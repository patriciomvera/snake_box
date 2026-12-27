import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s28501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963857187447791646) (lf 57349) (lf 57349)) (node (lf 26941055082509) (lf 900814488709169196) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535523106831) (lf 738675560435449868) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662517) (lf 101165136478230) (lf 16443662517) (lf 16443662517))) (node (node (lf 42333143932933) (lf 711654508266242076) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702859460773) (lf 9298122879135705120814) (lf 134702859460773) (lf 134702859460773)) (node (lf 778333) (lf 1062939682415673380) (lf 778333) (lf 778333)) (node (lf 1153058410315284664) (lf 1044949475108126800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691175955) (lf 8265105201110486532124) (lf 3691175955) (lf 3691175955)) (node (lf 1400987) (lf 9298077847537477845046) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 1130533264412213352) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 29140078370853) (lf 1116979577060179998) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679493) (lf 1144026463994495052) (lf 1679493) (lf 1679493)) (node (lf 7449976939) (lf 9076536751577721241612) (lf 7449976939) (lf 7449976939)) (lf 3162451))) (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 9298122878036193493036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791076936) (lf 738675560569667598) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 66528440148023) (lf 101166076002340) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758734477) (lf 9371720694350722990108) (lf 13758734477) (lf 13758734477)) (node (lf 12416639155) (lf 9371765743541136310324) (lf 12416639155) (lf 12416639155)) (node (lf 1728667) (lf 129752774836272) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 8781695123058330501190) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 819742003734659206) (lf 92369580261406) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9372062982216054931510) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 140754334695542) (lf 7852564517) (lf 7852564517)) (lf 3490079)) (node (node (lf 1026915284316102788) (lf 7379472340983537303592) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 126458200121478) (lf 1117015860944044110) (lf 126458200121478) (lf 126458200121478)) (node (lf 13429788191944845590572) (lf 7305649321597894688782) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195235))) (node (node (node (lf 4764803079) (lf 963880277192015907) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622121) (lf 9150395804158429397038) (lf 35737416622121) (lf 35737416622121)) (node (lf 1810581) (lf 738675560972320788) (lf 1810581) (lf 1810581)) (node (lf 140204444672183) (lf 9002902910864219226148) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96217938911367) (lf 9150395794262824747036) (lf 96217938911367) (lf 96217938911367)) (node (lf 136901614297269) (lf 9371864822732938641460) (lf 136901614297269) (lf 136901614297269)) (node (lf 2072797) (lf 129754721378412) (lf 2072797) (lf 2072797)) (lf 141304359002337)) (node (node (lf 1269899) (lf 7379508364282998194206) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 9371909865326282195008) (lf 8523341879) (lf 8523341879)) (node (lf 7449927751) (lf 7674584199774221926408) (lf 7449927751) (lf 7449927751)) (lf 3309873)) (node (node (lf 126456052433030) (lf 918826688195428392) (lf 126456052433030) (lf 126456052433030)) (node (lf 128106595147913) (lf 138555109113976) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 9076734911060837531662) (lf 69826438324271) (lf 69826438324271)) (lf 3195253))) (node (node (node (lf 13490004103) (lf 139646433083459) (lf 13490004103) (lf 13490004103)) (node (lf 64324987412517) (lf 109962840309806) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553951430) (lf 936833944711200790) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440393833) (lf 127555697705008) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14161207443) (lf 7896107269240841109532) (lf 14161207443) (lf 14161207443)) (node (lf 516123) (lf 139650057355316) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 1130534361642156102) (lf 17114603743) (lf 17114603743)) (lf 3195139)) (node (node (lf 10671546511) (lf 864777995108745246) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 9150548940839411433544) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282128667113555558440) (lf 1153049057083326472) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881)) (node (node (lf 128105521160329) (lf 95669054717996) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124497688531386380) (lf 1130512367248523272) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16443662515) (lf 936849887495585812) (lf 16443662515) (lf 16443662515)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 819747494782369827) (lf 548875) (lf 548875)) (node (lf 90673421238059478307651620) (lf 9371846803936382615596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 101165472776204) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114405) (lf 936849887629803542) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887797121270128132100) (lf 6420223628153316507676) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857885867424759956) (lf 9371954891426951331886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584825608356753915930) (lf 1098968479434702884) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 1108013064030961768) (lf 1024123) (lf 1024123))) (node (node (lf 5838921751) (lf 9371909845535072895004) (lf 5838921751) (lf 5838921751)) (node (lf 1548349) (lf 1135007169977630774) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 140754334580840) (lf 1925349) (lf 1925349)) (lf 3408153)) (node (node (lf 88255274414894044026257412) (lf 117658348077086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 47834058006599) (lf 9371954907919625748556) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 1062950676525318156) (lf 15906726059) (lf 15906726059)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 963870381587324982) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 9298167914032467279916) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 891797947900542990) (lf 15101206729) (lf 15101206729)) (node (lf 69826975162455) (lf 1107975676205858852) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171471) (lf 7527055294175667142684) (lf 1171471) (lf 1171471)) (node (lf 16577405111) (lf 9371810779537410097204) (lf 16577405111) (lf 16577405111)) (node (lf 1810525) (lf 134150821412912) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 1153052359779008582) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851398) (lf 7895981169550786134046) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091061) (lf 9371846814931498893376) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 666607514862911496) (lf 15638241445) (lf 15638241445)) (lf 3227941)) (node (node (lf 11745435783) (lf 94569274638376) (lf 11745435783) (lf 11745435783)) (node (lf 44535120453641) (lf 123159664394326) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307900154029) (lf 8781388847497343172622) (lf 130307900154029) (lf 130307900154029)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 1144024264971190339) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 7527091332868290822190) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 1130512368053829652) (lf 7986667591) (lf 7986667591)) (node (lf 140204310421719) (lf 8781587017975575740452) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171593) (lf 7379517370382741323804) (lf 1171593) (lf 1171593)) (node (lf 106115288703145) (lf 1135006070466002996) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353181) (lf 138005085356148) (lf 16980353181) (lf 16980353181)) (lf 141304358772929)) (node (node (lf 10478164998020038606860) (lf 98966650126366) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575607) (lf 139650862661696) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 891813890416492552) (lf 15638257863) (lf 15638257863)) (lf 3359031)) (node (node (lf 57727112224777) (lf 9371864816135868874792) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476249747592) (lf 698134917183275016) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13503516619794991923246) (lf 1153052356020912142) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277175))) (node (node (node (lf 900812293645844612) (lf 1144031961552699459) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11363716799950764670996) (lf 8265060175009817395246) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1108007568553853078) (lf 140747891458070) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956300021) (lf 17181376560) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1946329093) (lf 9371846795140289593372) (lf 1946329093) (lf 1946329093)) (node (lf 1564861) (lf 7896071254737473241142) (lf 1564861) (lf 1564861)) (node (lf 1843297) (lf 140754334302278) (lf 1843297) (lf 1843297)) (lf 3449251)) (node (node (lf 15100797085) (lf 7896107270340352737310) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 9150593976835685220424) (lf 12953559225) (lf 12953559225)) (node (lf 136904835915977) (lf 6051171644292049518604) (lf 136904835915977) (lf 136904835915977)) (lf 3227975)) (node (node (lf 90068884478223274941366282) (lf 7527082324569524437036) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1130531058946473992) (lf 15906480331) (lf 15906480331)) (node (lf 9224480056519836713138) (lf 1107986673335975956) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 810733699330375708)))) (node (node (node (node (lf 1204357) (lf 1144008871808360492) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 9371864818334892130348) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1044920335097200652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664461493) (lf 140749837615126) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293049483) (lf 9371702679952213475356) (lf 95118293049483) (lf 95118293049483)) (node (lf 1499191) (lf 9298276001523035996206) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 12349300784) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 140753327554668) (lf 2056435) (lf 2056435))) (node (node (lf 84023517546408279781031942) (lf 136349911810076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389140541) (lf 9298122883533751631926) (lf 8389140541) (lf 8389140541)) (node (lf 1990891) (lf 1108015261108060268) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 99517145063557) (lf 123155906297886) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217821732469624815622) (lf 9298276018015710412876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 918839882200670272) (lf 11074117765) (lf 11074117765)) (node (lf 11745452175) (lf 139649520484396) (lf 11745452175) (lf 11745452175)) (node (lf 1990867) (lf 1062934733740933134) (lf 1990867) (lf 1990867)) (node (lf 113039213253971786519593046) (lf 1044936279626416164) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 9961593105863866925062) (lf 95667980976156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135801968418967) (lf 8265042163909842763828) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369933) (lf 17181138992) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 9076861048134287851600) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 188425) (lf 7379481342685233922078) (lf 188425) (lf 188425)) (node (lf 9298023808193998979228) (lf 9150503900445091135552) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 2007269) (lf 8781316786604770230280) (lf 2007269) (lf 2007269)) (lf 3391789)) (node (node (lf 15503532167) (lf 95668786282536) (lf 15503532167) (lf 15503532167)) (node (lf 7047094345) (lf 138552827412566) (lf 7047094345) (lf 7047094345)) (node (lf 139104127393965) (lf 101164599607310) (lf 139104127393965) (lf 139104127393965)) (lf 3342697))) (node (node (node (lf 1171591) (lf 13690830915) (lf 1171591) (lf 1171591)) (node (lf 12282405043) (lf 100067235512366) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 1071941933398343700) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323383) (lf 8781695104366632828964) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1712269) (lf 100066027552796) (lf 1712269) (lf 1712269)) (node (lf 864792845495992488) (lf 9150548929844295155764) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338079) (lf 17181925560) (lf 6510338079) (lf 6510338079)) (lf 141303956119745)) (node (node (lf 14832345229) (lf 7896026205547059920926) (lf 14832345229) (lf 14832345229)) (node (lf 12819292319) (lf 112163608428616) (lf 12819292319) (lf 12819292319)) (node (lf 1958119) (lf 1071957875511640072) (lf 1958119) (lf 1958119)) (lf 3359035)) (node (node (lf 11342749833) (lf 1134999473396236328) (lf 11342749833) (lf 11342749833)) (node (lf 15772262603) (lf 698140414741495816) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 8781325800401094754324) (lf 131407344877742) (lf 131407344877742)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 16912449603) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 9371864819434403758126) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120885321) (lf 101166076878884) (lf 8120885321) (lf 8120885321)) (node (lf 141303956299961) (lf 1062963868517138480) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12147925139) (lf 9298077833243826683932) (lf 12147925139) (lf 12147925139)) (node (lf 2056381) (lf 7896107283534492270646) (lf 2056381) (lf 2056381)) (node (lf 17248821471) (lf 1130533262801600592) (lf 17248821471) (lf 17248821471)) (lf 3178761)) (node (node (lf 1843357) (lf 9371846796239801221150) (lf 1843357) (lf 1843357)) (node (lf 581699) (lf 138551887888456) (lf 581699) (lf 581699)) (node (lf 136904835670185) (lf 828744804203675660) (lf 136904835670185) (lf 136904835670185)) (lf 3391821)) (node (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 14027432077) (lf 1130534357481406472) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867061) (lf 9076861015148939018260) (lf 68727597867061) (lf 68727597867061)) (lf 85767142006812)))) (node (node (node (node (lf 80273610948740) (lf 11677491246) (lf 80273610948740) (lf 80273610948740)) (node (lf 1062952877763674276) (lf 1144008871808450604) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 1098963530625744908) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023543) (lf 1153049058022850582) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 774704903049543708) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 7379517383576880857140) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056415) (lf 114359611818032) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 140753998643318) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100615985488007) (lf 9372080982320913285148) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 136351656640566) (lf 4094009373) (lf 4094009373)) (node (lf 7852597349) (lf 1108016360619688046) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 126458200129735) (lf 14362001486) (lf 126458200129735) (lf 126458200129735)) (node (lf 68726792429645) (lf 828743704826249230) (lf 68726792429645) (lf 68726792429645)) (lf 3490145))) (node (node (node (lf 1351813) (lf 1116998268757762112) (lf 1351813) (lf 1351813)) (node (lf 16040452239) (lf 7527082325669036064814) (lf 16040452239) (lf 16040452239)) (node (lf 16309182611) (lf 1107970730014720014) (lf 16309182611) (lf 16309182611)) (node (lf 136905775538391) (lf 7674737337554715590692) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10671480967) (lf 810733700068573212) (lf 10671480967) (lf 10671480967)) (node (lf 16577388695) (lf 918833285265195060) (lf 16577388695) (lf 16577388695)) (node (lf 15101305037) (lf 114361558589520) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099733975230) (lf 9076897092324469669996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 12885540928) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 7674521149379438624776) (lf 7449944167) (lf 7449944167)) (lf 3178801)) (node (node (lf 100067236446342) (lf 900812289685913640) (lf 100067236446342) (lf 100067236446342)) (node (lf 14027399367) (lf 136354475212896) (lf 14027399367) (lf 14027399367)) (node (lf 1135037413930401964) (lf 7674737325460087685134) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3244399))) (node (node (node (lf 1630343) (lf 117653516173347) (lf 1630343) (lf 1630343)) (node (lf 16308953267) (lf 7896071250339426730030) (lf 16308953267) (lf 16308953267)) (node (lf 135804653068487) (lf 101165472858134) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372063017957968232630) (lf 1153051257985663012) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1543675923) (lf 7896071240443822080028) (lf 1543675923) (lf 1543675923)) (node (lf 1116998273120764072) (lf 9298167918430513791028) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8523604047) (lf 1130531063107223622) (lf 8523604047) (lf 8523604047)) (lf 1157564758855778496)) (node (node (lf 10551960965571011592206) (lf 9297978755151535980574) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325151) (lf 1135017065582280776) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1153030365385375752) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 15637749897) (lf 9298167911833444024360) (lf 15637749897) (lf 15637749897)) (node (lf 1679437) (lf 137997836484616) (lf 1679437) (lf 1679437)) (node (lf 7986913395) (lf 101165002260500) (lf 7986913395) (lf 7986913395)) (lf 3506557))) (node (node (node (lf 13624500363) (lf 1144052852273938499) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 1135002771931119662) (lf 101716973625493) (lf 101716973625493)) (node (lf 794697) (lf 936838892849070116) (lf 794697) (lf 794697)) (node (lf 136905641238713) (lf 1108015258624950320) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925125) (lf 10469621788) (lf 12147925125) (lf 12147925125)) (node (lf 2056383) (lf 9371846809433940754486) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 1130538760359821392) (lf 876645) (lf 876645)) (lf 3326217)) (node (node (lf 303139) (lf 9298077834343338311710) (lf 303139) (lf 303139)) (node (lf 13758963845) (lf 1008918473160114252) (lf 13758963845) (lf 13758963845)) (node (lf 9150634525732254580904) (lf 7305649320498383061004) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359)) (node (node (lf 1417261) (lf 7896071249239915102252) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 140754333794312) (lf 15906480269) (lf 15906480269)) (node (lf 16712114419) (lf 7674584207470803320854) (lf 16712114419) (lf 16712114419)) (lf 1144000075715338268))))) (node (node (node (node (node (lf 90117) (lf 10603749406) (lf 90117) (lf 90117)) (node (lf 59926672416805) (lf 7896107278036934131756) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028331806735) (lf 1130493675819008012) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104933028069) (lf 936831191234248726) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 42334217674757) (lf 7895918118056491204636) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322458773) (lf 9371909855430677545006) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 1130533259848810532) (lf 761931) (lf 761931)) (node (lf 1121531563521933496) (lf 140751448506448) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2080563207) (lf 117658213859356) (lf 2080563207) (lf 2080563207)) (node (lf 2056363) (lf 9371864823832450269238) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 1071984265065775208) (lf 942147) (lf 942147)) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 1134993975838097438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369609349) (lf 117661435084876) (lf 15369609349) (lf 15369609349)) (node (lf 7449960523) (lf 891789696731316236) (lf 7449960523) (lf 7449960523)) (lf 3293523))) (node (node (node (lf 1409392645) (lf 1135006070465912884) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 9371909854331165917228) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1130493675953225742) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826975260759) (lf 891802890870849572) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 95118293049477) (lf 6641611578635998052380) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 7527136372163099492404) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056395) (lf 138004547862576) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 1153049061244076102) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963857191810515078) (lf 9297915704756752678942) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980123837) (lf 7896107289032050409536) (lf 16980123837) (lf 16980123837)) (node (lf 15906709733) (lf 828739306377019400) (lf 15906709733) (lf 15906709733)) (lf 3522847)) (node (node (lf 1026919682362613892) (lf 774711500119310376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 16643981390) (lf 1646665) (lf 1646665)) (node (lf 13429720636300764741676) (lf 7674584203072756809742) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3260771))) (node (node (node (lf 1543626759) (lf 963880277192015939) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605737) (lf 9297969756748374245422) (lf 35737416605737) (lf 35737416605737)) (node (lf 2007189) (lf 85222083657748) (lf 2007189) (lf 2007189)) (node (lf 136905775440087) (lf 9076689887159191650340) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 783713206178758790) (lf 9297969746852769595420) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106115288719529) (lf 1008905279020580916) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810589) (lf 138004548485228) (lf 1810589) (lf 1810589)) (lf 141304359002305)) (node (node (lf 1286173) (lf 7527082316872943042590) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 123158187999296) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 1153011673687425032) (lf 7986798663) (lf 7986798663)) (lf 3309875)) (node (node (lf 1384489) (lf 7896125290236420390952) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 139654620758136) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291535) (lf 1153035863346249742) (lf 69826438291535) (lf 69826438291535)) (lf 3228021))) (node (node (node (lf 11342520453) (lf 14362001475) (lf 11342520453) (lf 11342520453)) (node (lf 64324987297813) (lf 9150485876150976970798) (lf 64324987297813) (lf 64324987297813)) (node (lf 999917328870719638) (lf 1044920335768289302) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147509) (lf 129754720993328) (lf 8121147509) (lf 8121147509))) (node (node (lf 7748434236364146507923) (lf 8265042150715703230492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007679) (lf 9372062981116543303732) (lf 1007679) (lf 1007679)) (node (lf 17114587351) (lf 1130537660177088582) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 12819095703) (lf 7896071241543333707806) (lf 12819095703) (lf 12819095703)) (node (lf 1441187619047702576) (lf 9298122893429356281928) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751456828358694338600) (lf 9076861008551869251592) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 1044936279962452104) (lf 9297942734051098345516) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 936833943771676680) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577880275) (lf 1044936278552674324) (lf 16577880275) (lf 16577880275)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783720896249823267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238057828838834188) (lf 918828887218683948) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100949364644900102929465414) (lf 138001058463756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905641205941) (lf 1044936278686892054) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537246859) (lf 756690504540028956) (lf 10537246859) (lf 10537246859)) (node (lf 9002839869819446395028) (lf 136351119769646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1107975678689460260) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 140753059119208) (lf 1040507) (lf 1040507))) (node (node (lf 30238650327059) (lf 123155772080156) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362575925) (lf 1144014369366589494) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 1071986464089030764) (lf 1990885) (lf 1990885)) (lf 3424537)) (node (node (lf 99517413531813) (lf 9150548917749667250206) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821735768226848834) (lf 136353133035596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943819) (lf 140749837533196) (lf 16040943819) (lf 16040943819)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 12214362166) (lf 11074084997) (lf 11074084997)) (node (lf 11142112670088899674126) (lf 9371954890327439704108) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1728595) (lf 1130512367651176462) (lf 1728595) (lf 1728595)) (node (lf 69826975162423) (lf 140748494602276) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 43433863667727) (lf 783712102304301084) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 7527172400960118521908) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 138005084799024) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902529118) (lf 1153056757825585222) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7896026205551422750854) (lf 8264916051025648255006) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12684992669) (lf 918839882334961728) (lf 12684992669) (lf 12684992669)) (node (lf 16443613413) (lf 828743704423596040) (lf 16443613413) (lf 16443613413)) (lf 3309861)) (node (node (lf 15503581353) (lf 7379481348182792060968) (lf 15503581353) (lf 15503581353)) (node (lf 7047028807) (lf 9150593984532266614870) (lf 7047028807) (lf 7047028807)) (node (lf 139104127590605) (lf 9002749776382260445198) (lf 139104127590605) (lf 139104127590605)) (lf 3228009))) (node (node (node (lf 1122439) (lf 112155421147171) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 819750794927980590) (lf 3691421747) (lf 3691421747)) (node (lf 5839052823) (lf 936833944576983060) (lf 5839052823) (lf 5839052823)) (node (lf 140204310421687) (lf 9002947946860493013028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1712271) (lf 819740899323330588) (lf 1712271) (lf 1712271)) (node (lf 136902151184565) (lf 1144013269854961716) (lf 136902151184565) (lf 136902151184565)) (node (lf 1826911) (lf 135252279517302) (lf 1826911) (lf 1826911)) (lf 141304224751841)) (node (node (lf 10537312397) (lf 7379517371482252951582) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 9298276011418640646208) (lf 12953575599) (lf 12953575599)) (node (lf 1908967) (lf 936849886690279432) (lf 1908967) (lf 1908967)) (lf 3408183)) (node (node (lf 57727649128457) (lf 963862685006020648) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 698136016694919176) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 675621311187435540) (lf 140203773485231) (lf 140203773485231)) (lf 3449251))) (node (node (node (lf 1138699) (lf 15033172003) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 112161863598126) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 140754333909014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1062958370958917680) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3557007381) (lf 918820091125661724) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 6510338129) (lf 1044949473161969744) (lf 6510338129) (lf 6510338129)) (lf 3482023)) (node (node (lf 1581215) (lf 8265042151815214858270) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9298167929425630068808) (lf 17248559293) (lf 17248559293)) (node (lf 128108608430249) (lf 1152999579327774732) (lf 128108608430249) (lf 128108608430249)) (lf 3260743)) (node (node (lf 11745468587) (lf 8264952087519248678956) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 1062934733338279944) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 140749837598740) (lf 2007157) (lf 2007157)) (lf 819740898585133084)))) (node (node (node (node (lf 1138823) (lf 810743593928343587) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 963864884029276204) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1062934733606715404) (lf 1712209) (lf 1712209)) (node (lf 16980549813) (lf 1153030366324899862) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093899) (lf 6420241642551826022428) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633258007) (lf 9372062977818008420398) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810587) (lf 16845832240) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 140753461772398) (lf 2056427) (lf 2056427))) (node (node (lf 100615985488019) (lf 138548935098396) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 123157516910646) (lf 4094074925) (lf 4094074925)) (node (lf 133056612319460) (lf 1130538762238869612) (lf 133056612319460) (lf 133056612319460)) (lf 3473693)) (node (node (lf 125906229469349) (lf 9150593953745941037086) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 9372062994310682837068) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 1153035863212032012) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 1155205) (lf 105558351282211) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 9372062976718496792620) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1071941932995690510) (lf 1728659) (lf 1728659)) (node (lf 113039213253971786519593014) (lf 1062950678135930916) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 9961593105864873598982) (lf 9297942725255005323292) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12819292311) (lf 109963242962996) (lf 12819292311) (lf 12819292311)) (node (lf 6241755165) (lf 17181925424) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887647) (lf 1153052360450097232) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 172041) (lf 7527055295275178770462) (lf 172041) (lf 172041)) (node (lf 1564735) (lf 9298077853035035983936) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 675614714117668872) (lf 16443547813) (lf 16443547813)) (lf 3457325)) (node (node (lf 12282355847) (lf 98967321215016) (lf 12282355847) (lf 12282355847)) (node (lf 5436416009) (lf 139652339056726) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598604) (lf 140747018207246) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195245))) (node (node (node (lf 13355835527) (lf 1117004865827602499) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 9297978763947629002798) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 140754333892628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310192311) (lf 9076843009546522525732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712265) (lf 9371765730346996776988) (lf 1712265) (lf 1712265)) (node (lf 1116998273120780468) (lf 9371909858729212428340) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6376054863) (lf 936857584546742342) (lf 6376054863) (lf 6376054863)) (lf 1157564759124410592)) (node (node (lf 8117414155484147122316) (lf 8264961087021922041886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 963880277192065096) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 140749837500424) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 15637749925) (lf 8265105207707556298792) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 738675560167014408) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663150) (lf 738671705970737172) (lf 139654017663150) (lf 139654017663150)) (lf 3391869))) (node (node (node (lf 11476770955) (lf 17046683715) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447589) (lf 963865983540903982) (lf 103916265447589) (lf 103916265447589)) (node (lf 712777) (lf 138001058660388) (lf 712777) (lf 712777)) (node (lf 136905775456441) (lf 1098992666072973360) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99516339626117) (lf 9371864809538799108124) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564851) (lf 8265042165009354391606) (lf 1564851) (lf 1564851)) (node (lf 17248821457) (lf 1071971070926241872) (lf 17248821457) (lf 17248821457)) (lf 3211529)) (node (node (lf 15101075613) (lf 8265060166213724373022) (lf 15101075613) (lf 15101075613)) (node (lf 614467) (lf 139651399532616) (lf 614467) (lf 614467)) (node (lf 1117020816129425608) (lf 8707538819708075819020) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457357)) (node (node (lf 15772016811) (lf 9150404810258172526636) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323533) (lf 1098963530357309448) (lf 130306155323533) (lf 130306155323533)) (node (lf 13724936103172250681444) (lf 1153051256911921172) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 963856087936163868)))) (node (node (node (node (lf 1089541) (lf 1144009971319988270) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 8265105209906579554348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1107970729880502284) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511271) (lf 9076861016248450646038) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 13758472325) (lf 94568469331996) (lf 13758472325) (lf 13758472325)) (node (lf 1396180759362289686) (lf 8264961099116549947444) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1826971) (lf 138002668585008) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 8560226107782356140102) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532423) (lf 6346436652957855711262) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 138550679928886) (lf 8389107757) (lf 8389107757)) (node (lf 7047258149) (lf 1130538762373087342) (lf 7047258149) (lf 7047258149)) (lf 3408159)) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661167575174) (lf 1117010363385823310) (lf 117661167575174) (lf 117661167575174)) (node (lf 68726792429613) (lf 6051207674188580175886) (lf 68726792429613) (lf 68726792429613)) (lf 3514795))) (node (node (node (lf 1105927) (lf 1135012667535679552) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 7896017207143898185774) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2007251) (lf 1130538755930636302) (lf 2007251) (lf 2007251)) (node (lf 136905775538359) (lf 8560181053094384680996) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222791) (lf 7896017197248293535772) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 8265060178308352278580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 138002669437008) (lf 16980386013) (lf 16980386013)) (lf 9445881521099197104318)) (node (node (lf 1286299) (lf 9150368773764572102686) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 1144019866924728384) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 8781325793804024987656) (lf 7986815079) (lf 7986815079)) (lf 3211569)) (node (node (lf 126456052433064) (lf 7896107275837910876200) (lf 126456052433064) (lf 126456052433064)) (node (lf 15638012103) (lf 138553498501216) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413527748780) (lf 8560181040999756775438) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3285391))) (node (node (node (lf 1122313) (lf 117653516173379) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 105564793733166) (lf 16308920467) (lf 16308920467)) (node (lf 122609976533143) (lf 138001058545686) (lf 122609976533143) (lf 122609976533143)) (node (lf 9372063017957162926262) (lf 9076870031144286797860) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (node (lf 516157) (lf 9371954894725486215220) (lf 516157) (lf 516157)) (node (lf 6375989279) (lf 1062958374113345606) (lf 6375989279) (lf 6375989279)) (lf 1157563659344150720)) (node (node (lf 10551960982613777399830) (lf 9371765731446508404766) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1144024264971239496) (lf 1581121) (lf 1581121)) (node (lf 66527500509225) (lf 8560226073697495678984) (lf 66527500509225) (lf 66527500509225)) (lf 3440961)) (node (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 101165472743432) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 1062930883168043028) (lf 7852679251) (lf 7852679251)) (lf 3539325))) (node (node (node (lf 7453250302387237781643) (lf 6198817663272125448220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025317) (lf 1144009971320078382) (lf 134702591025317) (lf 134702591025317)) (node (lf 991329) (lf 1130517866685792292) (lf 991329) (lf 991329)) (node (lf 141303956185273) (lf 140753326932016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 810733704834072708) (lf 1116978477548552220) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466539) (lf 918834384776822838) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 140751448268880) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 352291) (lf 9371864810638310735902) (lf 352291) (lf 352291)) (node (lf 1876169) (lf 13690847308) (lf 1876169) (lf 1876169)) (node (lf 1117020816129196200) (lf 7674584201973245181964) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3178833)) (node (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136905641320629) (lf 8560027923010472411158) (lf 136905641320629) (lf 136905641320629)) (lf 900806791724818462))))) (node (node (node (node (node (lf 90119) (lf 1116979577060089886) (lf 90119) (lf 90119)) (node (lf 59926672416781) (lf 109962706092076) (lf 59926672416781) (lf 59926672416781)) (node (lf 43435743043599) (lf 85221546786828) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582645) (lf 140747555078166) (lf 16980582645) (lf 16980582645))) (node (node (lf 42334217805837) (lf 8264852999531353325596) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 123156980039726) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007709) (lf 1071946881670430756) (lf 1007709) (lf 1007709)) (node (lf 1153058410315186360) (lf 1062977067757174888) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3691241495) (lf 9150548916650155622428) (lf 3691241495) (lf 3691241495)) (node (lf 2056347) (lf 1008906378532208694) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 1099005862830047336) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260687)) (node (node (lf 88255274378863047984037892) (lf 1144001175227056158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358017413252) (lf 123158993305676) (lf 125358017413252) (lf 125358017413252)) (node (lf 16040960235) (lf 936825693676109836) (lf 16040960235) (lf 16040960235)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 1144013269854871604) (lf 2483134469) (lf 2483134469)) (node (lf 26941189349391) (lf 123156845821996) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432137) (lf 85221681004558) (lf 14027432137) (lf 14027432137)) (node (lf 69826975260727) (lf 936838887815643172) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 112711552835717) (lf 6715398554930970476572) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819308727) (lf 7896071253637961613364) (lf 12819308727) (lf 12819308727)) (node (lf 1663131) (lf 130852286480432) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 9076861042636729712710) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870386419851410) (lf 7379472335485979164702) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 8265042170506912530496) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 9076437670186895654920) (lf 16443580645) (lf 16443580645)) (lf 3178789)) (node (node (lf 1026919682631049348) (lf 7895981175048344272936) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436416071) (lf 16912449614) (lf 5436416071) (lf 5436416071)) (node (lf 139104127639757) (lf 8560027918612425900046) (lf 139104127639757) (lf 139104127639757)) (lf 3309923))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (node (lf 1369121227842879528) (lf 9371756733043346669614) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134155184259220) (lf 138001058529300) (lf 134155184259220) (lf 134155184259220)) (node (lf 136905775440055) (lf 1153030367264423972) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1171597) (lf 9371756723147742019612) (lf 1171597) (lf 1171597)) (node (lf 136902151184567) (lf 12080234548) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353229) (lf 130854233006190) (lf 16980353229) (lf 16980353229)) (lf 141304358969569)) (node (node (lf 10478020865789331144716) (lf 810734799580200990) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523341871) (lf 136352327729216) (lf 8523341871) (lf 8523341871)) (node (lf 16040927463) (lf 101164196954120) (lf 16040927463) (lf 16040927463)) (lf 3391797)) (node (node (lf 26940786647049) (lf 8265060171711282511912) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027399305) (lf 139654889193596) (lf 14027399305) (lf 14027399305)) (node (lf 69826438291503) (lf 1153049057485979662) (lf 69826438291503) (lf 69826438291503)) (lf 3162487))) (node (node (node (lf 13490004101) (lf 1117010363385823299) (lf 13490004101) (lf 13490004101)) (node (lf 11363464594523139899412) (lf 9371846805035894243374) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1108007568553951382) (lf 1062934734277804054) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147497) (lf 130854232637488) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220629) (lf 109961632350236) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 9372080995515052818484) (lf 417835) (lf 417835)) (node (lf 14967038111) (lf 1130538759688732742) (lf 14967038111) (lf 14967038111)) (lf 3227907)) (node (node (lf 8191210140077751713934) (lf 105563719991326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 9371909869724328706120) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282196222757367775272) (lf 1153051256106614792) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162439)) (node (node (lf 1400875) (lf 9371729710346070769708) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601153036) (lf 1130517864806744072) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880243) (lf 1062950677062189076) (lf 16577880243) (lf 16577880243)) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 963864884029186092) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 112161729380396) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 891797947766325260) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712114357) (lf 1062950677196406806) (lf 16712114357) (lf 16712114357))) (node (node (lf 11610988683) (lf 7895963154052764991516) (lf 11610988683) (lf 11610988683)) (node (lf 9002857884217955877012) (lf 138550143057966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 140748495478820) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1099008063799459948) (lf 2072827) (lf 2072827))) (node (node (lf 47830836371475) (lf 9150593952646429409308) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575917) (lf 8265105215404137693238) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1130534364192292972) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 95119098552453) (lf 9298122870339612098590) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040943787) (lf 8707754992490189996044) (lf 16040943787) (lf 16040943787)) (lf 3490139))) (node (node (node (lf 1122437) (lf 1135007169977540662) (lf 1122437) (lf 1122437)) (node (lf 11142328850567662002218) (lf 136350985551916) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 12470512451469747699730) (lf 936833944174329870) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 69826975031351) (lf 891813892295540772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9961448981879698046982) (lf 7895990175650529263644) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282388631) (lf 900818886755680308) (lf 12282388631) (lf 12282388631)) (node (lf 8389402717) (lf 135250333057072) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544902398014) (lf 8781695128555888640080) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675913) (lf 94568603549726) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 7896125303430559924288) (lf 16980091053) (lf 16980091053)) (node (lf 1941733) (lf 7305577260705321746440) (lf 1941733) (lf 1941733)) (lf 3457321)) (node (node (lf 12282306695) (lf 7527055300772736909352) (lf 12282306695) (lf 12282306695)) (node (lf 4899528713) (lf 9371954913417183887446) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590573) (lf 9076536752677232869390) (lf 139104127590573) (lf 139104127590573)) (lf 3260777))) (node (node (node (lf 13355786375) (lf 963882476215304259) (lf 13355786375) (lf 13355786375)) (node (lf 7717953587) (lf 7896026214343152943150) (lf 7717953587) (lf 7717953587)) (node (lf 7986667543) (lf 1044920335634071572) (lf 7986667543) (lf 7986667543)) (node (lf 135805995245751) (lf 9076734923155465437220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1155209) (lf 7896026204447548293148) (lf 1155209) (lf 1155209)) (node (lf 136901614280873) (lf 8265105214304626065460) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510338127) (lf 138005219573878) (lf 6510338127) (lf 6510338127)) (lf 141304224751809)) (node (node (lf 12684861589) (lf 7527091324072197799966) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 1044936277747367944) (lf 16577847527) (lf 16577847527)) (lf 3424567)) (node (node (lf 1333091880732491784) (lf 1008898681950814248) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5302231115) (lf 1130481580922486792) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452463) (lf 828744804740546580) (lf 140203773452463) (lf 140203773452463)) (lf 3187075))) (node (node (node (lf 1006739467) (lf 15033172035) (lf 1006739467) (lf 1006739467)) (node (lf 101716973740181) (lf 9150503890549486485550) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510272585) (lf 90170355744804) (lf 6510272585) (lf 6510272585)) (node (lf 136905775554745) (lf 140750776483888) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516339626131) (lf 112160655638556) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 1585320401457348688) (lf 1130531063778312272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3514795)) (node (node (lf 1843359) (lf 109961766567966) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9371954905720602493000) (lf 17248559289) (lf 17248559289)) (node (lf 136904835899593) (lf 666609713886167052) (lf 136904835899593) (lf 136904835899593)) (lf 3293511)) (node (node (lf 11611234443) (lf 98967589650476) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 1130533257969762312) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867123) (lf 1153030366190682132) (lf 68727597867123) (lf 68727597867123)) (lf 864776894858919964)))) (node (node (node (node (lf 1204359) (lf 900815587817930787) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 11543363628) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 1130533258238197772) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443547829) (lf 8781587010278994346006) (lf 16443547829) (lf 16443547829))) (node (node (lf 112711552835723) (lf 7379472334386467536924) (lf 112711552835723) (lf 112711552835723)) (node (lf 1396149973036711958) (lf 9372080992216517935150) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1827027) (lf 108862053597232) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 1108019661100728436) (lf 2072701) (lf 2072701))) (node (node (lf 118208171532435) (lf 139648446742556) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 9150593966940080570422) (lf 4094074909) (lf 4094074909)) (node (lf 1876069) (lf 140753327317100) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 99517413499013) (lf 9371954882630858309662) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9372081008709192351820) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792478797) (lf 9076861010750892507148) (lf 68726792478797) (lf 68726792478797)) (lf 3408225))) (node (node (node (lf 11074183301) (lf 963875879145463872) (lf 11074183301) (lf 11074183301)) (node (lf 12819226767) (lf 9372080991117006307372) (lf 12819226767) (lf 12819226767)) (node (lf 16309215443) (lf 1130534357884059662) (lf 16309215443) (lf 16309215443)) (node (lf 113038991888536552793096246) (lf 1071957877390688292) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10671480971) (lf 9371729701549977747484) (lf 10671480971) (lf 10671480971)) (node (lf 16577454263) (lf 9150485879449511854132) (lf 16577454263) (lf 16577454263)) (node (lf 8389369885) (lf 108864000450630) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 9076861061328427384936) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 153933104447496) (lf 7895990176750040891422) (lf 153933104447496) (lf 153933104447496)) (node (lf 4362592311) (lf 9371864829330008408128) (lf 4362592311) (lf 4362592311)) (node (lf 1876133) (lf 828744803935240200) (lf 1876133) (lf 1876133)) (lf 3359023)) (node (node (lf 15503646895) (lf 8264961092519480180776) (lf 15503646895) (lf 15503646895)) (node (lf 57729796874249) (lf 9298276023513268551766) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413930598572) (lf 1044936278150021134) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3244397))) (node (node (node (lf 1237127) (lf 1135019264605519939) (lf 1237127) (lf 1237127)) (node (lf 16308936883) (lf 9371765740242601426990) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 738675561106538518) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363734) (lf 1153049058962374692) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 114358739894408) (lf 7379562406379015110684) (lf 114358739894408) (lf 114358739894408)) (node (lf 1116994424628740264) (lf 123157382692916) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8523604055) (lf 1130517868967493702) (lf 8523604055) (lf 8523604055)) (lf 1157564759124410560)) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 13422411848) (lf 12819226783) (lf 12819226783)) (node (lf 2023655) (lf 7674737322161552801800) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 12416524425) (lf 117659019165736) (lf 12416524425) (lf 12416524425)) (node (lf 15772246155) (lf 1130493675550572552) (lf 15772246155) (lf 15772246155)) (node (lf 139654017630382) (lf 7305649324896429572116) (lf 139654017630382) (lf 139654017630382)) (lf 3416479))) (node (node (node (lf 13624254603) (lf 1135043453861691459) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 11677581358) (lf 103916265447573) (lf 103916265447573)) (node (lf 991319) (lf 891802896575283236) (lf 991319) (lf 991319)) (node (lf 141303956283625) (lf 140751447654448) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537312389) (lf 963856087936253980) (lf 10537312389) (lf 10537312389)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 1153045214564942032) (lf 1130537660848177232) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3227913)) (node (node (lf 1843393) (lf 112160789856286) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9298276015816687157320) (lf 680003) (lf 680003)) (node (lf 1117020816129425576) (lf 738667307924226060) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3359055)) (node (node (lf 15771984011) (lf 9371765739143089799212) (lf 15771984011) (lf 15771984011)) (node (lf 15906611405) (lf 1107970729612066824) (lf 15906611405) (lf 15906611405)) (node (lf 13724918087124272316468) (lf 828752501456273430) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 10469531676)))) (node (node (node (node (lf 872488965) (lf 918833285130903604) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 117659287601196) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644407632502292552) (lf 1130538755796418572) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69827109511255) (lf 1153052356557783062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 11611119757) (lf 9150359765465805717532) (lf 11611119757) (lf 11611119757)) (node (lf 1396180759832092694) (lf 100067638165556) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 1728715) (lf 127553751547952) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 8781587036667273412678) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782210711) (lf 7527028273677414498334) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 139650191573046) (lf 8389107741) (lf 8389107741)) (node (lf 7852630117) (lf 140754334629998) (lf 7852630117) (lf 7852630117)) (lf 3440927)) (node (node (lf 810742502202318980) (lf 9298275992726942973982) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 126457260597382) (lf 1144031961552699470) (lf 126457260597382) (lf 126457260597382)) (node (lf 68726792233005) (lf 1153003977508569102) (lf 68726792233005) (lf 68726792233005)) (lf 3539297))) (node (node (node (lf 1006706695) (lf 1144019866924638272) (lf 1006706695) (lf 1006706695)) (node (lf 26941189365801) (lf 8264952088618760306734) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728661) (lf 140754333843470) (lf 1728661) (lf 1728661)) (node (lf 140204444672231) (lf 8707755005684329529380) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745353871) (lf 8264952078723155656732) (lf 11745353871) (lf 11745353871)) (node (lf 106115288719541) (lf 112162266251316) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 127555698122856) (lf 15101304989) (lf 15101304989)) (lf 9408965512754617893054)) (node (node (lf 1302683) (lf 9297942726354516951070) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 7047274567) (lf 1153003977105915912) (lf 7047274567) (lf 7047274567)) (lf 3244337)) (node (node (lf 126455515512966) (lf 109962437656616) (lf 126455515512966) (lf 126455515512966)) (node (lf 13490512009) (lf 139653010145376) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1153030365788028942) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 9740205152082650513412) (lf 639043) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089971177462849682) (lf 9371810776238875213870) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804653068439) (lf 891797948437413910) (lf 135804653068439) (lf 135804653068439)) (node (lf 9372058511608756486326) (lf 108863999754288) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12013707411) (lf 9371810766343270563868) (lf 12013707411) (lf 12013707411)) (node (lf 499763) (lf 136351522422836) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 1130533262130511942) (lf 8523603999) (lf 8523603999)) (lf 3162371)) (node (node (lf 10551960982613777399822) (lf 7379562407478526738462) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 8265105225299742343240) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004680) (lf 8781587002582412951560) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473729)) (node (node (lf 128105521160357) (lf 6715398563727063498796) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162573) (lf 138001058430984) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896979) (lf 140747420860436) (lf 7986896979) (lf 7986896979)) (lf 3359103))) (node (node (node (lf 1155085) (lf 6420178592157042720796) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 117659421818926) (lf 134702591025301) (lf 134702591025301)) (node (lf 991305) (lf 1044925283906158628) (lf 991305) (lf 991305)) (node (lf 1153058410315284712) (lf 936857586492899398) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1237015) (lf 1134992876326469660) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 8265060179407863906358) (lf 1466523) (lf 1466523)) (node (lf 827459) (lf 140754334384208) (lf 827459) (lf 827459)) (lf 3195149)) (node (node (lf 417827) (lf 963857187447881758) (lf 417827) (lf 417827)) (node (lf 1646725) (lf 1117004865827618892) (lf 1646725) (lf 1646725)) (node (lf 1117020815994978472) (lf 8560027917512914272268) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3211601)) (node (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806795) (lf 698139315498287116) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980549875) (lf 8781388851895389683734) (lf 16980549875) (lf 16980549875)) (lf 900806791725080606))))) (node (node (node (node (node (lf 548871) (lf 1144001175226966046) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 9298059827641410191404) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556239) (lf 137998104920076) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028021) (lf 891813891356016662) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887652997285959254020) (lf 86871887822876) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9002857885867424759972) (lf 9150593962542034059310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778267) (lf 1130534359360454692) (lf 778267) (lf 778267)) (node (lf 1153058410180968632) (lf 1099005864776204392) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838725143) (lf 9298122869240100470812) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 12214452278) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 1108013062084804712) (lf 1892581) (lf 1892581)) (lf 3277079)) (node (node (lf 88255274414891845003001860) (lf 8265105202209998159902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1044936278015803404) (lf 15906726091) (lf 15906726091)) (lf 3277145))) (node (node (node (lf 2483200005) (lf 918834384642531382) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 9150593961442522431532) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206733) (lf 101165472792590) (lf 15101206733) (lf 15101206733)) (node (lf 65428660084791) (lf 1044925280483147812) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7527046286980775231620) (lf 7379481341585722294300) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416639127) (lf 105565196386356) (lf 12416639127) (lf 12416639127)) (node (lf 9224371956932425629850) (lf 138004682096688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1153051260267364422) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870385950048390) (lf 774706002561171486) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 109964048269376) (lf 12685058205) (lf 12685058205)) (node (lf 1908965) (lf 1152999579059339272) (lf 1908965) (lf 1908965)) (lf 3195173)) (node (node (lf 12282355881) (lf 8264916056523206393896) (lf 12282355881) (lf 12282355881)) (node (lf 57729796874311) (lf 17046683726) (lf 57729796874311) (lf 57729796874311)) (node (lf 139104127639725) (lf 8707601871202370748430) (lf 139104127639725) (lf 139104127639725)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 1135017065582231619) (lf 4764917767) (lf 4764917767)) (node (lf 1369129474381414440) (lf 7379517380278345973806) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 891797948303196180) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 8560226089090658467876) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14026924173) (lf 7084369465202851627036) (lf 14026924173) (lf 14026924173)) (node (lf 136901614297257) (lf 1116991671688085556) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832738461) (lf 134152767889524) (lf 14832738461) (lf 14832738461)) (lf 141304358969537)) (node (node (lf 10478164998020038606868) (lf 8264952079822667284510) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 138551351017536) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 140746615554056) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012041) (lf 9372081032898448162936) (lf 15638012041) (lf 15638012041)) (node (lf 69826438094895) (lf 9076861011850404134926) (lf 69826438094895) (lf 69826438094895)) (lf 3252619))) (node (node (node (lf 13490266249) (lf 1135024762163740739) (lf 13490266249) (lf 13490266249)) (node (lf 11363716799950764785684) (lf 918829986730311726) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1108003719927611542) (lf 1071941933532561430) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131113) (lf 135252279214128) (lf 8121131113) (lf 8121131113))) (node (node (lf 1946329107) (lf 9298059818845317169180) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558540946620442) (lf 7527136373262611120182) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 17114587295) (lf 140750777180230) (lf 17114587295) (lf 17114587295)) (lf 3293443)) (node (node (lf 1302685) (lf 9150449838557864919070) (lf 1302685) (lf 1302685)) (node (lf 175926223011888) (lf 123158724870216) (lf 175926223011888) (lf 175926223011888)) (node (lf 13282196222757233557544) (lf 1153056753664835592) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3211591)) (node (node (lf 3154485291) (lf 7379508371979579588652) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285802504204) (lf 1044920334828765192) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16309182643) (lf 1071957876316946452) (lf 16309182643) (lf 16309182643)) (lf 3539327)))) (node (node (node (node (lf 1138821) (lf 11543085091) (lf 1138821) (lf 1138821)) (node (lf 130303739125925) (lf 9298077842039919706156) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 936833944040112140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 1107986673470193686) (lf 16980549861) (lf 16980549861))) (node (node (lf 13758472331) (lf 8264898035527627112476) (lf 13758472331) (lf 13758472331)) (node (lf 9002857885867424645268) (lf 139649654702126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 140754334023716) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1108015263054217324) (lf 2089211) (lf 2089211))) (node (node (lf 47832447049751) (lf 9371954881531346681884) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575901) (lf 117659958689846) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 1099008061853302892) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 125905692598437) (lf 9371909846634584522782) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772246187) (lf 1153030365653811212) (lf 15772246187) (lf 15772246187)) (lf 3539291))) (node (node (node (lf 10000375941) (lf 1144014369366499382) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122169870) (lf 138550008840236) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 1044920335231418382) (lf 1761491) (lf 1761491)) (node (lf 65427854778423) (lf 936849888569327652) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 9961593097067773902854) (lf 8264925057125391384604) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16577388723) (lf 7896107282434980642868) (lf 16577388723) (lf 16577388723)) (node (lf 6510321693) (lf 138005219033136) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 1153049061915164752) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 188437) (lf 6641611579735509680158) (lf 188437) (lf 188437)) (node (lf 16980091037) (lf 112163071557696) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 7674512142180183867400) (lf 15906676901) (lf 15906676901)) (lf 3309867)) (node (node (lf 15503646889) (lf 8264925063722461151272) (lf 15503646889) (lf 15503646889)) (node (lf 57729259986953) (lf 136353804124246) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 1153011674090078222) (lf 130307497500845) (lf 130307497500845)) (lf 3309929))) (node (node (node (lf 10134610055) (lf 13690830883) (lf 10134610055) (lf 10134610055)) (node (lf 92487031301390908245950482) (lf 8264961095818015064110) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 1062934734143586324) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310323415) (lf 1153035864822644772) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14026907785) (lf 8264961085922410414108) (lf 14026907785) (lf 14026907785)) (node (lf 136902151184553) (lf 117659824472116) (lf 136902151184553) (lf 136902151184553)) (node (lf 8523620447) (lf 17181376667) (lf 8523620447) (lf 8523620447)) (lf 141304224555201)) (node (node (lf 12684861581) (lf 819741998834958366) (lf 12684861581) (lf 12684861581)) (node (lf 12819292335) (lf 9372081002112122585152) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 1062950676256882696) (lf 16040911047) (lf 16040911047)) (lf 3506487)) (node (node (lf 12416524453) (lf 11274928168) (lf 12416524453) (lf 12416524453)) (node (lf 99740291179273090748661770) (lf 698139315229851656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017663206) (lf 7674521155976508391444) (lf 139654017663206) (lf 139654017663206)) (lf 3219847))) (node (node (node (lf 5033271307) (lf 16643981379) (lf 5033271307) (lf 5033271307)) (node (lf 99517816152213) (lf 9298077843139431333934) (lf 99517816152213) (lf 99517816152213)) (node (lf 794711) (lf 137999715532836) (lf 794711) (lf 794711)) (node (lf 141303956300009) (lf 1044949469739221040) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10537312403) (lf 9150503880653881835548) (lf 10537312403) (lf 10537312403)) (node (lf 1548443) (lf 900819986267308086) (lf 1548443) (lf 1548443)) (node (lf 15101321425) (lf 1062963871671484496) (lf 15101321425) (lf 15101321425)) (lf 3547567)) (node (node (lf 1581213) (lf 9298059819944828796958) (lf 1581213) (lf 1581213)) (node (lf 1153027620231151800) (lf 136352864600136) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474212521) (lf 6051207673089068548108) (lf 128108474212521) (lf 128108474212521)) (lf 3293515)) (node (node (lf 15772000427) (lf 7896026213243641315372) (lf 15772000427) (lf 15772000427)) (node (lf 15906513101) (lf 1071941932593037320) (lf 15906513101) (lf 15906513101)) (node (lf 68727329415221) (lf 1153035863748902932) (lf 68727329415221) (lf 68727329415221)) (lf 900805692213452828)))) (node (node (node (node (lf 1204363) (lf 963865983540813870) (lf 1204363) (lf 1204363)) (node (lf 846771849111306380) (lf 1116987273641574444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 1071941932861472780) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298276040563618513076) (lf 1153035863883120662) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537246853) (lf 7527046286976412385308) (lf 10537246853) (lf 10537246853)) (node (lf 1396180759832092722) (lf 7084369478396991160372) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1827019) (lf 138001997414448) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 140753864425588) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145171) (lf 9372062967922403770396) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 9371954895824997842998) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1099009161364930670) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 1008923970718318670) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792478765) (lf 6051198666989325418510) (lf 68726792478765) (lf 68726792478765)) (lf 3473761))) (node (node (node (lf 1220741) (lf 12885450816) (lf 1220741) (lf 1220741)) (node (lf 16040583343) (lf 6715425586424339398702) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 1098963530759962638) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672243) (lf 140749837729828) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745222795) (lf 7527082315773431414812) (lf 11745222795) (lf 11745222795)) (node (lf 135802505322647) (lf 9298059832039456702516) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843421) (lf 138001998348358) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106302) (lf 9076870070726705397868) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 237595) (lf 8264925058224903012382) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 963875879145553984) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 7305586267904576503816) (lf 1892455) (lf 1892455)) (lf 3506479)) (node (node (lf 15503581319) (lf 100066832859176) (lf 15503581319) (lf 15503581319)) (node (lf 7047028745) (lf 9372062999808240975958) (lf 7047028745) (lf 7047028745)) (node (lf 1067481769849749676) (lf 140749837549582) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3162479))) (node (node (node (lf 13355901063) (lf 1144026463994478659) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 7527136368864564609070) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 85222217875478) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957968363702) (lf 9076861023945032040484) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1204243) (lf 7527136358968959959068) (lf 1204243) (lf 1204243)) (node (lf 1116998273120780456) (lf 9150593965840568942644) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6376054815) (lf 1044943975603830854) (lf 6376054815) (lf 6376054815)) (lf 1157564759124213952)) (node (node (lf 10551816850382935736334) (lf 9150404802561591132190) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114325167) (lf 1117002666804363336) (lf 17114325167) (lf 17114325167)) (node (lf 1892551) (lf 8560181037701221892104) (lf 1892551) (lf 1892551)) (lf 3375425)) (node (node (lf 15637881001) (lf 123156577386536) (lf 15637881001) (lf 15637881001)) (node (lf 128656552321162) (lf 85221278351368) (lf 128656552321162) (lf 128656552321162)) (node (lf 1144045712696983726) (lf 7674584206371291693076) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3473789))) (node (node (node (lf 13624270987) (lf 1144050653250650179) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 1116988373153202222) (lf 134702859493557) (lf 134702859493557)) (node (lf 8120967241) (lf 1130512369127571492) (lf 8120967241) (lf 8120967241)) (node (lf 141303956283577) (lf 140753058463792) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12147990677) (lf 1008892084881047580) (lf 12147990677) (lf 12147990677)) (node (lf 1564827) (lf 9150485880549023481910) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 1107999867945271376) (lf 843877) (lf 843877)) (lf 3293449)) (node (node (lf 123158188507292) (lf 9150503881753393463326) (lf 123158188507292) (lf 123158188507292)) (node (lf 1679561) (lf 9372062992111659581512) (lf 1679561) (lf 1679561)) (node (lf 1049465172316979368) (lf 828752500785184780) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408207)) (node (node (lf 1053937981860438154) (lf 864785691690139692) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14832738445) (lf 140747891343368) (lf 14832738445) (lf 14832738445)) (node (lf 139104933028083) (lf 7305649325995941199894) (lf 139104933028083) (lf 139104933028083)) (lf 1116978477548462108)))) (node (node (node (node (lf 1409359877) (lf 963869282075697204) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 9150548925446248644652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513254010252525640) (lf 698140415144149006) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69827109511223) (lf 1153056754604359702) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13758603405) (lf 9297933718055750565916) (lf 13758603405) (lf 13758603405)) (node (lf 11437512784544503578646) (lf 9150404814656219037748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056403) (lf 138004279394352) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131228) (lf 1153035867104346182) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145159) (lf 7895963155152276619294) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 9298276005921082507318) (lf 12953559221) (lf 12953559221)) (node (lf 7315693605) (lf 140754334679156) (lf 7315693605) (lf 7315693605)) (lf 3473695)) (node (node (lf 1026919682631073957) (lf 6420241649148895789096) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575462789254) (lf 15033172046) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13429788191944845590604) (lf 828752500919402510) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3162467))) (node (node (node (lf 1543577607) (lf 918844280247222339) (lf 1543577607) (lf 1543577607)) (node (lf 35737416622125) (lf 98967723868206) (lf 35737416622125) (lf 35737416622125)) (node (lf 2007261) (lf 698140415546802196) (lf 2007261) (lf 2007261)) (node (lf 140204444672215) (lf 8781541981979301953572) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938911371) (lf 98966515908636) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107974313) (lf 9298077846437966217268) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810637) (lf 138004280049768) (lf 1810637) (lf 1810637)) (lf 141304359002361)) (node (node (lf 1269907) (lf 9371729702649489375262) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 9298122889031309770816) (lf 4228309023) (lf 4228309023)) (node (lf 7986864231) (lf 828752500516749320) (lf 7986864231) (lf 7986864231)) (lf 3260721)) (node (node (lf 126456052383878) (lf 9150485872852442087464) (lf 126456052383878) (lf 126456052383878)) (node (lf 128107132035271) (lf 9372063005305799114848) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826438324303) (lf 8560226076996030562318) (lf 69826438324303) (lf 69826438324303)) (lf 3178869))) (node (node (node (lf 11342520455) (lf 138546787237955) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 7896107279136445759534) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1130512368188047382) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 114361557975088) (lf 2039929) (lf 2039929))) (node (node (lf 12013723795) (lf 900805692616146972) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 138550545711156) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 1071965573368102982) (lf 15101321431) (lf 15101321431)) (lf 3187075)) (node (node (lf 86441664369572064459407374) (lf 7527136360068471586846) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702576) (lf 117661166649416) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13282196222757368004648) (lf 1153035862943596552) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3506497)) (node (node (lf 128104447385737) (lf 783720898397323308) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802504266) (lf 891797947497889800) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577896691) (lf 891813891221798932) (lf 16577896691) (lf 16577896691)) (lf 3383707))) (node (node (node (lf 42333143932939) (lf 7379409283991684235292) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 9150548926545760272430) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549304248956272712) (lf 1130531060825522212) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 9445854497302812360888) (lf 140750777417798) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2080563219) (lf 1144000075715428380) (lf 2080563219) (lf 2080563219)) (node (lf 2056371) (lf 112162400469046) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 1062977065811017832) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 1351717) (lf 10603839518) (lf 1351717) (lf 1351717)) (node (lf 1876173) (lf 1135019264605536332) (lf 1876173) (lf 1876173)) (node (lf 1925227) (lf 8781388846397831544844) (lf 1925227) (lf 1925227)) (lf 3244369)) (node (node (lf 59926403964941) (lf 7527172396562072010796) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806791) (lf 698140415009931276) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664576181) (lf 1153011674626949142) (lf 139104664576181) (lf 139104664576181)) (lf 86866653634590))))))
set_option maxRecDepth 524288 in
private def p28501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9f471c81e1076e072c63d8c7900b204c46fc82a71e0e088c0998dd701b63c440aa816302c2368c01e870100ba006c6bd801902963e2c13a85ba8e031bc43e68701015a01ac3b2c037003109f60f083b703960dc429e804107221db43b287910f9a1ebc378900904fa392a805c14b01f5402628c86671f41401e28c84431c953ed66a08fb51c5d401625b84f49f6b3ed40988df900aa0a9c798500388960e42800c2a71e013f1e2aa8fc68eab161435885ce8def1ebc3c886f700b91be602c8f0888b31be43aa856088ab116422a4fff8dee09143c887409ffb015c22f839e9ff712fc2224ff9809a0e727fbc3a307393d2e2678f4a8f671f3c3d94ff5805a3fce0ec80689fe31f3438047b98f8e1ee27f7c0c3044609127f6c02900d13ee60b081228ea31f7c3a882e683c3078402581e11a8201547dc4feb8a463f227f4c54108120e3a7f3c0ab1ef13f9628885d09f7704bc6fc43c18a920f041ce4e478c8e119a0f0cfbb1a82391c71783c703c23f8e01680689fc302c438187689fbf127424b84609fbb03246d14fd780663f5a7edc27504da0c1a7ecc52300660eec7ebc3f907093f561fb83eb094d115622a84a69fa7152c2ba4fd18c6e144a7e7c0411f6d17862f08306855f0abc15a830684fb01740988133003635ec7178df91bae052c13e85ba9f9b0eec2bb47a18f9e1e842824fcb8f7e1f163e687c49f9316142db4fc7855206fa7e2c5850ba13eee7dd8e469f87116c2534fc18e1e1c6a7dfc1f3060d3d0e2a58f429f7b088c0614fbb8a9638bc7a18fb9826237e27dbc3710a8611241c84fb58266375a7d9c56308d33dac3d3446788ce12542344f1780b23c5a7d8c42f08c93ebe2ef85310a2535ee010801d1af53eb62a1845107213e2e017801700e63e2c1834fab8f221bda7d4c5250cf215e2381c7c70e053e9e008800d02413e9600681228e0f1eec383428f80a60e72145c28f05d60a2a780c0591e013e8e1e181298a4e15ca092c129002a04922ddc0db01f516e62dd85090b711cce3de87329f4314f42b14f9f8a6a06927cec43d094d3e6e1a8835503811ec606d81228eab1d543d84ef98a5a3be20c2c179004a081c0c24f938bbe3e4a32dc0f70511196632c850f0cb53e662aa81c09f2f0d2c7854e739ce639be3338e6e9f2b0a643f1c7e30e9b1f2c3a64f938a9a1ac432b4f918cae195415c84629f1f10c42f447c18f821d9a7c6c7a90f831f3c3e04f8b84da03ea7c4c1ed00313de60208f78871f0dc41c74e958cce3a527c3c251060d3e161778301042d3e0e2a885129f0307542a8804b03793dfe02e87278e4e1f3c3794f7d8f561cf63e3873c9ef73dac3bd4f7986e20e3c7bbc05d0eca1f343784f75876a0e9c5f045e38a261a442f184a69ee715142ba4f71866e0d7a7b7c33706c13db618783609ed71f343b24f6982f206127b3c6130d453d9627383590d753d8e34784e30ca61ae27b0c139067e04140ad4f5f82720d0c055815c9e6f0cdc79b4f5d8c1e17f42894f5b8636167434c4f5989da0d8c7abc7990f361d7a352c68f069a138436486b90a9a0c8c25d86a51ea7161437143e789c23d4a1f0c3e109060f9a7aac68d098218143534f538d1e1b247a8c34d0d753d3e26286a48dc71a3435186a50bbe14ac28941db805614cc13d81db03451b8600586e30dc13d2602b8f489e9b1a3c31b86b9092a17a27a5c4ed0d5e1f743c9470b8f961c2a7a4c45f0aa60e827a3c3570d793d1629481d30aed3d0e15381d7037d3d0628d81849e7f10ec21f84a69e7b09641834f3b897e0fea79cc60d0d053cde18883629e6b005c0914f3386520cb40d24f3181b6049a35ec68f0d793cbe01c80189e5b10bc2534f2b87763c82794c1eb042d1ede3e687b6986730d461984a69e4f3c8c3d44f258a6a00e41c24f238f9e1c9a1dfc3bf1e4315241ce4f0f81ba0c1a03dc14100f51e1e3dd87868e333c3c38c4f1f8b7a08ea206c40d1e3b1bac38f4f1b8b0a173a78cc68f038215442aa86bc9e2f155c1ce4f158aaa06fa789c0df02413c4606d81209e1f1f7c3c94f0d81ea03bc00c4f0b83d608ea784c55707413c1e2ab81c08dff1f1c37f4f05970a1b045c647758fbe1dd23dac7c70f693c0e34686a49e03155c0df47798e1e1e52375c6eb0ef11cc63ea87308f0b1f4c3ca46e98dd21e1277fc3211dd53bf63a387cb0e211ade34786b69df717c418b86969df316142da457d8a8e15ca2bdc57b0a0e15f277bc50f0a22173a77ac5070a12173a779c3650fb13bc603e85931dd53bbe2a686569ddb1f743e84ee7862a3b9a775c1eb04393ba6346832d0b621a9a2eac6890ba93b9e34484b50be21a5a772c3350ec13b8e3cf83609dc31d64387c7d50e1d3b7e3cf835e9dbb062c19282169db71d643a2c7d50e893b6607285eb08893b5e1288ed491cf0c4418788e69dab07ac19283069da704dc25a81468f3f1f4c3ac476184960a622eac4b50d2d174e2e9850d0ba91bbe37787608dbf1b7c3cf85048e6b1f7c39a4ed181b60062767c42f08891f4e3ea87d29d9b1d5c765c7df0e313b263f287218f361c823eec7df0fb93b1e03e821c9d8b0c9410c471586c61bb63ee87df0ead0d9e26684d113010d96376871485b70d9c16d83649d8704dc257830f028d3b0609c84d10672056a75fcb8b082e2e8a75ec33506c93aee2c88301094d) (q (ReplayFast.packedGroup 6 0x35d6022838f0ed61e043b487031cb635fc6fe844900da18d408280ae8f4b011429e838f1ed61e9c3b587810ed21c0c025900d0f4a38a46ba855d00da13ec058863504460a440dc4dfb86920dba6eac705008a02cc200804b0cc20e8c6ea8e2700ce03346be806d1bee39442a881bd037e088c05887030ed20e347db844b1ca60ae46fd4df7808a3d941138fe09bab1c1433080450166100402583a30a7a0e3c3b487031baa154403380cd037a088c058806d1aed37560598401008a19841d1853d071e1da43bf842108f6011429e838f1ed61e9c3b487b90aba13e471090151c6929ce12882848f8f15540de4705809619841d180b31c5a075480b90111c76390c29d86650e0a3c242a881bf05220a9c6fb8f67025e37542218e410a3217642ae86350f021eb2382c1d5019a35e403690171c86199429d8e23016619841d187051c7e089c0fb841f08420f641ee8e3d1c8a14b41b68a731f320b4416b825f0c1a390428c85d90f8e15727ccc2a5047607cc0f585b694e711bc5394705a02e390c332853b03aa012c2a88f81037e088c14882a71bee010c7b380b10e0a3fc43c087a71f3138b68088e2c9e8307cc2894f099e123d027c5c2a71f1606e280ac2270b9140460258f0883ef14e43bd877f0f6e1eac2e484f90ab901ce03981f6a01b199471090171c51402623d846f175d401e27481769ffb15147fac5230ae93fb61a983069fd33bdc32e4fdd8a9e0e826fac7530e191f7e03386608f9719c480a479b8b0a3eba330c04b0cc23f8c0ea8d9e8cc3012c7fa804b1fc602cc3ef879b1bea010c025839f03860754716840100c60334718853d071e1f2c3b4847b0cc13f5e07880e29beb012c7f181d51be93f3e7e78969020a2bc27e7c109020e252a7c8c41f0ac20f647c8400b801602c27d9c02d1f5b149c1c2479b816600b4025839f00d207643cd45798a8e19cc2bc4f918a2a0e127c7c4690ac9292e539810f14953e3612b80e280171c0c0054f67889611347214567870a14c422245658ace13dc2b24d6f889635ba7adc7a70ab93d0620184011c7d3bee026839a9d77139c0b24da987a601ea6d3cc7518ee129a3efc02d0fbd35a63bf841e8fbf01247f9804900d201241cd80b303861f7c06681d51b3e38c471684010f9611d45a947df80920e6c3cd80b28fab14f41c746618efe10822afc6610abd1f3e29e838f1ef610823e6c6870bbe1a123e5c53d0aca1e9c3d58f6b0efe0e3c20f804507b235a41ee8da70f9314b41c247c79f1a17d2045c08b00311c0677b87008f7b151478d47bb88020ffc6d447a5889238a23d1c55103791e6e1d883a51c750e7e2ab839e8f3315547c847918d263aea3c7c3ab20111e361b88fac8f1705e47a047898d123d6a352c68d1ecd0f9e35283e6828f04dc0a341578272055a0aec13902b906260bc8188830705e40c1418782f2061a0a4c1370291051609b814482bf04e40af415b8272056a0acc13902b10e461b883908d5b1a2c35646ab8d161aaa3b1c6891df51a5e3448696871b0dc41c646998d121a62357c68b0d5d1c8e3b187228e2f1d8c38b47438f361d0a3c1c79b0f311b963c886e4879f1e441e746e78f221b9a3b6c7910ed91dce3de87728e5b1ef439647478f961d1a397c7d50e5d0b9e3ea82e68ee31f543b847538fbe1d4a3a4c7df0e911e063dd87c88eff1f1c3bf46fd8f9e1bf2216c7cd08591b763e686dc8a0b1e94282476f8f461412244c78f09111d4e3c484888e871e34244472f8f161222216c78108591b963c1842c879f1dbc1e742e78ea60b9a127c743049d07a639781e880171b9400546dd8dba002a373c6e700153d960228fe89ec70eb47e74f5f8d223e3a0c2c51f03093d3e3468f4e9ea3136c7af4f458d1e3d427a1c54b1e89038e09f80e28bd31a442f446b58d1e1ad235cc68f0d711aee34786ba82a704ec0a945918d261642351c68d0d451a8634686a08d3f1a3434f4165827a0592353c68d0d4d175618e85d49e2b015478a4f078aa63ff2774c0551e8538e61a98f629c5f1a3c7b24da380b23c1a1f8c4c51dd1058e1f883848167058c71c80b3008a368a1c5c53d06e23ecc1c54221885e11820b1c1630442375c7174fbb84be16ea6fcc5571bf1368e8068da29bf301241ce40b5816a00626ebc1d5200108866eb8e2e8437086c17682209baf058c6fc8dd700863f726ebc16303aa012c6fc80b3025e375c1de8fec9c9b0ef41ce41e18a9e0e72059c0b302c607847178665202e393276bc5850b65393e2968fd69c930d3c76b40b382c6012c05983a3005a01a40ea8e2e816739246eb8e2f01661db43c887af03c238e429e90070ab9392e0ea804b1f0215441198237202139260b181e11c7214f471781d501661db43c887af1f76393c1b682d70cee392c28c855c8167058c80b8e4d03aa012c0f08e390a7a0dc41c88fad088e37e415381bf037215440598e48a02f012c0ea8fc6a02b1ac432c501387a60fea808c1bf201f0a84183500d8192058a380c54d0e013eee1538fba8167088c0928155017a368c7f484090ed21c0c059500389c63d1a78ac2b91e293ed623485609f3b053c0534f998c6a13ec2ae4f8b844604940aa80b29c4b0aa46bdc55503753506770835c98f70dc48014c7988823e720b1c1631c491c06358865484fb015415c8f9882c738bc6a08fb5088e) (ReplayFast.packedGroup 6 0x5c0538377137938fe27c87691ac6371c01e8e790f5e386c2218e2d006a1eea716ceb90a321da46b181cb04be3adc3798f231c7e061c7164e3f8ed238fc6b14eb78ed2358c02e8e3f804238b67168e569a2700d4299828303451ebe6898ea50ed2358c6e38e79007a01ac2a880591fee1da46b181cb1c7e01747d587af1ef938fe3b48e3f1ac5344e3b48d63075e14f46e3803d1d6e1bc47b584fb1c3601541c884471d1e0a9c7988d129efb15943338eb90886344a7b3c45b07413ade0e187691ac6017471fc0211c7d3ac628d80249c7f37e472b4e358eb20d82714c73d04891db629e83af0042145628d8dac82c7149c2bb406b9d6e375c0358eb502c636543b685151cae39e43e7c51b0a721f3c0124df1803a00f402e45159be23eac3d7876d1d6e01ac75a85391bae158428a851900723ae4747827b039e068a6f8ce271c361da46b18e29007600f46e381610ed2358c0998df11d1e0a9c7884e298eda1da46b181631b2a00746eb805c9c4f1da40988d628def00fc00e86f69b5b116402e476d80d63ad427cc769076e358a0b1c06b1d6a1da46b183b71b5a375c3b48d63018a371c01e805d018a371c3b68ea51d6e01ac75a85391bae1bc47d587b70f5e39e42b084f90a2a40540b184031d6137e60e78e8e82c70ee40b14dad80361da46b180211cae007c6f881311c363a3c0a580db1adf09e407d476d9d6e01ac75a85391bae1da46b180411b5a0e3c7bc876d0f5e35ba6d6c40907fe371c0638eb09adf01ac75a8dd70ed2358c00f8df108861e3c75c4d13826637c263dc53907fe36b237dc5270786058a035c06b0ed2358c37d8ea51a260ea463d4d139d6e1bec75285410ed2358c0358dd71a2634440288df91cae35bc0108e291d6137e601c83be9adf149c1e181631b2a39e472b821b040226840eb8e8e82c700cc0b14c7b81963ac237dc06b00a63caa1dfc1d318f50a962938e2680d739e46eb8eb70ed2358c6e3803d044e3a3c7b386fb1ed63fc42a581d7077e02c4035806d1b2a37e475280591e0206f4152823b03d635bc0a5802f014e0f640688eb11c7e017420f877f0de935be74787691ac63ba46ea43bf880610247588ea500b20efa37dce8f1ece1da46b18e79007a375c37886fb00ba35bc6ca806d1efa38d46f84f7d9ade36541d18f670a4e00dc78483851cae0f6410080889adf0e8c3b48d631c6a37c401783b31add3d9e3b48d630036008400f8e571be23c260ee85291cb709e40d14df99bf23d92729c5250cea15ca728c0571e41390e2a0801d1c5116461e885909c83094415d4df9806637e271fc7690766358a71dc54907763ea2714c3ff1ef1375e6eb8e291d6a1da46b18e79038a3a3c72b8ee9006a37566ea8e1a9c6b1da40998d629c5b1da46b1812d1d1e09e46f84e298ed2358c0e58e789c4f0eec1c24dfd8aae06f26ebc7691ac6375c72b81c51cf137e63b48d6307460ea46b74dd79d1e070c3b48d631cf2072c75a85291dd2068c70d82791bab04b46f84daf874e15826d6cfb5071d009601282011ed136ae29981a29b4b09441a782ba9b2f09147be85648ed31da41de8d970ed1368601580689aeb0c9477547698ed2395c0e88d750ed2395c6cfc02b1b37012c0344d7f8a8a15da6bec529034135d6752806707461da472b802b1cf2344c6888535078a068c0d08eb1064a03246e38401019a36540368e8f1bee392c75b47cf9e461ea42b04769819235f473c8d7f1c3635d46e387690f9e3a941d284011b3e0f1c6cd4d9f9cf235d4024802d00d207646cdc46f08f63ad428d838a8f9f0ef46fc476980921da40228ea50aae39323b4c0491b361f3c20084030ed23a923e7cd9b00921f3c75a8f211d4a0e940ec89b88f9f0ec43e78ea51bae3a3a6bfc0cd1afd366e1d183bd078e3a9475a8d8188021f3a6bfc0d302fe39e46ca821b040235fc7588d811b2f01340168e8f03aa01a26c0c0fd1d4a119c22583a5140535fe73c8d95040205fc10d80fd077a0f1c0338ea508ce3ad422581c7134935f60698eb09aeb071c75a8ee91d1d35be758852702c531ee2a585290fbf06fc0de81a31c9206823ddc53503451ee617a821c8f4714d40d043c1809a0f023b5c02b03391da60f08eb68e031ac438047078a7a0e9c1c787691ed61dfc3d38f908e0b08e42a881c08e07036c05a87b08cc308e43d1455d86a20aea27dc04718f504462fb851281af13ec33083a3016640446d087031b36011c033844b0e0a405c6d685430f1a1da43b58f6b0efe1c1c3c387a701ae1eec210847b078e36bc5cd855d1b49035e6118c210096154472581bf052204bc6cb802904ea0da40a682d901f6197c23f80d709d204443d2c15502ed1c1627d8d9e8e0713ec3ef8f151b5a40446d080b30892012c38187bb173115762ae86770a3236aa381c551037e0a9c6cf44fb89f60f1c33044fb8cc20e8c0598705080201146ea9017019a13ec7298d7d0a8601b41c787690e0602c41118f811ca2089c71344fb81661c1420080450cc20e8c29e838f0ed21c0c6ea804b03aa3e2c0598401008a0e8c29e838f0ed21c0c0ea80cd202e1e9427d8d6f00da37dc05887b904463e026b7c6651b011ee63328e5a89f7011429e838f1ed61e9c3b587810ed21ee4381901703aa012c2ae84f909f640546ba85511f0206fc1118291016201b46c08d6f0c69))) (q (q (ReplayFast.packedGroup 6 0xb042ba4c27a12e3da46004459848e426c00d8c271d6e42a422c8725214a30ba392c0410a2e072c1d7853d1b5911660208371040a006c0368459007200dc63e8c4d02f207140c287250e521b7437f80e7010d116628b81cb075e14f422c8df0a15342dc1028cd7039642f439d8245044600dc623812d0aa207048548c5ca17b129409f849b092612840a08f23030a3cbc6d350b78a9e42ce1dc839c9d6f309c102805b21363adc1ee8ceb0072072c0598eb121471ca439e82450446428c06a4eb7894a124c1fd82ef060208741028a0c9c770df44ff4c279c76091c84d8c27092612848594c27838a147c01287290dfe1514102801b0a4a42dc044800500da36541d185730cf20eb465a8eb7184d42ee1d683b319a542de0e2851f00360f7401b90b707460f0c1dd8d950082334a85bc3dd1ca604cc6254e538a8a3e8c7298679199d42ce01b8444a14b050409e8239018538ee09f81411e5e31c4774879182623152123d09b2166091c0e280392149091e85981c306020bdc123823b0926126c25284a10f22426c177821d05fa42dc85d8bc9040a42d40e38be717b6152c2938ee91f8e144c5e88bf50bd23ea471d83c317be118c5f1845107fe284a85dc30105ee091c064823aa16f03245f750b3848e088c84d90b3216e42e60168bc8a16f0814122873b1e46061485ac039005a2f4a859c2470446426c00d90a1212e429428f8f69216338a439450a9854e32d2852c037188204fc09e812d1da331c462a82a70241091e85090ad048e168c5e982ef0602087484d90a9212e006c76890a5038242c40eb8c70a1632f4c0f182a718aa04b401b8c40a14b14dc2ab854b18ea31f40208517075e36b2768c141027a267c11380c31841168e5e981c3039606f42a58c7c848f42b412381c3038a071c0de854b17cd091e852909b214242a42c090970a3e061439487b50b460f7439e90ab0b42091c1ec9097028204f476880c318593b461778301043a0d6c34a813b09360bdc7528ed10d7a3c6435d864109e61b6a852d0ad21364284854909718022f240e290a51802147c00d81c51ed23c8c3d490b11822075c60450b18a720edc2b050af97fa04b45ff50a585de0c0410e8141027a42944cf50ad805a426a855c227048942a6016803717de04cc62850a78a9606f2852c22701862fea84bd0a5212e304a852c201040a3202851c141027a030a850c13f02823cba84fcf2f1801427619c8360a13704fc0a08018a133073c660509784063002352c4c106521a9284ac55700b21eba82bc08502913ed620b84ab010a05247da9056a12712b47718698a1231394323811d08c9423e19a829506c242363a6875aa1171a4c844c58b094d421e2579018a10b045408d8018a107133c3458137095e1cba840c42f08d541fe0f8823aa0af12ac82b507d8bfe1844289507b8ef213b283cc49d092e119283bc4c30d96181483ac32f0d4541662649058a0e70d5c838c63f09c61ae27dcc3cd1f7141be3778488a0db1384362906b86ae1aea834c4ad0ec5419e21b80e2a0cb0c8c781506380a206e2813c34709ba1aba78fc0e5204d1cde0548f1e845f1cdc11750618c821ae282fc2e70e960a5239bc7210e6d41760cf905b8a6614bc3535059865e3c0a3c4c4b10f11415e1e683e2a0ab1b2c829c6070d4540d626a9034a0a30cec356504f89760cb427086c106a63c0c35c86bb0b4e40da825c099209541360f583570475412e0468018a0930944144503d8c0a40f2823c49707f53b7e76f8696a08b13747f0504386be1e7c34c5041888a40fe24e83faa07b0cb436584bb0d451f8e3f186aca0770f341ef50398e9a1c7281bc54d0dc540d630e86aca067136c055815ea063085c817c52f034540b618e84b50b261a62815c18b050d40a62178462a04f17ac144440f879a103a812c05100313df62858f7ca047028410e50219e3a103a7f4c54d1fd1407e1a386ad203b3b240ae501b8b8e1aba80cc0eb028d163e10e80790b1e0f5a80ac2fb0431403626c8fe09fef16744894fe58c5a1ab27f0c3410c3e1ab27e6c0bd047535fe77a8d7e8e131c2409a4fb987c63ed63b987129f330f5c25347098e1e1c227c8c21703de16ca7c5c4451f0300dc3e44f7d8a2216ca784c0fd0c320aea768c9e10b8e28c275ac529033d3a9650a8b7b010a23e273cc0ab1361395e294802b0341389e2938fcc9bf314947844dd7809e3b42035ce2700d536567bf80249ac701443824769809e3ee2035c06b1cae37e47be44f980423dfc758406b8ed2358c0358ea500823ad46eb876c80d713e403580c51b29386e3828239023a030a035ceb500d6153c27c80531fee1da46b1802102fe3df46eb8e791d62078c39587051f560a9c02e803f1c353df6035866109f13cc628d85609e13151433a85749d73138435c4eb780a60782747c5350072068a330c0510cc138fe2878fe489f313e475a8e279d1e3ba47134e2d806a3c22713ce271c35375601880d48f77074c0d147af8a6a00e43ef44f98f5e01ac2a887bb0ed2358c27c8dd49b8f015415381be89f31ebc035855109f21eee02a81bf054e3a3a27cc4f90f5e1da46b18dc71cf200f470d84431c5a38fc00d80210f76395a71fc7691ac6371c01e8e790f5e13e470d84431c5a072c02e86f31e4638fc72b80371d621e2c6ca81f90ed2358c0e5814b01f6) (ReplayFast.packedGroup 6 0xc0405482f70476161400281b703520034177849305fa128410b852f1f06068c1f785b320fa17a43aa86a28e0b001402a8bd10896126c250838708c629f22d1c13f0276007c6678d6f17f90de627986a2851f14b401683c5179d00168568004848f42c43e74183894a126c24984a1181a08046d340878d7e1a8a01fc02b00310016392800517c61ca41238c0f051e3cac18082ef2142085c01f81d7197100fe059820119a600fc24d84a119723ba47e3846b18c233dc22889a4807f07140598cb91c5a3ba4625812d18c1001601f83790ef61d9420a82470e4a0f6414787291e5606242528301027e0bbc24d84930942050479782171fd61c143bf8da719be071410085a30e761d0437e8f231f56060c02e8005010e00640758037188d1dfe252849b092612840a0813d00820ffc2008c851866071410080c300ba088c7ff47058e0a30323bdc13f02823cbc667476586f21ca43b28c0d0752091c392828f1e561dec2a08c17214a03523bdcf79038a30046048e2d1dd242ba3b2c03f07b20c0409f82ef0276050479782171d490de601f83d9048e0a3c39287291e560624180813f05de05045e48bdf1e5e085c5e98feb04022fbc1ff8a14807f04fc0a0803f06f23cbc5e94379848e00fc5e4872917be0a3c3928f2b03120c04177849b094205fc100821706f2070c5ed854b1dd23f1c5e8846b17ea11447688a1307fe2fba1bcc03f05de0c040bf82171792091c100872917be0a3c3928f2b06f22fbc1ff8d1913450de6177830102fe085c1238189051e1c943948f2b0a460de201fc7250e5242ec01f45a3828204f485582451f7a30a201fc2470e4a0a3c3948f2b027e050401f8c0d0b46071484f470587fe305a2d1c13f0282427c02081890a460c04177817f0042085c02e86f50efe168c1bc8c16807f00fc60c82ef060205fc10b87051c76426a382c2ef060205fc10b813f02821c121bcc5851fd60de42da45a387fe107a01fc2470e4a0a3c3948f2b027e0504100803f0de23dac79784a50936124c2508da718e201040eb8ee91f8e31543c68c8a86f3151409f82ef09260bf425081411f0600641bc87650ae500fe1238725051e1ca479585a3008200fc62e8ee91969168e1238201003a1c9414787291e5601742d18c75196a3ba47168c5d025a311a2d1c24704021c9414787291e56062409f81410b46107c3bd8f6b071e14dc2a08f2f190a3ddc63845a3848e080409f814107fe10047978c850b4608e46104c51990a33147168c509e5730445f38ceb19ae01041d4801d027e050409e8f2f18fa0714100805d1b2a1bd427b873d1ef210047f78c2e8e530a3c7958be7028204fc00c80370e513f260968c629f4717dc2f44f7783ae3b42793c1d30ae93b4629182fd094216147fe85130cf219cc2f447658bee17a433786a28e4b1c9409f81410ec91c96147872517ce1ca60998c4c8e4b0c0409f82ef02821ca43924eb1990a31d42a08f789c37071463847258312148c24984a107de0f0c7c085b70b7214343928fa29a33075c5ed4d1785820a22667c021003a3002644c0411eee3d8a394cf2f042d14ee31b85ce851f0624180813f05de0504147853b1e5e085c60d453b8a760edc1d88be2851f14ec1db90a10a760e8c1238bc917de2f4c10081c71d621ca439e90ab17960a3c1d58bde851f155c1474c1b8a5a306a61fcc01181a1db6020876c987301b461bc4091bed2fce2a687548f9f071c7584705940a0de400c453b848e0624180813f05de050429d8bc90a5a3cbc10b8bd3038e3ac43e78f2317de1ea42c287050cce2fcc5fb869b0b691c160a0813f1e5e2f4c0e385648a771c1412381cb03120c0409f82ef0276050479782170a76300428d80210aca1ea4791818704be04c40998bff17fa1cae01b85ba8a7714b40e58c190a761caa60cc141027e3cbc60c4c1b87de3f2260cc13f027a04c4768453b8a363ac4793853a8e5700740e582011d6213e43e787290e56001402086ff1f5602241ec85b71c36161466f4705848e072c0c4813f0282197c33386651e5e306c61f8c19198e322427c87cf007a345c61b82a90e09306e0e58c1b191613e43e7803d1a32429461c4c3f888642d461f8ccea16b110c2ef8141027e3cbc29682ef05fa1a6c30b8285187f04fc09e8131026630fc1558120a16715442aa8d189c37386c2a785531a3142a602083909c37126c2508141074242a42328d191836386c6f88c38a1533d2485487550262319a854c13118d1428e2c28f829f53326475bc52d179d14ee29d86650ac5394e28685b69b5b065410b4c27838607246488e5b18d92f3e1f78384848f04fc0a0824700311c9630284448313426c0c48247805a2f5c01b81331885062684d8189048d11660698cee848f00b401b8beb033f04cc6274189a13600b484d8247033e42e400d84590e4a07845ef90b50a3e00dc5e781891e461ea46138be7038e14f41d58560984f124c2508e5308891c961be909a88b308141778301043a129424983fb17c60f7450641898a3e08140c281890386071c1318bdb0aa22f9c7d48bf2833f091c22c819f181a153c85090b308b2016c84d801b212e300428f81c52146309a0cfc459048e426c00d8725182215140cf83ad0036010402e86f31e464284600851f184d067e60882ef060208740e181c5180230240df8529033e)) (q (ReplayFast.packedGroup 6 0x1bc47f884f90162088c113872519bd168e24d82f705fa12842f4869b0d7113e66148c950376303401f83ef1be21bcc37e801d00da14bc002800d05fa128427c85850aa23e0c2e885cf0352068c0d081f901120f642d986dd19cd0fbe1da83ef19a513e66068c29007e337c60c8cd307de089c01f852f037637c437a873d048a07e40d081cf196904360568005007600340dd810d075e14f402a84f9003a01747bc86f30de21bf47b585a309f6307a2d1c00500aa00fc297800d05fa128403684090b46319c2c285511f0617442e781a9034606840fc808907b216cc63486dda0fa1ac42f445a38a7a13ea27cc53d075e06ec5fd8bff09f21bc47b584fa89f3168c604410d800a043402a8c62821b32746178c11000a02b401f800d075a30e468185510b0a00ec297810d03f206840c1c1a90ba1043601f858500da00740dd82ef0926017437986f10dfa3dac044878d07b2341c3bf85b2815b1fec002803b037604f47c28ccf0e52017437986f11e463dac0c1837109f2088c0d98055035202b464e8c7d182230bc63181791b2a080403686e109ee246c0868390815b0dc4002803b0376333c02e86f11fe23dac29e8391102a30846008c5500da02b4086810f10121b7240ac1bb0ed9060e66b8c9503061e2c63a44f9800a13e40d8803b0376333c3fd872900ba1bc47b5881511121db45e948899f8a00fa40ac0050362015401d81bb199e00fc3fd872900ba1bc47b58c9d18fa30446178c631b2a30e43c685211a06341c3cdc79b1a091ca61d683b719ad13e66678f850ff606ec09e8815134213e41d6818318521ca44cf44f983761fec66788151342129424d805b01aa3e14002803b0276124c250805d0de23dac4d1888909f22f4c6d348899112267c4d58429084a0c644d78fb5135913e666789a11f0a001401d813d134a13e41008729185d2f4e6108f651909268e66789a31d6208044d249a1987e32546128c9d194a14e42048f78902b016c06a8f85183600fa3fdc00500b6014c06a8005001a00fc3c8c3b91d6d168e02e8df10b450fbe1d183ef1e491dee2a785d0837700fc0e181bb0f221fec2978189000a003437b81a304f201543bd81cb1f9231323bdc1bb0f22070c3fd8189000a01543bd47fb8ff632740e48c6c8ff7072c0e28c7c8f2306ec08581c30e0a2f5c5f38189038e2f4a3bdc1bb0386315c64e81c918da14bc0c48005001a309c0968c428def32f40e58c908377070c3c8818902161c140dd87fb0ded06ee0dd81c30a461dea0ddc1bb0ff7070c3c8818900aa00123b2c2c1024906ee2a5879103860624002800d0a46068c3fd87650aea0b0418082f700a208ec0dd47fb8386148c3c88189000a00340d1830105ee0bf425082bb0ff601440dd823b0b0a144c2fd85e88ff7070c7fa4189806206223c8c10b0386152c3fd8bdb0f222fda3fdc1c30ff631b470d854b191a1e4629187908ff7152c29181c3038a324465887918cf615d237dc3f9014d1bde0988c5888b3100c5cc419f827e050401b801900aa1e420c4c52f042a0682085c04b215904062a685d0807f00fc677810101a2304a080c03f19de04041e28beb033e042c6408039027e04ec07d82791981042e0858c4f006e00fc6778101078a2fac00e810b189e0f0c67f81c90a360ee466d83a302760624687878f0f521bdc7918c651f76061a0c4c10b0886313a085c03f19de04041e2813317d50406080818908b2319402480570215116601f8cef01a63462085ccdb075a2faa080c1890076003401f8cef06020bbc09e86fb08b22fac028805900aa30c466d8c6506e20344650821d182600746f8806d0de61bc47b58815035a042c3fd894b02021b8240ac9a10f46425a085c371007606b40d4810b0dc214047f388148217042c0868a4701560e3237dc03f19de33dc68586fb19fd342e0e58ca08df70624006803f19de1bec0e1830105de328410e81c51afa320222cc03f08b133de0698bea831300fc67780d1000900fe01f8189019a304a01fcbeb076633040c48c13006600fc66d87cb827e050402c8018807f00fc64080211942071467b8c31007a01743788f6b08023de47b2838d0a86342c2238d111a2a0aa43e54d6f9efe3da268cc13117d500fe68c8beb009600fa68ccd19027e05041d48cdb00b23cba68cd0a100a2012c02c80551862319484c8ca11a322fac6608e2d025a313a68ccbeb19fe072c66d840108260f244dc4cf783120314609418980fa06246188cc580a2001201fc13f028200fa0c4ccc517d601f40258188998b02a4209807d00b6035265cc4dd02b9322e01a909a98e312d418e869898c332641ff8c9498bb0c3c625cf51188f3b341b04c3f993a0ebc64a4c2d97923066201840119bd303e02c8dfc97eb12d434c4bcf8e661d725e4c4a50936124c2508c2d18660ffc6144a13874e36024f7c4dd208a3b247b049a5987e30423bfc7550dc51dee2a386730ae91d962a28ed08e0b0014382805117951c16002870500b22f7a3a0cf2507de0872394c91b0156268a382c0a901aa001402a8bd10896126c250838708c62f245eb830105de04f43828223044e2fbc392821d17d6081449480ab14251c962a88fc48e0b001402a8bd1093612841c384630e0a06cc392844b17922f5c18082ef027a08745f5820513de04144944725860202a417b823b1836) (ReplayFast.packedGroup 6 0x309612a830698430c1c0f78512981b0c946064c1f80aa3c6260dcc471ec13066766835c982f005c0934c13809606e2608c1950435303610c8c0984d60c1a602c7bf0be930062de8bff89ce0d6435e4bfd81ee054a5fdc5cd0a25087e135821e97ef192c2894bef83de16425f5c3351dc52f7e377836097af0ce40ae4bd38b9616425e8c351060d2f2e0c981e2979307ac7624a4b836a144a4d7c2510dc9191631d86450a251576128855c935b07ac10c49ab838a36524d2c68b1e9501760e8805c93470c4484949a1875a32224cfc3a718f5222629e8dae8deb183437a401f8a42007a40ac4dd203d1db618a90188dcb0c94815442d83921db2127c3750dc907a61ba842c82fb05f4127417b82f607a21e7c373079d1c9e18c87268de3137437845a38682168a14dc31d053520262a48e268ff7153c7b347bb8cca3a523d1c0390f451e6e26490748f1b077c72b477f878e3eca1cfc059073d1d5601c8f9e8e530d1c76587dd09ba1bc40ad861901fa1192393c4b320ad1c962598d4120ad1c1625983611dc2415a37ecf251c9e085a37dc0f502a51bd612880f71a2d1bce26e87d10fb63b2c3ee86ef02ba409c1138f368de30d1c35646dd863a12d438787d3028e3c7c2ea45a389aa3f9229dc4e106a61ae228ac60d08891406192813b013a3924248815289f3041476044a585ea0ba410c43f989ae041c0ad43f589ce0d6435c43f385f60bac0c5821880e308ec038902487df0c9480a8286853b0c94166818b202a40aa14dc4b5029106b62d88f4e8307136c35c86b5066616f4810815c82b318f47e8410d86b23aea085c3e907ea129a06cc52b214502c614e82df053502b626d840d02b1017602585550f5d00fe23e847b08ea2d7201ec13f0282043200fc263030d007630286a28037013c0614003807e000c0858705007a006c7ec8bde8037042c001801d17c6006c5e58bd70e0a06ec01f813f093612840a0813d070e1004019801900aa2f44231844b12fa272c0d681a9003e292a01ec10b00060074382803f0a2a000c08587cb00661c1200ec10b0039007e11182270e4a2fba00dc0030216006a00ec00301a21c1200dc0c50e09000e01f85a30006007400d87272175007602d801d000a014c39480d4803b000c1d18e4f007d000e01f801b0b461c9c00180b10b46006c01f801d003e129463a8021007a337c0dd803f027e04ec0a083f90032029c01d805103f2017461486f5044e38a201ec03f003600742a585230b0a0fe428980ad0b65007e00e801b1fb200fa00ec00500b6014406a40038036036400e801f0006333c5fe8e2d1811000e01f801b0b4603643938021000602c4291818301660fe406286dd080237dc642854b0b0a173c2d9803d0a25060e01f85a3027605041f740d98b46006c01f87270306036402083870b46006c0dd803f094a031402e86f11ed60fcc5e48c2d1eca33ca1f9c0410376017401f813b02820fcc0fc86fa894b074c0c4418381b200fc00d85230b0a060c2d980a10b69060e00d803f0b0a148c7c180ad8a8a1614056403d8b0a0bbc249803c81b300fc00d85a301b2148c2a285850a260bf425081831ffa12942f485fb0bee1eec7c285b4894b148c2a285850a76144a0c1c5450b0a060c00240d9808206ec02e86f3000a0dc4058801b094a126c24984a1198a015427c84f70a02150460b8c3318ce365403686e101b2314227cc04100ba1bc47b58f79072213e42258c6689f310242258c1e81631ca464c803f0b4602c464a86fd003606ec27c8c05003a390c6448ca5195a15143aa8cb089f31ca401f85a30162325437e80410036148c0dd813b028213e41fc80a703f20854636805d19121bcc6568f231ed213dc2908f79195231842ef90a319491ca601f85a300361c9e1e18eb68dfb0e8c1d48fa881631bf402b80b08dfb006c01f8fd90009168e006803300090fce37986f11e463dac1c784f70a823da4642419f818a0012056c2ef0926173c01ec77f0b45006e01f80ad00360e8c727401b815a006c01e410d80620062063c4011ef100f60dd803f027e04ec0a0803307f2029c0fc821518fa00843e5801919ae00ec028805500ba30bc63186f30de23c8c7b58f691eca1e342908d031a0e42cc3cd401b815a00cc3e580ad021a00f400d8021003e00fc09d814107f2029c10a819f188100f637e8033007e00f41fc81bb008201743798f23007e161409d84930942050405381f9042a1e2c2a8852d0b66067c7ae8444807b06ec01f813b0282334c1f980c7014e30a40fc8215007a31d402e87270f151bf6209805b007e14561e48e4e89f304ec0a084f8821b02b408687fb0dfa337c29c81bb007e04fc0a0803300321ca401d85148dfb06ec01f813b0282010429e8f7900ba1bcc791880900661bf41fc878b03f2029a404c1bb007e10241ff876d00660fe409d81410dba029c063821501651fee01f813f0282006c00180210dfa1ca461b90250db91ca6252813b0936124c250814107de369a37ec13b02820fbc64246dd827605041f78c20821b02b40dd803f0276050464a8ca50a7a04344d084f9803613e2086cc9500a21b740868f788dbb04fc0a0801b003113e60108c6d07df0fe410a80a6821b031c63040ad800a014405640b18262315a056c7fb000a00ec0dd803f015a043466b8c951852303403683ef1be2)))) (q (q (q (ReplayFast.packedGroup 6 0x42ca2fcc5f9203943be3938ee11e3d42e626090b88bcb04f42f28164a1a3015423150bb8aa6118a0ddc493217606ea5fac31d0e1e1f4c14d8bf500fa4342876c4b30ed943ae21787289ddb3bb434c50dd8c422b3262acfb518a9185e19f90dc8a6714cc30b45e5860e0ac615885e4a08f0cd482350378b5a180c35045e581be09762f2825c9f2b0cfc81b410f821e3e5285ac10521691bee261832b01461bea874c0551e25439e2728fb0a12f0d3c84b50e593ae060451250c78692431a871c3230039438618582669fc317ac870448786221a6214bc7dd052e121c7f050e18c3219f22f1c5530bc5437e681861f21bb1c743a682609a0b0cfc1a38b1684c3092c68242098e620b9c13082089f7f2eec7df8a24835b0cb40d64c2d985a1db2846ccf3211a02c286dc32d0bee1a8a86cc32d060d435e10b85850a5e16ca6cacd951e05435631f8fb0a1a7190435e4d958b4e3652868c59304353bf677e876ca0730c5407590390ed9433e77887588bcf179c21b825ca19b406c350509386960c848494fc9868e3f227d9c33b1f6510e621c85e8a11f092c84750cb9d961f7439b50b78616430a14bc24b052d3b4e76985d501ca42da864ce1b0ed917be2f787a0a18f0b141b7401d8982007268bcd1717790b3e36682ce814b0634052821a9a2f345c54250c582123e5214bc68b0c3e0a5a861c33b06c143063168ee4a17f0cd419d8b16a17b05647a7c4c51e9d177e2ef8656a177164c83242cf859e0dba7a7c5ab0c061a7a66bc35319ad04462628f4f0d4616942d5811085870d24161836ea173181434f4d0b8d7e342a713c3511c4d42de2f58ecea16b0cfc859c74905293b9e77390569f2b0d043168f950b4542be19c835ca13314bc84c50a584ae0c1a84fc5290345426601581a2a12f3b2c3ee8ca505f61cda849c1eb1de21f8438d87368e1303ac38450758a52086a773c7170fb63b9a830c5eb0d01411e8238ee48c1318242fc8bfaa0af12d43b65047a11a0d72822c75919e53bc618e84b50e1e1f4c7784737868e1cda820c70d0ed900a601480fa9de30a6c7788698a0731c443a38264a06f043c26b82992072056a815c1811c6d40962928616845308a43a8502186960dba80fc5d5096a1f641b2876ca03b1824289501b843a086480cc0311b5540560e381c51a99400e018802f05093ffe7ff8bbf0c422eb27ffc61f0c5a2eaa7fecfc10e4d3a9675287569feb0c341044bfb8b962fea7f7c11902193f9e1948eb10d4d3f961448035050d3f6626e834702b53f46194861309821a9a65cc34719713f261b08ecd1a053efe2ce8b849f7b0e4c1e4409383e2024c6d44fbb880239b27dac109020a261a079c0f30337066c1454fb3995a1aba7d5c4e30d793ea681c82949f3f409c1a384dd20393e160e48d449eff0a1476881a09ef3343c6814df18c1617ec52542938d263efa0f2c7dd1be21a2c19f81391d961f7465c829301521d440f2823a9eef046408980189ed301547ad4f67897e3b3a149c34109ba1bc4149815a984b1a446124f5b847615440df40878652181c0434f2d897e3cb27a5c6070d7e1e6a795c437094d3c7e18683628cb7184c32d4d0786a2341a75bc60d09863ada652c4dd068e3b2c3ee8ca49e130d4c8304ed1850a14cc1444ebb80ae049a5e8c25117a13ade07b8ece9d630a1c2978c4e9d4b1f743784297867a1d2414b87509d2b03c41444e578d8e342a721c4e502c938ee32082ba9c531e7c2ea4e2789ca04740b24e1b9dc20d826fec0491e2509c617d8271043136561fa90371c5d09ae192826b1b2937de19286110b5a1a826f8c5bd204d377618e8ed29b5f10d431c85fb18a1350e7178bff0ce21b6a654c34709ba32a48134bdb9ac2071c6a146f78dee2f6a6d3cd471bba04b47024ca1863a12d46504d95841e0c1a6c0cf730aea151c35e4d7b85f6085a68cc7210fca1bc268bc5c7173d1c2618e87091da5345613783069a231d2438647c780961f1a687cec9204d30fe1ab8c3e9a1719041fa4d078c8e047415d4d05820a0a625fec4c317f9340e26e8f6099ff12c41ee86988c57189431586df1eb533de6bd8da3037201542334cd384a23254724869119a533ce19a836099df12fc820422b84560b9414a4ce783de0862632c4e706b2319266fc2fb0519336e188869699af194c35e4cd39c921a4c5254ccf8a9a1972662c18b043533062e68f46987f17342e58c3e98eb17342aa8bfe98cb31d46328bfe997b1a6c1454cb189b2406a656cbdf0fcd32a6764815a994b1bc4784815a8e6f409c39b8cb899431a64779829a993b122c8234c998d2607bc1834c95864a065c305828687df164c2f583ee852f0b9414b4c91827e094c76a40c1896a0c746488146817f030405f4c919de61752646c055037903b607680f30031322626d8f60990b3b340ab4c818672311c1fc465b864e196a63ececd02b931ee19282fb04de085a63ac27d1e3201440864c6d8eae319e7658f51173d31966b18f1900aa0592630c2fb05da0a1a05fc0bf00313156586810712a5314612a85e8989f0a1c14480350341313631f90029887094c00c4c418c1619fa61fced504aa144a117cf51068608ba61bc18905192fde3288bf6985f30bc11d4c339e820c1a618c339066a254a613c337184d30be02881be985b3b8416d4c29a07202c2613c335149d) (ReplayFast.packedGroup 6 0x16142c4823a8923141c72943c5808200846b740258a42080485880248787106c20c8b7a860b146c0e3888885f32ee44eb855b16cd074e25d9018831300e406787cb2129033e0c480cf1976074c74785350922127c8b2428f8c861182067c1d31d1e0be413d8d13188a0c140e987a3051e033a182c13317b90be60e982f90a6a3684248849f08890be682a81d31d1e097c3a08cf9078a0f0c1dc8bdd197e332465b86670a3201043d585551999062682a85550312074c74785e30ab2128c79c830520aa0be424c849f22be155c2308b9b019230d465b473d863a3b8c63842f98aa241520c4d0550aa2062429a873c8313111c17c81888e7b158462444a3860a14d40e98491093e1cf217cd011060906262f18559060a128c0e98e8f0e8232bc67181890f8230746728665089a317c06485bd06060be411d8c2b1826089c1538f3914ed30762248c1d187230ea671ccdd089201aa670c2c11e7132be18283ff08064522624cce10892346a3e0cc97089232ba3d5c5d91f6e1f042fa45e3860a074c29a8491093e178c39ec1db2245178e18285e3078e32fa2f1c30503a6367a182cf75060a33d482a854b19b10c168b381d30a6a178c6d08e8f04f63dd420990550a6e1e8c0fc86930d2233d46718c490a32325c0e583050f563e0c39e8ce1048a42ac09682231856317c1539062a2cf3dd429a856117c1178e7ba85e2a21b050c0bb4f75870e104c82a81d31d1e14d4248849f0a960f247ba910d22cb09ec8914f7583a61d044de44a38a6a128c7ba856117c20e1c8b284a31eea104c29a87410d261a447c18bf107fe0f245aa4f7583a61e8c2c9830305e23dd24d5c9ab0f4545962a59054986b10041ff8c349357028479244a380b6164c209905519ea152c1e485350e82074c2518491093e3c944de83fb221a26ac6d08ffaa24736842224f8f8d261a3c2a885ce9eeb033410e4f638d1a1a3c36946578d221a3c2aa82a90cad396e346868f06da13cc36b4da1806a396a5e6cb550b8e2dca067c30305e2033a3a0c3a31e4a3d8c6d081d3006a14a40d08bcd19ea0e8c18182f10e823dd45f083b319a93d8e6d083a303a63d8c2bd4f75875a0e945f24f6383a63a3c248849f0a2936866d08bcd19ea45945f44da199ea2f341d783a319f3074c18182f10f463c943a0c0a10e810ebe7ba8be5075e3352067c0cf04392f3602583a3179933d629a8560979b36840e9c1d3039e178e29a8cb70ac31a4c348912283a7073c0e881d317b9157e2a886930d1e10042eb82391799074e0e9855f039e32fa2afd0550aaa0ebc0e781c3199a19947c78f62860b0c141da8560860b1a4c25183050932124466a8cf50bc6157c67c5165875a33628b1c6d70cfd45861d58cb6a2bf19946665149819230aa61dc0c91875415634986910a6a144a80cc32322913c1e29891469d2f0ce4185824b06ba40743ab4c3f8d1e30fa6c5c329097641524d5c27b203119ae1928ed5193217420ecc5270a8e19ac1d185770cd619cc33783a303b2354c1d68e7f1e0e457a335c66f0ce619ac6a98527078e151c0ec85768cd719bc339915f0ce619bc3358e7f07763c1a335c0410ce619ac3378e970a4e3c542b881d31cd238dc29080211356362c0198e4f070a3a4410180a11409457e0988e10a2bb04cc6f5515b9a823b0a8acc70f1bb932b66569050a1eb133c87a9050a1cb439456a5157830238828aac4df2051454e24a84f4a2a337940998d4ea29b45346a7514f9a9e398c0e28e32a29b04c4706514b8142086a8a4c6cf0d45451e25b8ece843f0c9417d821e9f8337747e0815aa28b1db47e083f8a287133c188833b09da45065ef879ca27f181c88d50bd8d7e42e41fa85a52179438e36690e28d6f0d5c35b513d8a920e622c8c5a50b2144ee2d5860f0d4d44e61858360a10f1b0c71c5037862a051a509c04514253e4e1969036996319a47c94bd383e62f4a37ac3451961009e19386f4803f009c00f4439862a421a12dc25b08711fee02b87faa26f0c04001859305de0872381c04f0e0503b619380ed18860a32896c30f225944d632384608de70cdc3794a5586760cdc19a8a54a2670c6c34b513186320522897c013001a029a896ce1b029144ae7798788a2530ce41fc4ec78dba0a6c17d8ec6a24f0ce47b651258f2a13b238cc71909d9448e2ab8512a24311ec23c8b76a23f3c54230511d893a123c222511b86521a9a87ad0f50fc944662679050a22f0bcc1748286a22b133c19d8f58a2271324353511186762692886d10d1925443e008825301e23dfa5fec32717f93f5e2198fd6825710cc095510184aa44025e8c13d17a11c1618c8704a21b2f740e58cbe9b230c3c0a447e3840608046c845258a4a14a4143429f8fc60a7a885cecd1e3d44261a4834b1b4509c619282708e4b0c641218724a20f0ca483e86a68137026c00c4fd784a63f5a882c615050d440e25684af095623c2880c6011ebd43fe23d846f08f22d8274ac6011d2930861928c20a1fb0ba435e4c7d86220d8244fc30f061a0c4444f47198e32056a604c33918f909ce1398c089fdb1a3c1288feca1f711ec23c89be966712b42558b32a1f30c9c09d90f798860c1a87ac78309d93b7e1888edea1e7134419c90f189da1c640ae50b3988e05726eccd450266376260bc013182d1cde3ee8ecb03d60d3c39b501d8686)) (q (ReplayFast.packedGroup 6 0x164c57f854f0f1205342e88eeb13e105a621783110d2a0d6c354833b0dae0d8426f87570e5205a44aa43df88f22bd4583837715fe12ac20b83cd09da1e5c1ef456189c61ad22afc33b0ab30c2c25a90c88a7712ec26f84f5217218148a39029006e1e4229cc70f0fa6377476c86968a6f1b0419486a28427138425d86b907161aea107c20f04260c1a28fc4b709ea125428dc72b0889143e404829e89f7184c76744698a1a143c2838a4a885b0cb486d8f931e060f162d38512871715347a98f028683190429d42a98b0a153c289429f89be08820efc58700ea0f5a0c3c39d0a1a0f5a0c2c04d1c99007e01581de800300040c3801f019e11a463940019e2e007c15481870a36007c21683c50d221a4c0c285310a2614dc2b187ad0f0e1e9c7b587a91e461a3424f84990aaa11842f5868f199a32dc7db8449000226ec5b28b63071611fc3c581ab095a44cc52f87d10fba1bd20c2c1870a36007c21683c50ab2033c349869105e2126434782ff093e0a1c0c2852d0a2614dc2aa856308c21a0c3d38b61137e2ddc55a8f6b09aa06bc65b84fb15ee11241a0829e830b007c66180cf05fe0bc400f8287030e146c21683c50a3e32dc181853d1f4200dc3d487a71e463dac0c284fb1816316c06d900a8a3f033c17f82f1003e0a1c1e28ab288d3071c649442d8d221264347849f0cbe1e648af43c5803e061c78b9160876b0c445f58cda86cb1f641b28438874f1f9c3778cf28553033c63941878552061a1cfc67520490c0e0678c731992098c62242ab819e1e3c6378c07040e328a0c3c01f197d05e60e280211341007e0bc8e5b003d05e67c782ab06060e9c0678c9f193631bc6538179192e0ffc0c389b903922f6480b862a830f033c637851b038607544cf804117b105e60678c6f02f2329c64f85390a360e9c3468561073e070c0ea8f3117b21ea47918021030e14c42968cab194616045b888450bdd0e7e02c839f0932127c8008fc708c90e9e78b8c9f19360e9c64b43af896a44b2182c1d51b350c0e181804b060607547f1430386060aac0678f17085a2d4c18280b318fe0ed45ea43058d1e0f141d781c70a36282418287a90f4e3c8c7b5878b000200845f28be1133e1f542af8bf0860b071c1828cd50a7a3cc2182c1c7060a1594798865f0c36195c67243c599da34045f48cd90a3e07141d483c4885b0c0c349868d15e2033c5e68bed08d2320c680842d19b911a65f6878f0066033c1018c7f18ee072c28b8041133e1c1c234840118461a4c34785510472175a5f6c0cf17aa080c5f64bcda2d633c23c7c0cf179a1e3c6414bcd8406080460a4b5386061a4c3468af18a5a16d2181c0cf06060bc410b8e4f22911f060b888e4876b0ed4502478f840a300a155c2ab003d19b65cc8a7d0b8e2eca332cbcd14c118ae24f849908c21f0464d8ca7074a0ffc5a94469819e321c1018d0c85571a34347867b06da1b5200fc01f1a120aa629386930d22152c289401f9e2e33a41b88cd1019e323c0bc84990d1e127c28d83ab0552347400f8d2108c211243328b6516c232cc4dd838b058e16fc3158af0803f33440678c8f003e072480b8bf8803f0aa468e8f1719d2334432b83ab0a7a033c647851b0cbe19b42b18d1f0f521e9c7918f6b003e13ec7b28c5318d630f406d82ab009e049c223901721522fe2154cf1719d20eac29e8cd1019e323c34884990d1e127c2a891910f320aa480b866d0cba2fe468f8447039242a4234878ea3231a4c78b8ce90aa20eac2ac8499093e348423084490cca2d842fc867c9967033c64781c7196505061a782511c9232440a09137200606cc00c4fab869a3eaa123c2fb05da0a1204dc1c70402091a04bc08f0135022e04b808aa31f14bc8514fa580223e921e1c3c316a1463620d841716a9462e05e8176a31303947614ec98dea3b247a851878dde46161878cf2a3071d5c84e51819eae45e28bfc0bd06aa3c2a615cecb0fba3b046159050a2fb0cec63e4fcd86aa3f328bdc4e10d6945e618790c2853f092c14f5171869245c2891c34d224545de04e8216a2eb041438c51738d863d128b8c2bd1c8145be1a383f8a2db0db473042cf86460b3a738c207040239c28b5c0cf0166080c64d5149860645228b4c0bd1c4d306660c91289a370c7c68d516786822692776ceed204d459636181aca293033c10c50538652414a895c319040a0522891c3230d860dba863c30b19e542c6197801ca1573b3484e50958d8e0d34735c31f1cd5418e36390c69ca70cac729501986b605da3cbc7730f2d3dd61c4840a9de7105c2764ee386b241c23bcc77908713b861a191449cd70b2c1b747df819e1f7a729c09d1dd538ee0c082431c4108be0f380ab045d388e04f8bfc8f3f1e7c84e4dfb898e027c0a94d83861632026b7c32f02a5346e15e8dfa99f30c446404cf5813a2ff262fc31f18bd338e194828899bf09441a98e3a9977092c3108f94995f3b840a34c5f84a20af41444c49862233ca61dc30f1edd30e6166818b051530d60ea81be985703f430c8466983b138480241df83be068a602c4bb09c21b0427a4bdd89be118253bc4df08c522267358e23040e360a3a0c4e3094d1c66268833f0e31199e192818b19be3b72290c5211bb9178e895872683d307a4602455b863a1c3c3e98cff053514867798c708a3317ac07280c08947) (ReplayFast.packedGroup 6 0xcb41b2904b027e42921b2c32d0d1a0d3c0f591371e7a0d9264bc4e30c7e1afc1ab86b899270c3c3ab87591d961c3c760812f028d323e7388d84841f033c10744fb898213ea1e1d18d07850176067805c877f033c1df49b9896e26e21f9c4c107e517be27285ee990f0c848104bef8582337a468c4c522750fb61e588d086831b141a041df87da077a00fc529003d0bc61789148862716a45f7420986260822641c34f201d31fe185904698f70c2c8474c77867e437a135c0cf04d531ce1608cd28f5f41543d74c6f84aa3a52139c0cf04e5098619f826098c70cb46ca4c5b89c63d1c1ef85d698af138c2eb86b898ab138c629c323069a18aa623c2590bd118ae361862b22e5311635f801c987b425c3ab4c23869a1b1c8384c15842a302e36d8e3884271b041094c07865a16c48114c038d1a4362600c357060d2fe619d873c97e30cac8bb4bed9972089c813410f8496043a5f5c4b322592fa612590e097cb0c3c8ad4be189c21aea5ecc4ad0ac52f5618784b3028d2f3625c842709e926d62f589b496ef09dc8a34b538d8a307257bc2870a320a12578c3112139292e188879f0ec52826387843893a713447b049cd895a336a4e1d0eb0ead26fe71483609373137c27a49b581ca451a4d5c3770ae5268625782fc933f1f743eac4cf0d5d1eb62568ede8f57374c6b682071bb5053e0a783068f531d5c78f47a7899235ba3cccea522f11e5e7198e63040236223c7cbf52089128e3628ee288d70b1c2b8868287e7181476742fd862a4322141c7db0dde44e210ac4e321a9014660482da807b193c2b0403b8ca6138c7af8bfb1e8d00be3c7834b063e0dbc11181f903d63244017803b027a128417e849b226e400c142828900e2062c01e81411bf2012c02c8cb10dee332c0ba80a101a201542358051050611bc4e289b518aa273420a862118ae365c63140519386272c4e98417050500ee01d80a10f1e0d2c0f582151d8a065c01d8c91006201c461f85bd00a239240b583f30946105c4ba8b8f1ef22bfa251cba7160e3de44bf43f38f1e00ec1a58c91005e0334068904b00aa0a0e7048de1025a352a10ac03b069607ac18f8c25005e0854145852b018a09be851823a80a300ec017834b063e0dbc028826f042a32f2137cfd100a300ec1a5878f1daa0924724831f192207ac1b780511d8a0fcc0cb803100e216f461f826f1fa61b44337816b2096016402a8467177a31546548987218a254a137c03b0f1e0d2c648826f019a03448258059079109be0f580511d8a00ec3c7834b1daa0fcc4d5405180760284017803b042a0a2c295834b0b660314251403b8f1e39241a58ed503d60c7c76e8217032a00ec62180b71eb500ee18f81eb0696309413680511f2d00be0f5878f063e0d2c0178c7b226e0c1a017c0a1069607ac0178ec5063e1e3c1378307007a012c01d818b050605040cb836f04be034478080031e4a0f241d18fd30cbe19bc65a8cc7199614743d5402f805e1e3c1a58c9103d601c418f85930b0a000c612852d1f051e463c8916d1f0a38823c8d0151c62072c69f478f863e0bfc067828706960dbc346868f02ea1834369478b988e056a383c3370ddb08fc87745918a9e10a41ce43df83e616420a6c33b066e2c740a68a50879705bc57683cb17fa2a74185817116262c1c266816712aa42743af878307be105c20c8aff06ee2bd21e5c3cb02e22c4c255809f15fd0f2e0b88b1302ce2554268809d13e2027c57f83cb09da105c58343cb82de2bb418683ca8d6b430c39487568cef3b347a84657847e3dc2315c38b0d710f7e1ef84ec8bdf10dc08a84648baf193c3248512829b05b4589816b08de2c3c0a6847b16310536589814d06ae11ec2378b1920e22c3a2b2c33b206a1bb48bc45638622410a1efc4af11a212b458d832f08f611bc58c8b0f21c600740a6c14d15d90f2e3ce86ef02ce42744aa426d83d609b21b2c1eb1e1609b6775918f042d0536217814d16361b2c35f84c10c0a2c4c58e844508f2133c0728af506ee2bfc255816911a20cbc353859307bd05a61878caf22f105360a688d107960c4434a842f028612d413683650a1e1d648bc909d163a25540b490e70cee0b3428d450f8e1e1f4c76943cb8d2a0d6c334863f163a1b5c8bc91470eb203948ac426d84da1a541ad8169163a1b5c2af8a9d0a1e3ce20b4c42f0d8a138c589846108f205a41dd8af484db26dc25a83110d2a0d6c21786770ce20b441b2844501ca09b46ee870f0eb245e484e836105b62c744aa8333066e090c347813d14a23b544f8436586b610bc24584bf096e11942308aff16261b5c07e8387160e133420b83cd09da1e4c76587751d82102c600895482d312b43418f390bd62a741b28cda829b130c75b8a9d085e04ec18885630cee19c40a68ecf0fa21f6c07a81690eea1bbc58e9139213a1a3c27186c506662554253846508c22c4c35e83cb210a0e1c2de83d3160e2bfc26684170815158e75b8a9d085e05a458e84e30d8a18fc2b18b1308ca11843e887db01fa015c76586ef1d8244e44aa833717fe29442a78609073a0eec3414563885e04ec34784e30d8a18fc253846508c22c4c02b84ad19b617ac767868301ea3c341e982a4829b10bc09d83110cee19c47678169163a1a3c27186c5094e11942308b1300ae12b47868f110d320f541e9807517fe))) (q (q (ReplayFast.packedGroup 6 0x12cc0428829867244b2410c43518a11b8e34786bb19a60ba437184a70b0e3c0a40bc42f09ce11923fec4e5210a05923fac1ef03da3e62141c283090d0b86013886d0fea1ff440b82e1105221c2170c8170ffa21c42378479065e3d5487188211c9e218c75b837705c120865fe82e106ee2112170c4cf0d16214442e8821106e12ac1708ef2902f11ec437480188de2002170c37506e60b823fec7fd102d0b863c9879d0ea61bbc1709138907f3d5c62447fd895a1a241ba8373027213443a9875715e21ff2402cc23100920f6013886c89f703dc27d48358b623baa417c867184620ea208c4111e3a0572414d0b10d7e21ca40fc68d085e042c7aa481b8d9a1afc41e40b5817202d240cc44307e1205e0b388029023130462947ff89ce18aa3fec16f106d1fde1608ce2804f009c0ba88368fdf409c2018cb888e30f4428943719bba12d46fa402788e20dc401387f7107e05b40b884270ffa1fbc19c8475061e0d8442187570eb2137c217880d0e521ffc423480d8fa61c3c6ee89b50ba91ffe60288488fef11f4238477789be3ec2238c47110dd1ad630983f088e30dc435a8471096e362442b842702e21ad40b680271092201c239886913721b2c43c8dd31c351b2636589b88d6b05b425b880302e21ad436487f48d6b11c435a84df09ea1b2c43846b5804e1ad442246c989ba12d43fb46b588e6218a238c371084e2142229c6050a350dc60b884530fea0c3c1b886c110e205b44018339190226fc431909d0bd61d648a3870f073703945ea439987320e6c283800d07090dc625b87f5096604dc22984e106e20dcc27a841302da2174401833909b61b2440c906b0b7a102c3bb870f1a3e1db434488210d4a21c2229c87308a60f64013816d108a200c3ff86cb10de11c4431842f101a3f4441084df06161ad2406c69b1f02451a3ffc4530d4a20843ff81710fe91ffe19d87f989660bf23fbc31106e60dd434581391bb51fce7e585f488a705b4439880310e21a2c3f984dd08a51fce09c837506e612c471447ed8b2617ac65747e990d2207c04388648dd30c3c6a0876c8d9302ac3644027804e05b440146cf821231fa316c2511a0d114e26c87fe804f18b42298027085230146cf462d804e18b42148c048d930dc41b984db081a0572316c45310c20ce4229802709b605c43fc830f0c5a05747a88f610152206c41783610eb21c3c1b288110e4e3612316c45302e21fe418790aa88a7114c254c37710a1114e01384a9085212ec27a84df02ea05c422990530c5a1fcc3f68d830fd118b626e83470d1604e41ba837309661d4c3f8870d020e1db440f44a9804e1b3c0b887f509ba1a2c09c837506e612cc3a9875722f220da229c45309ba1a2c09c837506e620d40b887f322f212cc837445389ba0d1c3458475020e1fc40b884b30fed009e21488710d92009c25b84f509c2114c2588d8488a7388401386c910e212dc27a84e110d2041c26586890fe20ce46cf40279c42009c0828107105213743648871027212dc27a885b0952205c6b7849b09321a241ba8373096a1d4c386876d06ee207c4268e490e4e2032013c4dd068e21c434487f1096a1fd426e8fd90e3a1ba471088710d120d1c3f884b10c5a114c39087e5206a05cc1bb8027106118b61bb884c88a70dd41b8862d08a5009e6c18853004e2072710c6c913711fc609c837506e61224391815a8d931b2443847eb938645e2364c6c91ba605d436487eb0fe205c471087f89c531d4c4124e21862213c464087f3085e365639488258eae2bc23f8c7eb02e21fb2013c02706ee209a3f5c68902720dd41b984b5063a1d4c397870d0eae1f4438d8ddd0eda1a5c7b080e50bd61fac3f88107213a451c41a47f19fb2056c19c883c8fd703940978fd9104a317c41746c98d1204e41ba83730fd612d418e86c91bb60ce426b831d137e0d842f587590e1e3774072914710c51b2636488368fd71fac26d81710fe11fae35487eb02e236523f5c4e102e20ce41888c810f161fcc07e81051f62194c3f54e1b8ff212d4188868902720dd41b98ddb8ea6460a6e9c4db09ba21826cfc175107936563f686c90ff1362627086c509e935be0b887f2895310a41b981391ade136c1ba86890e5e12c425480ab06e213d42708f510e3e1bac20885c71b0b0ddc42b4d6f8e363d426b6c31f1f0d34fe2a981849a6708341394d218c02144a05fc0bf02c930de7e88613186d2fb676587dd17d9338e1288ce29a231db468887609a3f0dcc1ba872e9a1b0c2c0758e1b028934262d28512991f12ec35347e38fc6323a680c4c118a933c62e389a48c570d3419184c50c5533b6362917a92e305b44b845738a8e19bc2b941d183a2367a674c20f034117862f086a284f700e413d422f8b8e08ba672c12f026634ca66fc4df0741337631f8bfe99b30c347e44cd58cee3cda669c2f709361aea668c3251fd92f861ab8be0999b0d5460149ad831e26b2665c5f91993130c7868ece998f3c0488f4cc3832a310a65fc2b3055a0c1a005c04300da002a65ec25720cd0efe02c83be996f14d46d040c78752031a65ac60d0d0132ce25883cd091132c62179090995f0cbc889427b84f636aa655c211041a0aba150c2a70542038a653c13f209644da651c4cf1f65327e3ab917899370d3c348868f1e161a4c77a8f8286cb0d3c0f581b30d1a) (ReplayFast.packedGroup 6 0x85a3a0c68f0e81374e29190749b830e4c2a384669b3f138c66b4d8583da01ea026c049009a40a2326c2fb03de0aec326851288c709f42314d6f843a179c2d94d41822e32f269fc4e31e32368c8684d25a2ba354a68fce5108c112860f5832120623bfa24fc4a1093d345609f8f0e99df3e4410d4cd38316318476e45e7843a14bc10b449f893e179c1834ccd895a12ac5374c7f849603ac1334183879a02ac0c14c63805a0f22629c4e30b4e16b461f85d71e8d047e08f811701293146217846100ae3ec2147cdaf085e3f4456483c507260a3a4adc33b066a256a600d17914e12e6e19d833714f52d36262910695ef2fec62d4ad189c61afc7844ac9865a18141f98f5507e23e02554c85f21cd230e18788c2947707ac66649b58d7e3b8a4d7cecb1049263e01687c890b704fc7954569865a15a433a83c50d4d025642d8095003125460f7821c926b1a3c0f58c00917713448784879987e01c2080c1010d7521de08f8117003121d67c4821c8c87090416d46398992190c31c842c8c5b0b0431648738676133c188878a90e30afc72045af8b5e16a4289485b90b60062437c60707e121b60678d1490a301ec83c83d510a1219e5548b4d20d22d3a42bc5690ada144a31cc6390cd2215a05fc355017d218e70881311aa521860c384a690bf0dfc428485d82360584842885b9f1236a242bc3c5195d215600b84371f31028e89c8ac8812302440514847a2722b8a41ec6d90f3520ee1889114907310e4568483783163b7410d869b18c120c60968dea905f0cb400e482d857e1962415cf9302b11ade0ac86b68147028c00c4827861e0c2c45d482384ae006231ec6bf1f2610b486d8bfb0c7a1ada31bc63717f520760708eba878b16b41e242c7858e181c4d7481b9d4a4612403cecb1ea22cda3b1c3370ec5200e2688802879f0f3c28246e78dce14123c2c4ad09da1e143c448058e1e3b1a401c4cd12f9200626c8fb28f031a4479e476f86760ce44c746358bb218d43c0876e8dc7136c60d466b86721b8a005c21f0cd5001e003800a8a0b001c28247a1800e1e823b7c0070edd1b7e00386de8dcf001c37346e1800e1b823f8c1ed1eed1fa619c833712691f163e2898a8fb33d445cc47c594fe3d445cd4763866a2932355c5c30d56150c205412799223924093474388f62e6a38acacf0872240a371c33512a11a7e27c8b108c63094436e461789b62e5a307ca7f0ec628ea2b0c32d0425082e2c9828702fe082a2a9c6171ec1140e192818b04a22bda27fc759189112a606f84a889fb171c7d944eb86760c3437a823f0e2912a602a812689130b2c017446d882e171c888438b867208fc8858f5086eb12d438687d1225631c21b9c2e919490b8638d87e10de23f6430c80fd22e108ae3a48735066a09041154007907a11ec003886e8293154c43040af8ca6047440b4007903602bc43880070716218c10a811d029220dc624882a815f0e2c35f90b9098242f47178c630b0a009e29685b680131c343c987d1053633fc27640078eb21c3c170883d08da3b0c072865f095e11bc3b6800700120fcc43840098952219c26087e8800f0b8441e84af08de1d5c09b837506e61a243a984cd10b613fc32f8503107a0b8423784a909fa1d6438784af0eda1f4c2ea85f50f7e1f143188ff106e60dd43ab81370d121d4c266846d1d860e2c0138009000e18fc10a8161015e13ac0998dc101a63492236c149106d0e2e013880286e3208428941498292009c41e816b100211ec4024149804e12a40b58806807b194c8b84027807a1a240138870807b20f423782e1026e0dcc1ba883d095e134424486ef224e009c170813706e60dd441e84af09a21d0c3ec8371029217ac2ea8d1f0f2a00f4417887508ee211c1bb856086e30b8409b883d09a212bc1b9837509121c5c01e802701ca0dc4761846f08f620bc43a414985c220f425784d106e60dd409b84890e46009c0a4830f062a0c7441d882318be3d8441642a99a7e118a0a4c2e1026e0dcc1ba883d095e13443a187d9004e05242c98c71055221541bb8ffb108e10bc236886685530b8409b837306ea20f425784d10e861f642c98c711a3e1e54013838a82930b8441e84af09a20dcc1ba813709121c5c0a4807d223a347c3ca84ed08261d0c3ec80271e760aa4638856190aa0e2e779885e85530b8441e84af09a20dcc1ba813709121c5c0a48d1f0f2a13b41ee82a910620e2c19f882718be10e440e438b85c220f425784d106e60dd409b84890e2e051c09787f085530b8409b837306ea20f425784d11bb500f6013883d09a212a417084af026e0dd41b988790d120c741b884890e86347c07287170fb21e540a485d50d3213b403e8cff0bd6164c2098cef10ad009e431842f0982009c40d84e30c1e14b417786a30bfa0aa42b0803d0dc50aa61c582a908c10bbe27182e905de1aec8458c568c1f138c21784c10d1a1a7c781860f05d20bbc62b90890d75206e2548872804f206c1ad815505c2050c0138176903712a440d885d10721b0c43b4863907a11bc431485d88f620f2422c64722e112a641e8479108a12a441e84cf05c212bc1ba837321061e54276841710b921a62608f5d0d3d21963068c5e90c30e847a480530219214e12c8fa290a3190c31c8512909b03941f94849857a00ba1b8c2e1026e0dd41b983709087)) (q (ReplayFast.packedGroup 6 0x1e743778657125920ee2ee807f1076211e266897e907712ac276879d0dde0cdc321913910161afc83882f31242252416686070dc9202e23d89968d5707b40f783d683d30c945fa81e9100917762078a5a800f03fc00345db8d6237dc2eb440f80fe2cbc255840f09da1e4c765896508db3d4459c440f899a13444b041e983160b5a0bec9fd11ba178c59a407f908e07a403f817d081e29c45378ccd0676133c276847b0f3a29b43779139189228e43168a48881f0cdc2078b8116fe20ec26784ad048208fc276847b1382282c3ca879d16fa1f4c377848719b644e42c985eb053a2ae2207c4cd081e11b427684ad141e13ac5ca446d8f261e743ee86ef0dea195c508440f899a0cdc20784ed0f261e543ce87dd0dde1bd43219139172a2724560816703162fd4479440f82ce440a0bec07f108e07a40be8a6f199a299c26684ed0f3a1bbc62480af149105f603f884703d205f45bd84cd08da12b4188840e88db133419b84e5141e0c3411f865717223d643ab863f19ba120c3ba8e14881f0cdc7ac823f141905f603f884703d2059c66b833706b21a3c272813d220605f426688eb05fa11ec55c8b7d085e18fc66e860d08c2153c7e2800b198a2024341417da2060cdc276879d0dde31f45c6417b847e16745ec407f83d2211c0b38447081e01fc0bd88a10956133477987950fa605f44598789112505f625584cd1de61e543e9870f0f261dd43ee83cd0e4e3b0c4f289e31016039c88890f521061aac24385bf0bba093c714417b82f6286447e88ff113208fc41d417b866e227c23d84ab099a11b47798f590f3a08fc3778a351466312465889f480ff103c255888b14f612ac2668ef30f3a1bbc03f88b322fa22d203fc4ab099a3bcc3ce86ef0f2a1f4c3878793079a07e42238137061e3b0c6c8876d01ca039c03f88910d12121c66d8c490ea616542ed824f02f605f43a8917914aa291408e8e27197a02e443a4891a2f22a52445c4ab066e224445288fd11fe20ec267847b048213b447d888b0f2a1e743e986ef090e336c89c85930bd60a7445c48a5866e12ac5ef84ed099e2e9a448c337095613342368ef30f2a1e743e986ef0c8644e47b68919112223142438cdb08f6164c2f5829d122d225e1928804881f225c452840f1143277c53c85e31155103e25584cd1de61e4c3ca879d0eea1c3c377840f11421c9c4f18c4913b9229644f88a5142a1c1c47c48a5866e12ac26691411de5225e44b8a7519ae2ccc47c833709560c3c17e8f6f0eb21c3c3e98ec308f204cc5628cdd0c7e0d6434784e5027a2e945aa8487085e164c230854f077a0ee40058d4a912f12ac2668ef30f261dd4207879d0dde225c45088a3a30a2942450c8b31892229244bc4ab099a3bcc3ce86ef066e0d84188830f1225211e0b388a303d21394423889714ce22a426684af09da1e743778c00912f228445b889711d613ac47948b7895e22dc5c08c3b141522de18784af066e13342768f590f2608fc3ee86f51421228619b88a111d623cc37a87e70dde44e423d88b7051e23ba450c337095e290425784cd09da1e4c3ee86f5171d211e45181e9108e12ac4508a7b099a3bcc3ca879d0e1e1bbc72a8893116a396e18690c29cab1c9c8bc89e4914312ac4508a19113223fc61dc30d047e445250cc4ab0e0e393450c48a1866e12ac266846d1de61e743778c3b114208fc78f48478956228c0f484e5108e2e6c5204a7b915629ec726c4cf230213b2520cb3311f20bf4426c28f1589211e45181e90956133477987950e1e211c520884d1161290625584cd1de61e54387846d122a21364268ec2908f12ac2668ef30f2a1c3c27486d9108e22c43b6847b0d4a2902423c4ab099a3bcc3ce86ef066e11b423d86a5108d33c623d8b7c9147228c4da8b3297bf1e741878bde966711ec5d148a3914626d47124a37a30e1e72460c30d19e5009e2c38026914712ac2668ef30f261dd4207879d0dde1e54387816703d2230459988a3061e1db46798a369147229486388a2966712ac2668ef30f2a1dc459948c183d226d40b384cd09563bcc3ce86ef0f261dd420787950ee20cdc89c847b166623048c28a9e96673f442c9903a95db0c3c45f41e982ce07a459c48758fa631c42c98bf520960c940ca887483d3296c7158aed165e197c59984471aba33c434483cd099a3bcc3c987950fba1c3c3e986f511ba04dc63885d51bba1db43a985990bb6039c0f44cf199e22d3a6aec3cd099a139431f8cdd0b7a3bcc3c987751ab938562de8d5d88160e1c1104cd786b2026404680c50ff9103e2728cd71c4e16f42074aed965e296c71589b50ba612ac59c8e4d1aba2d248b38aec9abb047471380cb019238540988d5c9c9b171c5a44e2b88f62d12678c34519e1195e18686569c531664282440f8152103a41dc4ad1075389623d8b8a9c4312b42558b909c3736bc305851288bf13941c9845708be129c5ff858b0ba100c60d2803500621e9a402c7d3100915262a484609c23303c71282a708cd07260e48e2a900b40b440249518a260f144a846fd9e4a1bf410c4df58396071472a45e18d1a416426485e0906320c47084deb97462a2c2e38bc294c711e423d8a629b8337042ba45e18bc20f12207c4cd081d3036295828c85e30bc41908c0d06dd376e1a68c56972311ec5c8469d8d3a169c7cc427384e6) (ReplayFast.packedGroup 6 0x5bc2338a3f087222c2233c251194a2a3a171c7751d9604e41e6840b070e1184233842b01fa1d4c171815a911712ac26884ed0f263b2c445807f06863d4445d815b01fa212c61185d31ec204c458388a9858a22a40338d45044e3542454cc0f1c8d212e0aa884a912711ec4c0488b911601fc449889982d624e2445c07f1132224c611888b08f22992445c4ab09a213b43c987dd1116409a452c4791261224e03f88991846224c0b58880912712ac1a188bb0156224c23c8b5a913301fc45284ab113210bc1a68e391a7d229642984e90da6138c03f88a50d62314421781e108c1229621786d3069a367c69f48a18aa232320cdc61501f2066a44cca632242224e1a289a5111711e4332488188f225b243ec2870b26000c1074199a0960f1410e821b03de3e240cc851290eb03e400c446388c61182429c07f21c6214c439c417166521b60b788f890a701fc871882b9056212e23d84ab06ce13b43c98ecb132e2e8c7a88a8a907713343be482b82d601fa404c329186d1e863448cb28a5f14bc6744791819e32aa3c5c4af19251df62558ef28de70db43c846979c2233da31dc31518fd09fe13f886c8c6b1afc41545ef869235b229dc6cb0a75171615690e88b830ce44ad45b78c76214a1dfc7cb077d143e18e850e8ad30c3c4df44fd86721e2a0a0c3250281123e89c8ab718922a62241c337067224ea235c33706760ce449f441f89a2306c18584fb15b90b1e19b83391271053619a814c80ff01fc16383c2876b156c27f42c7858e2dec1da82c70906107c5358b8d135e3d421dac2c716f60b1c1da863512ea29ac7648875171d107e16383b512e90b1e31a8483076a01fc163841f0729117e2de8fb2883f12ac20b84e914ea2e94188841f174e1b5c3798fc919b62c1c2f5864708d621cc33e80fd1012391a20fc3110672134410a80fd0f150e5620b897e858f18d403f8417076a120c43a8b9b12fe2e9c53a84d1058e23e4197841f142a195c3ab8ecb18563b0465c839507e63d5407a80ef01fa02a400c852d011621440fa85b6883f132431c841f061613ec562441f974e3f24583842f0c0a20bc429846b0ad2384434142c789560c3c17e87071f922b1450a8c93160e190c16343b590fa1a5c241807f0c6a0e8c22f883b091e299c4258b7f170212b418884cf083e1df4217909115f631241da8fb313461d5c28e85c50b821f743d086252231123e22f8167099a22045c784fd14d5117e5c6845f02ce23b222fc4ad14d60cdc31f85ef19ba1a3c272813d085e085462884610726117c89685d1091e01f42c6837d016a01ec00c488186220c3c478487d8d2e120c0b3863516f613344da8b8f14d623b42e3884d861e3eca41dc337067629c234bc1670d2e01fc241841711f229d45d2830f0ab60cdc71a46978c6a01fc2418167082e1a5a409c8ff05fa2b2a34bc9b5173612ac27288f914ea1c1c17e884d142918d603f85dd88f63afa2ccc0eb1f8114fe194907d0d45120e03f840f965e028e20b8b3880ff01fc22380a3081e17742418ccd0d2e20ec268833909da1e4c3ca879d1d961f4c3778f61227221f488890f50a7e220432f8eb71486204c51c848719b616542cc86349103028c20785dd090601fc666883b10fa1344276879d0dde45f423d8a9090fb333426884ed0f3a1bbc5788a949077333449f914312791a5e6668697199a24fc726887c8d2f1344276879d0dde449c57888b28907177420784830d2e20ec2558a6a90770ce426884ed0f3a1bbc89c84fb147d1a5e03f90068907177420780a300fe24cc49f84ab0676133c276879d0dde44e4497848309f621f2241d179127d103e051807f081e120c34b8ec909562dea34bc4ab12e9120e2558b8e881f103c19b883b00fe120c267911109da171c3c9879d0dde1a5c26784ed0f3a1bbc89c89451d6e133c276879d0dde45e444043ef83160b341f742c7858e273a438c5c712fd20ee051807f107621c4255888b1d9233c2445c4ab08f625da438c4ab08f62e4a41dc40f090601fc26784ed0f3a1bbc3c9880b0d2f2fb416d4483881e028c03f899b21e602ac5d340ad9a82022a051c5dd1076134419c888b0146333427687930f3a3b2c377815b01fa13e489c80ad15e2294c5f78a42815b2bc42748c0b14a5028e445883b0bba138c43880a30c7e1a5c24184ad085e085407e846116fe0e1c05580ac8d2f0ce426884ed0f261e543ce8ecb0fa61bbc0ad84f90cae44e432180fd11260c4424386970b2617ac50689c7053a2af2449cb0117de2afa051c88b1c42028a438c4ab0147177441d833909a213b43c98ecb02b603f43ce86ef21e602ac44586431126194c1a980a3062213b43ce86ef1edd028e051887113a1224e26884ed0f263b2c27c879d0dde43cc0558af11611222e43a8e250bba20ec19c84d1095613b43c98ecb02b603f410a888b112311ec545488b8bba20ec26884ab09da1e74377865721e602ac19c91390f263b2c27c888b15a227c4271884c911720ec2ee84ab21e602ac599483b80fe25d403f883b127121d635f907105d2311241dc5dd00fe20ec43a417b866e05ea43ac33710ea26640bd892c90eb202c255888b133221d47ab8f3691170cdc120899912420c4443a87950f3a1f4c37784870d2e44e42c985eb053a252243ac84709d920ee2ee807f107612ac4bf84cd1de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x389c0f58f0b20963d6c2de8edd0eea104c20d80d500ce2c9a3bace2709561dd45a445dd800e01fc05e816702d6389c71585dd029a20fc23d8705122120fe23d8a2c8bbb01fc0038355017a389c0b58e43022a046c71581eb1e16412c7ad85bd0aa23b742ee883f108f0cb477b8198907f390c07e81671c4e12ac888877890671e2447e48239612178c465481386760a5416e90c2891f133c19d91110d5e104c20d87e701aa1bbc033848e8ef312ac3bc833518f6204c57284cd107e1df23bcc8d316162a8426687790ef9202e3ca883a8eeb133c8b384ed118e1de454b4771865e04ec6cf82331fd91cde2608f5d0a363ec221ac4351f45107e1649020881f24b42ce8998872b0db484b41e5869e3e1a003c8b3095601fc003840f03ca1cdc43c839509da13344498c4d192e253c2e587d1066a107a39bc1e5081e001c459807f0f3a1bbc39b8771189a325c2e587750fa30cac04e8eeb0a7e16ca3b8c79d0dde1dc23bac3cb118224b23b8c5c122723adc4a44737800e202a29fc32b03d602742f3450183d62fc227dc21518a22154090440f800e103c4238872883f260c493859d1d6e0a0c4a2440f83ca1e7437787950fa6001c459807f081e107c16d8243034e248220fc6fb1259103e42583e1869e04ec19581eb013a2fc477588670a02083a0f2c00703ca2592171c0f501de01e605b80bb0031001e45981e509a2001c03c877d08f60f2c7b0833f1d961d5c59c913905c63adc56242e389a23d84765875718920cfc20f8bc080f3001c26888b30f263b2c7b083ca800f1344459813b095601fc1a78007067201e43be885305c628541f0842f09f618141f981a7061a1a3419785b7158a32bc07289cf22720604248852d0eb230cc3a2824904c90f865d28a151d6e16741418ac485c704ec63988ea80f3001c19c84d1116601fc3c9879d1d961bbc760815d227203f4054886700f2191c0d388ab13da3c7c12189b280f301fc45984d1000e0ce43c98ecb02ba02a4433834f0276079427480790d1a0cbc171825105260c1c20586d90466367a171c00706721e743779139010711ec56e407989a20ce43c98ecb02ba02a443387950fa613a436d8e39015a22da003c4d103ca237403f88b305c61bec0f2807915a20cbc2558223081e1e543b887931d963d542c9903b07c22cec4fb883301063f640038cb880f3134403c87d08817132482c84910a7d01e6207807f0f2602b43ba832f09921a341a784d1027610bc59c83cd1692138c3298d9f0e8216f42e583d7081601e41c38307055a420237dc34f027607ac1b28c030a031bec05b80bb10450b8e26888b303ca01fc280873711ba1e4c32384d109563adc2078b3911d623145a784e3189a16f417148eb865607ac04e86fb17e23bac0d3902e8e6f13440f2807f0e6e23763be8b388e6f1cdc3c945019166079403f84e90db638e442987930f2a1f4c280807f0e6f1cdc268840f168e23163c289fa9173102473f48b788f62f1c3c48a3290cf0d3c09d832b03d6027472987810bce09ba280c34f02762d3c433878913fa07ac280827f17e102b61a784c321960bb40f881b31e1a02b40a948b383ca401a455c2c11b4921e644588728f170c3c3c5909c90e30d5c271906b0b96315c35c86490b9a1a340f5832d05e20f144d690cc85e30cb41ab81eb19220bc42498003226e164c04c8ec50d4e01c40cb85ff17f50bc61ab81eb18a635d47628099032e21e20f2c16f05e2079403f887121c62662438cc2310e2438c5e2487190e2438c4894871a1c613441a588491d96432c7b082fb11322c6a424c4ab0e1a1db43938adf091228ba178c80b05e2119e23d891085e3079403f887105e22124454847b09a2340423348499152421c38cc47b17850bc603f8849115611ec25588b30eda0bc40828ebf0e310bc65908a9f0d860bc2459c4d10e1a3b2c7b08b18915701fc42484ab08f63afc8ba8b1e909307ac190834b09562124454908706ca02ec6538c030492095c825821702fe40e457048a988f62f02438c4d1069612ac42987930f2a3b2c3ee90cb0e1e3d847ec86f103d61db439380fd0c3227b48b889f090a713443e8c77d16650796429807f03ca221c61184d111521f447658f6107da0b1484b89148fa31f4443848a998460d2c0f5891509a2432c3c9877d11f107962f181e5125a0794611888b06423bc43ca81e510e71df44bf41e5863a178c611834b09a221cc51880092196079417d89f111330b146524009863a12ac004487389a2308c1908ef121261e543be8ba690a701fc23d885290e31e2444d485390a612ac19083671d7e13b43ca8ef11221214e48885e31459176e2ce8bc485e3138c1a686b90c9e192462a84931e8a176c1e281ef05e1119e5908467146520ae07580fd1f81119e7fe8f6080ff20ac233807f10a621b66118b8e90a7119c712482b88ce29ac233807f1056119c7648b7a905705ac4ba446788ce105c53a8467082e01fc4158c23174e20ac233841710a601fc5d2816b231a105c4bf88710ab621b2438cc230ba60d14267871b1a0605740ad8b0701fa04c4454482b90e6119e4158467113201fa415c07f1056308c233816b10e1222e26684cf130921c6255899b068a21c44d2484b93321e2449644679096222c25584d109da1e543c98ecb08ce3d84528446780fe308c3878349058a) (ReplayFast.packedGroup 6 0x166a151c251057e0a8a2cdc2510c26166c1464195831606522cdc0f901e23ddc05a810c832b1a3c1928bd103da0d4c128813d1932065c0ca8bf71eee2ffc330810c85471b940d7907c81cf11bc07382bd0012001c0b7912302d6166c0038795064a240c4028bb081cf039c47582a2893f11bc255849f0bbb1c3c4058b368b871e5427dc70f0e29039e0048007054605bc2378a5901ce134427d88070f250a8e0048007054611bc0b58b3c854711bc151859b900613ee3be8743166e0c8483142a389561e54387849f0642418c23d82a2893f23643b68aa4854720e4482400980120a8a152c25106a204f460181ed064a3264152445f88722452004c46f08be00242678007093e396c50e44f985823f9a22fc4f90012001c22f846f19ea133c27d849f893e1d7a27dcb0f230a240a22fc4fb09f20024003846f19ea117a2adc64314f9117e1ad84e90ab61d642cd870f0db2117c8c489028ab745e448144fb89f20024003846f19ea133c25584fb0eb21d7c3c184ed1762156c48145b78fe215722cdc7570fba446430c9009058232d2282c167133913ee19d917906c20c4448344f98012001c2378acf099e42dc3af846f093f1e0c248c77d173111a6185824303023fd4172826488bf181c3fb444fa2e23e9402a87b11efd0ff68718adc87c3258c8ba8ae88013002407ac00701e900260b7800887871e2450e400980120a8a152c2c10c0e32547f286451eee3902151c007045311bc5d94009800e002407ac46f16790026237890302d6133c00480ef931203d40c7400982d600240b584cf1312402407a80ee80130d2409b84cf0d16262453e8347201203d45d88009063a3b2c3ee88991972409c1248228831f2c3c7b08ecb1762002448140f5a1c64022077c2c5212e002442440e782ce258a051c78500ff105c59b403b889e1d4a013c75706ea3c7a003c0a3004e01fc0b38007189a172c01d863f09c61a3c09d84c309f500ee31f8c4d09c610bc26182150c1211142308c5101ea0784152837b0d060a8c01d4007878601fc01381670146063c00380e701de2844186846881df001c013818f01460f0c0778eb707f903be0038027031e01fc0b383c30146117c073c0e7065e1a3409d842f0c0a0fcc7aa85b701de12442968f4105c606cc65f8cc901162142073cb8f02ce25d407983e101ce42da234c46912f62c0c2688c1a88d30cec19c897a81e7191c1a7813b064e0b0423482511b5e22ac0d982930a26045c6f88ed101e6006414381f104fd0f860b38abf128602b441243c380fe009c0b380a30786325c62685cb0fa10f0e03f8027031e001c1f086fb07860c2c003802701463adc55e43c3876a0d843ab8ecb0786117e1e58fc912e90f860f5809d065608742c983e1076a268c5c643fd861a0c2c4f443c3960613e44bd43b5866a0ce44a6424f8672306a073c0ad0ead009e00388ed00fe0ed41aa80bd1c86389c272818f0146001c25780e7049e325c581833505fa2b041478026849f0ff418784af017a389c5c68a0d171e05341278c4d1b5e44b44d18b7b17f608142668f5906f60f0a1fec4af06aa02f4721811b022a389c0f5904b1eb63b74127cabd029a0bf2073c18f061e0ed403f8355017a390c71380a3000e133c22f8027099e12bc187918109da0cec223884f171a283457f8c490eae1d640b48fb313461f7407385810b362dec88c85c307fa1894282824f2105123e68a80fa831f001c0c78b2e891305341b0445f88be3c2a1dac18f200d0bc63669052831f05ac00380a310da05bc00389750146133c03f800711da063c3868439157a0c7c24482cb0c1a438c5068b8d1bba0dd4072812f026638046a288651bfa0a220c7c34b1d96432c7b082fb11322bfa051ce25000f063c1da800700fe02f4713816b02ce105c34784ab11f22c1c051830f066a33cc17e87050eb22b1450a855b05e22e920c7c3b5000e12ac03f80bd1c4e059c247818f136a127c44f85dd066a33cc3ac875f0fa61e0c27684cd142a1c1441945dd93e2208c26687851635127e05e810d023603f40b38e2706aa07ac66b8f5b1dba127c63d85dd19e6312446145dd89561d7c3c184ed099a2b1224fcb07099a1df43ca870f153a10e41f6418f891e001c03f8167031e127c23d8ba3099a1df43ca870f0e4e244224fc0bd02ce389c23d8a17113a27cc2668a370ef9063e00383b500fe02f4086811b09ca059c0b58e2706aa13a40f58cd7209a3d6c63a85cb1dba0b4c0c786db0d620cb424f8736831f315c7418dd3031e034c0f1448f891e001c0b583b50956357459c448f800e05ac715441b88561d4a0c8c19103c50ed6003807f06aa02f47138e4302ce177420d848f0eea053401383b50e0a3fdc4d18912876b226c51783b513e11dd603f80070836123c2ee816706aa02f472187751026009e34684e5027a10bc2608605094e146c013913e902728c448a85e317891dd61aa80bd1c8603f471384ab099e13b43c9879d0e921bbc8bc881307d9123e1aa80bd1c86046c08a8e27095607ac785904b1eb616f476e8779091e1dd23bcc5511c86045408d88468eeb02f471381eb06aa390c08a811b20963d6c76e80fd02ce1de220dc00702d6028c003816b169201fc003841b02ce05ac25584cf09da1e5438787750e4e236a3bac16b13f5106e1aa80bd1c86046c08a816702d6)) (q (ReplayFast.packedGroup 6 0x2b542428030810f021c5cf8bbd150a13ac51240878c2e2c4c5128a850ec60cdc18680f5170a131434686b7132204f40b384e71216195c3ac81fd15aa0ca40438fd111a22ee42d2847517523cb42eb83d30dd3205c1c090848c2f28945428617173e13ac5de46178c2e26446858bb9015e1b8a35bcc6d0cad185e5128a850ec60cdc3d48c671509184631d86631dc907f609b81fc8bff0e0487b45f788e611d45b444f984a213e20fec0eb049607f2242c33906ba1d5c7658759069e0d6c07586e903fa1204124815b01fa0aec0d382d887bf15ec718420987f60e041e98018840f081c2d285ab15ee175c2ff8820840f131488d8bd3169a18442e68c5a83fb1d143878147028a09941338485040e07f410443d989ae185a088c3570d7e3d3c1ec811105d617dc5fd83df0a2517de35f85f71e990f6628685cd0d6d0a662d285ab17ed01460558050841708cc18340f5944a0c3407a890b0e4e1c3c3ac820b19e62c4a105c3d9144a03d4485871504162ef419d87270e1e1d64392865713ae069c542420b8e4e1c3c3ac87130e661c343a48085061a1afc685870507ea2c4c0a68ba90c32042414c87610e4a2b544eb8607059a082a38aca2512161c9c38787590e1a3b2c1ad899106720fe45d48705177a1c546818b13034e1c944eb4705992e195c54240f581ea196e0b3899081eb289418683d901ea2ef432d8fc91625196e1ec80f50cb508be1178b9e8cb70cbc2648a25039a181c89f82510582196c2c98287150a05fc3b181e70cae2f3c7fa41cd977a137419c8a25061a2b5489c84fd0eb21d7439887450e5a1c140d389d721ca090c0e6812d08d21fb41344705861a1df232dc2510c0e0b040d38fe687b3196c5898335144a0f644c881670e0a242a32dc3d906b628945dc899102ce242c32d8771817a389c371c47517510f661ec8339144a2c4c18686e3173d102e0aa8a4f0cee2c121ecc78506720d6c1ec87710db228945cf8bbd15aa13ac19482510e0a2a14485834f02760a4c20547718f0a0ce45128b9f15aa0c341b08c810e0a1d5c5d4890b1d961dc47a88a848f0b0d6c0aa910d0f0a0c2c19c83610eae3b2c1f68c89173d1e765868c89172d1e1619c87f90f0a00c612f835b144a242c01881a705b238ec4eb4031865e132482d80308f0b0c2c3beca850eeb055433b8b9e8ec708fc512469f861619de33b869e8d43243c76488f685e70bcc172c2fb04df0954137420b84920b94194820b0d411d4e61e83608e871a6c758473793221c8e5428ec9173d1c56512865b121518d635f863480e30cb40f582191dd60d5c3478c91032e01c42e685cb187e124c88346bd86a6434a31ec3531c82228435e463586ae18f4245906b0d72172c31a419f865a0d9406280bb033e3bac3c081b507891c1e65d86a515a91a7e84e8361066e24da32dca850e0e2d0a109c329042518c626983cd082a3dd2312c4dd02721a2c20d87288c1f12dc2224609a19e2bc21afc33704820d7a29cc31d0a7117c637787a08a331c8c3d0424783163b746698519048d17765f687568b873b6c134443585e610d2146c251051916de11f822e8ab712cc6c845018c3e206a138c271203513ee259816889570034061449f99de0bec60644918be215a2243c0fd0ca61dda20bc6c520e50f8631f8cec878703f43bb432b8982184c7f3400988de00240038b8282a707c400c40a3858218c203fc325027a0d44160825120923f941438c99192a09fc32285b68013028c0b380070012028c20b807f08de0cac3ca87d3078603d45d8407f8146059c051841700fe0024003860902a50cae401849082a711bc04e832b0956200c24887930f2a3b2c3e983e114fa1f4477585cb0b26121c24f868f06a6190443380bb02a50f8640184910f263b2c1f044cd925a090c490449f8d3e263220bc00720110fbe53e83e18fb226220a9cf47091607ac195809d0a0202dc0a980351a2a0062051c0a3000e0a8e23789028147028c003846f143a1c9c38783e0824f0cb409340ef89520432051c0070012028c237860901dd049e1288c99054503be23d8bae814701fc004800708de028a073c3372271028e34780a301ce04f41ac80ef017a043402a812709f60f863ca862481df2e64266877d0f2a1e7438787d30dde156c5d884ab139a121c38a83ef13a9028e1ad868f09d2039c09e83590db60fd430c80a3017a043407e80550572049c58788272119028e07380a3095603bc266874281df13b43ca879d0dde03bc63e847b176903be3e983370ec622b4540860f032a2fd2073c9030f162622051c417173101fe03f800701de028c23789f902ce23642ee8726814703bc00480a301ce0f847a58e2a81ef094407b8bfd0cb60afc40443e181de401a051c0ef00fe001c237896313f2028c59f40ef82d611bc077418f8d8e39aa077c0e700fe00240c78009000e05bc18f80ef100612443ca870f0fa6418c1f087270f12241a1f0c47b143d039e23780e681eb0cbc62240e7800e039c0b78b3c8147134405140e7800e039c0b5849e81cf001c23788031732170c3be407f81ce01fc07a816f08de05ac1f0462590762e621f0c009000e03bc0c7c6c30d4903be0c7898880ff039c00380ef08de127c0b384ab00fe0f82304c6bf105d03be073800708de05bc0b5880301dd063e268818e81cf039c07a459b83da) (ReplayFast.packedGroup 6 0x21c0ca82a501ea06c40dc8c1300aa07f66728dcb026234a20d8c031010e059c0938035032a0a9407a86bf03fa03940d886bf010e059c5a18ebd0eae1d643ee870f040e168c5d44207921e2f545c441fd89ca0a3a0d8caeb119e2bf427d8b16832b00d40ca86a481c704f460180e303da4212071c0e3016a05920cfc099182106560ca86d918ca021a0cac031065a00d436c8087032a1a342cd8bd0824f00c401a832d0d1a062c0938607059a30e463091171a2a06c2093c0350d4a00c401a8087024e319436c4127827a0d440934087806a1a94043819f0d9a1b0c4c88b13040e2ef20d8c6a51fa2184c41b86e5209609540d883c4833f00c401a8251010e0af41a4832d0c2621f47e840f596862a1412089d681df1a84457408782ee00d467a8030806b00d40b590e3006a00c4077832d033e021c54d8ad7128e27bc56d86c310e22b343108f950492204424d8934810f021c0cf803501de0d2c01881eb02de03d411781fd049609345c38993096642d4820424d98ee2642117c03501de0d2c01881eb02de2efc5c48b1708ea12cc125824d175907f657e89530966432c82040f5919e08bc4874087833e03bc018803502de1b0c43881fd04ba021c5c38b1501ea2eaa043c3d904ce32ec2a98663010d099e23a8b0c83fb24344678885197624020cfc03501de0d2c01881eb033d03be01a90e301dd03d6259833f228903be56a81fd006a05bc077816b04ce03d41348bb881eb03d449b426996260c5414b8c770e1a43b44b940ef83fa03bc01a816f1512243c5c48b17096605ac125890f132a1db4082901d0e19099e11788ce81df00d468080ee84bb264c23a898683fb00d40b5873703fa2ef2126c76d0e221d1c075831500620cb4346903904ce05fc2f58217098202642478ece83fb00d484380ef8dc62ee201acb43006a00c412680ef0c6a07f485f826881df00d412681fd05a603bc85f86d904ba05dc01881eb1f9a02f41aa8ef71dde3a643bc8ffe84bb2a6c46787f915f903be126803503fa03bc56a824d02ee02f408680fd18f503be01881eb065a2a6c4678afd09661fe416f8c31207204f405e8a3b02fe03bc66b821683fb00c48c58364806b09340fe8031013a1e9c0f58bf1006a14fc0d181670df60cb4775825d15aa00c404e81eb17e205fc3d380e50616092c13287452089097631a8c3103d62a6c4a98b1706160d846c181ab0eae2c341e290cb0c7210d20fec031049a07ac5f8817f02ce1bec618809d0f4e039416982f904ba20f42f582cf03fa251a12ec031013a1e9c0f58bf1006a14fc0d186fb02ce04ec196868d03560d5c49a85e11a2a09741718f0b0d6617147d88fb518f6383c86e8ad685f304ec1968a9b06160d8416787590bd61d1441e8265049224d2126c24d16850986253869d0b1d093656a8261049a0be2130c261049a00c404e87a701ca059c1858c2722721d643a2839517d217ac3cd86bf0cb61dd419143958816254a191ca891f92293a130c24d04c20be6613826884c3196c018824d013a1e9c072830b184e44e43ab87590e921d142058be904c2198c5dc42d58672177489c42cf8616170c1b0424d96860b3c126833b0cb609a2167c723049909a65c28ad50ff2242a126c24d00620cb46228bbc849b2d0c5c28a8515aa0cdc12687f90cb6242a126cb431772093419c8269059e22bc3fc8a3c859f2b5419c8155061619dc3fc88f6849b11d45d484c9027609342718d9f0ca610bc84582c38ba2153c230426982aa2de455d869f14d1093656d8a8906161dd211ec0b720fd08be4428c77121907f656b89ef15b506ee04b8208806307f45de8031168608bc11e81bb00622d0c12882bd065508f60fe8bbd00622d0c126822f962605ac4c890e3040f27bc5dc41bb80622d0c10381bb16262b540fe8bbd006209a45a141bb80622d0c1a482c321ca275c51281fd177a0c8c346816f02d6242c4c884c120ba08bc542823d06de06ec35190650a5617f464181b51e8108f632f836d072a1c343938b8506ee0be41ef422f847a08ba161c03116862b540fe8bbd049a2c4c134cc7702d62642126c031168607f45de816b1322069c39141fd80622d0c0fe8207a1c62ee20fec03116861b0c352865f03fa00c45a1912305aa421c37141fd80622d0c1a686c306460b0c167816b16262ee44c887071a022ea20fdc605039b10bc28d40f781d6379a07aca4f147a31dc54340878f3a2c3438d87450c7500c607a8b85144a00c404380f71322059c485813d16262ef41ad81cd15aa0ca48c287570fba1a942d186d91752139440f41cd9626059c4858bbd049607f409b833b0d160c348bc8d0d0eae07ec3a840f7810e2c4c0188a2519b22ef2043c031177a0cec04380f5170a131451280f7017a059c5cf8e2712162ea42b28bb9034e275c1218f1f0eb21cc43a2860509f2275c26c8a25061a1a5456a90e501d609942348269049a14742f987c31f661ed42df859e81ef264480c80f7039a00c60438a25061a03d45c28111177200c45898617132202f40b3810d121603f43088ad5040e1b8a308c30d19e61d5c3ac87490e8a18420fec335061a0d740fe87588c2f2e7c242c4db049d00c607a8b85010e04445dc80310ee22642018ca250062090c4eb81a7010d00c619c813901ea2e140438111144a0c341ae87571d960fe45d482070ca6))) (q (q (ReplayFast.packedGroup 6 0xe04166822f0cfa054c17881a10096046c11d41b787b2059416682c104be057405e835506521a947e888d10b4a0934338838102a644040db8512847711e423789ba82cb097c0ae83d90a1602f4306835509d20e042648165021a305c11d83810352093400c423b84be05747b487a318c105961aa860d017a0e04264826f0a1605ac36b848f04760bec12984a902ca06a424b8019012e01ea11dc3550c1a02f41c084c90a1612ac078837705160a24176823b1e8613fa255c0bd035212aa264c0bd04ce06cc255c4c90031123e2478fcd05f60bb4255426f86aa183405e8381027a1a3419486a51fa2234412682e504de0c1c28cc1f103520062285c381022913fe7f4867e8957313c25582f1188113ee70b844b1d3d13e6246903e83933d04617411b823637d45ed411b9cee07246a34115817a0d54721811b022a1ff4264c097064506460318190898320c46a944ab8a4a313a247cfe90d0109be0d0874318c209ba245ce751f7636ca23bc02b1ba9054e0a98f5a88e307cc11d42c385f60b0c7a04319863212bc0a344358ad615bc289441f9fca066c690417b885e04f425f817b0e81102e18f841e87b300241ec825c87bf0d5409e81eb064a45fc0508c2504d90f6612f815d017a0d540038e430236045404b832307021ff20a4c1eb064a36b202bc05702910c8e0f88da881c7146407142f18a16141c32e415d88de0572170ccf502ed09a61938dfa82bb0574134800883f7245476488f882bb0bc40ae8322832b056c7b080fd108a2c6a0aec19502de05741ec82e1000e0d0c268847903f60f7c0ad8f6106ee03f44228aee83f711e438d84ad085e12fc29c81fa85c312b40038ec91ea2245438d842f05c10f6600383d908f20ddc5b843d9800e0b8c1bb91211d922cca0aec16f07b2001c61184bf085e057405583df88f611e41bb8b5682bb12b41a184d102ba1c6c29c846687b3001c271862b184622a21e2c97f0b8e266a191c2f1032a049c1e2800705c626640b780070646221a1e2c127000e0e564cb837708ee25b21a4cda308c50c8e4bf84af085e12fc191853913361f8437a432389c618fc10a8377085e06c462884611e223c8467043139ea223e217cc96d083225fa170c4bf0a710a5e05182e0832b28fc093889105e2002484a8939052e11e400482e302de2a34191847900120b2c18f8313032a094417c82e086470ddc532431388f2274c38d84bf0a1e0ddc45342f98dba22c2178c1270012388c80342e3898a0bc20a4c1491fba2ffa167c47906ee2c8a05ac0b502190b0e0c99104854b171c59c42718dea23e20fdc37711bd049e093800902d6050e23c8377164d049e0938a3f08f600240938143037311bc56741438286139c3478127027a10bc79683d106ee06e431f82c319b906e623c8ab48287050c0938167117d050e004812702862b14167846f15a5050e0a1812704e207ec1878ac703722b8a0fdc4e50d1a04f479683d1098a07ec5544271824e12bc25f842f04e20b3c571909105490b3e18781b8854b10bc5728aa10a7213fa138c37708f22ab2093c47b024d02e605c8fee824f0024093827102ce22c2138c12704e20a5e237847906ee297a138c12704e218b4545427184e23b0c07281b106ee298a138c70f0eb2228a114c0e50361049e23d8229024d09a61bb827084530024114800904d20a3e1bb846f04e311e45af4269827a1a3c273863f19ba3cb41bb8c5103c23f7a114c22904b9099e0898fd684bb0ddc87f422989ce1a3c09e82079e5a0f4c0bdc3d106fe175c3744127824e05ec1ad84e9040e1b640d68008840f21bc004417b8452081c004833706b613a4518823f17ca039435286d908de0fcc0bd42298452059c44d84eb11f108a6004830f194611e41bb8664840f059c48a41278012081c093835b09d21b5c2e9831304522f0c272860d155210bc1bb885f0cfa046c7908460849b1834117c43301e23fea103c20702ce0024112c47906ee2392103c009024e0c3c05085d3062608941038ca2844b0c3c0dc8ba303622aa407880f910b902d67eb80b4840f11bc33641b98b8e328a093c1670372002410381271229081e23c8377112906e644f8009037228c465185c7142906e609381b91785049e2758127174906e62378337047e2f9407281b102f70ddc23c8b64824f05ec09341b18c1a3d9a093c3370cae08fc3ab875f0f5a2f643ee8783024d06561bb8a46824f147425684cf0dea446427685d908f217d46b487c281ef04e40828fa902ae089482f40ef86723062071c343206502fe79d837f08e102960278f35003501966ad83ab1aa9018601b8384807f003c255403580ca018400c4031806200d42d88fd1007e05ac0188035007e06b41b68031006a00fc19680a10b623bac8b28d170ba605bc05280bf01ee03bc44240bf8062206401a40a5958628f44a38ec915b500fe01880350b620cb47aa8031006a00fc36c81ac810f379c0998d50807f00c401a85b11fa200fc0188035014216c4747821a807f00c401a8087103200c401a85b1014a139c1ac81ad0d7e00c401a8c0705f60fc421d837701c617dc01f8baa810f00c401a80a107e205dc22187a6806b00c4196868d006a021c09e812703d63f341aa8a3b184a09b46488099209615440d48055078a02fc138848b2235049e043816b006a1a940938031006a) (ReplayFast.packedGroup 6 0x27c0578127010611bc52e8a83116a12bc17e8a5508f60474549864721cd027e057816b013e02bc093814d02fe09c43f386ef216e236a0cac37711a905fe1a284af08720bf438682a5133d05ee0b580ae82bb020c5d9409f815e05ac04180af024e053404f80e70eb21c3c22f414d82ce02be00480af029a0ddc452414d815e05744a4817b029a0d14057808304e61f543f08a09110d05ee0ae80af1292053426780af010605ec0b7896482f70c2c1398fb2829b02bc041899a8223020c57040af80120ddc04184790329027e5a48083805e027c0a6808315be0c44004817b1292059c45f84bf0222027c057817b129202f471381b882f7027c004814d0f1611bc23d88bf159e066c56e4111953a11bc67981a1159d020e057809f00120444041414d813e0b8c55340af813e049c0ae894902ba002404f80af0f16053445f846f03362b3a0a6c09f02ba020a057c09f05c60574553409f8012082c257846f08721c5c3ed814d0f160bf461682df207205fc04f8c710b26080c057808f229624b40bd8a1c815f053410584af05fa0cdc21c870f0eb2431c3c5846f127229f40578a50813f053410584af05fa0cdc21c870f0eb2431c3c5846f0012027c1038111176226648b48b1a840f24e453e89b51519053610580eb08de0024103809f04be0b8c0a68111168e03042f584bf167a10bc28d8214829b11bc004809f05c605341418b3c829b082c21c870d1d960b8c0a6420b8012081c105828f011e0a8c0bdc17b00110a3e1058009040e027c151828389ce04f4347863f19ba3cb41e8877b1fbd082e17682078012027c147819b8c7e138c09d868f085e3cb423083d107a631446658f0d0a9e43f46fd414d8336259204fc47b013e0a0c48884af0f1611bc17e8997029a2eba04fc00908f6081c347813b02ce0cbc04f8dfb11a20d9c141830b05e228b44cb8ba31b06093c1c58baf07962a2c1a98d9f0416096457b42f1861603942d883f1106a17ac241821b227205fc2e1428388f60bca0a6c0af0299081e103816708f60bc410382e309d24024179828306720cd460589568507002404f8317095a131c1b082830ebe164c3c1836709da104c1fd849d072a138c27e80fd08ca193c32480be85e70b8c5a242f1840e11ec28282e308f62d2c18584e909a2360c12782f11769046e19c811a84df00241bb826e840f4024176813d09c60024347820685e3302c58f42eda00e0b8e17180090c56138c176811120110b8e00482e318460a3a172c37715650b8e171802f01050b8e004816f05c60b9423342ed85da0bc4004815d0c56138c0dc42f185da438c17882ed21c60bb4004846f08721ffc315870d09c63b2c23d87c485db05741768083184606e2176c16f08de0bb41798c2312050bce17682f182de119a176c16b05da308c21c870d1d9611bc1f742ed85c60024172cee705c311e417042e388de22a46118bb085c30ddc5b740e38272038a06bc0c901ad0b0e05085b1065a3baa14bc4e71c5e1af436d4273878a24e212ec25d167109be5d2841916e1097620c8b2684ab2b845538501153901c634783570292324403880790b2616b417980031da9082625f8208837712fc0dd4149813205220aec25f02b9094e346869c849b0bd4326423b827e2152117c7e3016508a617690ca83e316745a341e5868e1a2c2578137134a13b445d87930f2a101c20d853883931c3438791251d961f743f741a18a1e1d620cdc46d14b506565b98b551d9229820c8d07b028d063e13888b08077101401d415386e6028a08dc33512b102de42b868280bf1344445403d8d1e0d5c6488325014200f489b8934807b0c940f580a1011e052410e85e703920062017c4e904be05740a9803d00120b8419281eb069600bc050913704e500f60048e2302a613a40bb828f04be057401e80b700be0ddc23c8b7280bf054c01e805f01e20d1c08d822502a603c40c784bf06ee143c38d89d308f22bd20c7c31f052d046e2688913145e065438d870f04520c62078c377110102de1a5818e80bf0024711803d05c6054c803403d801200f40a9825f02ba13a4711817708160ddc2bd90fb07021e8c6cd811a807b388c2748f6302a6097c0ae817700be00f405b836d034e09441a5831f011e443c11d864b0ca206cc04b80050032066c61940b789d2097c0ae81531c4605dc02f825106da1b4c0d3832a807b09441b6834b063e023c0788d9f007a07942e5841f10ed017e27481531c4605dc12f815d04ba0db41a5831f1ec603c41bf81a10322017a047c1f1016e0f4c047807a839302ec172419183ca26aa02fc1e506960c7c0c8822f0192017c066909b064643dc00c8c6f058506860f281c922020682078cf630da63f443098593000609341958fe505120c1c0788518849b3f442c9800311a20bec17280b7017617fa11dc251063e113a117c31f06ae06445e581a9213608bc12a8c4317f608f2117c1e506ae30cc183864904663eaa0e4c3570d6219240e441e58b9a193c7d541b788a2359a0d0cbfb1f55059612881e5019e0a1a0a9c00904be05741ef800904be05741ec815302ca05ac27481b71a86172c0d0837f02b1068612f815d02a605940b584e9036e350c880837f17f5054e1ec8165059a0ddc0a9854b06fe15da0a9c25f02ba0f640b282c106aa142c05e837709d205ac0db86d70c1a)) (q (ReplayFast.packedGroup 6 0x18ca03fc2bf04a20d4409e807f192a17ec0d78c20879f225c3ac432382ce0c8a0a9c2c104a21d5c0a98758874f0e9c2d142f781d6081a145c06f084624b2037ca1d068a04e426b842d1136113c4fd830f0672041c89482f70e361c84103870f0fa61f946c58a2f0d1212d47e0829b096e1834072844508561cbc037824f13e101be03783451b1628bc19c84d7101e0d041608a3105161e8c0d386ad0d5e175463889e10c4618a42c1851d07b63b241e7444f868a1b4421682f7040e0c7c165844f06660dba227c345085a0bdc1038d8b145e0b2c50e810711361b4426b81551f820394432860d024a0a2c343878d07e910b60b88344884705b41a242f7913603ac12f84b70846287421782f714620d1c26e842d1f8228bc21cc4530a7510b607e81050eee191c4f842f7885e137c25b86c50c7e0f848388215053e153c17b851b211617e2211c4b7113610b451883411b1227c419f914508e612cc5028423141910b644d8347228a12cc506837708e62812207c1051d2d04b67068de5025a353a1facd35026637320fbc40303ee10121c4ca310bb62e3a1c1c40f12e90dc644d8ff711d90bfe083810912a90a1617f80cf0509099612580eb04c90456018816b0db60fd408a82d71e2a0d6472180bd01ea39a208acc65006205ac36d83f506e2192471783590d1e04f45fd8389070604521c4c0310db610742dc8e911aca0b4c0998df304663f6a1b8c03102d61b6c1fa806318ca045420e85b9202e3a420c9c19306e10956192830721ee330c04c825486cb102c17182ef840e3b9c16e425585d635ea105c2f11ea20bca103c389040e05b44a44207812610b41054093871210b45538207117e12dc0498acf137210bc214842701a22af456284db04aa2b8471c8a9d1ec21c6c387872717aa27b40729137088a1d0429886ab05de1bf212ac38901262b3c4dc8ac5084e2af41e680cb085210b410388bf0d5210e44f6822515be09547648a3e84ab081c45f8ac906ca095456e4439840e22fc55e84b30712137c39386250e19024e1c484b7040e22fc2168aa706720fe47658757012645e45704093885a2a9c19c838907f21c7c37584e109ea10a42138ab3157a2b1431880930b7a2f8451f442d82ea0e22003c0071a2d03d600380f48063001c0184421800e439220fc0071a0910760038fbe8837001c5094419800e3c1220ac00708391036003886a8817001c5dd4407800e2e1a202c00708410ff6003847e87e7001c57943ef800e286a1f2c00716b90f7e0038ba887b3001c4b543d3800e251a1e5c00713250f1600389908787001c59243af800e2d0a1cac00713d50e2e0038aba8713001c56a4373800e2b621b3c00715b50d560038a288697001c4954345800e2892197c007144d0cae00389a68653001c4ec4323800e238a18cc00711790c56003888e85fb001c4e242f9800e275a179c007173d0bc60038a8485db001c54342e5800e2e12171c00712150b860038b1285bb001c5dc42cf800e2e82152c00716d50a8e0038bbc851f001c5df4283800e28aa138c00716cd09be0038b6c84bb001c5b44229800e2ac2112c34709ba20343f0871b0de2056c30c83c28417001c56a8171000e2a9c56a88bf061e320484e8acf0eae1d6426f842f0e52203457086c115bd081e003817115a9079626e8339020a3f247b082dd1f51073619d83ae839307ac86b8eea8373193c66041a180f600d20cdc5231dad065625d86cb09e9064634886930a25063e0ec906119b505fe2148b5282f70c44127414d8d8a05340ae405f8976017a0aec3571d71053631b906c828714a4793412785d21ee2088c797040608146bb40f19a323f62057c6051f1642e204fc4b5010a1e242ce83cd0fae1dcc1f2409389ae3d441e68389082a02ac206408381061eec74340838bd6198c3dd8e8880bf1b2c216402f89aa4142004c2a514b5001e017808302d6017c04980830012001c04f8aa7097e11bc56791690a1e2a743ac91848127027c04180bd06aa0024003809315be11ec2628add0c0a11bc56781cd1c85020e0038949015e133c02f8009000e020c25f8377158a2acc20c81e48107020c0038adf08f60ff2057c0070221020e003894900be001c3c58aa680bf024c45f8007800e03c42578009013e020c2378479087203ac38780c10f2a17ac25f837716be10bc2228037022a017c27682f9015e07245aa40af81062dca003c0f1000e12bc21c870f0f2a02bc267826f09d902be0418bc4800f001c871800908f60b82003c0af000e0cec4d080f18012024c1124007801202bc2678093000e12bc18a8e2b08de03c41f9837701ca09740c840f1859e0022003c46f11b2001c23c8194815f020c00480f1015e12bc18a843908f21c3c093875905fa12242e040af8126020c05740f18012027c16180f1095e11bc23c81270f1630b40a1916902b9050e04f81a70999049e0418377165103c60498083001202be23c837711d1024e004802f012611e41724093812600240b380f0812702bc18584d1049e0f2c00480af061642743ab84d1024e0ce404f90b30152024c1a781b31e1a08a46fd4127815e0c2c26884fd01fa093c6c180830012049c0ae8b1d06ee3c5c723412781061c62057c16f0286002204fc17b015e049c0bf809f216e1d643878439029a1d5c3ee818e813f027c52d417f829a) (ReplayFast.packedGroup 6 0x163402a81bd1c36064c143411d8dba009c192834481cf00c40c040b982d60f1205ac42d040e02d41e280b902de044417190570e1a3b2c10540b9816a0f142168207062e00c41d780b9075e0ce405682a30dae1d4c73482d505e102d6103816b075e113c21690570abe1c3c1518759021a039c05e82f0815b02b410483af016a0a8c216811d05ba0b04103855f089d047610480b500621b5c21680ad075e0a8c0b382e30abe159425a820707be05a415f811d1c4e45a407280c9033902b6104842d016a00c436b80ad078902d605a83af04130b140b2c2dd019700c40b240b5885a0c4405a83c50196072e07e81bb89fa06d626d82f2819702d41e2842d006202e6188835b190230541ef40b5885a00c405c82a702ce043417180bd018a032c17883370e7a15642c9820704ce082405a841c825b05941d7840b0cbe1b6c05683c502ce0b8c25a81b5054638e409641b582ce0b8c2b2816907be039408e8e2701921302056c3af06220554640909d02ee0f7c3ab8e3905463b2c056820a833b03d46d3416583020594103418182d605bc1e282e302220af4128831f08161b7438d820a82cb102c77380c0822305d401540f986423262015c16f02ca00ac0b5842d05c60a8c84983c48057069c17c80f9034e0604162802b03b204447348e8b0396071c6a9876b1c6d044607c802b034e06040ec86470f4604420c0c0f900620d920b2c02b0c82194c16e812d88ea0f7a088c6f301a608e2015c175006200ac20540d9897600c2015c0d900560b1407c82ee805703e41038175006205ac01580f901b204440d3834f081610841e284b520ae40e4386824905be3b2c15d83f901fa0f7c7ec8fab054504460ba80311f2e0c840628eeb0b2603ac290840a81b305d4060c16f05c500ae0ba81a705f20d3c0158c8701f20dbc17582bb02ea05ac0b7875501fa1cac0608e390df2081c815889b07de03ac6f484491bbd03062de80c1205606d2060c34b19520a0a015c1b306d600aa05bc0af135216744ed402b82ea00c40b780f9016e004406080d90b72069c088812d083a398c74281c7039638cc0158d4e825b04442dc82851bf23ad420e8e331d1a060413183550a42226a088c32906560c542f182fc81b302dc0088097018203e406c8755034e00b40ba80d5084a0be4379857b0d8e35fa06cc0b7002203040ba803101963be40dd40c1869e07ac653904b0f0209b205bc16f01f2030417d825904ae03ec00c8079011e0ab40d380d9016e412c25040b782ea00c40ce82850b7204b40668069022201ec1ea80b6825b16e420e812c8223033408840b786aa226c77380b7065d044624a831501d604443d540d982ea00c41cf8dab01b208640b280cd00f6125c11e428586e60e5418c85e3071508f60ba80311b5605940698fb10473108406b41658de604b4194832b0b3a0bf2060d09b02ea00c40b585bd069e05bc07c82bb034e08e411980fd0b760c1c3c0868f019e326c0da83030bd60e7c0b280cd0de60c5407580c0836b0f4c654836682cb17ac06c82ab06aa226c80f839481f30d3c18f8251057a05bc68d8175006208f407281a7036603e411981650bd6344c6fc80c10de6033400282930f0218547c140f9850a06d407c9170850b0ae4254823d02ea00c468d82bd063e1ac411981650cd21b4a0b2c1b304a20a1c6458164847b08f42aa831f057a06cc24f423d863e0af4539828522e206cc0da90a10bde08cc07cc251057a06cc18f834f051206cc0b5834f047a1ec407c887681830ca4060831489530af40d9831f069e08f40da849f1fae21d224fc251069e0a261428a7305123b44850860118651256066811122ad123e6b881311a4512261c28037228d121670381311a91097612e826f0c3e0fca241c5ab1a11067e192821b093e085a05ac19f016911ae199856108d511fe7428e8107ba361a23dce090262352a23cc9cf1cf22482237c58b07f511b66af84011a4d019603283b307620e946ab446786221212032c065076e0eb474d400980122d22146c3250519117e4b1847512cd057e4b28b3916920d0c26d80ab02be171c68744398a62323a180c3010fe910660f6808d00f60f546b742e591b6244422f8902815f0b940578175165d0bd66c584bb085e10e2057c2e508320b9417a8b8f08da10a42338b8309be02bc5c5847908dd02be172846d09e60bd45c782e508da10a42338b83085e12dc0578171171a0894476446d96f60bd45c782e502da25d4236817111da11e45c58195171a08944d7916f170511e62b2917913862e0a236c2e5096e0cec24a84df1706041c894871b0e3a1c8439887450e9a1f9481a8b8b135e2e34365882f0c0a42e46c58a0d088a164c10385b701ca43042348a6b15fe069c4e3441982da25d217ac2e505ea10a423642f585ca0bd425b84e102da13d44ba841902e22bc4476880d0eb111b617282f507c22e2c23e8b5087c312dc27083e10c7e36246288591053d0bd623682f488df05c4476446d97060b9425b8d890852119e2398b5085eb2e0c228830f05ea32044ba42f582da0b92080c4e105ea07ac0f781011d71063e0c7868688bf197c2284453861e3202228c45108a600c41e28cf90815114e0b88475122111460b6844f82ce0b8a216c03108150dd619d8cac85b71d5c1ba82da884712ec29b43db8c1a451a1a8c5d90fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x4fc00b84e3016a05dc13490f901aa07cc0a8823a816b138c34780d502e23f5405340ad89c60a9c1a682c9183e06e46e3408980e2022427182a7069a307c347805506da0da483586b91ac608cc15885e5060e3e9c84d408980e20a9c16980890946001a044c4e30d1e01547898121027e03841a48357082e31340bb8d630466053c06a4071854e049402bc16d000d00f62988faf1e7e0f441c2403b8d6244045fd402f8d1e05241ab803d00e2324403c8f0b0b961f4401d8913007a01c41ab81490d1e324403c8f0b0b961f440f58325083200bc0d9800702ea00ec47c8055021a015c46d407f896e129a02bc3ed08ce221a01dc03b00e22e9401d800702ea05243478357192201e40f58071007a0c9420c802f00aa043459c860912fd00ee003817502921a3c1ab8c9100f207ac038803d064a106401781b3009606a478581c900fa173401d84db00ae0a6c3868ecb1942164c10c8197029a15d461f82d71ec21bdc4db405780e200f45c6803b00e2001c0ba8b4709b60d5c0f581490d1e324403c803d064a106401781b31e16072403e855b0e1a3b2c7b08b1a8077001c0ba81490d1e0d5c648807903d601c401e8325083200bc02a810d03663c2c0e4807d00762d1c4bc811b17d500ee003817502921a3c1ab8c9100f207ac038803d064a10640178055021a06cc78581c900fa12d401d895f076a44b201dc00702ea00f4192807106ae05243478c9100f23c2c0e4807d03d610640178055021a06cc4b28955066a2faa017cca704a900ae09784fc804b0c3c19a80eb04960a543a5874d0e1e1d143ad814517d20994012835c80173bf431d4007800e0b8401783c5020a0cfc015800b05e610b426d8599018100be0b5802b805e10b400382e100560eba017c00b075e0c2c00382e1078a04140dd402b866a01fc005c20700160c7c216800705c200bc165816b078a0cfc0b782e3063a00ac38d8d0307f20a8c61183de805f02e401783df05ba00ec216831d018100ee00382e113de0a8c216816f05c611f41388377015e178c1a2803b0e36015a01dc42d02de0b8c25a842f069a0c7c38787d3005614e45fa829b0d3200ec2498d33069a0c7c89b8c99032e0db46ed403b8b2601f400382e1067e04e421686890492087c17381ff068900ae21684b50fa61a64387829b000e0b8419f81390d121b7412482e703fe225c1a2400b840e002c01d83df005600be23a82dc8057081c018842d075e002c01d83df000e0b8419a865f005e0b8c01585690e7a17ac2c9829d083a0ddc2398270807710b41d7800705c2312400382e10eae1d64765803b00ae0f1201dc03b000e0b841d78335085a059c17185690bd6022444b8114811310bc271863f042a1a0c23083bb1ca100ee21683af0622001c170803105461b5c7e48c49078a1d5c3ac81670fba1f4c17182f30baa12d480685eb031e0b72005c207085a0ebc188800705c20cd4018803b07be002c1518fc918920f143ab875902ce1f7438787d305c60bcc6ee8c71201a136437a80e505ba1abc17881b10b7a45fc20e400b885a0ebc00382e1066a022417184b500160b3439e912d0b2601f4662811502ed002e216808905c612d4271868f000e0b841d7833500620b5c31f80ad078a04f46a1835918921cf489687590b2601f4217850f18a2118425f81e10726002c20e40ad8f4a02261d78167015a02243ab40ad885a001c62482e08113001c17083c51d96015e0da8f6080770ebc01d802f885a0c44640802e807711d410382dd059a00ae17c800705c20424103842d075e0c4417184b500560cd42068c490e7a15a489687570eb214743a4870f1bba03a401d86270c5e17d43df87c30dbe1bfc2cb859501120d14057806d007a08ac178403b800e02c4170402b800e0b841d783a70545001e003820700560ebc185803b078a072c05a402b80760f1402b82a309ba00ac1788343000e05bc171842d040e20ac05a4057885a001c0b782e3096a00ac178803b078a081c06582dd18463b841ef403b8076015c72b816480af015c1788007040e0ebc19b842d00ff15642274057800e081c08883af085a059c05a82e301fa156425a81a70e120b7c6169039038a0be201dc2a3000e05ac0b383af085a081c2af82e2800f001c17180f3005f059c1e24007800e03cc1e24007885a12d409b80e7075e1a2412880ad027a04b416e8d0707be001c17880bd18e60d14017833b05462fbc32081a705f20bcc02b824309a6397416d8db10076399a017c0e7075e10b409e812d05ba09440568d0707be001c1788c73068a12d412f829100fe00bc3548bef0c82069c17c80570486397476f85631cce150c28e8350805f02f412880ad1a0e0f7c01882a30dae135435782f30df222e46db400781ce0ebc12880ad066e01fc00386190c8200bc151400781ce0ebc19b8223085a12d401880ad0aba046400380f5191a429c76f85510bd60a5c8b14007815a157408c811301ce0ebc19b842d006204741a28027047e079c39a822d0b7a0a5c003411da096091a03fc42d0fc21f7408e40078062039c36b82a304460ebc17980070ba613ac68e807f068903ce073815502ee039c1d7812d05ba10b418880f319020f7a079c0e7006202b409d82a301e60bc476482f2825b00c4056812c82770c9c09d825106a63fb471c86531b3e1b6c15d85510466) (ReplayFast.packedGroup 6 0x19207ac53101ea028404c8443070a10ec30985fd020603cc16c82d301fa019419681af00b20a840cc410382ea00c207ec32d03ba10d42d38ce681eb0cb407a8217039e09ea07bcdcf026234ba07ac03102ea035406c816d01e607ac0f681ef007e030c029806501ea1a6c10d81dd04f503d61968f03035a1f2430985fd086a0b62079d03d006102e605c8de081d300c40b882e501ce03c40828107161e413c0748bb31d96327a078c0311312265c17f8089209e266a074c10719722eca073c965020e2cf2065c46b1ed903063e48439070902e66ef8d990836378a058c889016235e41018d8c816308041028e3c8017002c7f08d1080cb0f24032801c81270f3c79b4025890a0e9423d401d803a2c9c011c175000d0076012801d004609c407484e10d821a940498413084e29840b6820712da02bc5aa830b01de103c0c180e716bd024e138802501d21b040784025803a008c5b88a61004a25b466a8b54803b008c13880b9003a2dbc5308b71066e08fc1208311140a26f40b880b111c90076049801d04e22d4c5b940b9812600741388c0516e5024e011801d04e2104c2138a6116e602bc5aa823f0482138450289bd01261b042b084bb065a413c1ac8f0315ea25b42d685a70306175c0ac8b5f16de1a9465d8206812709c40b888e5061e008c530833716e2024c5b780b1819602e40c5878f15e9024e138801d16e605c40118a61016209c40aa8092804709c40b88b5511ca0304079808504e2008c21380ae81e709c4011842711ca03cc25980ae81e7239406091310e261dcc1388023084e03cc20980e906ae13845b880af0d820f341f186bb0d72164c2a685cb10d103ce011841304e2030425a8427015e2d542ce8727010a3ee2073c65315e9008e138817111ca03a407380c1061a03cc360802281e709c4078cc1d01d1008e5b88cf900464272076c70f0eb2449a074c01d16e5039e012896c81972dc42488ab2818300745b9827102e20d5c13884e1004a239418780c10d82158410986bb0d72249450089e70a9a172c19c84db10d2093c3fc8af5053227fa060c0c10eb200944b6912711c90306472830f004a09c40608a0712de00bc55b8b5909b6093c6c18af509fa121c5b140c18e1e28140179057156502e615f85028047008c3ac401d84e21f04138801d16de02245af84df22f21d5c2178729016305b44b640898aca114200ec08916e200741384089862200944b680b9004a25b41388171044a2392012c16d04e1008e5af880d16e100761ad8d8b040e2c9c3659077004a0bd4044801d061240f45af828b02da25b401180ef021e26f411f8af5034e2982011c0b10182032c011831119022d82058c0e7016200c40b886cb1b162394187912719021d6455787310e8a42e481e80eb0b2611a450140e789ba0c44578824f19022bd41f2817111ca157c0a98aae81632d8c15280b11901032e060802316e90306018817111ca0c3c05ccc8116bd02265b2808911ca02e4594826f08a625c205cc17504dd02260b8826e804702e45b183e5108203044b4808906220cec1b087570fba409c26e8ecb17ae13f43ac87d30e1e377463885d5053614742f680230f32040c07f806d0c36160437340c182da0f9205cc4d50c3a02e4152831106e902e630e84d506ea02c60b888e6815b12348a9409386822bd43628337004a239c056823f04822dc44b689bd140a1a2407b82490496024c166860d0dc902b63628025015a239c4728341066e13841b187590e1e40141f080d3024a02bc1cd81fc815b12e42138d88804b23946028025207a109c056834115ea0cf46c580b113ce1bb455540b189760d0457a86050d460ba475c90710c322d7c145823f0d9d02b61f38b26804b0f9c59388e51b160f9c1a08af5066a05b45308417029a05747e785270c06186434382d10162070c3a78721004a25041fc8aae811305c4470407181120304038837b032101c61538ee9015a02241e480cb00e2115c22d8055018206fc0e781c1000e015c7d38f131e22048400b817102ea02e416980e701aa08d41188b7721ed039e7ea80a701d22f2205cc175002e073c16680e701aa3f5405380e9094a02e425b885a81d3077c79f914681cf1b2411a80c504620c1c198821b021614b42d984b70b0e216a065c13d1f4e1f2a05cc3d70b1611c2044c0ad1dd202e404440bd9e0e0e12044cf17000e05b406582a700aa022403880fd017a186422e80e901ce252c0788af881cf02c43a7874d0e421d6c073833f1fb2056c26d8b5a81cf12dc27a836d230a2572065c2a700aa03040df81cf011201c407e80cb1f4e048405e80170c32117407480ed10fe23a407388c881db05cc25e84f50ce20b4c2ef80ec81d30f6413783f301cf13746148f60819705b419140c1815a02240388ee9054e01547de85570aaa019405e84e5044102f607e812101c2118426584df07b209bc1f9841f1ec21c743a680b1052a09741258229059607941e140ad80e20a9c0ea80ad198e02d626f8006815b10bc038408980e20a9c02a84e3015a06e461a8088815b138c02a8c6506920384090408980e2022427182a700aa06e40df82cd016a02b201dc37b007502e678b8064816b00bc0b68114815b0224153805500e20d5c056868f1f4e3c440908017027e038405a823121ee43e413b914702ed02d634783571922)) (q (ReplayFast.packedGroup 6 0x9fc0a581a501f6084468a40179e2e00a41dc8557030a035400b80cf0a6a00e41df87cb1e2e06240e181cf0052069c01a82370466155c0c2805900a609fc0d282111a2a024407d4017819e00e41df87cb1e2e06240e181cf0052069c01a87fb002e01247ea84571039012678b80290772155c0c280d4802f033c01c83bf0f963c5c0c481c3039e00a40d38035046e08cc1dc8557030a0164067805701aa3c4c0908307002e08447ce403584460ee41d187cb0aae061402c8007096e007c27a817100ae03540ba8035002e006c05380491e2237640fc904d0012049412286d5088e1cfc32f878707f9006e1f5801a8093005c06a8223014e07e4826800908f61b5432f80491b2e36c40fb8e648093382c0988d4c806b0064090807518f2014a014c0cf00721f2c78b8189039e0efc1bb8035005210f4221804d01b6375c03c8048809b00a401c87cb1e2e0ddc1dc8189039e14d42ab8185009a08d4118827f034a01e406780dd1a2a083c108848f08f602bc1ee914c809b016406780390f9600d4014843d08863c5c1bb8189039e0efc0248057018501262ab8059074202a41c380770e82129c22a84cb003e13943418083080e0f2c167828f05da0f342e38347082100a60c481cf0aae06140298189039e033c29a80390f96155c0c28f1706ee03140148161006a0ee41d181c300b20efc2e28dd90092038400a8445044608c400383a1060e007c11d8f330502129c28885870a66069432f81f9015e365c23f40498f96016400c876900ee10bc7e14035819e00e43e58189039e155c0c284b70986110401a8079046a08c402b805301be05dc1838321063e1d5201ac189039e155c0c28441096e10fc261848d00a6368c01c87cb0aae14d40b085c5005209f40bb85e918be144c07c81a4805308d41598da2803f155c02c8cde8037001c1d084df10b50026018800901b20cb41bc8031001213bc21d8031001210a421380d9065a1a3418086fc801300c400480f302e200a42d883f12296006c80886b503b603240ba801f08860b9417b80b88037002406680290b6213e4018801b09e2018c2308c0501e60fc40648c07005a049c298914b03b600d42ef854702da01340248f11058605c402d80b901d61ad4103406380120324018801b09e200a460380cd0b6213e4016812707e214c48a581db006a05b402680491e2230141618171077a0f0400e86b5040e016c0758de10762378a02dc8b103f6221a026c2a908c900d617d811f057642ec126402980620024196805b0052006c01884f10012033489b816d01b20cb4346804d085e0c04016821d042e01a434d9099077a451c814829f04fe0adc7884029805200c40b6817501e605c41728b45132e114c5d740298012021c0148613019a006c01884f100c644dc196803503da085c13c877f00ba020a01ac035011b11f400e40878062006c27880090192033404340298012033400d803109e2018c06481710052021e016808680c744dc06c832d0d1a005c2198260803700c4004832d035a006c02dc06300ce030200dc03101b213d426f832d1e0616b40d68c05001203340b6817500b603cc0b8802d0d4a0b640d1821703d6174c17280af040e12cc07590370e221c2c09a801b01ce03a40788e6508f2041c1208a7c810f00c419680c1010e12742198d850069021e06c832d0d1a1114180869b0439014e1fa803f825e04c4695402581ee04bc0998d38803709cc083866c802b005c00a80c28013002408180f30062036419681f90d1a1a5400d80d5011a028404c80c1004a13c401f8c8f1fa210ec2fe84430602086480d80530a1a050c2bf81c31bb201943e580590df2422c79780871a820d2411182450e761ce43d987b722a2168427b85170b923a042018db480a70f5c21a84a70f96019201fc103003600c401284f101aa0cb404c80a101820dec06c868d0b26169c0ef800301fa129a012c32d0062036478186a31372169c7ae854b0df2019200dc01b1fa2164c001803100121ad430986a5015205b407984f1004a338c8a3812501e90096346843d18f201dc129401b804a0314196803102da3a3c01f8009015203cc0b8821b042e16c42d687c903d607b4061801b002a014c07d806507ea3704074403f813200fa012c03102da0cb40128099021d0096062803101b205b400480cb0b620b0c1bb9013003a3c5c00d8024819700c419680c106f6032c2fe89510ad601947de86f881970cb401880a901b205b400480f30d4e1a8c27880cb088a451c219876901eb03a41fa400981e60364018832d01ea074c351816d0216035427880a900120b64086810f831a00fe794803e821b03d41f880d9065a1a9c3518031021613c4079816d01aa02a400480cb088a10cc8a3876903a61b040b880790ba6043c086866d04e632046c18aec821b00c40b680f3021a03a40998dd0821f296c073815e821b34c40978d3a8197164c001803102e200dc07d843d002e094a004c0d9065a1a9c2c9800307e21a340048279042e1aac63c40098062074c33382d7228e036419686a70b26000c01886a30d82074c3468e49051a09ac1998009006205c417280e9061e032c3ab8ecb02ae09cc4bf880113350026004845f1f3e2d22085c0f501b20cb43538593000616b42d386a300620fc40468e4f09e2094c07ec4330862412c28983970a96) (ReplayFast.packedGroup 6 0x5aa008c00101ae01bc7ea8012800b3c5c062806100ca015c0028011021e04ec00a8025007a021402780e1029a19ec01a403d80c2008c08a80c500ca149c02b800500220e0403c8015004a3f5c05d803d01ba110c7af854b046208d40c880bf0b5e120c07a403d886601840328f8d0a9606fc0608052804b149c09280a50a96069c2bb401580ae001400a82b90249005602b8025002a1864062806100ca015c0028011021e149c0548085011a15cc0a5804f0ce62edc40a898a804b00940308057000a00441c080650a4e045407d8573000e04dc01e804f88f601cc242403d8af219cc41640358cda046200ec035003a020c74f40359ab201cc6af402580c201942938053018215e2008c0650a4e0e1401a80111f4a009400e80731a5a04bc69b400580c2019429380c500ae05140b48547009e0644002803d05723e9a01ec0b5027610bc2538077009e21dc01e8dd70131043e2a2811f0a4e0184094810f029a0fec1e885ce821f01842a285850f7a144c09b812d027a001c7be410b82160382084c04b1fe5034e077836080c3018409a8f17026a034c06b40618a960182070c08d010a05145d74061826a058c0698527026a04a4099812100ae018408780e11e2e40a2070c133026a3944084842f01c1043e09a813300ae0184293867902bd018629381d700c20e147d28052821301841c28fa700a502c60848105110500963b480248027004c0878f2080270e64000842f016a04ec03784a700260e14030800d027602c4037800f10c105ae05a81290216152200bc01703c501fe0b5806300fe3a720b5cea100e63ab2003cbcd000d033e067800681ef03dc00340b7816e001a0b4d155000d036606c800682cf29dc00340b18162001a070c0e1000d026604c8006803f007c003416587b6001a0b0c60f000d02b60568006817b02f4003415f8912001a0aed005000d0566364800682030404003415782fe001a0aac195000d0546112800680bf017c003414f901a001a0a6cd89000d052e5f08006829326e400341478682001a0a2c29f000d050e28f8006827b3014003413b896e001a09bc4e1000d04d621480068267109c003412d8d8a001a095c4f5000d049e2788006824313bc003411f8972001a08ec4dd09b62e7208dc0070aa212e4851846f0a25006e00384df137219bc00d41199d6601cc754411797ba001a08ac171000d044e6678bf30f99035e06b8006822338240318e0a821f00347d6410d9cbe018c730410b8a4e15f2037c10b19d601bc5f1410b803a018c5f34027a12e009a081ce13089a3aaa018c613006103ce0308c790027141c0798013073903f6230866f00c9033e3e98789019d03e625884b511ad03de36590b881eb0cc468a40f38a120dfc1eb40f193f607c405740ef861e0c3444d40eb86a63602015c30f005503a6604912681af019427980d7010635640378ea281c738142258e6c811715041ff808a81c3137c89a40df81be36fc0398dba81bf018c03f8db881af358403f8d588133451c095860e8117035c0454045808a100404c808681b302b453b40d79ef6025a068c0c11fa502667bd8098819f203444d40cb93f628c450e85651459030e1288325226e07ac0a48d75069e14bc10b40c183aa075c03240b9863a0c6c44d40b7805a02f2058c4b70acd029e117807301610276192821c81330e8c20a409787461012048c3a30721022e1d1838e810f0e8c1c6401d87660072042c4730039020e1d6801c80ff0eac00e407587520072039c3a5003901be1db801c80c70ec400e405b89b6038a02cc0d301ad00c62118030809b362c0184049868e1d4a01cc4b50a7100ae26e84b5005605a201ac52700c1002e4c4802912062c3c0058b3c80530f84003401b9f6210bc68f400b800e13843628105067e0a440aa8029003641cc0ae814d024a1864293800b040e362c017806f200a034421380af0b721c9404280b71ae5002e082833f0015006e014830f000e13843628039009226c400d9005001200d44ed9057040d012600384e10d8a0124802842907c200742398a7c8093001c27086c5003609042079005006a081a01cc105067e0554386870f1d961d647b0815709b611e41af8a74806b001c3628101064a109c21480d11e4a085a014c00709c21b1401a90050826109c06883e1015e00e41038d8b059a18346698028807312cc00384e1020a0cfc68891450c3229f40c18b98806b001c3628105067e05740a686190a4e00d4103800b801612042a94035859a182c343402980362a340bd84db14e9006e003801b047e0f84145401b861e103c85780ef040e1d5c3ac8ecb0e1e3d847a88481028e039400383db1731005e01c80cf00b2155c3e581891e2e06140e783b90052005c6d180d5003608343c8809d0422412c65f8257057644247cd81770eee0e8200dc01b006a033c01c87cb1e2e0ee40148557030a035400b8da30eaa01240b785ef03ea029a024c0170eaa00e401480cf1e2e0ee43e58557030a03546d180590df210bc713804d0032022c03a804900fe05da026c1171fad006e0678f17077200a42ab818501aa016404b83f7003500d601c87cb1e2e0ee401485350aae061406a80171b46062428981cf009a1d54880807304fa0ad401a8052809b10c4067820d0f2208446238cbf0886014a024c01f02ed00d601c8535019e))) (q (q (ReplayFast.packedGroup 6 0x3a4c09287030006094406a8f730dca44ba013c131000a3ba403240259dd23a0a010cd5f1ab200940008005008e112c01080971ef6021a012c06500ae3ba402a8d2502921ec2010c0d900ae00940108988804b008c06c800500ae039a010c0050262009426d812f020a036408a80010042019c6af80d51ab202a41ff813b1f3e03a409581371211008601280d9022a008c0108cfb1abe33f47418def1d3e03246e184091d66009c13a8e4a804f209c16c82d11002051c5d94025819a03142368d5880430ce426d80d9022a015c0008023004e009441383610eae3b2c5eb80a901aa0f1c01040278672136c18683610eae3b2c5eb80a90802122c06a8e7f1b1e37b410080211c5a3912012c005004a009c50e4025800a00940158a5913f23b2489b8b4102023342015c4db005622b4446824100a100ae3f4830f189629f2012cae9004a19ac62e8a4c804f0c9400480c315d200943048b108043032400dc01d01b2001400d8dc51d46112c2008b9880370074000804b215a03640028021004e36f46d9801b008e14f404580911b921d9c03385511e461ebc3e78058804f008400e8001009642b463180d900ce015c08a80270056106c0168e450a6a1f7c2a884591d5100b60e3809b139602ac48f402b80da00140218001091639b4043885912fa23d4022876701fe020437040278002019c02590ad003a0364071841b020601743e380590446026a010c021019a35aa010c01d083603346c7401d877a000200dc44b1b79001600280611c2d00162098021000a006c3bf8527077634f4709804110c6022c70e800301a1006e209801b00ca384c70c80c908363672002c01d004231a4635877f000a34f403a8e1280430ddc01080271c2601d400a8d3c804f00841bb8413029244f2010c377003b018c70c401b80c2007c0ae40178002019c2b88061002e019200cd09d0672321200ac3c70001004e0308137025a0572008c12f1bdd000e00180111fd603da001c1150022000c00980570705004e0088feb00060764009857100ae005400c83c70cf6004c2b88061229e35f43308476803321ec491891d0bc6246a00ac06b002615c473d83c707761e8c6b28ea702f23962001c01302ae008c00885bd00360454001838900320dc2001c01509ba000a00acbc501de00543cf8698803716f40788b47022a02e40be80f91dd9004600983c70036018400e8011016a03f40a440118026151400d837d00ae04ec2b6819102ae004433786750cf6008488085130ba605040928127001e3164845402182c204ec08a80fb027e096c28981272115004600d813b0022111433c8d248023004c2a2815702760184095849b0ba6017c0cd801d0ada06442b88443002239245e48fe91b421a02008c06100260df42b88011018a04540a18e8f10c619cc01080610262356423681b7173100860308e1f1bfe384c7028d9d1a7a150c70b81c50042031a00ec3bb0025006e009854500be066c0ab856d0ae201840568433086219ec28981ef003a412c24e8433003610bc02b843d0ba6014c0d98124803b086c04e8e8e8037033406481a0803313744264015896a12c44794011843635d484f400f85fe2c3c0828988801b02d4095400789660c3c8938c8110521d645d887d319fd00161cc80b501e602f4007800d073a061c2838f3f02bd000600880050002021408a80610276015c4c78f251df6008c06680a70436226c4fc8929004e053407b8a2300562882000c005005a0c140308005019a000464e8127026e004477d80130032001c00a8685035e069c78d807f011a37aa00ac0130046045400084990936049c0308005019a327429681370032001c00a80111df615540d386551c7e01fc6f584750cd9005634386450c0a18342d4858906620aba003c01300c200140088efb0192037c0038061000a004477d801300fe00540428b98800f00440028001026e049c03080cd193a004c003868500350066002802d1b35001e0898658800703bc7d9400180c200140088efb0026001c03f802d0192037c02b8001009601a40ea8003034e049400a811105fe2e62001c00500c200b4008804b00d2075477d8013000601fa00ac403081239f2001c011002a0014009806100223bec06480df044e0432000c00503a201840aa811f000a000401680c9019a00742c9852d07d2000c25384330032012c04a40198b6a162403d804b0031007600280111df6018410d80a70515001e0038061000a033408f801d029a3bd477b811a804f02140468a1e804b02c4466401d80221c040028efb01c1006e0468085175d0056042808d14fd004e002802d021100462178005005a012c0348011034e015c0098f1103563fe40b34013800a00b402580690022069c0d58057016a02dc08f808f0032000421b885b07a23fe408b81671f5e0262008c005005a012c03480b5085e0d2423181af1ff100160428061000a0354727801301ee04ec0a6801100fa045402b8023002a2d045a388d912c613741a3829b0e1a3b2c073815a802b0044030800500ae035409d8013029a1dbc08a8033002a3eb405080ef0046393c07b913d0036007433d8989023a093c145890317662ec40138b0e80372e644c48b3d143a29f42db8bb2802b018400a401380c2004c00acf1700c9004e008913d02150046030800501aa02d421780110036) (ReplayFast.packedGroup 5 0x2d1c81a8fc1168a039409d8514800b006c0068001020e000c0118061015e2ce409d814d027a2d145a38ee70bc6081c4fd802f14b63d4402d871b085600e2000c0230002001c0308003167a04f45a38029168a2ce4006813b085e00e404f8ee70e3627ec1038f51005e296a000c007026e000c006801b004600040308b2b165a136c014813d16622d1c7738aa3000a053c38d8f511ec2295c573803b1b3d001e00381270006003400d8023015e2ce459e8b4909660f34312870d0e4e27ec0048151168d001e001802300c2052459e400580c20572001c003003602bc00683390046045402b87f9040e003c5ea80e5000a1d5c7659129000e05945d981470015001e00d800d067202bc3fc82070006003c39380050eb21d5c7659129002e0024011800703d22f145d88137005e10bc1a440078006006c0068339015e1fe4103800f0e4e00143ac87571d9644a400b855b00fa2f540728009033e065c3e984b3061e018400880c300322ecc5d789d51762001c53e813706a6360466d82411cdd0066004802300c2006436a8148803302d432986970c79005e00d80af022a287451880cf006228ba008c00d0002018403382bf01aa02a401f8018801f03b400640038006003405a87ea800b449c0064003801e1aa401180610276004406580090daa0014001801f0255004600d80af10860032007c00f001a0c3c03081590672006c05787f9040e05440068fc906722c6c5d282c118960124546400f801a0c3c640801b015e003419c830f0ff23f241038b0f009a2ec40a98360801b045402b8887001a002400e80570036003c8bc87590e1e02bc393892c801f0184006813d00ae266a006c0570022007400d80af1332266c2f1855f125a081c006801712422fe40e6859307ba01f40078d751271003e192805700c2190c12087590126053c0518765001e380a006c0571336007409d802300c21b544cb800d01122622008c01d061e015c09d801b0046018409b814d015e26644cb85e31dce24b4103802f058e24e41b0856917d61cf43ac85eb00fa164c1ee8bf503d233140cb801112420904739401d80ae008c4b2401b86ee000200bc2cd002d005608a88f8802301840a680ea800b00041e3801500c203340008067003639d47578d930042001400e8e8300863a7c27d853d01221d9c79187cf016632dc008402180c2006c0388e8280370184064801b004201c4745402180c20004064801b002a0ef4030841b00e239fa00ac0610192370c00a801b00c203240388db6800700840328131000a0094098800500ca149c08a80570002009c6928e7f01b600dc020808b02920ddc221812301f6)) (q (ReplayFast.packedGroup 3 0x12c45788a4b0eae1d641038ecb019e00bc18988b0800b000c000811500460b9448a80b511b6003419c8061029210bc36a872900121d5c0694003801a000408a802311b60ce400182070026245400280b5138644e2002c1150002008c46d8003040e0c2c002800c8007000408a802311b6003402689130622000c002cc811205000e00d8001022a008c46d804d1226003405781390052000c48a842b09ba2bc42f880148007000408a802311b60134489800d016a00a46ca89148003003409c801b0046000c000810709ae00140578b39169212cc1e6868b068e45bc8a2871b0e42081c387872f0fca1c9c21589fb0012) (ReplayFast.packedGroup 0 0x1001a006c011811500c2236c057800312220b94002813d1226))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28501 : (runProg 6 (evenMask 217) (s28501,get4 s28501 0) p28501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h28 h44 h56 h64 h72 h76 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s28501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4231,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1107,(R Z5465 u103 103),Z1107,Z1107⟩,⟨Z1984,Z6046,Z1984,Z1984⟩,⟨(R u106 Z2982 106),(R (R Z7332 u28 28) u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z265,(R Z5065 u103 103),Z265,Z265⟩,⟨Z1351,Z5575,Z1351,Z1351⟩,⟨(R u45 Z2297 45),Z6382,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3101 u108 108),(R Z7706 u28 28),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u12 Z515 12),Z5178,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1496 93),Z5678,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),Z6656,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨Z894,(R Z5289 u103 103),Z894,Z894⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z5795 u103 103),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u49 Z2682 49),Z6957,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4455 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),Z5497,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z6114,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3009,(R (R Z7501 u28 28) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u72 Z289 72),Z5101,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u83 Z1388 83),Z5597,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u109 Z2324 109),(R Z6474 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,Z7783,Z3206,Z3206⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5204 u56 56) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z5706,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z6712 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3465⟩,⟨⟨(R Z932 u81 81),Z5317,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1817 u97 97) u103 103),(R Z5829 u103 103),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R Z2756 u56 56),Z7086,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4565,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1206,Z5518,Z1206,Z1206⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6178,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3032,Z7536,Z3032,Z3032⟩⟩,⟨⟨Z343,Z5124,Z343,Z343⟩,⟨Z1443,Z5624,Z1443,Z1443⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6514 u28 28),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3293⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5237,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z5742,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2587 49),Z6798,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3550⟩,⟨⟨(R u83 (R Z988 u81 81) 83),(R Z5382 u103 103),(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨Z1854,(R (R Z5869 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2802,Z7150,Z2802,Z2802⟩,Z3843⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4647 u103 103),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1316,(R (R Z5547 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2236 u108 108),Z6262,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3054,(R (R Z7637 u28 28) u88 88),Z3054,Z3054⟩⟩,⟨⟨(R u65 Z447 65),Z5151,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1475 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),Z6588,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3319⟩,⟨⟨(R u80 Z755 80),(R Z5260 u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5776,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2651 u56 56),(R Z6873 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3619⟩,⟨⟨Z1035,(R (R Z5427 u56 56) u120 120),Z1035,Z1035⟩,⟨(R Z1947 u34 34),Z5996,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨(R u113 Z2928 113),(R Z7240 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4265,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1117,Z5472,Z1117,Z1117⟩,⟨Z1996,(R Z6058 u28 28),Z1996,Z1996⟩,⟨(R u106 Z2986 106),(R Z7345 u28 28),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z270 u8 8),Z5074,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1356,Z5580,Z1356,Z1356⟩,⟨(R u45 Z2312 45),Z6390,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7721 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z522 12),Z5182,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1500,(R Z5685 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z6672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3433⟩,⟨⟨Z908,(R (R Z5299 u56 56) u120 120),Z908,Z908⟩,⟨Z1770,Z5810,Z1770,Z1770⟩,⟨(R u113 Z2714 113),(R Z6987 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4491,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,Z5501,Z1164,Z1164⟩,⟨(R u72 Z2074 72),Z6134,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z3016,(R Z7510 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z300,Z5106,Z300,Z300⟩,⟨(R u83 Z1395 83),Z5607,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2329,(R Z6482 u88 88),Z2329,Z2329⟩,⟨Z3211,(R Z7793 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z563 u76 76),Z5216,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1533 93),Z5716,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6752 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3491⟩,⟨⟨(R u83 Z968 83),(R (R Z5323 u56 56) u120 120),(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1825,(R (R Z5853 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2770,Z7091,Z2770,Z2770⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4587,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,Z5523,Z1254,Z1254⟩,⟨(R u44 Z2197 44),Z6200,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3037,Z7542,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5128,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1450,(R Z5630 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2365 109),(R Z6524 u28 28),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3300⟩,⟨⟨(R Z695 u16 16),(R (R Z5243 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5749 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R Z6830 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3572⟩,⟨⟨Z1005,Z5389,Z1005,Z1005⟩,⟨(R Z1869 u108 108),Z5954,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2810 u56 56),(R Z7169 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z3855⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4691,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1333 u28 28),Z5554,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2240 u108 108),(R Z6290 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3079,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z470 12),Z5156,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1484 93),Z5657,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R Z6600 u64 64),Z2435,Z2435⟩,Z3333⟩,⟨⟨(R u80 Z807 80),Z5271,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),Z5780,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2662,Z6887,Z2662,Z2662⟩,Z3645⟩,⟨⟨Z1065,Z5434,Z1065,Z1065⟩,⟨(R u98 Z1956 98),Z6008,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2942,(R Z7246 u28 28),Z2942,Z2942⟩,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4367,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z5480,Z1138,Z1138⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨Z2990,(R (R Z7352 u28 28) u64 64),Z2990,Z2990⟩⟩,⟨⟨Z281,Z5087,Z281,Z281⟩,⟨Z1360,Z5584,Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R (R Z6450 u28 28) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7726 u28 28) u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z538,(R (R Z5187 u56 56) u120 120),Z538,Z538⟩,⟨(R u29 Z1504 29),Z5696,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2515 113),Z6682,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3454⟩,⟨⟨Z923,(R (R Z5303 u56 56) u120 120),Z923,Z923⟩,⟨Z1789,Z5814,Z1789,Z1789⟩,⟨Z2731,Z7011,Z2731,Z2731⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1186 83),(R (R Z5505 u56 56) u120 120),(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6150,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3020,(R Z7516 u28 28),Z3020,Z3020⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5111 u56 56) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1402,Z5612,Z1402,Z1402⟩,⟨(R u45 Z2337 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,Z7810,Z3242,Z3242⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5225,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1552,Z5722,Z1552,Z1552⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6760,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3528⟩,⟨⟨(R u83 Z972 83),(R (R Z5336 u56 56) u120 120),(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R u44 Z1835 44),(R (R Z5858 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2780,(R (R Z7107 u28 28) u88 88),Z2780,Z2780⟩,Z3800⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R (R Z4607 u56 56) u120 120),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u93 Z1281 93),(R (R Z5528 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,Z6218,Z2209,Z2209⟩,⟨Z3043,Z7553,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5134 u56 56) u120 120),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1460 u76 76),Z5640,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2386 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3309⟩,⟨⟨(R u80 Z712 80),Z5252,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1591 93),(R (R Z5757 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R Z6835 u28 28),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3589⟩,⟨⟨(R u83 Z1018 83),(R Z5395 u103 103),(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R u109 Z1905 109),Z5966,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7184,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4715 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,Z5558,Z1342,Z1342⟩,⟨(R u44 Z2250 44),(R Z6358 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3085,(R Z7662 u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z495 106),Z5163,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1488 93),Z5666,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2471 80),Z6612,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3351⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5276,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5784 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2674,(R Z6921 u28 28),Z2674,Z2674⟩,Z3672⟩,⟨⟨(R u93 Z1082 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1963 98),Z6016,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2959,Z7285,Z2959,Z2959⟩,(R Z4159 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4407 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1143 u88 88),(R Z5487 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z6090,Z2035,Z2035⟩,⟨Z2999,(R Z7387 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z285 72),(R Z5094 u103 103),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1383 u28 28),Z5588,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2320 109),(R Z6462 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),(R (R Z7732 u28 28) u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z555,Z5192,Z555,Z555⟩,⟨(R u29 Z1508 29),(R (R Z5702 u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨Z928,(R (R Z5308 u56 56) u120 120),Z928,Z928⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z5824 u56 56) u103 103) u120 120),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2751,(R Z7042 u28 28),Z2751,Z2751⟩,Z3762⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4543,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u83 Z1193 83),Z5512,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u109 Z2128 109),Z6162,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3028,Z7531,Z3028,Z3028⟩⟩,⟨⟨(R u72 Z331 72),(R Z5119 u103 103),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u83 Z1406 83),(R Z5617 u103 103),(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u109 Z2357 109),(R Z6502 u28 28),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3260,Z7846,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5231 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2576 49),Z6771,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3545⟩,⟨⟨(R u83 (R Z983 u81 81) 83),(R Z5374 u103 103),(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨(R u98 Z1845 98),(R (R Z5863 u56 56) u120 120),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2784 u120 120),Z7137,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),(R Z4625 u103 103),(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u93 Z1293 93),Z5536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2232,(R Z6250 u28 28),Z2232,Z2232⟩,⟨Z3048,(R Z7560 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z408 1),Z5142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1465 u76 76),Z5645,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2396 45),Z6580,(R u45 Z2396 45),(R u45 Z2396 45)⟩,(R Z3315 u120 120)⟩,⟨⟨(R Z746 u16 16),Z5256,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1595 93),(R Z5766 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,(R Z6855 u64 64),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u83 Z1025 83),Z5410,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1924,(R Z5984 u88 88),Z1924,Z1924⟩,⟨(R u49 Z2895 49),(R (R Z7227 u28 28) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4731,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R Z5564 u103 103),Z1347,Z1347⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6370,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3093,(R Z7680 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5168 u56 56) u103 103) u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1492 93),Z5671,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z6624,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5283,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 Z1751 98),(R Z5791 u103 103),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2678,Z6950,Z2678,Z2678⟩,Z3684⟩,⟨⟨Z1095,Z5458,Z1095,Z1095⟩,⟨(R u98 Z1969 98),(R Z6028 u64 64),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u106 Z2975 106),Z7312,(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z4187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4239 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1108,Z5467,Z1108,Z1108⟩,⟨Z1987,Z6048,Z1987,Z1987⟩,⟨Z2983,(R Z7335 u88 88),Z2983,Z2983⟩⟩,⟨⟨Z266,Z5067,Z266,Z266⟩,⟨Z1353,Z5576,Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z6384,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3102 u108 108),(R (R Z7711 u28 28) u64 64),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5179 u56 56) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1497 93),Z5679,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),Z6658,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3385⟩,⟨⟨Z904,(R Z5290 u103 103),Z904,Z904⟩,⟨(R u98 Z1757 98),(R (R Z5803 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u49 Z2693 49),(R Z6973 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4463,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1148,Z5498,Z1148,Z1148⟩,⟨Z2067,Z6116,Z2067,Z2067⟩,⟨Z3011,(R Z7503 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z290,Z5102,Z290,Z290⟩,⟨Z1389,Z5599,Z1389,Z1389⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,(R Z7786 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z560 u76 76),Z5206,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1530 93),Z5711,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2549 113),(R Z6720 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3467⟩,⟨⟨(R Z933 u81 81),(R Z5319 u103 103),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1818,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1818,Z1818⟩,⟨(R Z2757 u56 56),Z7087,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4567,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1212,Z5519,Z1212,Z1212⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6186 u88 88),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3033,Z7537,Z3033,Z3033⟩⟩,⟨⟨(R Z352 u103 103),Z5125,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1444,(R Z5627 u103 103),Z1444,Z1444⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6516 u28 28),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3294⟩,⟨⟨Z671,Z5238,Z671,Z671⟩,⟨(R u29 Z1567 29),(R (R Z5743 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),(R Z6805 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3560⟩,⟨⟨Z989,Z5384,Z989,Z989⟩,⟨(R u98 Z1856 98),(R (R Z5870 u56 56) u120 120),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2804,(R Z7151 u64 64),Z2804,Z2804⟩,Z3845⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4679 u56 56) u120 120),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1327,Z5548,Z1327,Z1327⟩,⟨(R Z2237 u108 108),Z6270,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3055 44),(R (R Z7638 u28 28) u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z455,Z5152,Z455,Z455⟩,⟨(R u29 Z1476 29),Z5651,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2420 109),Z6592,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨(R u80 Z756 80),Z5262,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5777,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2652,Z6876,Z2652,Z2652⟩,Z3620⟩,⟨⟨(R Z1041 u88 88),Z5429,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨(R u113 Z2933 113),(R Z7242 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4313,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,(R Z5473 u103 103),Z1120,Z1120⟩,⟨Z1998,(R Z6060 u28 28),Z1998,Z1998⟩,⟨Z2987,(R Z7347 u28 28),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z275 72),(R Z5080 u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1357,(R (R Z5581 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2313 109),Z6394,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7722 u28 28) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z524,(R (R Z5183 u56 56) u120 120),Z524,Z524⟩,⟨(R u29 Z1501 29),(R Z5686 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z6674,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3434⟩,⟨⟨Z920,Z5300,Z920,Z920⟩,⟨Z1786,(R (R Z5811 u56 56) u120 120),Z1786,Z1786⟩,⟨(R u113 Z2719 113),(R (R Z6991 u28 28) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4499 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1169 u19 19),Z5502,(R Z1169 u19 19),(R Z1169 u19 19)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z3017,(R (R Z7511 u64 64) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z320,(R Z5107 u103 103),Z320,Z320⟩,⟨Z1396,Z5608,Z1396,Z1396⟩,⟨(R u45 Z2331 45),(R Z6484 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3232 u64 64),(R Z7796 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z564,Z5217,Z564,Z564⟩,⟨(R u93 Z1534 93),(R Z5717 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2553 113),(R Z6753 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3495⟩,⟨⟨(R u83 Z969 83),Z5330,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨(R u44 Z1826 44),Z5854,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2777,Z7092,Z2777,Z2777⟩,Z3795⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),(R Z4589 u103 103),(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u29 Z1255 29),(R Z5524 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2198 44),Z6202,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3038,Z7543,Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5130 u103 103),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1452,(R Z5631 u103 103),Z1452,Z1452⟩,⟨Z2382,(R Z6526 u28 28),Z2382,Z2382⟩,Z3302⟩,⟨⟨(R u80 Z708 80),Z5248,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1581 93),Z5750,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R Z6831 u28 28),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3574⟩,⟨⟨Z1008,(R Z5391 u103 103),Z1008,Z1008⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨Z2828,(R Z7176 u88 88),Z2828,Z2828⟩,Z3861⟩⟩,⟨⟨⟨Z194,(R (R Z4693 u56 56) u120 120),Z194,Z194⟩,⟨Z1335,(R (R Z5555 u56 56) u120 120),Z1335,Z1335⟩,⟨Z2241,(R Z6292 u64 64),Z2241,Z2241⟩,⟨Z3080,(R Z7655 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u12 Z471 12),(R Z5157 u103 103),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2440 44),Z6606,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3335⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5272,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5781,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2664,(R Z6900 u64 64),Z2664,Z2664⟩,Z3647⟩,⟨⟨(R u93 Z1070 93),Z5438,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1957 98),Z6010,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2946,(R (R Z7247 u28 28) u64 64),Z2946,Z2946⟩,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4369,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R Z5482 u103 103),Z1139,Z1139⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u106 Z2991 106),(R Z7369 u64 64),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z282,Z5088,Z282,Z282⟩,⟨Z1376,Z5585,Z1376,Z1376⟩,⟨(R u109 Z2317 109),(R (R Z6452 u28 28) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7729 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z550,(R (R Z5188 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1505 29),(R (R Z5698 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6684,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3455⟩,⟨⟨Z924,Z5304,Z924,Z924⟩,⟨Z1799,Z5815,Z1799,Z1799⟩,⟨Z2734,(R Z7015 u64 64),Z2734,Z2734⟩,Z3758⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4521 u103 103),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u83 Z1187 83),Z5507,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6154,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3021,(R Z7517 u28 28),Z3021,Z3021⟩⟩,⟨⟨(R Z325 u8 8),Z5113,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u83 Z1403 83),(R (R Z5613 u56 56) u120 120),(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u45 Z2338 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3245,(R Z7814 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5226,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1553,Z5723,Z1553,Z1553⟩,⟨(R u113 Z2557 113),(R Z6767 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩,⟨⟨(R u83 Z979 83),(R (R Z5348 u56 56) u120 120),(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R u44 Z1836 44),(R (R Z5859 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2781 u120 120),(R (R Z7117 u64 64) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4611,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),Z5530,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2215,(R Z6232 u64 64),Z2215,Z2215⟩,⟨Z3044,Z7555,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5137,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1462 u76 76),Z5642,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2393 45),Z6570,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R Z3311 u120 120)⟩,⟨⟨Z722,Z5253,Z722,Z722⟩,⟨(R u93 Z1592 93),(R Z5762 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3591⟩,⟨⟨(R u83 Z1019 83),Z5403,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u109 Z1906 109),Z5974,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7203 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4719 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1344,(R Z5560 u103 103),Z1344,Z1344⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6360 u28 28),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3087,(R Z7664 u88 88),Z3087,Z3087⟩⟩,⟨⟨Z502,Z5164,Z502,Z502⟩,⟨(R u93 Z1489 93),Z5667,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2481 80),Z6614,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3352⟩,⟨⟨(R u80 Z819 80),Z5280,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5785 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2675 u120 120),Z6927,(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3675⟩,⟨⟨(R u93 Z1083 93),Z5451,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1966,Z6018,Z1966,Z1966⟩,⟨(R Z2967 u42 42),(R Z7286 u64 64),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨Z35,Z4419,Z35,Z35⟩,⟨(R Z1144 u88 88),Z5494,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,Z6094,Z2041,Z2041⟩,⟨Z3004,Z7390,Z3004,Z3004⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z5098 u56 56) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1384 u19 19) u28 28),Z5593,(R (R Z1384 u19 19) u28 28),(R (R Z1384 u19 19) u28 28)⟩,⟨(R u109 Z2321 109),(R Z6464 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,Z7770,Z3195,Z3195⟩⟩,⟨⟨Z556,Z5193,Z556,Z556⟩,⟨(R u29 Z1509 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2526 49),Z6696,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3462⟩,⟨⟨Z929,(R (R Z5309 u56 56) u120 120),Z929,Z929⟩,⟨(R (R Z1813 u97 97) u103 103),(R Z5825 u103 103),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2752,Z7054,Z2752,Z2752⟩,Z3763⟩⟩,⟨⟨⟨Z88,Z4547,Z88,Z88⟩,⟨(R Z1198 u88 88),Z5515,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6164,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3029,Z7533,Z3029,Z3029⟩⟩,⟨⟨(R u72 Z332 72),Z5121,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1409,Z5620,Z1409,Z1409⟩,⟨(R u109 Z2358 109),(R Z6504 u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3261⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5232,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R Z5731 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2577 49),Z6775,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3546⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5376,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R u98 Z1847 98),(R (R Z5864 u56 56) u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2786 u120 120),Z7139,(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4627 u103 103),Z141,Z141⟩,⟨(R u93 Z1299 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2233,(R Z6252 u28 28),Z2233,Z2233⟩,⟨Z3050,Z7562,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5144 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1468 29),Z5646,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2397 45),Z6582,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z747 u16 16),Z5257,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R Z5767 u103 103),Z1606,Z1606⟩,⟨Z2648,Z6857,Z2648,Z2648⟩,Z3616⟩,⟨⟨Z1029,(R (R Z5413 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1934,(R Z5986 u28 28),Z1934,Z1934⟩,⟨(R u49 Z2901 49),(R Z7233 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3879⟩⟩,⟨⟨⟨Z244,Z5057,Z244,Z244⟩,⟨Z1348,(R Z5565 u103 103),Z1348,Z1348⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6372,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3096,(R (R Z7681 u64 64) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R Z506 u76 76),(R Z5169 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5672 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),(R Z6626 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3372⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5284,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R Z2679 u120 120),Z6951,(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3689⟩,⟨⟨Z1098,(R (R Z5460 u56 56) u120 120),Z1098,Z1098⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨Z2976,Z7314,Z2976,Z2976⟩,Z4213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4243,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1111,(R (R Z5469 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1990,(R Z6054 u88 88),Z1990,Z1990⟩,⟨(R u106 Z2984 106),(R (R Z7342 u64 64) u88 88),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z267,Z5068,Z267,Z267⟩,⟨Z1354,(R (R Z5577 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u45 Z2300 45),Z6386,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3103 u108 108),(R Z7718 u28 28),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u12 Z518 12),Z5180,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),(R Z5682 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z6662,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3386⟩,⟨⟨Z906,(R Z5291 u103 103),Z906,Z906⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z5807 u56 56) u120 120),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2708 113),(R Z6974 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1151,(R (R Z5499 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u72 Z2069 72),(R Z6122 u88 88),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z3012,(R Z7504 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z292,Z5103,Z292,Z292⟩,⟨(R u83 Z1391 83),Z5602,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u109 Z2326 109),(R Z6478 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z7789,Z3208,Z3208⟩⟩,⟨⟨(R Z561 u76 76),Z5212,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z5712,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6746,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3488⟩,⟨⟨(R Z934 u81 81),Z5321,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u44 Z1823 44),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2768,Z7089,Z2768,Z2768⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4575 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5520,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z6192 u28 28),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3034,(R Z7538 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z5126,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1446,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1446,Z1446⟩,⟨(R u109 Z2363 109),(R Z6518 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3296⟩,⟨⟨(R Z692 u16 16),(R Z5239 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z5747 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2602 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3564⟩,⟨⟨Z1001,Z5385,Z1001,Z1001⟩,⟨(R u98 Z1857 98),(R (R Z5871 u56 56) u120 120),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2805,(R Z7162 u64 64),Z2805,Z2805⟩,Z3850⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4683,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1328 u28 28),Z5550,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2238 u108 108),Z6274,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3060 44),(R (R Z7639 u28 28) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z459,(R (R Z5153 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1477 29),Z5652,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2421 109),Z6596,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3321⟩,⟨⟨Z776,(R (R Z5264 u56 56) u120 120),Z776,Z776⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5778,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2653 u56 56),(R Z6877 u64 64),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3642⟩,⟨⟨Z1042,Z5430,Z1042,Z1042⟩,⟨(R Z1949 u34 34),Z6000,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u113 Z2934 113),(R Z7243 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4347,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,(R (R Z5477 u56 56) u120 120),Z1127,Z1127⟩,⟨Z1999,Z6066,Z1999,Z1999⟩,⟨(R u106 Z2988 106),(R Z7348 u28 28),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z276 72),Z5082,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1358,(R (R Z5582 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z6398 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7724 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z525,Z5184,Z525,Z525⟩,⟨(R u29 Z1502 29),Z5693,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6676,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3451⟩,⟨⟨Z921,Z5301,Z921,Z921⟩,⟨Z1787,(R (R Z5812 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2720 113),Z7004,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4507,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1170 u19 19),(R (R Z5503 u56 56) u120 120),(R Z1170 u19 19),(R Z1170 u19 19)⟩,⟨(R Z2107 u42 42),Z6138,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,(R Z7513 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z321 u8 8),Z5109,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u83 Z1400 83),(R Z5609 u103 103),(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u45 Z2332 45),(R Z6486 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3234 u64 64),Z7804,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5218 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5719,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6755,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3512⟩,⟨⟨(R u83 Z970 83),Z5331,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R u44 Z1827 44),Z5856,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2778,Z7093,Z2778,Z2778⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4599,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1261 29),Z5526,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2199 44),Z6210,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3041,Z7544,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z5132,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1454,Z5638,Z1454,Z1454⟩,⟨(R u45 Z2384 45),(R Z6528 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3303⟩,⟨⟨(R u80 Z709 80),Z5249,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1583 93),Z5751,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R Z6833 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3575⟩,⟨⟨(R (R Z1010 u19 19) u28 28),(R Z5392 u103 103),(R (R Z1010 u19 19) u28 28),(R (R Z1010 u19 19) u28 28)⟩,⟨(R u45 Z1873 45),Z5960,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2831,(R Z7177 u28 28),Z2831,Z2831⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4695 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1336,Z5556,Z1336,Z1336⟩,⟨(R u44 Z2247 44),(R Z6354 u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3082,(R (R Z7659 u64 64) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z491,(R (R Z5161 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1486 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6608,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3337⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5273 u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1651 80),Z5782,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2668,(R Z6905 u88 88),Z2668,Z2668⟩,Z3649⟩,⟨⟨(R u93 Z1076 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,Z6012,Z1960,Z1960⟩,⟨Z2947,(R Z7264 u64 64),Z2947,Z2947⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4381,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1140,Z1140⟩,⟨Z2031,Z6084,Z2031,Z2031⟩,⟨(R u106 Z2992 106),Z7373,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z283,Z5092,Z283,Z283⟩,⟨(R (R Z1381 u19 19) u28 28),Z5586,(R (R Z1381 u19 19) u28 28),(R (R Z1381 u19 19) u28 28)⟩,⟨(R u109 Z2318 109),(R Z6458 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z7730 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z551,(R (R Z5189 u56 56) u120 120),Z551,Z551⟩,⟨(R u29 Z1506 29),Z5699,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2522,(R Z6686 u64 64),Z2522,Z2522⟩,Z3456⟩,⟨⟨Z926,Z5306,Z926,Z926⟩,⟨Z1800,Z5816,Z1800,Z1800⟩,⟨Z2742,Z7029,Z2742,Z2742⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4531,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u83 Z1191 83),Z5508,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u109 Z2121 109),Z6156,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3023,(R Z7518 u28 28),Z3023,Z3023⟩⟩,⟨⟨(R u72 Z328 72),Z5114,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u83 Z1404 83),Z5614,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u45 Z2339 45),(R Z6498 u28 28),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3258,Z7835,Z3258,Z3258⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5229,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5724,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 (R u98 Z2558 98) 113),(R Z6768 u28 28),(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3536⟩,⟨⟨(R u83 Z980 83),Z5358,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨Z1837,Z5860,Z1837,Z1837⟩,⟨(R Z2782 u120 120),(R Z7122 u28 28),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4615,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u93 Z1287 93),Z5531,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,Z6238,Z2229,Z2229⟩,⟨Z3046,(R Z7556 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5138,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R Z1463 u76 76),(R (R Z5643 u56 56) u120 120),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2394 45),Z6572,(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R Z3312 u120 120)⟩,⟨⟨Z724,(R (R Z5254 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u83 Z2616 83) 113),Z6848,(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3613⟩,⟨⟨(R u83 Z1023 83),(R (R Z5404 u56 56) u120 120),(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u109 Z1917 109),Z5976,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7206,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4723,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1345,Z1345⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6366,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3089,(R (R Z7666 u64 64) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u106 Z503 106),(R Z5166 u103 103),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1490 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2482 u108 108),Z6620,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5281 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5786,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2676 u120 120),(R Z6947 u88 88),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3680⟩,⟨⟨(R u93 Z1088 93),Z5453,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u98 Z1967 98),Z6022,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2970 u42 42),(R Z7309 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩,(R (R Z4175 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4435,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R (R Z5495 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2052 u8 8),Z6096,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3005,(R Z7394 u64 64),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z287 72),Z5099,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R (R Z1385 u19 19) u28 28),(R (R Z5594 u56 56) u120 120),(R (R Z1385 u19 19) u28 28),(R (R Z1385 u19 19) u28 28)⟩,⟨(R u109 Z2322 109),(R Z6470 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,Z7772,Z3198,Z3198⟩⟩,⟨⟨Z557,Z5199,Z557,Z557⟩,⟨(R u29 Z1510 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2527 49),(R Z6700 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3463⟩,⟨⟨(R Z930 u81 81),Z5310,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z5827 u103 103),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2754,(R Z7067 u64 64),Z2754,Z2754⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4551,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1202,Z5516,Z1202,Z1202⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6168 u64 64),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3030,Z7534,Z3030,Z3030⟩⟩,⟨⟨(R u72 Z334 72),Z5122,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1440,(R (R Z5621 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R Z6510 u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5233,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),(R (R Z5739 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2578 49),(R Z6778 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3547⟩,⟨⟨(R u83 (R Z985 u81 81) 83),(R (R Z5378 u56 56) u120 120),(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨(R u98 Z1848 98),(R (R Z5865 u56 56) u120 120),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2787,(R Z7144 u64 64),Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1304 u81 81),Z5541,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2234,Z6258,Z2234,Z2234⟩,⟨Z3051,(R (R Z7634 u28 28) u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z440 65),Z5147,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1469 29),(R (R Z5647 u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z6584,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3317⟩,⟨⟨(R Z748 u16 16),Z5258,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5774,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2649 u56 56),Z6859,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3617⟩,⟨⟨Z1030,Z5419,Z1030,Z1030⟩,⟨Z1940,(R Z5988 u28 28),Z1940,Z1940⟩,⟨(R u49 Z2907 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3880⟩⟩,⟨⟨⟨Z247,Z5059,Z247,Z247⟩,⟨Z1349,(R (R Z5573 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6378,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3099 u108 108),(R Z7697 u28 28),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z512,(R Z5170 u103 103),Z512,Z512⟩,⟨(R u93 Z1494 93),Z5675,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2493 49),(R Z6628 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3373⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R Z5793 u103 103),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R Z2680 u120 120),Z6953,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3690⟩,⟨⟨Z1101,Z5463,Z1101,Z1101⟩,⟨Z1980,Z6034,Z1980,Z1980⟩,⟨(R u106 Z2978 106),Z7316,(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4251,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,Z5471,Z1114,Z1114⟩,⟨Z1993,(R Z6056 u88 88),Z1993,Z1993⟩,⟨Z2985,(R Z7344 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z5069 u56 56) u120 120),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1355,Z5578,Z1355,Z1355⟩,⟨(R u45 Z2305 45),Z6388,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3104 u108 108),(R Z7720 u28 28),(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨(R u12 Z519 12),Z5181,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),(R (R (R Z5683 u56 56) u103 103) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z6666,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3427⟩,⟨⟨Z907,Z5298,Z907,Z907⟩,⟨Z1765,Z5808,Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R Z6986 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4479,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,Z5500,Z1158,Z1158⟩,⟨(R u72 Z2071 72),(R Z6126 u28 28),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z3015,(R Z7506 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z298,Z5105,Z298,Z298⟩,⟨(R u83 Z1394 83),(R (R Z5604 u56 56) u120 120),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u109 Z2328 109),(R Z6480 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z7790 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z5214 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6747 u64 64),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3489⟩,⟨⟨(R u83 Z967 83),Z5322,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1824,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1824,Z1824⟩,⟨Z2769,Z7090,Z2769,Z2769⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4583,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5522,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2189,Z6198,Z2189,Z2189⟩,⟨Z3035,Z7540,Z3035,Z3035⟩⟩,⟨⟨(R u72 Z383 72),Z5127,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1448,(R Z5629 u103 103),Z1448,Z1448⟩,⟨(R u109 Z2364 109),(R Z6522 u28 28),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3297⟩,⟨⟨(R Z694 u16 16),Z5242,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2603 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨Z1002,(R (R Z5386 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u98 Z1860 98),Z5872,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2807,Z7165,Z2807,Z2807⟩,Z3854⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4687,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1330 u28 28),(R Z5551 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2239 u108 108),Z6278,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u44 Z3066 44),(R (R Z7641 u28 28) u88 88),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u12 Z460 12),Z5155,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1483 29),Z5654,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2424 109),(R Z6598 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5265,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5779 u56 56) u120 120),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2654 u56 56),(R Z6883 u64 64),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3644⟩,⟨⟨(R u29 Z1044 29),Z5433,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u34 34),Z6006,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 Z2939 113),(R Z7244 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4353 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,Z5479,Z1128,Z1128⟩,⟨Z2001,Z6070,Z2001,Z2001⟩,⟨(R u106 Z2989 106),(R Z7351 u28 28),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z277 72),Z5083,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1359,(R (R Z5583 u56 56) u120 120),Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R Z6400 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7725 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z531,Z5186,Z531,Z531⟩,⟨(R u29 Z1503 29),(R (R Z5694 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),Z6678,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3452⟩,⟨⟨Z922,Z5302,Z922,Z922⟩,⟨Z1788,(R (R Z5813 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2726 113),(R Z7008 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4511,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1172,(R (R Z5504 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6146,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3019,(R Z7514 u28 28),Z3019,Z3019⟩⟩,⟨⟨(R Z322 u8 8),Z5110,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u83 Z1401 83),Z5611,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u45 Z2333 45),(R Z6488 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3235 u64 64),(R Z7807 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z5222,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1536 93),(R (R Z5721 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2555 113),Z6756,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3524⟩,⟨⟨(R u83 Z971 83),Z5335,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1828,(R (R Z5857 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2779,(R Z7094 u64 64),Z2779,Z2779⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4605 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1278,Z5527,Z1278,Z1278⟩,⟨Z2203,Z6214,Z2203,Z2203⟩,⟨Z3042,(R Z7545 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u72 Z392 72),Z5133,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1457,(R (R Z5639 u56 56) u120 120),Z1457,Z1457⟩,⟨(R u45 Z2385 45),(R (R Z6530 u28 28) u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3306⟩,⟨⟨(R u80 Z711 80),(R Z5250 u103 103),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1590 93),Z5752,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R Z6834 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3578⟩,⟨⟨(R u83 Z1017 83),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1894,Z5962,Z1894,Z1894⟩,⟨(R (R Z2834 u103 103) u120 120),Z7180,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4711 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6356 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3083,(R Z7661 u88 88),Z3083,Z3083⟩⟩,⟨⟨(R u106 Z492 106),Z5162,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1487 93),(R Z5664 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u80 Z2470 80),Z6610,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3339⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5275,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1654 u88 88),(R (R Z5783 u56 56) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2670,Z6918,Z2670,Z2670⟩,Z3668⟩,⟨⟨(R u93 Z1077 93),Z5448,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1962 98),Z6014,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2953,(R Z7271 u64 64),Z2953,Z2953⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4399,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1142 u88 88),(R Z5485 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,Z6086,Z2032,Z2032⟩,⟨Z2994,(R Z7376 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z284 72),Z5093,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R (R Z1382 u19 19) u28 28),Z5587,(R (R Z1382 u19 19) u28 28),(R (R Z1382 u19 19) u28 28)⟩,⟨(R u109 Z2319 109),(R Z6460 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R (R Z7731 u28 28) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z554,Z5191,Z554,Z554⟩,⟨(R u29 Z1507 29),Z5701,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z6690,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨Z927,(R (R Z5307 u56 56) u120 120),Z927,Z927⟩,⟨Z1801,(R Z5823 u103 103),Z1801,Z1801⟩,⟨Z2743,Z7039,Z2743,Z2743⟩,Z3761⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4539 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u83 Z1192 83),Z5509,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u109 Z2122 109),Z6158,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3026,(R (R Z7521 u28 28) u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u72 Z329 72),Z5118,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1405,Z5615,Z1405,Z1405⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6500 u28 28),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3259,Z7844,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5230,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R Z5726 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2575,Z6770,Z2575,Z2575⟩,Z3542⟩,⟨⟨(R u83 Z981 83),(R (R Z5359 u56 56) u120 120),(R u83 Z981 83),(R u83 Z981 83)⟩,⟨(R u44 Z1838 44),Z5861,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2783 u120 120),(R (R Z7127 u28 28) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4619,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),Z5533,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6246 u88 88),Z2230,Z2230⟩,⟨Z3047,Z7559,Z3047,Z3047⟩⟩,⟨⟨Z406,Z5139,Z406,Z406⟩,⟨(R Z1464 u76 76),Z5644,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2395 45),Z6578,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R Z3314 u120 120)⟩,⟨⟨(R Z745 u16 16),Z5255,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1594 93),(R Z5765 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 (R u83 Z2617 83) 113),Z6850,(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3614⟩,⟨⟨(R u83 Z1024 83),(R (R Z5408 u56 56) u120 120),(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z5982 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R Z2839 u103 103),Z7207,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4727,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,(R Z5563 u103 103),Z1346,Z1346⟩,⟨(R u44 Z2259 44),Z6368,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3091,(R (R Z7677 u64 64) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u106 Z504 106),(R Z5167 u103 103),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1491 93),Z5669,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z6622,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3357⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5282,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5787,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R Z2677 u120 120),(R Z6948 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3682⟩,⟨⟨(R Z1091 u81 81),(R Z5456 u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u98 Z1968 98),(R Z6026 u64 64),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2973,Z7311,Z2973,Z2973⟩,Z4179⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4447,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,Z5496,Z1146,Z1146⟩,⟨(R (R Z2053 u8 8) u56 56),Z6106,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3006,(R Z7397 u64 64),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z288 72),Z5100,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1386 u19 19),Z5595,(R Z1386 u19 19),(R Z1386 u19 19)⟩,⟨(R u109 Z2323 109),(R Z6472 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3205,(R Z7775 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z558,Z5202,Z558,Z558⟩,⟨(R u93 Z1527 93),Z5705,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2529 49),(R Z6708 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3464⟩,⟨⟨(R Z931 u81 81),Z5313,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1815 u97 97),(R (R (R Z5828 u56 56) u103 103) u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2755 u56 56),(R Z7084 u28 28),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4555,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1203,(R (R Z5517 u56 56) u120 120),Z1203,Z1203⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6170,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3031,Z7535,Z3031,Z3031⟩⟩,⟨⟨Z340,(R (R Z5123 u56 56) u120 120),Z340,Z340⟩,⟨Z1441,Z5623,Z1441,Z1441⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6512 u28 28),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3291⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5234,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z5741,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2586 49),(R Z6795 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3548⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5379,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨Z1850,Z5867,Z1850,Z1850⟩,⟨Z2801,Z7146,Z2801,Z2801⟩,Z3842⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4643 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1307,Z5545,Z1307,Z1307⟩,⟨Z2235,Z6260,Z2235,Z2235⟩,⟨Z3052,(R (R Z7635 u28 28) u88 88),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z446 65),(R Z5149 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),Z6586,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3318⟩,⟨⟨Z750,Z5259,Z750,Z750⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5775 u56 56) u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2650 u56 56),(R Z6862 u64 64),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3618⟩,⟨⟨Z1031,(R Z5423 u103 103),Z1031,Z1031⟩,⟨(R Z1945 u34 34),Z5994,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u113 Z2921 113),(R Z7239 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩⟩,⟨⟨⟨Z256,Z5063,Z256,Z256⟩,⟨Z1350,Z5574,Z1350,Z1350⟩,⟨(R u44 (R Z2263 u42 42) 44),Z6380,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩,⟨Z3100,(R (R Z7704 u28 28) u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u12 Z513 12),(R Z5171 u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1495 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6654,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3375⟩,⟨⟨Z883,(R (R (R Z5288 u56 56) u103 103) u120 120),Z883,Z883⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z5794 u103 103),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2681,Z6955,Z2681,Z2681⟩,Z3691⟩,⟨⟨Z1105,Z5464,Z1105,Z1105⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨Z2979,(R Z7319 u64 64),Z2979,Z2979⟩,(R Z4223 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28501 ok28501)
