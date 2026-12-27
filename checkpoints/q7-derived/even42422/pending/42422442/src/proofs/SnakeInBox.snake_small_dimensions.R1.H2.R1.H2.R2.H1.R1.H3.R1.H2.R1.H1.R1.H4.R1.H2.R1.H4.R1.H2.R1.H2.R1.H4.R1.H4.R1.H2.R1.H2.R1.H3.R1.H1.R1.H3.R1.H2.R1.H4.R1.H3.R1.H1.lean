import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s38333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 1130534359494672422) (lf 57349)) (node (lf 90671650296583557193433100) (lf 954863182198366262) (lf 107763951239216) (lf 90671650296583557193433100)) (node (lf 1044953874296258696) (lf 900815587817930792) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1892455) (lf 9372026952319524274228) (lf 1892455) (lf 1892455))) (node (node (lf 4899282953) (lf 3244369) (lf 6051171642093026263048) (lf 4899282953)) (node (lf 106114751783085) (lf 954875284275494988) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 139646433083432) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 9371864829330008408128) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704687637) (lf 107212853018652) (lf 8559964867118130970636) (lf 5704687637)) (node (lf 434217) (lf 1144046255204073539) (lf 434217) (lf 434217)) (node (lf 66526963769429) (lf 1116987273641574444) (lf 66526963769429) (lf 66526963769429)) (node (lf 132507124957360) (lf 8265096220299510841420) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1400995) (lf 783720896249823267) (lf 118757188632596) (lf 1400995)) (node (lf 97926090784102505085681668) (lf 7379562406379015110684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338127) (lf 9150548926545760272430) (lf 6510338127) (lf 6510338127)) (node (lf 135805995245751) (lf 9298276037806919712880) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335443) (lf 3391773) (lf 972885277557686299) (lf 1335443)) (node (lf 1062946280693907620) (lf 918839888039215168) (lf 118760409858116) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 1008905279020367912) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911015) (lf 8265042165009354391606) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3318163) (lf 82472499068936) (lf 1155085)) (node (lf 8929043885775664726162) (lf 117653516173379) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1144046255204073512) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298240007368016167116) (lf 9298122889031309770816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282159251) (lf 954852741669879836) (lf 7969885229540465754124) (lf 12282159251)) (node (lf 2056383) (lf 963856087935942684) (lf 2056383) (lf 2056383)) (node (lf 136904298930377) (lf 9372080991117006307372) (lf 136904298930377) (lf 136904298930377)) (node (lf 66528305913909) (lf 9372062994310682837068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30239724216359) (lf 1116999921515298860) (lf 108861718052886) (lf 30239724216359)) (node (lf 47834058006599) (lf 7822338307344378200092) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 7379562419573154644020) (lf 843877) (lf 843877)) (node (lf 8121147497) (lf 1130534357481406472) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 13288562758) (lf 10000375941)) (node (lf 97318524477583) (lf 1080971125838446656) (lf 135254426697816) (lf 97318524477583)) (node (lf 61028197556295) (lf 900825483422728232) (lf 61028197556295) (lf 61028197556295)) (node (lf 108807751488355205353373736) (lf 1080963973643878454) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918820095354028164) (lf 3244397) (lf 7305703361494888349704) (lf 918820095354028164)) (node (lf 134152566636692) (lf 963886874261880899) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151174) (lf 8264952087519248678956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203907735787) (lf 9150503904843137646664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 729109) (lf 94560953106467) (lf 6493992582353198022670) (lf 729109)) (node (lf 4362592311) (lf 9297933718055750565916) (lf 4362592311) (lf 4362592311)) (node (lf 1810635) (lf 7527136368864564609070) (lf 1810635) (lf 1810635)) (node (lf 136905641205941) (lf 1117024657037197390) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 22542605918217) (lf 900818892459933748) (lf 7231916400593078714404) (lf 22542605918217)) (node (lf 57729259987013) (lf 8855392004271011168284) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990887) (lf 9371846808334429126708) (lf 1990887) (lf 1990887)) (node (lf 1024123) (lf 1130538755796418572) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1130537662727225452) (lf 10134560903)) (node (lf 26941189365801) (lf 963880277192015939) (lf 26941189365801) (lf 26941189365801)) (node (lf 925773) (lf 1117002666804314152) (lf 925773) (lf 925773)) (node (lf 15906726059) (lf 7527172407557188288576) (lf 15906726059) (lf 15906726059))) (node (node (lf 3288440841) (lf 3219847) (lf 127552476479496) (lf 3288440841)) (node (lf 1107986125593821334) (lf 1117010368419266646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571222) (lf 9298023798844391161900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129856946225) (lf 9371909869724328706120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1564823) (lf 10939383848) (lf 9076770939857856561166) (lf 1564823)) (node (lf 1581121) (lf 810733700068573212) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 8265060175009817395246) (lf 6241820701) (lf 6241820701)) (node (lf 69826975260759) (lf 9372026969911710318676) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 57727649128457) (lf 1080962877555081268) (lf 118758262374436) (lf 57727649128457)) (node (lf 7047028745) (lf 783720896249823272) (lf 7047028745) (lf 7047028745)) (node (lf 7315693637) (lf 7896161325630509187124) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054703836) (lf 16845537300) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1130511270421233712) (lf 1106053)) (node (lf 90673421238059478307602444) (lf 1080963977066709046) (lf 9076770958549554233392) (lf 90673421238059478307602444)) (node (lf 15772262603) (lf 1008901980485435432) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 7379562420672666271798) (lf 7047274535) (lf 7047274535))) (node (node (lf 109960357789828) (lf 3539285) (lf 8559928836122088685576) (lf 109960357789828)) (node (lf 105564995961004) (lf 1080976068271767619) (lf 105564995961004) (lf 105564995961004)) (node (lf 64327403610133) (lf 1117009263874179112) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127639725) (lf 1080969471202017344) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283283) (lf 810737553593761820) (lf 7231862344203410636812) (lf 117110136283283)) (node (lf 991297) (lf 1144050653250650179) (lf 991297) (lf 991297)) (node (lf 6510288969) (lf 8265096202707324796972) (lf 6510288969) (lf 6510288969)) (node (lf 7986896947) (lf 9371900864724097204300) (lf 7986896947) (lf 7986896947))) (node (node (lf 88255274378863047984037892) (lf 878307491996762156) (lf 7969732112650693017622) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 7896071240443822080028) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523604047) (lf 9150593962542034059310) (lf 8523604047) (lf 8523604047)) (node (lf 135805189939383) (lf 1130480481410842632) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 1130533261996294212) (lf 2483101701)) (node (lf 1433647) (lf 105564055650368) (lf 134153572876356) (lf 1433647)) (node (lf 130305886822541) (lf 1144013269854748712) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 9371846809433940754486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5167620109) (lf 3490145) (lf 7969732104954111623176) (lf 5167620109)) (node (lf 64324987412501) (lf 123158389325902) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470204565) (lf 7084333445201925619756) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298226494919463764140) (lf 9298167925027583557696) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 118756651761676) (lf 14429642887)) (node (lf 137451705614506) (lf 1134992876326158364) (lf 137451705614506) (lf 137451705614506)) (node (lf 1117015867454570696) (lf 8264952088618760306734) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 112434676557187077582258228) (lf 1080980466318344270) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 88859811120685952352403462) (lf 95668451000366) (lf 127553416003606) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 9150503880653881835548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876647) (lf 8265006135112823734324) (lf 876647) (lf 876647)) (node (lf 8121032793) (lf 1130481581190922252) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 1130534362850115672) (lf 13221666949)) (node (lf 96218744414351) (lf 1135012670153392192) (lf 135255500439656) (lf 96218744414351)) (node (lf 7583948877) (lf 963875879145439272) (lf 7583948877) (lf 7583948877)) (node (lf 136905372803301) (lf 8265096208204882935862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1171471) (lf 3178869) (lf 96766150443016) (lf 1171471)) (node (lf 7986405415) (lf 1080980466318344259) (lf 7986405415) (lf 7986405415)) (node (lf 119311441748167) (lf 7822239236948668891180) (lf 119311441748167) (lf 119311441748167)) (node (lf 140203907735727) (lf 963880277192065096) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 221195) (lf 107214061027368) (lf 8560027918612425900046) (lf 221195)) (node (lf 8523341879) (lf 7379481341585722294300) (lf 8523341879) (lf 8523341879)) (node (lf 2056415) (lf 8265006131814288850990) (lf 2056415) (lf 2056415)) (node (lf 134705544077493) (lf 1144050653250650190) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 57727649128487) (lf 918833285130903604) (lf 7305793448880598712356) (lf 57727649128487)) (node (lf 4899528713) (lf 9150548916650155622428) (lf 4899528713) (lf 4899528713)) (node (lf 1925315) (lf 8265060178308352278580) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 1130512367651176462) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 16846274670) (lf 11208351879)) (node (lf 4362477615) (lf 1080973869248479299) (lf 4362477615) (lf 4362477615)) (node (lf 925793) (lf 954875276826345512) (lf 925793) (lf 925793)) (node (lf 9224444023324234301610) (lf 8265042170506912530496) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225005487863463944) (lf 3441021) (lf 135249057988616) (lf 1225005487863463944)) (node (lf 3691421737) (lf 1080987068958376032) (lf 3691421737) (lf 3691421737)) (node (lf 1777753) (lf 9150485875051465343020) (lf 1777753) (lf 1777753)) (node (lf 7584194665) (lf 9150666034429723279432) (lf 7584194665) (lf 7584194665))) (node (node (lf 122058542596238) (lf 123156241842216) (lf 6051207677487115059220) (lf 122058542596238)) (node (lf 565315) (lf 9150395794262824747036) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 954858784151945262) (lf 15101305045) (lf 15101305045)) (node (lf 113038991888536552793096246) (lf 9150593984532266614870) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7181033515) (lf 1116991671687995444) (lf 129753378816036) (lf 7181033515)) (node (lf 110514274869385) (lf 900814488306286632) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 9371900851529957670964) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 1130533258909286422) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1130533260654116912) (lf 1597573)) (node (lf 95119232770189) (lf 1116992771199623222) (lf 130853695766576) (lf 95119232770189)) (node (lf 1679437) (lf 1144009971319816232) (lf 1679437) (lf 1679437)) (node (lf 7986798631) (lf 8855301946572114755638) (lf 7986798631) (lf 7986798631))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 6124985639985762959368) (lf 80396297311661228071944203)) (node (lf 131954281685164) (lf 1135019264605519939) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762974726248130400632852) (lf 1117010363385823272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057823917) (lf 7896161332227578953792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283269) (lf 864780749122306076) (lf 8781388846397831544844) (lf 117110136283269)) (node (lf 499739) (lf 1144052856904466556) (lf 499739) (lf 499739)) (node (lf 119311441764553) (lf 8855401020266358947884) (lf 119311441764553) (lf 119311441764553)) (node (lf 16577880275) (lf 9298122895628379537484) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229502117) (lf 954857689941966892) (lf 91269531746326) (lf 125906229502117)) (node (lf 125908377247941) (lf 7527172387765978988572) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 9372080992216517935150) (lf 17114587351) (lf 17114587351)) (node (lf 9150697582724241866934) (lf 882780298318929928) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 13154345028) (lf 4630618117)) (node (lf 91276186993368266130636814) (lf 954868679756505152) (lf 127556637229126) (lf 91276186993368266130636814)) (node (lf 1062970472097464460) (lf 100060793061416) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 57731139051561) (lf 8265060179407863906358) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95118293049483) (lf 3195235) (lf 90169080578056) (lf 95118293049483)) (node (lf 99517816152213) (lf 136350381572174) (lf 99517816152213) (lf 99517816152213)) (node (lf 9002984002601856041108) (lf 8855220876281263800364) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826572574767) (lf 9298276011418640646208) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675913) (lf 1080949679992627228) (lf 7969660050658608447502) (lf 1543675913)) (node (lf 8389140541) (lf 7084324429206577840156) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 819750794927980590) (lf 761931) (lf 761931)) (node (lf 136905641320661) (lf 1080981565829988430) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 127005875298439) (lf 1080971124630487086) (lf 135249997512726) (lf 127005875298439)) (node (lf 1035945575462789314) (lf 963856087936253980) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942147) (lf 9371810779537410097204) (lf 942147) (lf 942147)) (node (lf 136905641238745) (lf 1130500272888872972) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 14496522328) (lf 4764803079)) (node (lf 131404458745999) (lf 918844280247222339) (lf 134156391448686) (lf 131404458745999)) (node (lf 7584096335) (lf 1135012667535654952) (lf 7584096335) (lf 7584096335)) (node (lf 1117024664621465828) (lf 9371909859828724056118) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 11745222795) (lf 3309941) (lf 107761266884616) (lf 11745222795)) (node (lf 135801968418983) (lf 1135023662652096579) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 7379562415175108132908) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372026984762366017710) (lf 1135017065582280776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10478164998020038606868) (lf 107214597963816) (lf 8560036925811680657422) (lf 10478164998020038606868)) (node (lf 1581247) (lf 7895990175650529263644) (lf 1581247) (lf 1581247)) (node (lf 1126021967398977738) (lf 9371810776238875213870) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9150688575524852891828) (lf 9150548947436481200212) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3288670245) (lf 954862082686738484) (lf 107763145932836) (lf 3288670245)) (node (lf 5973286981) (lf 9150593952646429409308) (lf 5973286981) (lf 5973286981)) (node (lf 1597603) (lf 9371864822732938641460) (lf 1597603) (lf 1597603)) (node (lf 14020088513050675347516) (lf 16845488142) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13356032135) (lf 3293511) (lf 5239505895649074839560) (lf 13356032135)) (node (lf 62125695672361) (lf 1135017065582231619) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704933395) (lf 1117004865827602472) (lf 5704933395) (lf 5704933395)) (node (lf 68726792478765) (lf 9371846814931498893376) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 14161191059) (lf 3359103) (lf 78074720927756) (lf 14161191059)) (node (lf 532535) (lf 1135030259721961539) (lf 532535) (lf 532535)) (node (lf 5973401685) (lf 8855355984270085161004) (lf 5973401685) (lf 5973401685)) (node (lf 132507192107241) (lf 954875276826361932) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 15101075613) (lf 131954482479144) (lf 8560027921910960783380) (lf 15101075613)) (node (lf 1614019) (lf 819740899323330588) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 1116988373153202222) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672231) (lf 9298276023513268551766) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745452171) (lf 1144013272338382900) (lf 96768163708966) (lf 11745452171)) (node (lf 128107668906181) (lf 1008900880973791272) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 9298122882434240004148) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443678942) (lf 1130531060825522212) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 11811553307) (lf 1597575)) (node (lf 130304007577765) (lf 1144014369366499382) (lf 108864805060676) (lf 130304007577765)) (node (lf 7315496973) (lf 918833285130780712) (lf 7315496973) (lf 7315496973)) (node (lf 15638257863) (lf 7527172402059630149686) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3440987) (lf 8559955857719852957704) (lf 11476787339)) (node (lf 12148170899) (lf 116559171977294) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1135030259721961512) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104127590605) (lf 9371900858127027437632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 954862087049461892) (lf 918820090991370268) (lf 96766418878476) (lf 954862087049461892)) (node (lf 417835) (lf 864776894657396764) (lf 417835) (lf 417835)) (node (lf 136903762043081) (lf 8855446056262632734764) (lf 136903762043081) (lf 136903762043081)) (node (lf 2007157) (lf 9150666036628746534988) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 1008900885470511148) (lf 96767089967126) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 8265042150715703230492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 7896026217641687826484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393833) (lf 972852292208517128) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 1130531063107223622) (lf 9463472261)) (node (lf 97318524510375) (lf 1008911876090257472) (lf 127557845188696) (lf 97318524510375)) (node (lf 6375989319) (lf 1080963973643681832) (lf 6375989319) (lf 6375989319)) (node (lf 108807751488355205487820840) (lf 9371864823832450269238) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112710479093893) (lf 3178857) (lf 8560036922513145774088) (lf 112710479093893)) (node (lf 99517749035156) (lf 138551552344142) (lf 99517749035156) (lf 99517749035156)) (node (lf 65426915254343) (lf 7084360466799689891884) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826438291535) (lf 7822338331533634011208) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5972877321) (lf 1134992876326379548) (lf 7969669057857863204878) (lf 5972877321)) (node (lf 4094009373) (lf 7822194192156302082076) (lf 4094009373) (lf 4094009373)) (node (lf 680011) (lf 9150404811357684154414) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 1080987063388209230) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1035927981061849222) (lf 819754099167117364) (lf 7969741127546529169444) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1134992876326469660) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990885) (lf 7896107282434980642868) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 1130531059214909452) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 1130537662458789992) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 109964249645128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583932489) (lf 954873077803057192) (lf 7583932489) (lf 7583932489)) (node (lf 1117024664621449416) (lf 9371954895824997842998) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 3288457229) (lf 3252619) (lf 108860778528776) (lf 3288457229)) (node (lf 135801968320663) (lf 1008923977362178134) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 7896071249239915102252) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144045712696983726) (lf 8265105225299742343240) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14832345237) (lf 109964249595944) (lf 107761669537806) (lf 14832345237)) (node (lf 17114325175) (lf 9371729701549977747484) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 9298059828740921819182) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511283) (lf 9150593983432754987092) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7046766629) (lf 963877534721294388) (lf 9002902910864219226148) (lf 7046766629)) (node (lf 48933166948361) (lf 9372026939125384740892) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 1080962874132250676) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527069) (lf 882786895388696596) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 73733) (lf 3359055) (lf 6124949611188743929864) (lf 73733)) (node (lf 4362477609) (lf 112155421147203) (lf 4362477609) (lf 4362477609)) (node (lf 14295916691) (lf 123151745400872) (lf 14295916691) (lf 14295916691)) (node (lf 62129722466349) (lf 8265060184905422045248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 3473791) (lf 8707529812508821061644) (lf 1220629)) (node (lf 991287) (lf 1144037463741677664) (lf 991287) (lf 991287)) (node (lf 66526426882121) (lf 954857684640317484) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507124990184) (lf 1117004865827618892) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 352291) (lf 138549404860456) (lf 7305793440084505690132) (lf 352291)) (node (lf 1613893) (lf 8855256896282189807644) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 8265096203806836424750) (lf 14832738461) (lf 14832738461)) (node (lf 136905775440055) (lf 9298240000213807661152) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 24741897609229) (lf 864791188510081078) (lf 8560262118987189125158) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 1144008871808172072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16443547845) (lf 9298167918430513791028) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 1130512369261789222) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 1130537658029604902) (lf 286725)) (node (lf 90673421238059478307651620) (lf 963870381587324982) (lf 7969885249331675054128) (lf 90673421238059478307651620)) (node (lf 1044953874296242312) (lf 918829986595848232) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449944167) (lf 9298276004821570879540) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3375445) (lf 6124958618387998687240) (lf 9195012228)) (node (lf 132503030849709) (lf 963882476215304259) (lf 132503030849709) (lf 132503030849709)) (node (lf 51133264076821) (lf 963886874261880872) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507057873101) (lf 954868679756595264) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 878296495806578716) (lf 82472767504396) (lf 46732801187861)) (node (lf 991285) (lf 1135043453861691459) (lf 991285) (lf 991285)) (node (lf 6510288981) (lf 1135001672419491884) (lf 6510288981) (lf 6510288981)) (node (lf 132506990739632) (lf 8855392030659290234956) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1466531) (lf 810742501865848876) (lf 6125057705276382412822) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7527136358968959959068) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8523620447) (lf 9298122879135705120814) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323415) (lf 9372081028500401651824) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597587) (lf 3440925) (lf 972885279906660420) (lf 1597587)) (node (lf 1062946280693907596) (lf 918839882200670272) (lf 127556503011396) (lf 1062946280693907596)) (node (lf 130305886871693) (lf 1080962874132037672) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577781959) (lf 8855337975369133785142) (lf 16577781959) (lf 16577781959))) (node (node (lf 1946263563) (lf 3375457) (lf 6125057697579801018376) (lf 1946263563)) (node (lf 1482805) (lf 117660831105102) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 1135043453861691432) (lf 134704738771093) (lf 134704738771093)) (node (lf 9298240007368016167084) (lf 9371909865326282195008) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 954848888547205148) (lf 108861046964236) (lf 14429642899)) (node (lf 1466539) (lf 1008892084880736284) (lf 1466539) (lf 1466539)) (node (lf 1008925627905638600) (lf 7084360467899201519662) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 68727329300565) (lf 9372081008709192351820) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 56628540203047) (lf 1135014320024813612) (lf 8560262110191096102934) (lf 56628540203047)) (node (lf 98530627489893313900199942) (lf 7896125283639350624284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876645) (lf 7527136372163099492404) (lf 876645) (lf 876645)) (node (lf 8121147481) (lf 1130537656016338952) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 16845946950) (lf 11074117765)) (node (lf 131403519221927) (lf 1116998271643877440) (lf 129757942218856) (lf 131403519221927)) (node (lf 61028197523471) (lf 918839882200645672) (lf 61028197523471) (lf 61028197523471)) (node (lf 136905372803303) (lf 1116992771199713334) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891447050372) (lf 3244399) (lf 8560081958509419560968) (lf 918828891447050372)) (node (lf 1499191) (lf 963886881576763476) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 7379517379178834346028) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507192090799) (lf 9298077857433082495048) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 729097) (lf 94568939094056) (lf 7231862345302922264590) (lf 729097)) (node (lf 4362592303) (lf 9371720694350722990108) (lf 4362592303) (lf 4362592303)) (node (lf 2056413) (lf 864786791201767470) (lf 2056413) (lf 2056413)) (node (lf 136905641074869) (lf 1135039055815114830) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 57727112241189) (lf 900818886352986164) (lf 8560081973902582349860) (lf 57727112241189)) (node (lf 40136939708425) (lf 9298113862040845713436) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 918833285265195060) (lf 1892547) (lf 1892547)) (node (lf 1040507) (lf 16845471756) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 16846258284) (lf 11208302727)) (node (lf 35737416622125) (lf 963880284506996808) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096329) (lf 1135017065582231592) (lf 7584096329) (lf 7584096329)) (node (lf 16040943819) (lf 900825483825446976) (lf 16040943819) (lf 16040943819))) (node (node (lf 106505) (lf 3375485) (lf 129751499767816) (lf 106505)) (node (lf 1107989974220062870) (lf 1135024762163740739) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076770979996205891734) (lf 7527172396562072010796) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7584211049) (lf 8855446071655795523656) (lf 7584211049) (lf 7584211049))) (node (node (lf 1826967) (lf 13086867496) (lf 118756785979406) (lf 1826967)) (node (lf 1441187619047702576) (lf 7896017197248293535772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8389369933) (lf 8855355985369596788782) (lf 8389369933) (lf 8389369933)) (node (lf 69826975260727) (lf 9372062998708729348180) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7046766601) (lf 1080962874132160564) (lf 8707908128071660404772) (lf 7046766601)) (node (lf 57730333745161) (lf 810742494416699432) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 8265096207105371308084) (lf 7315693605) (lf 7315693605)) (node (lf 2089087) (lf 1130494776001740822) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1130512369932877872) (lf 1138821)) (node (lf 97318390292645) (lf 1080963973643788342) (lf 118759067680816) (lf 97318390292645)) (node (lf 13758980235) (lf 1080959575597105192) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 7527136373262611120182) (lf 7986864231) (lf 7986864231))) (node (node (lf 13422895238) (lf 3359063) (lf 8781289765007005958152) (lf 13422895238)) (node (lf 131953275027628) (lf 1080976073842098252) (lf 131953275027628) (lf 131953275027628)) (node (lf 64327135043605) (lf 1135023662652096552) (lf 64327135043605) (lf 64327135043605)) (node (lf 130307900154029) (lf 1116998268757852224) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516339626117) (lf 810733699330375708) (lf 7305649320498383061004) (lf 99516339626117)) (node (lf 991273) (lf 1144050657881211000) (lf 991273) (lf 991273)) (node (lf 8120967257) (lf 8855392013067104190508) (lf 8120967257) (lf 8120967257)) (node (lf 16577896691) (lf 8265105227498765598796) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274414891845003001860) (lf 900814494413422636) (lf 8560027923010472411158) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 8265006121918684200988) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321431) (lf 9298167915131978907694) (lf 15101321431) (lf 15101321431)) (node (lf 9372063017957968363734) (lf 1130481580922486792) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 1130534361507938372) (lf 4630585349)) (node (lf 61026184060967) (lf 105558351306816) (lf 8560262136579375169606) (lf 61026184060967)) (node (lf 1062970472097464516) (lf 864791188308672552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1908841) (lf 918834384776822838) (lf 1908841) (lf 1908841))) (node (node (lf 5167751181) (lf 3514795) (lf 8707601867903835865096) (lf 5167751181)) (node (lf 3557072917) (lf 131952334995534) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834406084) (lf 7527055302971760164908) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298240007367613317292) (lf 9371954901322555981888) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429905047) (lf 1008892084880957468) (lf 129751768203276) (lf 14429905047)) (node (lf 4362575925) (lf 1144000075715117084) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454554312) (lf 7084369475098456277038) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 112434528969722038816768052) (lf 1117009263874179150) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100617059360903) (lf 1008901984982138926) (lf 129752439291926) (lf 100617059360903)) (node (lf 127008023060679) (lf 9298077833243826683932) (lf 127008023060679) (lf 127008023060679)) (node (lf 843843) (lf 8855301945472603127860) (lf 843843) (lf 843843)) (node (lf 136905775554793) (lf 1130484879725854732) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 1130537661385048152) (lf 13221798021)) (node (lf 131403384971407) (lf 1135012667535679552) (lf 130857722298476) (lf 131403384971407)) (node (lf 647245) (lf 1008911876090232872) (lf 647245) (lf 647245)) (node (lf 132506789388489) (lf 8855401025763917086774) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3154239499) (lf 3195253) (lf 7305793433487435923464) (lf 3154239499)) (node (lf 7986405399) (lf 1080980471888609364) (lf 7986405399) (lf 7986405399)) (node (lf 135804250415315) (lf 7896026213243641315372) (lf 135804250415315) (lf 135804250415315)) (node (lf 140203773485231) (lf 1008916274136858696) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1286173) (lf 98966985670696) (lf 8781388847497343172622) (lf 1286173)) (node (lf 8523341871) (lf 7527055294175667142684) (lf 8523341871) (lf 8523341871)) (node (lf 1728715) (lf 8855301942174068244526) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618513108) (lf 1144052852273938510) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 2751782921) (lf 98961281540148) (lf 7969876235535350530084) (lf 2751782921)) (node (lf 57730333745223) (lf 9298122869240100470812) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925283) (lf 8855355988668131672116) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 1130531059349127182) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 1130538762775740532) (lf 13355835527)) (node (lf 62126769446959) (lf 1080973874818842696) (lf 62126769446959) (lf 62126769446959)) (node (lf 12396716473472877428808) (lf 963882476215304232) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 1941613) (lf 8855337980866691924032) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3473789) (lf 5534662810227242549260) (lf 1543675923)) (node (lf 450613) (lf 1117015860944044099) (lf 450613) (lf 450613)) (node (lf 53332287348821) (lf 918828887218683948) (lf 53332287348821) (lf 53332287348821)) (node (lf 62129722695729) (lf 9298239987019668127816) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1581213) (lf 123151745310760) (lf 82473304375316) (lf 1581213)) (node (lf 581699) (lf 9371756723147742019612) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 963865983540903982) (lf 15101305037) (lf 15101305037)) (node (lf 140204444672243) (lf 9150666042126304673878) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 11745468587) (lf 1116999922052169780) (lf 130852890460196) (lf 11745468587)) (node (lf 128107668906183) (lf 918828887084204072) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 8265105214304626065460) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 1130538756467507222) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 1130534360165761072) (lf 1138823)) (node (lf 130303739125925) (lf 1116999922186387510) (lf 134152230699056) (lf 130303739125925)) (node (lf 5167996997) (lf 819754091852234792) (lf 5167996997) (lf 5167996997)) (node (lf 6912794663) (lf 9150449851752004452406) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3539287) (lf 7231790284410349322248) (lf 9597722763)) (node (lf 1466419) (lf 1135019269370642508) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1144031961552699432) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104396091597) (lf 8855392024062220468288) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 810733704834072708) (lf 864776894858919964) (lf 9002749775282748817420) (lf 810733704834072708)) (node (lf 1007677) (lf 783712100156768284) (lf 1007677) (lf 1007677)) (node (lf 136903762043093) (lf 9150548925446248644652) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577880243) (lf 9371909871923351961676) (lf 16577880243) (lf 16577880243))) (node (node (lf 125906229436549) (lf 954857684640227372) (lf 7305703369191469744150) (lf 125906229436549)) (node (lf 117111747289221) (lf 900805692616146972) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827031) (lf 7084369478396991160372) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 1130511267736879112) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 16845930564) (lf 2483200005)) (node (lf 91277957880799342247591950) (lf 963875884313002048) (lf 129755660517446) (lf 91277957880799342247591950)) (node (lf 8707854107422429315212) (lf 954863182198259752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528037642281) (lf 8855355989767643299894) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112710479093899) (lf 3228003) (lf 6494001586253917896712) (lf 112710479093899)) (node (lf 134702322573477) (lf 136347495546947) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 9150368781461153497132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856700463) (lf 9372062987713613070400) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 188437) (lf 1080971123422527516) (lf 81373390077966) (lf 188437)) (node (lf 4094074925) (lf 7379472334386467536924) (lf 4094074925) (lf 4094074925)) (node (lf 778323) (lf 7822239238048180518958) (lf 778323) (lf 778323)) (node (lf 136905641320629) (lf 1117010363385823310) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 819750800901554310) (lf 1116999921649516590) (lf 6494001601647080685604) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 1008892084881047580) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 106994141370981130044981282) (lf 7527172400960118521908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933528) (lf 1130511268005314572) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 16846094424) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 918844288233209928) (lf 135256305746036) (lf 7010555477762724118670)) (node (lf 794703) (lf 1144019866924613672) (lf 794703) (lf 794703)) (node (lf 1080992019110461640) (lf 8855446061760190873654) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745222791) (lf 3162487) (lf 7969885227341442498568) (lf 11745222791)) (node (lf 135801968418967) (lf 1135023667417153620) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 7527136367765052981292) (lf 119311441649815) (lf 119311441649815)) (node (lf 1080995317913796782) (lf 1144024264971239496) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10478164998020038606860) (lf 105564055535656) (lf 91268994875406) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 8264925057125391384604) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 900815588220796974) (lf 1810525) (lf 1810525)) (node (lf 9298262528114529304756) (lf 9298122900026426048596) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 26940786647049) (lf 954870335466537012) (lf 7969885242734605287460) (lf 26940786647049)) (node (lf 7047028805) (lf 9298167905236374257692) (lf 7047028805) (lf 7047028805)) (node (lf 8929278100447367282850) (lf 954862082686828596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675216444) (lf 1130485979774369812) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 5460866824533992112136) (lf 7305658333200028598407)) (node (lf 4362477613) (lf 1135017070347386952) (lf 4362477613) (lf 4362477613)) (node (lf 7718232147) (lf 1135019264605519912) (lf 7718232147) (lf 7718232147)) (node (lf 62129722662957) (lf 918839882334961728) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 12013723795) (lf 3383707) (lf 6051198665889813790732) (lf 12013723795)) (node (lf 8120705079) (lf 1135030264486920288) (lf 8120705079) (lf 8120705079)) (node (lf 53332287348809) (lf 9150503889449974857772) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107185) (lf 963882476215320652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 15033958556) (lf 136350381572136) (lf 90169885884436) (lf 15033958556)) (node (lf 1630403) (lf 7822239228152575868956) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 1135002771931119662) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672215) (lf 9372062999808240975958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15772016811) (lf 1144013269854871604) (lf 107763280150566) (lf 15772016811)) (node (lf 119310502109321) (lf 1080958476085461032) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 9371909858729212428340) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678910) (lf 16845668388) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 16845766704) (lf 1204363)) (node (lf 130304007577741) (lf 900825489529700416) (lf 8560262135479863541828) (lf 130304007577741)) (node (lf 59928551661581) (lf 98961281417256) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 900819986267308086) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3473755) (lf 81372987424776) (lf 13624270987)) (node (lf 16308936883) (lf 116553870327875) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 1144037459110920232) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104127590573) (lf 8265105220901695832128) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087519248516) (lf 918841536836894748) (lf 7305793435686459179020) (lf 954862087519248516)) (node (lf 94905178124558540946620442) (lf 900805692213231644) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123709622493385) (lf 9150593961442522431532) (lf 123709622493385) (lf 123709622493385)) (node (lf 68727329415253) (lf 9298239989218691383372) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1026919682161262724) (lf 1008900880973979692) (lf 8560172038198548529174) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 9298059818845317169180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321433) (lf 8264961099116549947444) (lf 15101321433) (lf 15101321433)) (node (lf 66528440393817) (lf 1130522262853320712) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 1130533262130511942) (lf 10000343173)) (node (lf 97318524510351) (lf 1008913531800387648) (lf 129756868477016) (lf 97318524510351)) (node (lf 7449731143) (lf 1116992771199516712) (lf 7449731143) (lf 7449731143)) (node (lf 108807456308923179341512744) (lf 954863182198456374) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 3211625) (lf 8781397851398063046664) (lf 112711552835717)) (node (lf 134152566751396) (lf 139648916504654) (lf 134152566751396) (lf 134152566751396)) (node (lf 48934106488855) (lf 7379508371979579588652) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826438291503) (lf 7896125307828606435400) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 729111) (lf 1135014318951071772) (lf 9076473702282449567758) (lf 729111)) (node (lf 8389107757) (lf 7895981168451274506268) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 9297978763947629002798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028053) (lf 1117015860944044110) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8486322024707295297670) (lf 864790095440904244) (lf 8560036937906308562980) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1144000075715428380) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 8265042163909842763828) (lf 1876163) (lf 1876163)) (node (lf 136905708339416) (lf 1130533258238197772) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 1130538761970434152) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 954873083104755784) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 630857) (lf 963880277192015912) (lf 630857) (lf 630857)) (node (lf 7449976939) (lf 9298239977124063477814) (lf 7449976939) (lf 7449976939))) (node (node (lf 122893) (lf 3342711) (lf 8560262102494514708488) (lf 122893)) (node (lf 855784546461073558) (lf 1080981565829988387) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 8265006130714777223212) (lf 135804116066455) (lf 135804116066455)) (node (lf 1974385) (lf 8855401035659521736776) (lf 1974385) (lf 1974385))) (node (node (lf 14832345229) (lf 112155286634531) (lf 7969885230639977381902) (lf 14832345229)) (node (lf 1564847) (lf 7084360458003596869660) (lf 1564847) (lf 1564847)) (node (lf 6510321693) (lf 918829986730311726) (lf 6510321693) (lf 6510321693)) (node (lf 69827109511255) (lf 9298167936022699835476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 57727112224777) (lf 1008905283517022260) (lf 108862657576996) (lf 57727112224777)) (node (lf 57729259970569) (lf 9298275991627431346204) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 1116991671688085556) (lf 7047258181) (lf 7047258181)) (node (lf 139105000128748) (lf 1130512368053829652) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 335881) (lf 3457359) (lf 7969624018563054534664) (lf 335881)) (node (lf 62126769446953) (lf 112163272900684) (lf 62126769446953) (lf 62126769446953)) (node (lf 16309215443) (lf 131948912164904) (lf 16309215443) (lf 16309215443)) (node (lf 68726792233005) (lf 8855355995265201438784) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946329107) (lf 3506559) (lf 81373255860236) (lf 1946329107)) (node (lf 4362510377) (lf 1117024657037197379) (lf 4362510377) (lf 4362510377)) (node (lf 5973401673) (lf 963864884029276204) (lf 5973401673) (lf 5973401673)) (node (lf 1085498367919587504) (lf 1135019264605536332) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 417827) (lf 138551552344104) (lf 107762072190996) (lf 417827)) (node (lf 46734412161093) (lf 9150404801462079504412) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 9371900848231422787630) (lf 16980353181) (lf 16980353181)) (node (lf 136905775308983) (lf 9298276029010826690656) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 59926403964941) (lf 900819985864613942) (lf 118758396592166) (lf 59926403964941)) (node (lf 972888033719779464) (lf 810743593928343592) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443547813) (lf 9371954894725486215220) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 1130522264866586662) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 1130538757541249062) (lf 548871)) (node (lf 90673421184014633310388236) (lf 1008906383028650038) (lf 9076689893756261417008) (lf 90673421184014633310388236)) (node (lf 1663051) (lf 954858784151683112) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 9372062981116543303732) (lf 7986815079) (lf 7986815079))) (node (node (lf 109960357789828) (lf 3391829) (lf 6493893499862860808200) (lf 109960357789828)) (node (lf 132504104607919) (lf 1008918473160097859) (lf 132504104607919) (lf 132504104607919)) (node (lf 64327403610181) (lf 1008922871206674472) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057873069) (lf 963875879145553984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 6125057699778824273932) (lf 99516339626131)) (node (lf 532521) (lf 1135043458626453624) (lf 532521) (lf 532521)) (node (lf 5973385289) (lf 1144008871808450604) (lf 5973385289) (lf 5973385289)) (node (lf 7986913395) (lf 9150539935839179931724) (lf 7986913395) (lf 7986913395))) (node (node (lf 1351717) (lf 864785697394393132) (lf 7231862349700968775702) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 864776895597117468) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6376054863) (lf 9371909855430677545006) (lf 6376054863) (lf 6376054863)) (node (lf 140204310323383) (lf 138004682096667) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 7158066364012550996100) (lf 3473693) (lf 1130522266879852612) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 918841539252813888) (lf 129755526299716) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 1116991671687872552) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577781927) (lf 9150485880549023481910) (lf 16577781927) (lf 16577781927))) (node (node (lf 1946263557) (lf 3408225) (lf 6493992579054663139336) (lf 1946263557)) (node (lf 3557187621) (lf 123156241842254) (lf 3557187621) (lf 3557187621)) (node (lf 121510330671253) (lf 1144050653250650152) (lf 121510330671253) (lf 121510330671253)) (node (lf 8855504637150434525356) (lf 8855446067257749012544) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782145171) (lf 954870333855924252) (lf 8560262104693537964044) (lf 118209782145171)) (node (lf 2056371) (lf 1080949679992406044) (lf 2056371) (lf 2056371)) (node (lf 1117015867454570708) (lf 7527082325669036064814) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 68727329169461) (lf 963886874261880910) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811084653856798556166) (lf 1144008871808360492) (lf 118757322850326) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 8265060165114212745244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942181) (lf 864790089736650804) (lf 942181) (lf 942181)) (node (lf 66528306077785) (lf 1130538755527983112) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 13221601413) (lf 3506477) (lf 1130531064315183192) (lf 13221601413)) (node (lf 131404458762415) (lf 1116998268757762112) (lf 130857453863016) (lf 131404458762415)) (node (lf 100949364644899552838074382) (lf 105558351282216) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789404873) (lf 1135007169977630774) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828892453707914) (lf 3285391) (lf 8707655911099364409352) (lf 918828892453707914)) (node (lf 3691405351) (lf 1008922871206674499) (lf 3691405351) (lf 3691405351)) (node (lf 103367511432038939215151126) (lf 7527091331768779194412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140203907735783) (lf 9371864833728054919240) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1261056275651919880) (lf 107213926793256) (lf 7305649321597894688782) (lf 1261056275651919880)) (node (lf 8523358271) (lf 6715398554930970476572) (lf 8523358271) (lf 8523358271)) (node (lf 1827027) (lf 7822284274044454305838) (lf 1827027) (lf 1827027)) (node (lf 139104664461493) (lf 1144046255204073550) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3288670247) (lf 900827139937992756) (lf 8707655926492527198244) (lf 3288670247)) (node (lf 5973286983) (lf 9371900838335818137628) (lf 5973286983) (lf 5973286983)) (node (lf 1892515) (lf 7822338320538517733428) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 1130494775464869902) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 1130537662861443182) (lf 13355786375)) (node (lf 3288719405) (lf 1008916280780783688) (lf 3288719405) (lf 3288719405)) (node (lf 794697) (lf 1144024264971190312) (lf 794697) (lf 794697)) (node (lf 16040943787) (lf 7822320312737077985344) (lf 16040943787) (lf 16040943787))) (node (node (lf 401421) (lf 3391869) (lf 130851011411976) (lf 401421)) (node (lf 9076653868811560468630) (lf 1144031961552699459) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 900814488709169196) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856913457) (lf 9150593976835685220424) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1564815) (lf 116561319460904) (lf 127552879132686) (lf 1564815)) (node (lf 12953575601) (lf 8264952078723155656732) (lf 12953575601) (lf 12953575601)) (node (lf 6241755165) (lf 9298077843139431333934) (lf 6241755165) (lf 6241755165)) (node (lf 69826975162455) (lf 9372081013107238862932) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1400875) (lf 1080971125033140276) (lf 127554355527716) (lf 1400875)) (node (lf 119310502125765) (lf 819749693805658152) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 9150539922645040398388) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529118) (lf 882787994900324374) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1130522265537675312) (lf 1204357)) (node (lf 97318390292621) (lf 1080971125167358006) (lf 127555160834096) (lf 97318390292621)) (node (lf 15772246155) (lf 1116988373152940072) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 864791189248278582) (lf 7449927751) (lf 7449927751))) (node (node (lf 13422895236) (lf 3408215) (lf 78074452492296) (lf 13422895236)) (node (lf 1080969475564880044) (lf 1117004865827602499) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 102762974726248130400632900) (lf 1008923970718318632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104396091621) (lf 1135012667535769664) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108525670533) (lf 878300893853155356) (lf 7969732107153134878732) (lf 117108525670533)) (node (lf 516157) (lf 1144052854756982908) (lf 516157) (lf 516157)) (node (lf 8120901705) (lf 9371900847131911159852) (lf 8120901705) (lf 8120901705)) (node (lf 16443662547) (lf 8855401037858544992332) (lf 16443662547) (lf 16443662547))) (node (node (lf 88255274414894044026257412) (lf 918828887084204067) (lf 8707601875600417259542) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 8855301932278463594524) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114603743) (lf 9371954891426951331886) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363702) (lf 1130494775062216712) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 1130538759554515012) (lf 1409392645)) (node (lf 61026184060943) (lf 107215269249088) (lf 118760544075846) (lf 61026184060943)) (node (lf 990904631520952460) (lf 900819985864507432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454227529) (lf 7822338321638029361206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 42334217805837) (lf 3539297) (lf 8781388844198808289288) (lf 42334217805837)) (node (lf 7852171301) (lf 131948912164931) (lf 7852171301) (lf 7852171301)) (node (lf 8117540287063797563540) (lf 7895990184446622285868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1957999) (lf 9150666030031676768320) (lf 1957999) (lf 1957999))) (node (node (lf 118209782145159) (lf 1008913529384468508) (lf 5534689832924518449166) (lf 118209782145159)) (node (lf 4362575917) (lf 6420241642551826022428) (lf 4362575917) (lf 4362575917)) (node (lf 778333) (lf 7379517380278345973806) (lf 778333) (lf 778333)) (node (lf 112434676557187076642734132) (lf 1135023662652096590) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 127005875364007) (lf 1008913530592428078) (lf 130851950936086) (lf 127005875364007)) (node (lf 118210990497927) (lf 9371864809538799108124) (lf 118210990497927) (lf 118210990497927)) (node (lf 942187) (lf 9150449850652492824628) (lf 942187) (lf 942187)) (node (lf 136905775554777) (lf 1130485979237498892) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1130538760896692312) (lf 1105927)) (node (lf 105015105872015) (lf 1144019869408149568) (lf 134156257230956) (lf 105015105872015)) (node (lf 6510207049) (lf 1080969471201902632) (lf 6510207049) (lf 6510207049)) (node (lf 136904835899593) (lf 9150548930943806783542) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3154239495) (lf 3228021) (lf 7969876220142187741192) (lf 3154239495)) (node (lf 65424633159703) (lf 1117009263874179139) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 8264961094718503436332) (lf 119311441748119) (lf 119311441748119)) (node (lf 140203773452463) (lf 1080973869248528456) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10478020865789331144716) (lf 107214463729704) (lf 90169483231246) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 783712102304301084) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 9150449847353957941294) (lf 2056403) (lf 2056403)) (node (lf 9298276040563618513076) (lf 8265105231896812109908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7046766631) (lf 107214463942708) (lf 8560172045895129923620) (lf 7046766631)) (node (lf 48933166964745) (lf 9371909845535072895004) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 9150503893848021368884) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 1130533258372415502) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 16846323828) (lf 11208417415)) (node (lf 7583703087) (lf 1117002666804314179) (lf 7583703087) (lf 7583703087)) (node (lf 1728595) (lf 1008918473160097832) (lf 1728595) (lf 1728595)) (node (lf 68727060930667) (lf 9150485886046581620800) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3506557) (lf 6051171644292049518604) (lf 10134659219)) (node (lf 8120623157) (lf 1117015865977405536) (lf 8120623157) (lf 8120623157)) (node (lf 48934106603593) (lf 7896125292435443646508) (lf 48934106603593) (lf 48934106603593)) (node (lf 7584194609) (lf 9298276015816687157320) (lf 7584194609) (lf 7584194609))) (node (node (lf 1843357) (lf 123158389325864) (lf 6125057704176870785044) (lf 1843357)) (node (lf 614467) (lf 7379517370382741323804) (lf 614467) (lf 614467)) (node (lf 16980386013) (lf 1008901980485697582) (lf 16980386013) (lf 16980386013)) (node (lf 136905775538391) (lf 9298239994716249522262) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11611234443) (lf 1135006073083625524) (lf 134151425392676) (lf 11611234443)) (node (lf 119310502125705) (lf 954857684640038952) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 8855401024664405458996) (lf 16443580645) (lf 16443580645)) (node (lf 115457101795695841518534718) (lf 16845553686) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1204359) (lf 3408145) (lf 1130537658700693552) (lf 1204359)) (node (lf 130303739125901) (lf 1135007172595253302) (lf 7969885260326791331908) (lf 130303739125901)) (node (lf 7315497029) (lf 864790088797028392) (lf 7315497029) (lf 7315497029)) (node (lf 16040927463) (lf 9298023804341949300790) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3359067) (lf 7305577260705321746440) (lf 11476770955)) (node (lf 3691421747) (lf 1144026466477916236) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 1080987063388209192) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104396091565) (lf 9150539929242110165056) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954848892909928580) (lf 900805692213452828) (lf 90169349013516) (lf 954848892909928580)) (node (lf 516139) (lf 810733698323644444) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 9298122878036193493036) (lf 123709622509769) (lf 123709622509769)) (node (lf 16309182643) (lf 8855446073854818779212) (lf 16309182643) (lf 16309182643))) (node (node (lf 810742502000967812) (lf 963864884028997667) (lf 7969786155846221561878) (lf 810742502000967812)) (node (lf 8412670172896167502018) (lf 7822320292945868685340) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2089183) (lf 7379517383576880857140) (lf 2089183) (lf 2089183)) (node (lf 9372058511608756486326) (lf 891787497707888648) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 972886377069330459) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 963875879145463872) (lf 135253218738246) (lf 91277957943850287122169870)) (node (lf 1062970472097415308) (lf 963870381587218472) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66527500509225) (lf 9150503894947532996662) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835723) (lf 3260771) (lf 7305658325498614562824) (lf 112711552835723)) (node (lf 134702322573461) (lf 136352529055822) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 9297942734051098345516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69826438324303) (lf 9372081002112122585152) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5972877333) (lf 1116978477548462108) (lf 6051207674188580175886) (lf 5972877333)) (node (lf 4094074909) (lf 7527046286976412385308) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 7896026214343152943150) (lf 1007711) (lf 1007711)) (node (lf 139104664576181) (lf 1135024762163740750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1035927981531652258) (lf 1135002774548742190) (lf 7231871364596804927524) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 1080949679992717340) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892581) (lf 900818886755680308) (lf 1892581) (lf 1892581)) (node (lf 136905708437736) (lf 1130512367516958732) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 1130533264412213352) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 109962102161480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 925775) (lf 918844280247222312) (lf 925775) (lf 925775)) (node (lf 1117020816129425608) (lf 9150593966940080570422) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 95667109314694) (lf 3211639) (lf 8560181037701221892104) (lf 95667109314694)) (node (lf 105015642742935) (lf 1144030862041055299) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 864785691690139692) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144046262788374702) (lf 8855392028460266979400) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 85837127663780156267462668) (lf 107215269134376) (lf 8560081961807954444302) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 9150368772665060474908) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 7896107279136445759534) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040562678857908) (lf 9371909876321398472788) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 57727649128485) (lf 963869287243235380) (lf 8560181053094384680996) (lf 57727649128485)) (node (lf 4899512329) (lf 9371954881531346681884) (lf 4899512329) (lf 4899512329)) (node (lf 1876069) (lf 963869282075787316) (lf 1876069) (lf 1876069)) (node (lf 14020088513050138345532) (lf 1130494775867523092) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1122313) (lf 3457357) (lf 5534653800828964536328) (lf 1122313)) (node (lf 62126769446957) (lf 1144024264971190339) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1144026463994478632) (lf 14430150867) (lf 14430150867)) (node (lf 68727060930637) (lf 7822338327135587500096) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161207443) (lf 3408255) (lf 6493920523659648335884) (lf 14161207443)) (node (lf 450601) (lf 1144037461594194016) (lf 450601) (lf 450601)) (node (lf 66526963769431) (lf 9298077842039919706156) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074417) (lf 1008918473160114252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 303139) (lf 136347495456808) (lf 91269397528596) (lf 303139)) (node (lf 1663171) (lf 7896026204447548293148) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 1144009971320078382) (lf 14832803997) (lf 14832803997)) (node (lf 140204444672183) (lf 9372081014206750490710) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8633859947400709554314) (lf 1144021519816441908) (lf 9002902911963730853926) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1116987273641295912) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8855446060660679245876) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443547838) (lf 1130500274633703462) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335435) (lf 3522841) (lf 891820483057057819) (lf 1335435)) (node (lf 130303739076749) (lf 900825483422752832) (lf 8707836088069808390212) (lf 130303739076749)) (node (lf 100344827939107644646129676) (lf 954862082686615592) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 7822320307239519846454) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3490139) (lf 7231799291609604079624) (lf 13624500363)) (node (lf 12282388627) (lf 116561319460942) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 1117024657037197352) (lf 121510599237781) (lf 121510599237781)) (node (lf 130307497500845) (lf 8855401031261475225664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 85767142006812) (lf 7969876222341210996748) (lf 1237015)) (node (lf 1564851) (lf 918820090991149084) (lf 1564851) (lf 1564851)) (node (lf 136904298930389) (lf 9298167914032467279916) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727597867093) (lf 9372026965513663807564) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 107762206408726) (lf 8412526040113556504708)) (node (lf 8412670172895966150788) (lf 9371846795140289593372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101305049) (lf 9150404814656219037748) (lf 15101305049) (lf 15101305049)) (node (lf 8121147509) (lf 1130531058946473992) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 1130534361642156102) (lf 11074084997)) (node (lf 131403519221931) (lf 1080969474624847936) (lf 130856380121176) (lf 131403519221931)) (node (lf 5302181903) (lf 1135007169977434152) (lf 5302181903) (lf 5302181903)) (node (lf 108807751456828358694338600) (lf 963870381587415094) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552966797) (lf 3178861) (lf 9002758780282980319240) (lf 112711552966797)) (node (lf 134152566751380) (lf 139646433083459) (lf 134152566751380) (lf 134152566751380)) (node (lf 65426915254295) (lf 7527082324569524437036) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826438094895) (lf 8265060189303468556360) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 172041) (lf 1144000075715338268) (lf 82472901722126) (lf 172041)) (node (lf 8389107741) (lf 8264916049926136627228) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 9371765740242601426990) (lf 1827037) (lf 1827037)) (node (lf 139104933028021) (lf 1135030259721961550) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 26940786663461) (lf 864790088998453300) (lf 8707610890496253411364) (lf 26940786663461)) (node (lf 4899528773) (lf 7896161312436369653788) (lf 4899528773) (lf 4899528773)) (node (lf 1876131) (lf 9150485879449511854132) (lf 1876131) (lf 1876131)) (node (lf 136905574121688) (lf 1130534357749841932) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 16846225512) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 954873077803057219) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096333) (lf 1008916274136809512) (lf 7584096333) (lf 7584096333)) (node (lf 16040960235) (lf 9298276005921082507318) (lf 16040960235) (lf 16040960235))) (node (node (lf 122889) (lf 3449251) (lf 118756383326216) (lf 122889)) (node (lf 1107989974220161190) (lf 1080981565829988419) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 8855301941074556616748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129856946281) (lf 9150548940839411433544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120956816359564) (lf 112161125400616) (lf 9076689875064563744782) (lf 120956816359564)) (node (lf 17114325167) (lf 7379508363183486566428) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 7822338317239982850094) (lf 6241820749) (lf 6241820749)) (node (lf 69827109511223) (lf 9371954912317672259668) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 3288670217) (lf 1008905279020490804) (lf 8560262117887677497380) (lf 3288670217)) (node (lf 7047159881) (lf 9372062967922403770396) (lf 7047159881) (lf 7047159881)) (node (lf 7047258149) (lf 1135006070466002996) (lf 7047258149) (lf 7047258149)) (node (lf 139105000128732) (lf 1130533258775068692) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 598025) (lf 3178833) (lf 8559919828922833928200) (lf 598025)) (node (lf 7583703081) (lf 954875282128011340) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 136347495546920) (lf 14430134419) (lf 14430134419)) (node (lf 110016824881924623630630988) (lf 9150503900445091135552) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3557007381) (lf 3539327) (lf 6051207673089068548108) (lf 3557007381)) (node (lf 532533) (lf 1135039058432458864) (lf 532533) (lf 532533)) (node (lf 8120901719) (lf 1008900880974069804) (lf 8120901719) (lf 8120901719)) (node (lf 1085498367919587504) (lf 1144026463994495052) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1351843) (lf 139646432993320) (lf 8560181044298291658772) (lf 1351843)) (node (lf 46734412128261) (lf 9297978754052024352796) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 8265105211006091182126) (lf 1826911) (lf 1826911)) (node (lf 140204310421719) (lf 9372063005305799114848) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 59926672416781) (lf 918834384642531382) (lf 127554489745446) (lf 59926672416781)) (node (lf 1044945627757707400) (lf 819750793317302312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15369543845) (lf 9150666023434607001652) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 1130531060959739942) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 16845684774) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651596) (lf 1008906378532118582) (lf 108863462883376) (lf 90673421238059478307651596)) (node (lf 5302231115) (lf 963865983540641832) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 9372080995515052818484) (lf 7047274567) (lf 7047274567))) (node (node (lf 109960357789828) (lf 3424597) (lf 7969633025762309292040) (lf 109960357789828)) (node (lf 132504104607917) (lf 1008918479804039244) (lf 132504104607917) (lf 132504104607917)) (node (lf 48933972254741) (lf 1080980466318344232) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104127639757) (lf 1008911876090347584) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117108525670547) (lf 878297595318222876) (lf 6493992581253686394892) (lf 117108525670547)) (node (lf 8120705065) (lf 1144050655733727352) (lf 8120705065) (lf 8120705065)) (node (lf 8120901717) (lf 7896161321232462676012) (lf 8120901717) (lf 8120901717)) (node (lf 7852679219) (lf 9298113888429124780108) (lf 7852679219) (lf 7852679219))) (node (node (lf 29140078370853) (lf 864785690951942188) (lf 7305649325995941199894) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 7822284264148849655836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8523604055) (lf 8855446057362144362542) (lf 8523604055) (lf 8523604055)) (node (lf 140204310192311) (lf 138005084799003) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3490077) (lf 1130531062973005892) (lf 1089541)) (node (lf 1062946280693858444) (lf 105558351282211) (lf 130855037943876) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 1135006070465789992) (lf 121509793800333) (lf 121509793800333)) (node (lf 15503777959) (lf 9298059833138968330294) (lf 15503777959) (lf 15503777959))) (node (node (lf 3020136461) (lf 3440993) (lf 7305649318299359805448) (lf 3020136461)) (node (lf 64324987412517) (lf 123151745400899) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 6715398563727063498796) (lf 134705007206549) (lf 134705007206549)) (node (lf 9298240007368015970476) (lf 9150593972437638709312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12282159239) (lf 963856087936163868) (lf 8707836057283482812428) (lf 12282159239)) (node (lf 2056363) (lf 1116978477548240924) (lf 2056363) (lf 2056363)) (node (lf 1117012018962530504) (lf 810743595673223214) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 112434676557187077582389300) (lf 1008922871206674510) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88859811120682653817520134) (lf 864786796906020910) (lf 9076843001849941131286) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 8855355975473992138780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827459) (lf 7822284277342989189172) (lf 827459) (lf 827459)) (node (lf 8121131113) (lf 16845438984) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 1130533263338471512) (lf 11074183301)) (node (lf 131403519221903) (lf 1116999922857476160) (lf 134155988795496) (lf 131403519221903)) (node (lf 6510207053) (lf 954868679756480552) (lf 6510207053) (lf 6510207053)) (node (lf 136904835915977) (lf 1144014369366589494) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828892453707908) (lf 3482023) (lf 8781442887394336833544) (lf 918828892453707908)) (node (lf 3691307031) (lf 1008922877850550356) (lf 3691307031) (lf 3691307031)) (node (lf 103367511432038389123694614) (lf 819749695416352812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192058031) (lf 954873077803106376) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 237595) (lf 95668450738216) (lf 7969732108252646506510) (lf 237595)) (node (lf 4228309039) (lf 7084333436405832597532) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 7896071250339426730030) (lf 1827019) (lf 1827019)) (node (lf 139104664330421) (lf 1135043453861691470) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 26940786663433) (lf 918833285130780707) (lf 96768029491236) (lf 26940786663433)) (node (lf 7047028807) (lf 8855401011470265925660) (lf 7047028807) (lf 7047028807)) (node (lf 1990891) (lf 7896125296833490157620) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 1130511268139532302) (lf 2089211) (lf 2089211)))) (node (node (node (lf 10134610055) (lf 3293509) (lf 1130538762373087342) (lf 10134610055)) (node (lf 3288719401) (lf 1080973872671359048) (lf 3288719401) (lf 3288719401)) (node (lf 925769) (lf 112155421147176) (lf 925769) (lf 925769)) (node (lf 15772246187) (lf 7896107289032050409536) (lf 15772246187) (lf 15772246187))) (node (node (lf 401417) (lf 3416479) (lf 134149546344456) (lf 401417)) (node (lf 4362526773) (lf 1080987066810892384) (lf 4362526773) (lf 4362526773)) (node (lf 9076798001593970114710) (lf 7896107278036934131756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7584210993) (lf 9371954905720602493000) (lf 7584210993) (lf 7584210993))) (node (node (lf 1826959) (lf 123151745089571) (lf 130851414065166) (lf 1826959)) (node (lf 12953567408) (lf 8855247889082935050268) (lf 12953567408) (lf 12953567408)) (node (lf 8389369885) (lf 9371864819434403758126) (lf 8389369885) (lf 8389369885)) (node (lf 69826975031351) (lf 8855446079352376918102) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3154485291) (lf 1116991674574110772) (lf 9003074047650059616292) (lf 3154485291)) (node (lf 128106595147973) (lf 864785690750451752) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 9298113875234985246772) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529086) (lf 1130512368188047382) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335429) (lf 3358987) (lf 1130531061630828592) (lf 1335429)) (node (lf 130304007577771) (lf 1116992774085738550) (lf 129754184122416) (lf 130304007577771)) (node (lf 1053954476615417994) (lf 1135002771930857512) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798663) (lf 8265006136212335362102) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 3424599) (lf 6051198663690790535176) (lf 1006739467)) (node (lf 131954281685166) (lf 1117004870861127756) (lf 131954281685166) (lf 131954281685166)) (node (lf 102762089264516544363790356) (lf 1080981565829988392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057823949) (lf 1144019866924728384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136348821) (lf 819740898585133084) (lf 8560027917512914272268) (lf 117110136348821)) (node (lf 499755) (lf 1144052852273938499) (lf 499755) (lf 499755)) (node (lf 123709622509781) (lf 8265105209906579554348) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443662515) (lf 9150548943038434689100) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517413499013) (lf 94568939372588) (lf 90170020102166) (lf 99517413499013)) (node (lf 117111478853765) (lf 9150449837458353291292) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843423) (lf 9298276001523035996206) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 1130500272620437512) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 13153894427) (lf 2483134469)) (node (lf 61026049777679) (lf 954868685058244672) (lf 9076843028238220197958) (lf 61026049777679)) (node (lf 1062962225558880396) (lf 918834384642424872) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500738633) (lf 7896125297933001785398) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81000834017453136196747268) (lf 3162467) (lf 9002749773083725561864) (lf 81000834017453136196747268)) (node (lf 64324987297813) (lf 131954482479182) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 8264925065921484406828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826572574799) (lf 9298239982621621616704) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 963870385950048390) (lf 1080953531236483100) (lf 6051198666989325418510) (lf 963870385950048390)) (node (lf 4362575901) (lf 6715389547731715719196) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 7527091332868290822190) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 1144030862041055310) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 127005338427527) (lf 1080959579020197934) (lf 134150485868566) (lf 127005338427527)) (node (lf 127008023044231) (lf 954848888547295260) (lf 127008023044231) (lf 127008023044231)) (node (lf 876611) (lf 9298023803242437673012) (lf 876611) (lf 876611)) (node (lf 136905775456473) (lf 1130494775330652172) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 14496235547) (lf 2617319431)) (node (lf 131403384938639) (lf 1144019866924638272) (lf 135255768875116) (lf 131403384938639)) (node (lf 647241) (lf 1116998268757737512) (lf 647241) (lf 647241)) (node (lf 136905372803273) (lf 9298122883533751631926) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5301985295) (lf 3277173) (lf 8560172030501967134728) (lf 5301985295)) (node (lf 100617327796375) (lf 1117009268907638868) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 9297978762848117375020) (lf 122610110881991) (lf 122610110881991)) (node (lf 1144046262788374758) (lf 1117002666804363336) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10478164980977407000588) (lf 100066497314856) (lf 6494001589552452780046) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 7822203199355556839452) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 9298023799943902789678) (lf 2056395) (lf 2056395)) (node (lf 9298276040563618382004) (lf 8855401042256591503444) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 57727112241161) (lf 954862087988478004) (lf 8707745998485074772004) (lf 57727112241161)) (node (lf 57729259986953) (lf 8855446047466539712540) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 9298077846437966217268) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 1130538755930636302) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 16846340214) (lf 13355901063)) (node (lf 3288703017) (lf 1117002671837872200) (lf 3288703017) (lf 3288703017)) (node (lf 5839167571) (lf 1080976068271767592) (lf 5839167571) (lf 5839167571)) (node (lf 68726792478797) (lf 9298059838636526469184) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3539325) (lf 7969633027961332547596) (lf 12013707411)) (node (lf 4362526761) (lf 1135030262339436640) (lf 4362526761) (lf 4362526761)) (node (lf 66526426882133) (lf 8265060173910305767468) (lf 66526426882133) (lf 66526426882133)) (node (lf 7584161841) (lf 9372062992111659581512) (lf 7584161841) (lf 7584161841))) (node (node (lf 1843393) (lf 131952334995496) (lf 7969732111551181389844) (lf 1843393)) (node (lf 680003) (lf 7527091322972686172188) (lf 680003) (lf 680003)) (node (lf 15101304989) (lf 1080959575597367342) (lf 15101304989) (lf 15101304989)) (node (lf 136905775538359) (lf 9372026971011221946454) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15772000427) (lf 1135006070465912884) (lf 8560081975002093977638) (lf 15772000427)) (node (lf 128106595147913) (lf 963864884028997672) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 9150548929844295155764) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388927) (lf 1130494776941264932) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 1130538758212337712) (lf 1335431)) (node (lf 97318390243469) (lf 1135007169977540662) (lf 8560181070686570725444) (lf 97318390243469)) (node (lf 5167947789) (lf 900818886352863272) (lf 5167947789) (lf 5167947789)) (node (lf 16577798375) (lf 9371810780636921724982) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3391835) (lf 7969660047360073564168) (lf 13624254603)) (node (lf 12282405043) (lf 1144026463994478659) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1117015860944044072) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507057627309) (lf 9298113881832055013440) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248530) (lf 900827138327379996) (lf 7969786150348663422988) (lf 954862087519248530)) (node (lf 516123) (lf 819740897712603164) (lf 516123) (lf 516123)) (node (lf 136904298930391) (lf 9371909854331165917228) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056519836713138) (lf 9150593979034708475980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026919682631049378) (lf 963864884029186092) (lf 9076590800270807924758) (lf 1026919682631049378)) (node (lf 7822338331541218279556) (lf 7896107269240841109532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843297) (lf 7527091336166825705524) (lf 1843297) (lf 1843297)) (node (lf 2039929) (lf 1130512367248523272) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 1130522267014070342) (lf 4630814725)) (node (lf 91277957943850287122137102) (lf 1008911880586788928) (lf 9076843038133824847960) (lf 91277957943850287122137102)) (node (lf 5302214727) (lf 1008906378532012072) (lf 5302214727) (lf 5302214727)) (node (lf 108807751488355205487820872) (lf 9298077847537477845046) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95118293049477) (lf 3309923) (lf 7969741112153366380552) (lf 95118293049477)) (node (lf 134702322458773) (lf 138546787237955) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 9371729710346070769708) (lf 1761367) (lf 1761367)) (node (lf 69826438324271) (lf 918844280381472840) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 188425) (lf 1116999920441557020) (lf 7305586271203111387150) (lf 188425)) (node (lf 8389107765) (lf 774704903049543708) (lf 8389107765) (lf 8389107765)) (node (lf 778267) (lf 8264961095818015064110) (lf 778267) (lf 778267)) (node (lf 134706483601589) (lf 1144031961552699470) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1035923583015338118) (lf 1144009973803499566) (lf 7305658340891777351716) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 1116978477548552220) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925349) (lf 7822320306140008218676) (lf 1925349) (lf 1925349)) (node (lf 136905708437720) (lf 1130522263121756172) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 4764852231) (lf 3408193) (lf 1130534363923857512) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 109956397858883) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510190665) (lf 109956397858856) (lf 6510190665) (lf 6510190665)) (node (lf 1117024664621465800) (lf 9298167919530025418806) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1006739465) (lf 3228023) (lf 9002902895471056437256) (lf 1006739465)) (node (lf 135802505322663) (lf 1008923970718318659) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 7822284272944942678060) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144046262788341934) (lf 9150539933640156676168) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10537312397) (lf 109962102112296) (lf 96766553096206) (lf 10537312397)) (node (lf 1564855) (lf 9297942725255005323292) (lf 1564855) (lf 1564855)) (node (lf 6510321741) (lf 9150485876150976970798) (lf 6510321741) (lf 6510321741)) (node (lf 2023543) (lf 8855446078252865290324) (lf 2023543) (lf 2023543))) (node (node (lf 2751766537) (lf 963869282075697204) (lf 8781541981979301953572) (lf 2751766537)) (node (lf 57730333745221) (lf 9298239962830412316700) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 1008905279020580916) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 1130500273425743892) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 73735) (lf 3539277) (lf 6051162634893771505672) (lf 73735)) (node (lf 7583703085) (lf 112161125417036) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 117653516173352) (lf 16309199059) (lf 16309199059)) (node (lf 68727060930605) (lf 7896125303430559924288) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 945853788350218387) (lf 3441023) (lf 8559955859918876213260) (lf 945853788350218387)) (node (lf 8120623145) (lf 1144037459110920259) (lf 8120623145) (lf 8120623145)) (node (lf 6510288983) (lf 9371864818334892130348) (lf 6510288983) (lf 6510288983)) (node (lf 132507057856689) (lf 1080976068271784012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 319523) (lf 136352529055784) (lf 96766955749396) (lf 319523)) (node (lf 1728707) (lf 8264961085922410414108) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 7896161322331974303790) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 9150666047623862812768) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1417261) (lf 864791194952532022) (lf 108862791794726) (lf 1417261)) (node (lf 128107668906121) (lf 1135001672419213352) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676901) (lf 9150593965840568942644) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 1130511269750145062) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597579) (lf 3375389) (lf 1130512371275055172) (lf 1597579)) (node (lf 792728653582860428) (lf 918839882200645667) (lf 9002983993249698086980) (lf 792728653582860428)) (node (lf 130305886871749) (lf 963869282075574312) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911047) (lf 7896107283534492270646) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820592747806859) (lf 3539291) (lf 8559964864919107715080) (lf 909820592747806859)) (node (lf 16308953267) (lf 117653516173347) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1135039055815114792) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104127393965) (lf 9150548936441364922432) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838921751) (lf 107212853329948) (lf 107761535320076) (lf 5838921751)) (node (lf 1564843) (lf 85767141785628) (lf 1564843) (lf 1564843)) (node (lf 136903762026697) (lf 9371954890327439704108) (lf 136903762026697) (lf 136903762026697)) (node (lf 68727597867061) (lf 9298276018015710412876) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1368103) (lf 1080971124496269356) (lf 8560181045397803286550) (lf 1368103)) (node (lf 1630279) (lf 918820091125661724) (lf 1630279) (lf 1630279)) (node (lf 123709958095064) (lf 9297978767246163886132) (lf 123709958095064) (lf 123709958095064)) (node (lf 66528440295513) (lf 1130533257969762312) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 1130538759688732742) (lf 13221568645)) (node (lf 105015240155303) (lf 1080969471201927232) (lf 134154915053656) (lf 105015240155303)) (node (lf 7449731087) (lf 1144014369366392872) (lf 7449731087) (lf 7449731087)) (node (lf 108807751488355205487591464) (lf 1008906378532208694) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 774704907278172292) (lf 3195245) (lf 91268592222216) (lf 774704907278172292)) (node (lf 1098977826827436180) (lf 139651063988302) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 810742496161595436) (lf 65426780905495) (lf 65426780905495)) (node (lf 110620845065368920025317422) (lf 8855355999663247949896) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972860937) (lf 1144021518205829148) (lf 6125057700878335901710) (lf 5972860937)) (node (lf 1564735) (lf 9150359765465805717532) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 7379562416274619760686) (lf 1810643) (lf 1810643)) (node (lf 136905641205973) (lf 1144037459110920270) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2751782949) (lf 878307492533633076) (lf 91270471270436) (lf 2751782949)) (node (lf 48933166964805) (lf 8265096193911231774748) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925351) (lf 9298059832039456702516) (lf 1925351) (lf 1925351)) (node (lf 2056315) (lf 1130537656284774412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1130534364192292972) (lf 9597689991)) (node (lf 1450033) (lf 954873085252239432) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 1080973869248479272) (lf 794701) (lf 794701)) (node (lf 15906726091) (lf 9372080996614564446262) (lf 15906726091) (lf 15906726091))) (node (node (lf 401423) (lf 3187075) (lf 8781695088973470040072) (lf 401423)) (node (lf 1107989974220161174) (lf 1117010363385823299) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8191327264458147414166) (lf 9150449846254446313516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7584211053) (lf 9298122893429356281928) (lf 7584211053) (lf 7584211053))) (node (node (lf 1237135) (lf 112163272884264) (lf 108861181181966) (lf 1237135)) (node (lf 2089151) (lf 7527082315773431414812) (lf 2089151) (lf 2089151)) (node (lf 8389369941) (lf 7896125293534955274286) (lf 8389369941) (lf 8389369941)) (node (lf 66528440148023) (lf 9150666041026793046100) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7046832169) (lf 1008913530995081268) (lf 8707836070477622345764) (lf 7046832169)) (node (lf 5973286921) (lf 9372080982320913285148) (lf 5973286921) (lf 5973286921)) (node (lf 7852630117) (lf 1144013269854961716) (lf 7852630117) (lf 7852630117)) (node (lf 139105000063196) (lf 1130538756333289492) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 4899282953) (lf 3211601) (lf 76974940848136) (lf 4899282953)) (node (lf 7583834161) (lf 954875276826345539) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 138546787237928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110016382146554406048989228) (lf 9298077853035035983936) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5704491029) (lf 89620666974236) (lf 6493929530858903093260) (lf 5704491029)) (node (lf 8120705077) (lf 1135039060579942512) (lf 8120705077) (lf 8120705077)) (node (lf 53332287332425) (lf 1080958476085739564) (lf 53332287332425) (lf 53332287332425)) (node (lf 132507124990128) (lf 7896161338824648720460) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1368227) (lf 139651063988264) (lf 9002983966861419020308) (lf 1368227)) (node (lf 97926681115943860034904130) (lf 9371765730346996776988) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510338135) (lf 8855401021365870575662) (lf 6510338135) (lf 6510338135)) (node (lf 140204310421687) (lf 9372081019704308629600) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 59926403915789) (lf 107214598160438) (lf 129753513033766) (lf 59926403915789)) (node (lf 8560262138234951729288) (lf 864786790262095912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9003074085041038983332) (lf 9298239976024551850036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 1130533259983028262) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p38333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c0d353b186e201149d853b98c1e4e1c9a2c17726894ede32d867ea76b055c06053b384824bc29c3d38710e14ec62148398884f109c2108550a75f055c02080c0a75b1dac2e942d780a2183a168c2d105ae0ca246dc85311b522c647088b10b654c7698e86a4837305fc0dc53ab8ed22324469c8df11a54ea630c83e70bde19529d3c09301a94e960ab8114a74705dc02793458c224d129d0c65d0d494e7e1b4802b07094e7632e86d2a7371bc430a86d2a7270dc49c9537fa6fe1a829ccc1f306514e5e0bb8611059a069a9c9c04927254e560bb8613034d4e4e1f8839aa723055c02093148c1f0dac30784b9074d4e3e00480190bf2127c1cd538d841a0ca29c5c15702e54e26431886ca70f228441d53858a8e10aa9c1c63d074a4e0643588b8a6ff171c3a5532d86d21794242838489cb0dcc1f4932c89c7138c2a284e4a59f01c4967537d88ea13829bdc70b0bf2174a9bcc48707094dde2fc849f265d20de1b8883685c701040ab934c85c30b8418e82e2a63705d498d53758e960a6c355537382ee0b240e681a711e218fa9b8c7f50db10ec61b983b0a6df0fdc045536d80d60ed295ac07125694dae01c80830026030a97ac77525e94da617d8754a6cf05f402181948eab0c2c1828dac8e9f03b408946ab8eaa16e43a746a78d5616dc35353658ad610d29b1c7c10ac602ac984867b040e23ae4758843918e210a9b0c71f0e423a5a9afc6070c7906762fe819c893312642a8535d812602fa9adc70b0e994d661aa82da9deb115423484611de949de11a87c324ed4d5e0558ba4a6ab043c15e53538cba1aa23c9c09301851e3e3c785c10f2506ee31281baa6a303540f6809304494d3e1b885690ad60e729a6c09301814d2e23b8716a69321b4465c8e111954d1e0c081ed00494d1616481a6a687005c2e953418c260e961b583a4919f0dac02e83a6906320c4462c8c5119d4cfe14b8328a67b012408a533b82fe18842e944cd81ea133423f53398c764cde0d288f18dae22e243ec86b10f9220e47888f311054cd60f58252a667114c7665331891a23a4443c8dd110d4cbe1b883f3265b00fc1cd532b8ba61f243888550a6531854328532785f20c247045325800e20ac46f87fa91cb05d4957818c900b23944029323914a16621c1c369070521ae46f886aa6430b24616418982ea06223e8c7c10fa14c7e03080848e1b1f24386482f86d2176c1e9838290232044417531d841e0ca2386c70d0aa14c6e15585dd0066062a98cc5db07ae18f298bc7470fb94c560768114818f16541af87f6818b031400580c6a60f4c1c2cc53138ae20e2421653118f8e16443c387f4a61f193c381530d86a61f1c3b587f4a5cb0d0c972530b8f861d6c3f25309867619ec3ea530786c622a4455885a8fbf1f1c1a9858d0fea18742b687df0cba045a982c58d26014c0e3e285730e761f82980c7c706a61fda08dc5770fbd045e3e287dd0fbe1c2c2f985d2811b045c006811a81170234004808a900301241cb47ff800e20043ff52ff8cc6103a1dcc06f07714bf63e3876b0fea151438b52fba4d6228a40dc8dd10350ee61b984db0c460ee297cc5ef07294bde37286030c7d4bd61ac87f2a5e7128c29252f182fe186c0db52d9800a000496c52ef853e0ca2976c57108614bae3a187b8a5d30a5c16e52e780920462972c33106c5496e92d8ba901562cfa971c37102fa012c01252e188ea154296fc5f5084a0e7296ec5fd00960e62433c8a110cd20b6470882ca5b7186496b4835808e0adc08c4803900620d211fc23f04720ca296cc5db0c7a4aac1c243b386e60eca96bc37307694b5630f862704a94b3e1b992cea5a717dc35247cf8f821f3a968c65d0d9d1fe63e381bb0c4218943fc52cf8c4e0ed2966c62503714b2e0a58172a59304340838024a58f15c425652c586e60ee2961c3730c4e0ee2960c17f0c4e06ea95fc697085d204646c881090f323cc43c48c191b2230295ec70b0e954aee2b5842ca57315b495bc7c50fbd218e4708862a56b189c0dc52b39146222e479888a90f720844524809901221ea420c8e710814ac693688a4912322ac4484807900e223a957c867114220ca3f9c7c70fe54ab631e92ab90c6238445d52a98e3e0cdc3e952a78cba1a8a952c61d0d9d4a8e0f582548cb316d43c646578cae16d432c52a18b82171c367529f8b6a16dc367529d901623b294dc0a10cd64a4a940c33925014a6693588e2a52f1f0c2c486af0fc94a3619a928ca52b06040c18328a52707ac11152658f861abc932529188161542947c7c50d3e1f8242ec7c110b94a363e085670e3e1f4a945c8571043239c410528986ea0ddc2a8528789de11bc248528588de1312941c677040d4a062b386770fa949fe14b927c97370cc41978b9aa4fb07ac194527b828e159c0a85279a4da215a42ec5670fa520de2fc839a8daf237c41b46d58daa16fc36b480d901a2172457c7c30b121faa3fec7fd115e16ca93bd2730fd549d611a927391f2212e463884a908f23cc423527181da0092937c475095d49b647388e4a4d723cc47852698142088a933c5b31172237c4575265868a16243f5926386c6498647888f310a9497e1a1832f028e098c1b180a710b6054c405c80b104d497641088e71029496e05380a919e549660a3855b065e054292bc4090855495678c84471e81) (ReplayFast.packedGroup 6 0x18f445d88b910c64c649bd8061278244528ddd1bb229951469508794a377022c88384e907f20eeca2891bb236e10f402b8607074a21ac45c9463237a036c882821b08524daaa32c56d0fc15146883808b09d20fe401f94510106018495654518116441c27483f9007e020c0309450a8c7175c3748636a8a350ec1dd81cd231e0b1ca28531980aa1b5c43593bb2832461a883d1bf01160fa403283ed220e45248a393192285518630f92c4a63318240e693191176218c9bd93c121d9517e09a90f2a20f441c03281cd288f4f04a23545d909e207a883c08b07760fa41f69106a55b04ec8c5510780ca020c01c803b255a441aa2dc5690959516645c941aa8af1bbc8e3545587da476aa29d41b23a1514602a93e7289f20ec438941923b551362b5842aa897104420a80c30436477aa24c0db2229511e06d910ea55b4ab4a22c0db22194ab60a0916d21e645c4304937b0bb61ea495654438bb61ea40d3510781b64422320d1c3238219048835441821203daa1fc5d90f4e18f29bdc03126f545be099813b22dd50f601f85ef073150ee304861323a950e614b82baa86f04ec8e95435807e01940425433853203daa18c063010d4f4e30b87ab27a550be25694018a9610b2320c03126f6181ca00463f80c64c222d0c6410b4218fa41bc4a9106d50b603283b291cf1e84473528380ca4a0aa15c59502d150a6205809ea84f1ec4259542581be036c883542381b6442aa10d2ab2835507ea0d85db006a22ec4318384a83b181c1d2541b8bb618ea9f6c61f076d4f5e9a0938727294dee20b882ea6e71ef438587ba805b00b4243841707014c5e98b9340a6d317643d38640a6c717d41cc5337873212ca8ebd14b228a10fc8eb531da5421e2a8a5c43d0876452a98bc873107a0692985d30b238607148dd530b839a077c8d9530984864c1631081b6a3930f441e291c8a553189c1db52838c320eda940c5f3263923ce30e93ec91cf18249b946e58c121b92470c5d727ad237e304933691b30cec9b147f982fe1fe2463c33b250522de16488e0916b0dc49bd48b386c24da2455c7c1261122a63e293168fbf1f7c98248a18b0e4c2a0a8c14702a11f5e3e087d6831b05d40c6418b82ea062a0a9c14702a505560a38154829b051c0a6414f828e053a1bfc36906fd0e061b48380870f0da41c341a982ee06a21d3c36b074d06960bb81a48fcf1f0c3f347ed8f861fb23f4c7c30fd11f963e187e4913f1f04940485f8f824aa23e9c7c10fa50e8e1b583a287530dac1d447d58f821f523f5c7c30fd512961eb84a49053217c414481d90be2072407c8ab101d227645588a890e322844384875918e21d240bc8c7102d1fee47387fa8637239c18d484f91e6213a048c8f30121220646c8880800f237c00345b3916e16ca44dc8b50b65226645985b28a77227c29d4897913214ea44ac89b0a75213e44a853a901f227429d47fb912e14ea18dc84f063502464078090800f1fec00354198c26017421e83a4a82f187c1d853d180ae4f42a0ac06127814e5602e939485af0f3416b536d86e64db20cec17d03394d2e3e4934a899b0ddc266534180ba4d0297fc37525fd046e3e2811aa637076498d480186e2200296fc37125bd4be61b892f88e2f1f2438b41f5830207d23f8c7c70fe11fd63e387f48fef1f1c3fb41b782fe06da0dac17f0369103e1ba840e833705f40cd419782fa065a0ccc17d033106ce0bf81b2872f0dc41cb439d86e20e72334c7cb0cd11f763e287dc8fb71f143ed43b786e60eda150c183054111fe1bb847e832b05f40ca47e18f8a1f8242ec33d10b90e661b88398872b0dc41ca52cd80da4b329eac62327a94ece03493b2a6230d6498840c78f8e031a960c07125814b761b892dca51f15dc947541380ae017489f541186460c7c16e540f8db61b3a9f5c3d727d5168e2d186bea7d31c2c3ca41a78c1205dc9f481a6a81b018c0bf8241036d502e3bd87b88dbb1b7431b540980ca4b5a252c0350949501e089801b017d1b960e486e4a80b187c96b54038cba1a82a00d38907494ffe0318082a7fb020c9fdc03f07f14ec62fa93b0a4ff0a3c93e829090a70184041485186aa49fa413c827063622ac428483d90a620f29ebc1df27ad4eee0e693baa7f312dc09753f7881610c299bc1c902ee4bdc1159336a7eb020c99cc00b01a91b960bb822b0dca4ce29f9c8f10c754fc6097800d01054fbe30e865d0ba54fb61b8870b26f61b2c3ca53eb806a4c6495584a4a7d323c431e52cd82fe0b649665381a70218ea9bcc8a5110b239c44244a586d2176c9bc4499894a12621c2c36907094f9e0bb81a6a77705dc30493ba837701b40bf82d903754f962b4859e91bb1304447c53b111e237444c53e380d64b129f0c5db0c061b9431d53df8cbe15429eec3890a494f6e03892c2a7b34aac9af53d78dd618ea24bc4970aa14f561b9806f09b60eda9e5c571095d23860e5804f0c221e749e548bf91c222fa461c8d911854e4e2f784a127252136479884d06354f4e385878aa7a3183422183a4a79f171c36953cd807602121dac3730c320fbc1da52b582fe4ad29e5d3450e0a236e3b488db107912d63bd82e0896312c429f84b4a77301749dc53c98ef6138a1cdc37107354f1e01d8082a78b16dc36953c38a96151c26e53c18072020a9dfc5ed0ca94ef601c8084a777)) (q (ReplayFast.packedGroup 6 0xaf2a3ec71d0e3e36daa3dc695256d514630e9450a8f318743c554778d7a1faaa3ac0fd02a151ce1918220a8e311d4255546f8abe1c743e9546d8e3a2172a35c80f11f551a61a78258892b12542a854678ece1fa2a2fc34928b31d743f44295852a2132199c3330aba02b40818154a8af4a7c30a86529123224447d54098c465022a2ac7570fd1514e2fd8196a6c712ac0249362a89f128c355544b808e0652a24c5f1032d511e03783b2a88b00f40cc528387de4a0aa1dc037262e4abc996527180ce49c2a1bc6130349509699f8750a84303bc150541386be1fd29c4c45508c24e22a02c58d0fe94ff60359404a20b01a488253cf8b824f3a9ecc04303314f5e2f89328a7130e0c9c49340899f17f426753d18e1e0a828c2c5fd009646129ddc1b710a206e29dac0470bf60adc0cd53a7911a13029d2c5fd00960e7297fc09725fd4e0e0fa8328a70319940fa44cf80960e6a264c4cf0992154221ac22f0869476e30186e30876476a41bc049106d4c5e1569316a63f01bc96d531d8bd20e0a98bc5e703154c162048668a587186432952ad852e0b7a8f3c06d230d478e31381b6a3b74e041d251d587064aac31d51d387ee00f498f51cd80b20b1c9f34897910e225a8e0c5fb033545368a688baa37b0a5c1aa82dea36f00f404451b58b6a06628c6c5f10331462643488030315461e30d85f1230b06e40db819b10a206628c1c5fd033545c62fe8198a2df085c0cc43b580ca0ed28b6c03d032945a603292daa29b20b40c5514b807a020a897c24701a9444e12393a6886b18240e781a4885f10bc2a08434a21f184c02e822b08764c5a885c6970df944262ed93d926f54416127930490df50849bd45a386ae0b7a24ec607117622e4431886b105e112c1d24497893a125a2d0c72f0ba500b68a6802d00c6022c1dd85a107ee0fbc30d83f5036e08a49e080db284a4f1c041910b2212443488290f3004e10f430693d1090e21b4437886311860e041c284610b45220641481528c830d341b346338b321fec45245a19102022c1dd802d00c644bc88783f323ca015c21e8607074a21ac45c85a10c6619040ef94528c671bbc31991128b43181c1d2886b1172190437781df0b4119069e08640a21f44bc02b843d005a018c04583bb11020fcc9e080db220a44248878607074a21ac45c86e30bb6506c1858636a28f0a5c15c51458c4a06da8a1c173226b055c160512f81165154440511583e6174a440c02d00c6022c44093fca227470c8e08607074a515c4359458a22312a41ce51078c0e176c9c1510580c64c249e09110910300b403192c290e7199441ec09503e900b6016914c8353142c0d443a38c3a4c72016c0df005a471a0d4c4f71ed503ae94f932880ab18542f586f10ca100b68a6808b077622041fb83ef07ea00b48db91b9236a10f402b9115230612ec1d1886d10c6036c88280392782004c00a813522da055c9da8115017e1044240821b06fe17848de402d811622041fb80eb23c2022c1fa87970776441c309941910da21cc431883d01b644bc02a802d0076020c0098015283221b443181a902ae4ed405f81150822086c240837f0bc204ec8c641a9827643f2016c7970c265064436886310e620f406d805522d2036ca0c886d10c600b202ac05500c25054429800d004e04bc99682c3222606a42f6822f28924442897d109282a04ec8c2510781160fbc8ed488181d6441c8df843d0f2e022c1dd941910da21bc4318881225e44d48ee83f3239a036c88780392782004c00a93a523c6086c9b580bf0822055c8b8803507021204292859702e211ac36d8290a26b0eec89a941910e620f402b93bb231d44d621e806110a6003409782c3039a4f5a897c08b073e13a41fc803f10a61ea49565107a37e022c0759107225e44d48ea83ed23b944d61dd913507da461c02a944f277544d68e9806527825112897d41501b644341f6910aa20f1ea48ea8065288d43b620a882e81d7022c1dd80eb07ee0fbc1fa9107227e451c8a29143282643b409d9134a1db184c030941510a643b400680270076105c097912f0586121c1c088610dae21ac0d493410452452c30a86f50da64e7414586650449441e04580eb07ee441c8dc91150276460a88ad41501b64412883c08b01d60fdc1dd9107283221b44319437222a036c88680392782505400980152312512c8b78157022a02fc240821b06fe17848ef511581160eeca1b941910da218c21e943b01b6517c01d80830026005488a81570226045406080bf0902104410d837f0bc217948c691e709761d0c799545f81160eeca0c886d10c650dca1d80db005a45a68b4813522e5512637a9328a2d345a401a84870702104420a936b04364632016d45f005950eea0a88530076036c0a090f2805b43f40169168a86f022c1fa91d0a84717b430b87ab0ca1441e04580eb07de0fdc8839415286e461a98cc58f0b3d46ee2c7918b8ad6167a883c08b01d60fbca1140eb81d645323ffc359065103ae8dd910701160eeca3391db06d6015c8df817728765064436887301b6218c41e9319239a443c01c94152782462c0098015274a478c10d80bf02ae45c401a80eb0ffe032c16381a8a74b10542f0837f0706120401a93a522e14c668df941910e620f4a1d9449282a4c62a33c3f323c14c6602a93192776461298cc5db039a) (q (ReplayFast.packedGroup 6 0x57ce20083f9007e214aaf8c853285557be022839cabdb006c09755eb84f209a460455e988060fe403292c4abcf018c0d955e580be50aaaf1c0db2231578605e8172abbf0e2421555dd813207d2aedc27f04e63462aecd4132a96031aad9c5712b65575e30e81ef0da5575635695d38b2a1fc2ae8c72b118a226aae7c10f02b9573636685d2ab9709e413f8c94ab9309a497255c5ab8a36a2ae3c77f0ba5570eacd8da92b8657161848df6ab3b19ecace55c39b520bc4add8d9aab8307bc98255bf817a088aadec0cf1bad56ee3ba941291b30cc445588d911de0c544068362ab730d5c194516f808645baadbc0cf046956d62a5842aab6705ccad8c10f017a0572a66c675299956b628f810f2b5956be2b394f88bff0e2c2ff55ad871212c2ad5c89f0ace4a74a7c55a98ba6567c0d682dcab4f0c8c11255a585620892458c71b1161566eacd8eaaab4719dc90755a1844e08940f5828eab3f1dbc3bc85d2ab3b02ac103559b860a326aaccc235108e2152ac9c1570571168e14b85a2aa8b0a0c0c881eb0441510e36186c70ba54e262339388893b0ef424e45318c125512209c5310825476e1e391daa2130f1c884486f87a621ba1ebc3d72885441e1e09106ab031d0cac954a9869652a2ab3c57f2b011b7630186dcaa8f1764ab3550580a2551aa3ac5892a0910d619a94748293013c21a409182920242a94c3392a51519e1a49466aaef0cf4abb531d806e4c72a1bc05d286d52b62af94aca97f0ceca5f556b856a55aa888c5f9222145c60259170ab2f15ec3ee543d87ea50f2954c07125510676025819ca7df0d4c98093ef0fe954a62b29528ab2b156c19a850b0b3221eca8d410d821a0572ac9c29726a9520619e8567104249b40a8948110b956462af80ff067a0542a33c58728cd563e3b787792a4d56362c683590fe9562e2b094f8aae31594ab855898b061662ac3c57f0ab61662ac2c6c9018d3ede7db8550ab07166497dd2fb0fd156062759284a8271654a09557f880e157429d557d8a5e14b41a2875b29561fa2abdc73d0fb551cea3982baaaf30cc4a3755778ace054aabac4b92271527e0248499293d55ce34f811aaae302a40a953ad8ee24eb2ab7c35f0b2a031c3fa86c5275950ae1af942aaadb00f4a684425883e10942a8556b81de4f42888c04922211b762eb86dc870b00dc2f48384a8870734a214ed99db255ac0f081cf229d55ae8aa81c722a13b66841908503924222286c50d0a1613f476c5569981a09a4627537f8be64dfaab3c6050f3218f2ab2c5190f75558e4319556aac3002496b53f38712100a0d2d3f30349069e16381a6aabf176c1eb86e4aab717a401b955a831300dc2f48188aabb1a5c060534380324d0aaadc383255e0622aacc04f0dc9555e2ed8382aa9b010caa6555588763ccaaa9c04729a1554602594d0aa9f1bcc3108243273954ee37b861b2a7555362fb821d03314b0e37b85eb2585552e30e86d2a9a30864a68554980760452aa3c3c307491d4624f8750aa8b175c0e7863aaa8718dc955937aaa83159c19e87d4a3c701c48f1553f8ace1f52a9ec82911de1f52a9dc5eb0ca554e69e382bca73719749cd55378e5e1c5aa9ac5c70d511d3e024874eaa6701441d355318cba4ceaa97c22f1ab554b62df86a899c72ccc0548ce2aa57134416f48a98ae622a28c2c62700e24612a94c0ad02a5549e341868f0ba554962fa85f30955548e2c9877b02561382a90c57b0fba4adc397950caa3f1f2c3318550aa3b06040bf8252aa37156ca3a551982221d0c2585517824604a401255158b061f0c0a3855b0ff5544e23a8511095954460f88258aa1f0dc41ba842aaa1b1a3434085d2aa171cd43a285d2aa13160ca2c92fb0b3154160f380cf2a093a8e2bf85831d45541e20183fb0c324b12a82c26506961af493b55038ab653e2a2cc34928b154062ad94f910f61662a7fc64529fb0eac1fc54fb81720572104c54b0a8e1382102c209061e0812a7cc339014e054aa7bc57529eb1cec3ee54f388de13c424854f18af64adaa77c32d04c653ba209c5390826123a12dc7730b221fd212bc25b063e095aa77c1e7040d53b6349842aa9d71b24a7254e98eae0b72a73d4e71b7a0bcc6ca54e785fe0b9c71254e586ba1fdaa71c8f70fd1538635e8234a9bf49843f454dd908e08c2a6dc1850401536631281b4a9af156442f54d580d206caa69d3d525520b72a5bd4b711d153462fb8198a99f1e543dd548181f25202199c33906661c9441488ef297d53362b187d4a9971c4423f54c98e265082a63c06d036553168e3920f032f17dc0cb54c38eea1fd20aac84510160552a60c847046951662c19458a97f19ec2b187d69157158c45554bd880a0de421554bb8e7a1f729d0c5f3274152e62998490a96f221c24854b583564d62a59c77f0f0a52c634886850ba5521e2c39486a95f0d143f454898b125222a36c8ef28d952b619b87250fa552ae44884c4910711bc277875b0922220c3f454a98d621faaa53c2970579529639d9498a947151c21854a1a4f21f4aa4fc5f50735527693c87d4a937152c21854998ada1f72a4bc56d28f552562fc8398a92718840da54918d920d7412a806904b1523e93587eaa91b07048f7548b90522222a44c6af0fd5521e3ad87e8a90b0cf42b3866b0fa9520e23a84dea9031c6415e547f863a) (ReplayFast.packedGroup 6 0x892a49cd192b163d5a3fcc35f0b2a524c3fc95d2ad471a4c08d56a1865e55c2b4fcd8b1a3a3cf4adbc1e72b6d51de2c4947689f30e8427c9202ad3b133cb4dc53f0a9610cab4cc82104e65a02b4bc18505815a5662e844f18f15a4e0c1938aad23561464d568f992a5334636568d8faa4a74abb529ba4da20842b3957725361f52b45c53d29455a263e581ef06515a1e0c8874105755a1635686fcad073464ad78bceac5f02f4b17568190ae0d8ab3fc3290572063c9a3567d995e56bc5a9557f8e3255fab39c293109958c60678e86ac330a6493e55c38ace0cf4b258150a287034c8a1513591b2570cacd91352c3259f2b16c78705bd5866ac28d492c6239e41ac82970f8e3a1c06796730d5a1b0436281730af20ca4b0c868f2c5959ceb188e792b760d6414b8a3714761f1cae987850efe549c0b985790652587cb39567d91b259eaa7dc10b29f559ee707967985ea312a89ad1352b765246753830b189544d6a489134acdb50540b451359c1e44d4b2cc2f91d4d592e94e885cac0f210c41256058d2e1be2accc0c9285546260c7934c91b3566cae188d923125664b36965706be1f1c06386c12c0a006c14c9382ac0b0d7c06386c50d5a4bf43e392952c2e581c19896050b760a24b23964b2cca033c0f3823510922104ace96592a4e4c3ab3bc289261d59b689a9656ab270844ac9513586be1f1c94a859525fa031c0b986c10d8a44d4b3687412ade008cb02513586be4bf43e3929506460a64b028741032244d4b3b5605a8261dcc06386c50d820d7c2ca93432c0a04bc0b456778d2206441125605818e1b14360956f26865812b3ac06d036d53761a192e503ce537442a5599ab32031ab39c4310856055c1c583892ce31d2c15e54c183ce5304ad755998d5a56ec1ac82970f8e0ca40f295eb0612362479d834325ca033cacc566f820a042c012565786120bc472a549185061b24ae9835d0f8e07ac95194910c4a4eeab2ad28b06c5577e2b895deac9b042c0c982b8ac770e2421755d787161d24b1d557f8cd61f428c4c8d92b0a566a554c46f2afd2366ae1959b1552593406396690662504c46c960706c6215c9369655299a575c14691892cad575e3e387ef2caa59a414783312c0e0d8c42b926d299a05ccb2c8579017a0574aeb965b86460ac410f48d9a8261fbcb3487c72cb659bc146967111de20349728caf11b219dc8c4920eace359a419894cd2cbe46261dd86a7254e17542fb838b0bd64622b37c2972baf575c194566d85760af40c881592512174ab35c10f02e51fe60dd87f900d250aab34c26904fe361a9e2c5b527895936b26959aaccf01b40b4566598120bbc69b566383ca0ca2b30c69d0bfd59661788e30ac9b504c3ba964508aa592e71f82ef18f159267bb8d1b2b562f42554caa9018e566ab21c3232229576e19182baa28703440124aa9ab36570c8a195db0776590c208964928262aa42ea838b2c965964b2a964d0522595ab2cc2972cb217dc15d5659acb60d74b2f823d2cb1597e90786772cbb0c2468d565b86123ddab25c38b0baa1044aed83bb0bf617b4b2556598f8e4cfa554c6cb0d9a450caed835d0f8e1a8c554829b0efe5954b2b823d0651595e9078677199a0bcc68d56559eee0bcc729565385361c5ab24d59b2c92570ab28c2bb057a593e0238198ac93590c20886cb2286576c1dd96490d4617541c5964d8bee17acb25c2912313471c900920d263a00dc0ec9188ac930d7497e86cb0d9a450caed8aa90c9a58fc3ba8291241e591433b964785e23332b22c2f11ca52aa63e39645252a174c22a8aa8ac8b2b9c57485d2ac87450c77a9641abb63c5446c8d18a5fb0a6c39992fcac731c643a187d310ba157c5df5637843a0b028a1d143018d4e2e14c8024a287450c1ae87c727161a74b1b538b8d961b349c5563782e607ac2bc80bd24fa0894158815ca7170d743e396372c79450e365835d2c72091c8a186a1043217cc2fa85eb02e60b040858595282605a41dc885307f9450eb1b81eb271659040c885ed22860892b20c6cb0d9a0d743e3963ca71758e4123938aac7f1d043da563da4fa4a5414d85d29e03158c2af8f00a7170d742ca941302d205cc1ae87c724fa0a6414d83b9252a214436586cd03d658f42dd8191044a4e2ca0a80b701620b041fe951711e558f69a185d3025e0dc426a83f8ac731b2c36681eb06ba1f1cb1c86a10be60644160938b043d58ee29295e8ac7307ac110817d032249f414d85d32c6f2aa422a8ae8ac6b15c41c49633ab6a12aab16ccdb1a9209940f38a3714761f1c2ca835f282658b4ae38b8b1c1e56bc1a394c1a982207aa9ec33b0ace54f4ad7563188963a1ab17c57902b958b62bc92952512174c14d87110652587c2a8562baa9a0afab14c719057d571e3c295c6ac4f11b42625625abd2002401f92c50801588e13c827317e1588612a960f04b1587e204840b03e958760f8825cac370d743e387850efe445694a91150651586643981f5013a10c2b0bc26904e632bab0ac0432319584e677844b19f9584671f80cf1a6d581e1a19606ac1f01a40dc560d84e62362b05c6f3018d58263278700ac0f0d0469b5605803e0352b01c29b065158061b8837307f157fe5df95711e0157f62dc85b50f2157ee194929503de174aafccc6d2ae22c8aafbcaa9019e26b2afad289268d)))) (q (q (ReplayFast.packedGroup 6 0x59e678096792cff068c1b355e7ac72077c7ce5085abce4212b1ccf8f03c6403aad3c0632b4d579e0f19154ab630c2c72a55a7a78e4f04041818f05720c8c10f555b8aea56c2979d08103b242228d7c1910bda0aea8b9d05d03b23fca7bdd05d03c63e9a286c3290a9e027a0d1c1a3235e3dec14b81a30a1a45ccb64816b28da049c97892f2a8db0a5c16f8625036e0054004806902d215242c983290416576c15c870b022a1d0c3c552f380f643847d381d90652082c858525d8c4a01a40db51739812067c12f9173193646bea0980c7259a4414a15517386965c2c63c4f7b834606d430d94d52bce067c12f87f91ef645cc17a9610a2e742340f191649ef7302461b8c9b18f20d1cb854f598ca24ca430b87f29717185c3c64967867a49ec414946c894f55dc92e80e8834714341438f7b03460a5c16e82db023a049c090812b171605ac0b1917312ce46bc14b968905ba3dec3e387850efe4a54194820b05720aec07c8719094e1d241858f58894f1d2c2e984a725113d667b48bd11eb2159cac89267a91653ca8d8d1b12d9546be8d7832904160aecb6593d3236307340e590e0a35f3e9c0e5900692cf0a5cb4481f712da25a46048c8d192e2c8c27e89672902104447a881922ea326c3e395c7065259fc0c8934701f20aec024814525e6488403e955b23c145d61a59486a2e70a5c16d8b8b05ba1d5cb4497012d0e45cc8d7959f22ea26b28d7d29500f63e9a8bacaf915b224b41a585872e0d45ce4b689692b3d44ce35e8f388347068c72ccd3705ea30224b3c33d029657e494e968e834739640d18c3700f6259c85090bf1f4e04cc0df909b2162082c4b5c2b10651259e61b807b02be584484641a38a1a39647bd82f502d60be464b81a302be259cb8780ed211a01f40a18c5d22c6146428f812f00124c524b3d70f211a04f489942c583ca08d20d1cb232c72068c85f81372321068e19e814712d6259c1a387c103460b2416282c7236242848d7807d027a050c62e927b234a207c28f87af109a32148d481e90e461c6c933943e9cb35c44045850d1ef605ac17a8b77067a159c1858e551cb22e2c0308853282a0a649e3812f031e00fcad38519058219aca8c87190fae5c547244e59850e394cb898e590d625c6402f93c722e645d40999190ae335844b8c517381064f1c0c781bf22e55c6636a9166a2e7463c0999172ae271f1c2ca941328564a5402f808327824f1c008818f2b4e0b042f9870b27dd5c462868f7b186e5c44b879719186e5c4c8c891530266017c9e39174ae3305ac030971910a55c4e0b5971300be020cb8cd3c72c725c5e0c782c0ac732c8c19e87432c723214b8ac8ed10165642b89c2c722795c4617c8c96ae1f033c63c4b8b80c22e2c041570da4e63a1ab65d0bf03ae46fa939c6bd0b125b2c93987ecae175b2c9399476a117202cabb450d9e02312c6a48a37147601ec286967b052e5a24b64970b05be18940db806928563aac74386d90d7a033c845570b852e5c26093970582425c140b956c9a7fe2e2e0c796c88a1b3c041478d49146e28ec7bd850d1d560d2ca59829705ba0b6c3ab8127024204ac74d85872e0a2e2cb83c7e9290223d2b82d705268e009419480b10a9e057c04f5705831e042c15c54b39e0259ea9fac05f27e918d617a8e0e8a1b3c04625807b146e28ec7bd82a30fc61f1c89a8e6901160bd4707829705ba5c04a59968906524e343c395c71d4e082caed95a725e6143431a85ed21b55966b2c8e0eae07469409b90dcae030a5c3ba82dcaddf02dcb7756ff8072087ab7ec34f06cd5bee03096f980be05a29f8c06127e13dee7808f7b1d515bde0d68254adeb018c0dc4f7b86a232645798aef06ce0a041438d8b1ef201ecb7882972d125bd47bf86b106163decb43959f05be0b7409381212612439483493c72cfd5bd6add96f386163deab78cc9905ea395ab77c15701624e2c15c56ed86a20d9ab75c01301815ba635687e69e030d8478096bd2d8e5b8cb5796e7860a25a2b72c07b18f159a62c394a89e033c04b3481732dc30a3c80d96bd2d8e5b8c1ab8297252a0ca4b4381ef2b3e0b7c09381212cfe042c9a3554586b649f297ac6912a893c06b6c92f51e0209e44b689692d7a5abcb634f0186624bd414181eb02e65af4b6395812dc20d14b7183632d5e215c0be926d1e015b8e182896cadc30c14b484f01843e088405e866b1e021f52b6fc0b7043d5b7604590c8a50b13c494256cb8d7a5b2ab6dc0cf1e794bd697a96d9860a3262b6bc77b2dab04ac16f56cf86123deaae7c5752b9d4bd618296c72bd60cc4604834325ea0d8c42a926b2d9d4bd64b4896d052e326c3e38359065207bcb5e92f52d0e1b1497e85d2ada7158c20c87d4ada300240d956cfa8ee31e2b66d4d9258206cc03684e2ad97033c11b56af852e5a1c42887c92d5d58a693d885d01f258a2b64c03b05715b1e18282f1186d5b160088114ad870a6407682b8ad830bc472b56bf86621f4ab5ec309060a325ab5dc73d2b2d564eac98328ad73033c79d56b7967a5ad6a3a8bb2ad671a54abd56b1a232035c8ab56af852e21441aa87cb2b515ab630e8794ab4f569c15c569f908e031c356969eaadf031c360956ead03115479e54efa9de0cb44209680ad57112c79c4f0b88c23c2ab2ad6552ae15aa6410958aad4f4a2408b56a58142) (q (ReplayFast.packedGroup 6 0x105498e48499efa3ddc249c34b0d6208d2238c0a70672079c13296a32bfe209441188171086221c07482070cd64adc2a9807b18da325c6428415019b03fc28384928197347c68d8d090696158407f850701965cbc68c86b11eb63aac18782351092212c44288f9092214cca5440cbad460d9c677825f01523c045f8882500f6205c074407983460a8c06480cd019e032cb9a826503ce01e479c8f3f1e763c9c358834b2b26158407f8f5b2b1501e6053833906a25a8caff88251046210c40d8887040e080433585e3256e14f42a98169023a3cec793817501fe141c0a2849100f601e41b7847126493d6e40f882324d6221ca5c87ea8fe719cc1a887470e7a1c640d18caf1b1235e405385612b1620944118817110e5c742c987f302d203241b3825f01d201ec60447f382560be469b46738fe619cc5e78455176519ce3f98f5b0a735a047bc40918ae210aa03bc0a70672158407f958b0a0e209441188171086221c074820704021244014807b00ee19cc0c5853908e220ac0488006ab3b0a5c72b54bf9046206c0a24f5b8fe652fc0d18f3d9a32259e22a8cfc902703fc4b347f386a23cf43e392950b2a5c8438c81a32e564c04a09825f0d5a1b0436286f30dea22d43f98bd3167a2ecc59181e7019e01ec4758ba5085e028443980e90652204c14b884716ee0d1c11a47f3a82622d438581a32b3a029c3f98af32db632642e9807b0e9203a47ad96a910291fce053833903ce504c38c95af11d6207c4128847108608043f984a7046a08cc1a381c1186e31b44b69695262256ecaeb95c68fe7504c38580cf2bee31e43f9830b1e75567668e8cfd17e2033c03d84a7014202a42178ceea97f1c64b965325a64a062a79ed7211e7a2f540d196b691d70ceca5f88eb2b395ce62c9812b02d13cf6b9097390e325cb47bf94751e795cee311878cae73068c68e8d1f0696068c38c885d11c65cde935947719f95cd60678cfcae6720fc40f8339014e57fc103866b023557fe19c958b2bfd5cc6312878c91f7202c47d419f833e08c2b97c26d04ca3462b96d64b2b5d5cae1a98366ae53581c10057218e32068cb90572783b247bab18c8292c615c8e05384a6ae43362c5a9964b2cf95c3614b970524ba0b7ab84cd1d014e2f4a3f9c7410ba64eb436287f2addf362c65796ef0cf63582b83c54d0a8612b2b77cd8b16a632bcb3e80a7040b20944218204add7079c4218200adc35b84132826717e15b86604826f195d58862ca9288abeb1a54a7855cb8c4a1ed2755c5611d555236ae58c4b04fa3a928e1d3c100725baa852d0a52386523486151b3a9e205ca852d0a5039e076c8d952f382c6049c09095f4a10b15841978eab81fe05420d1d08525e6068c0b98eab2c420a0cb8456bda91231e2b47c1af04b958860d192f302e615ec842947b051d3aae0d192f3210a097c19f835706b60d7c14796b32d8e3aaaac9c5071e4d3aae6258e0f1a923aac75381a10eba5c32842d08503d64bcc0d187c52e4605cc93e929510a215ecb8382b50566564c0ae86950d125a9cb4785c30d9e5882b47c7c50af6564c34481eb2dbe58648a196ef2a1606bc1295085ae464bccaf581a30f8a05cc2bd97072b261a54b70972325e65af4842968eab275c84ac9972586460acc1105721844e0adc0ae57078af61f143f0972506465c84b8382c0ae430ac4b9057258652084c15d56bdad7a068c97981732bd653c434a96e0ad4f1f14a0980c70b2a1874b5356bda5e659eaa48d6bd292157aeaf58c4b04ce3522b91c31f063a4bcc0d181730af6565ca7897232e0e0ae2b91c2b72e4308740ae571fa19247c40e091c6a14b42940e190b2ae3b35e45a98d7d2e3303fca7952f3a5e65bfe1a796b0adbf063cb6f56b98b861724367546d831e5bfa979c1a325e60d4c1b39573050e5ae4a368c6cae270be461b5709aae61f14b8956b983464bccb8788a906a60d9c3e2816b28264a54b5c82972d125c74ae396c58022008c08a56b9ab621f141a9929502d61654b8788a906ce1cf4abd970925fa086414c93ef2d8a0b02979d2f3034655cc63696ed050e51b62308c94a5e70d44b76828703461f14454970f02d65c6414b970906525c74105971b2e3e0a5c15d96b928da5c2c0af92f2ad730a5c16e970502be04ac9e992f380f60c2cb5c92f2ae3f0c2c6c4571d8652082c15c571ba78e00ec00a8114ab630bd4ad8571985ea394cb8ac4551c7d5c4e2bd959729e21a2410d9281056a0572b88c6210da15c3e3a2869b0fb55c2e30d8650ae131cf4abd821905755b2600981b29e0302a40a74635867a55c20d1cf012d92068c62583570c695c0619e927aad930d440d154b388f61db43999652a35f4b34ae941a39e025c040d18c4b296628dc51d967b052e06b442896890f92174cb6491af1ef552ce78097012d1e5c04a59570782ae087a94dc33d25355c1614b82daae03068cb58c28106cd579603095e4ac530cf4b14568da192017c8ab508b8142422ab08c07b2c22129ab3fc33d0ace5a32b3cc135213558c647787d6ab4f5ac4864555daaba087a0d1c1a31e0259fcb3c9085ab4e421414b8d491896099c0cf963100d201b4a1582df1d0e3aac3ab834b24e558c614b8a37147606dc312970505bd42166a48c4b04ce06d4a6a861b2c624212b3ccf012cfe59e4707968f852e0b6c51b8a3b2e11) (ReplayFast.packedGroup 6 0x5ca4b3c1a312cd5286b7e8076a9271f24b0153ef8082010c16053d9a7b22fc413b8c94a7b309bc13e8d18a7030964129862103714b862b892e0813302649c0535780f62c8a9aad3c10072004c05f532580f62fc2972d29524f13d362838f4ca4f315eca7896a70cba031a93ac57702361a1cb53407980f231e2939c0a726ad44d62bc94faa1f34f1c9e0815c8cb31c2c32c874a9eff0d7c095962c912322442604f7d88fa15427aec32d06c539663a393549ac30d5cb6b4bd58b0e1d9ca3384f108de2f4608f94aa97674a242bc8a868fb31d0c2ba8bb28ce736349ec82b880ef01dc33987c70fb215eca78835f018e4a5432e96a68fb319cc5ea87d917a256ecb674bd197aa5b043ecc67317a2068c6b08bd51cb20a3406394130c3a0d7c3e387d92a964e743328329052e568cb2247d986121f64b234f3d86b2530a72ccbd50ce6068c03b96c7018e1b1436087c706be4a54a098595052e4c443bf832910e607d4ae7801b003e027423f85d30aa205646c6c2b90bf60af26bcc7190f792f5633981a317a235845ea80c7282618741468cdb273a3aa4ad18ea497ab2f4475486730fc60a8c89a8e69089e3a1a339c0770ce62f44acb873d292119ce5e8959b0ce635e40d18bd11ac22f54a3a830518f135e633981a317a235846bc8bd49b1301bc0974bd58696336c5ea8d1c9af351d47434d4980f6312a5ead2e52e6e2152339cbd11b1636345ea807717a235240d18caf065a3584463885724da210479e86731b12361c05086771cb119ce03b8bd11a92068c6b08caf065a231c42b926d1082215493583451e7a362405095cf1af2157c3ea866b1ada16243f586ad0ce536260d18caf17a235241968d611b1208040c295da9e7b068c6578bd11a920cb46b088c710ae49b403b81e51b1202840fd8e59ab9e1f542af8d789b132f446a480771b12055c15e82972cc936267e182f11a6e35f614b95b897ab36340d18caf1a920cb46b08d8b118e215c936885524d60d1438c8bd50fa61d0c2968d8928be34dc14b83571af93586b0b8e591a912f566a48d8b195e36346bc9617065a231c2af94a097a305ac03b4bb3821e3d6a5a9c2bb0bee594241fc07b193111c6b0f83288343193cab2407782e6358441f80770fba15dc5d2847100ee20fc3ee853d0fb63df441f80770fb61a340d18d61167a2d4c1328bd52dda1bdc5919651052e2ddc0d08bb30f6a0bdc5e84bb386961d5c9398bb29cb309a41328cda9ac3068c72c8d61107e01dc45487db0fba19ac2bb8f5d1a3211846774d1facc6347a6b0ce591b0e20fc03b87dd0aee11846b04e59907e01dc45487db2d4619ac72c8f5d1e793df6b9586f326013d7619c80a704ca079caff8f3fac0e081a79ec83f2d46068cb094e59907e5a8c6b0844b1ad920fe41f8f3d16463964add830b17a13cf641f81a3167a3cee5a996b517a939665bb8d1b85ea2c8a47cc36102e5231e1a28362907f05cc46388f9028e01dc0d18d1b1a3a5c2419c826503ce347c149883f2b3a34740f38265068e21343e1969f1efd20fe19c881f107e053479d82009a3f0ce415d82bd030a03e47ae4d1b91f201dc19e8d1b014e09940f395af104a210c100818505760a5c79e4d1b8346346c4b3c30b17e1231e47c807703463cfcb9788c7052e0aec15e818501f2259c68e970906723df24b3c34d2e5e0cf493d881f104a49ac42195bb12ce343e05381e70401259e68c8d1f06961ac4b3487e71cb2343a463c8f91e7e01dc4b3853903ce029c19c81a32e5e051c3e095af103e20944218201118e061472982bb068e59ca4b3c1a31e7e259c68c4f5b8a2649ba67ed48919f9259e0d189669e7f23e403b81a306a20d9c12f8f3f052e56ec15d82bd2ca2061407c86490f6a1d5c3bd8f5b0672029c7bec1e71ebb5ca40a64f5b8346347468f8d0f067a49ec1a58587103e49ac3f686bd19f93cfe47c835106ce097c03b96f11e7b051c3e0833d1e7a029c0f395af103e20944218201030a0aec149884d068e584461b4f3d83462fc417a8ccc9e7703e4b4b4f2780be020a6bed4870fd235f472cc7572da923e60d18caf014e23e414b8e589a13164c0b448f9834601dc15d82bd030a362cb3e8825108632bc19d835106ce097cb77820122e2554c0f283290a86153c215484b8c9e1ef2424c6f50f7901de03b81728fe749e41b147d9ab76346a339c2890dfd01e61a580cf29c101de33987c50e6a1d1403c8353018e504c2ca92950c3a01dc49693ef2a16046c3608ba508e311845e7407780f219cc06394130d5a0d4c1b3825f0f8a4a542ca87450e6a1d1c39e871903460a8c23887f31e7a079cb9988470fb2033caa58235046619941a38177284a281c7298e5500ee39223ecc0a70f8a0d4c94a87450e6a1d1c3ec93ef1e72046c77a47d98f8a007c0088ae92d8a4a2456380bf0aee1f6407f8a870cf243e23f9c0c7282618743e28353252a1cf4360950b12da0c2c57644718e8a1cd44d693ef1ada046c2258d6080f319cc39e807901962f42066c2972da9032e1858b2280f319cc1a887470e7a1c640d182a30fe601e4065826503ce11c4066958b29f2524c7ae852d09271ac41a5927529510336053833903ce099440f88251046211c40b8843110e03a41038201005201ec03e85e3031620cc4338849109603347ab84931eb903362b080cc9097))) (q (ReplayFast.packedGroup 6 0x595c6fa46998e161e3203cc6991dc601e234ccc9508aa31e22d0c6990e721f8208dc57702361f7434386990b4149ce30c85d29e77002406a407980f205ca152c3572e7101e603c82a50f8a0d4494a92752b710a965f88b230672051c03c8f3b2d4649cc1a8807706ce097c6108c09193657e40f387c306960a9279dcf3b00f201dc19c80a718423024b708c9503ce03f40a688251086081c3358679023631b2946c7191eb50c6602094068133092c04c42a5903e2094426884306320a941004159a51a59ca03cd64519322c8c2b38bf129f2208442b881f108e01dc61083352cfa097cb488159050a30240f3969700f2326ab4bd5bb0606325ab48c25f0512312c14888c72d2159f6b3e81729b172c8c2b38077184210d440f882924d623bc3208281050e302464a885f192e56ec64d834b2d7908de03b9697046e5aac1808ee31b155aae11b96452d2b0d34b58568183d64a4c0cdc221008617c40cd561da2324d9c8e355bd8cd64c3a8b3c66b0e0521161379722846f59141a68077108a59f4b4b80772d2a591403b96ab2c8a08dc18080772cf60cf46fa8dfb0d62587493d81332b7a1b548b3815f235958761a586b1103e20a493588ef2cd21f9c42e8deb0eae1c64b9c812b096a4ecc3da423780ee5872119c237062a08ca6c5c07716ca3304ad58df4908b01dcb3e825f050e5a046fc8d8b17a63474b8483351a1e211440580fd02995a06b3e828700ee5a04b4a56abab7659eab40c30104be5a02b54c66b085d5a7e27c854b26255a5e1808df8ad2b0c045b2528d905223bc946568180ee34a4660807b2b7a5c8a687c1871a1d59f63209644acf70c041858df6ace7159c21a560f8c36583ab32c2af10b9598e39f87bcacbf1bd4063565d866a15840818150acb300ec08954cd8c6a4a74a665645ac9201dcb225657a4ca375ab26c0771bea11546eb51838096460ab24c07705ea0c046cd56478bda1d32b22cc21186f0bac61b5631801a0054041561d860234a2ae6c73f0ba552462b3833d2c6255da8e0c2230442010c8e04f39803a003c0604cfd86ee0dc4255472d8086010415c472999fa34622d2c72d0b4a1ca268fc345291114e636595cc819717740c54077819614e4acb873d00ee524229cc07702e5068e004811480ef14e406581a300ee3ce40b58d1eaa732d4c3f04d1f869e1f1414b832927324a54b7e823f047622a4b8282dd2e7254e4b16961d0ef2185c31185251a3e0ffc8b88049057158b698a959aac3b0044a85961b857a011c15d561382ce4a248a1561182ae19ca29ccf39019614e43ee85772b633bd4b558f14ab47004c00480c28a73032c39e8538aa735c6c57453ed803e004405f53578e8e15cc3f05325807250c279cc0771dc70d3c14283669d970e4c08892c69d0f15c4219854b0965347e68f8f3908ce3b2a68fc4552c252bbe71f82f11d0d2ba6acd803d057120fe1dd931c8a73568cad88c9682b34fb464a40cb82b2032cb6c8ea882b3068c0658d1d15e62bbc03b853906aa0a5c0ac825f02d64e64a5a8c99107e5c245e98d1f2aca5bca573c54502d1259e2e1861d2c3a0092065c0cb292214e40658ae712ce5b8c51d4ae7adce28da4b3c077052e52d41aa81a3273205ccab2965103260af408281572c8d032e03b853906aa0a5c0ac81a3050a05ac9cc94b52c222b9cb24896715d256ac0654ae986163252573c077052e0d549cc825f03464c9457386772b5624a449693572aca54e48714ae780ee0a5c1aa939915d22b9c7718bcf2aca029c68fc2bd1a3e4f1c7d35325852e0d549cc899d13322fc499295652ca20aec15e85f1278e3dec870823f2c2f073485f5611ac062d4aa8ec43f01d152e61d58400a943162421f87ea9eff07c405994289a37030c0ae4539ac0e01dc0ac82850a72056403b82851efe5c540ac816b00ee0a147bf94a12b56346aa50c1a305ea2fc29f6d5ab16453dfe72982f519293b8e03d8c94976717c42f682c095f310f490348eb81f2057246cc5c70b7e1e42364c51108ea13e61c492c682b301dc0d194b9294258440ac8aef15e65914b2b4159a9725284b08961700ee0d5414b81a3054658b4b2b871915f21f8c3e3859511b20ca40f28159133a23ac5d94159852e3dfcb2b951d296a0d549cc95650a5259740ac9603018e597c9f68f391ece3ddc27c8ee282b30d54b2b951d052e4e64ab294b50d92574cace961b2c9a0562b2bd51d052e52d41aa82bd021604140ab96470b765942b23c025228607c42864af9852e547419887192c8a2be4463885724da1f4c2af959d158d591614b835527325594a48551d86aa05fca8e815f2e0958b6a5c94a12c22585c03b81a329220a5ca5a8a3714760d549cc9565057a0aec0858105228600940f8962ca96b049ca5a562d86aa0ca41298c4b231a06ac0419638ac2f068cb1195ffabfe336ab09c44f1dc55846a509607ad8e59eab01c5f30d4557fe1378c4a8327042c0c982c0ab97190cae555f7acae5962502ca3705e22812aebc18102fe09520acd59b010604140ac8157004a07c4a88809b29260ca43a585f30bda17e421995b904de58e2adccc79089631b2ad1d5b12e255676ae7810f0ce5566e15c8d8d0331564e2fb86a2aacb0a5c3a087332b514e663e59398aaa711d428894fb8ae20e2425554e1824e048401254c3a70201b412954b9a942) (q (ReplayFast.packedGroup 6 0x14242818e649a570d2469557578ef61372a47c583291e1662b9ec4d32e795d561a28343068234f2ba9c5090a063162ba8d0cd07a6436aba7c33b0fa55d3600d8114ae9715642ad893aae930ce40a956f186725bc2ba3c4a101215d164109590ae8717e41ce5741893e0af2455d29d115549a641094812aee0c8c934573f81be569a838c0e701ca41c2b9ec06f076d5ce60098009017d5cde31385d2ae6b12bc2568749008a0e628dbc429236d5cce96684dca10f037c0739086adc35b6486696e121b55cbe2da83b6ae43152c2a084aea91f523c451571d8b0652bab8ac26904e632dab89c31d05755c2602788e681e303c408a56e582fa5b928c4c2212312088ab79c57b0fc158e61fe83710716174a85cd0b92c715bc619e8ce0abcf003414c81092b35510623c9440a3f30a6c8fc50b983ba579a4a4c95504d22522859d0b921655bbe1978152adb35b6490d83c324555b960c08220adc30f0486956d9879e0f6c90a56838aae155473a567b8ab2155456948c78662231ab38c5f70d5149d6b37969324e9593696e8395100217e416056498bda17c415d56418aaa5422b0ec5ef0735584e2ac85551d2d57e63ae87671d3d57be1a287f2abdb4ac43e955cd8ab6155c2aa8ba0ab8b155c2aa8a80ab73250c1398952ab07160cac150b983be07740e290b8aa6b16e4a9a55b1ad260af415d817d2cdd54fe2bc842aa8830a64a2054458bee5112a96c5b52a5953768b884b2a98b1d2415d534b8ab2156c2ab8baaa3f31cdc9a5449b8a1613dc2848edc892b126c24a51efa3de09e41338d3ea3df30041348c40978715642ad85551785477613194dca37317d41ca51b78bea57ba85bc065236d1ffe3e382970ffd03de0af80f6a153477485481c303b642da854d0a9039e46e28eed1dd21b607048fc50c38c0618ea859d0c323de078c85950c383960734861548d8b2e05caa29c06700d25c12a03c0a916612f865f09406a89715642ab8e7ea7174a549c58328a80f501c133826517cd501e654826f17fd4f662e085b50e951fce19887f32d7d4e8628585031d294b962ac85570aaa3c1a93ac15d004a14fc07b5213857a1c2c6c696709ea313dc28585031ea12f86139826904f22f8280cc57f09813de627b850b1d3d3d5e00995ec9e771cc4ae647d186be1f42102c0ad0cf20814a944d499a9205a277ad597274253c20cbd171032e4d9c2174227867a208493695772a7e02841134ea9830e36a2752c5eb0be61ed26b6c5eb254d352616983289a3315d42564aef86be1f1c972472986be56ec12d812e833b5adc154407980f201dc0ce8aee85a70b4c3944aefabf257120cec19d00f201dcadd8d1908aa2bba68cce531d4a0b9c6fa407982d601e201cc03926992f3e0058f3a80f301e4b3d4bbf8d361ce43ed4079833a56ecb2480788fa31f1c94a92748e5303cc154c713054108de2b984aa840717cc3a9419d833a326c03b83011bf5067603b82031bea067411b957308c2372211bc077040637d4610827d1bf208dcb6c8da8846f05ac03b82031bf237d4610827d16ca0cf4a038077046e3082101c19d040655ccad842038e523bd43948203291a0aa46a4832b24ca5b92154c2032c0e01dc0ce96e1055215e4b1780bd06b607ac3e88fa706520a7414f8bbf0232011c11290b10d3a1d4c15690e6977f0d6c7d39295017a41fc2bc810d2c26036c84647d186b6022c9e3803b002a049c069811902d20e242a3842c8553080c1544729840656e2154d48d051e35b2086c575016e0432101c16b2dc107ee07e8bbe83f3164c9be419d80ee4f647548361033a33041969406833b3aa41b08291068a4f6403b832b06c62154935819d03f24994b7191c718f2061c39441f9a7b234640fc91c72c3a514c0539597179d067619593d9068a0d8c42b926d10aa49ac1b082910f8601dc0ce964c83f332540c38d18833b0674394901903f232640c391c7298a5874a29944b03f6484c8bb82a9063507e693690190cee53143e882af040645dc0fc8157223106761b0829127b201dc64a8d191ef2061cb2094ad238e3d5ca29819726ce0674a258e86ac9b0d849ec829100f20cac1a2836310ae208442a926b00ee59343948187298a587433b9708ac9b5a0c7bc4ea99d525932b3dc07900ee59ea754d3d900ee5b840b58c4b05223a9466d8187298a19ac33b94f11d515b8ea2981970fb55b8618080789adb1b546b69210adb7011c10f56d98662501ab6bc3310fa95b563ab87b2ad9f1db423d84dcad8f1db43bb94b0a657188c99556c5820253cab60c6972b7d599619b87d68407210418d82a70405500e94f9402a4f7599493d56bd8bee1a82b53c35f0f8e4a54b5392b6a7a34f44b5bc01b002a0352b5ac06b26a1595e3b99656ad4f1a24b5356b18ae2154421084b2844f19ac1134295868e0a52a66c33d29995aae38a847d05415a5e34f91c1251d4fa63dd93e90f795a4607280e720fd59f613f9264acab006c06054f584d24a361979654a26745dc17191189b1749ec42e80f925192efe0808bbe986f597494e94ac80f305cc1a88367186e326403c8287192a55cc2308c6c9b0f15cca7a4c3780ee308461b8d8b00f135b68998d870d5e35b2899c6b1226559ce06a8168acaf144c9be56458d261f822d0c5770b4157e617e83031d4d56e617e8ea480f301e40b954079b52) (ReplayFast.packedGroup 6 0x9c4102827511ca17c43d7977d05ea13ec750877b1c2909c63d787ab0c9a17c42f78275040a0ba476a846304e20bec17781bf06f600eca1891f723f50dee13a85ef0f561ebc5d98d9f0ef637c42769221247e122c8c042e98f5e1eac2f885ef04ea0ba42ea879708b21ebc3d5864d04ea0814174879708c617bc2f885d506f64724258803b286206fc8fb44b18bde2ecc25882fb1bcd118e326916886f74784910923f006e0ab41bd4459a3fe5df41ec90b121ce00dc17d837b8b4a20c40c642e989e609ec472864903ee0a4413a85ef0f5e48041e8920a84e347448f6848523c1081613a84f311ca17bc2f585f10f561ebca78957b26062efc2d087e10ada081423182fb08b23722102c2051972335c66d8cd309fe0dec90f82ad2395081613882e91b4e39d45c3818704090ba6174867908c639e2174c2e906f6368c73c818709fe477a174d21d239e13fc754427591ca17ac32687ab04ea0ba43ed8e6e85d309d427985ef0bd619343d587af1976318c9818bbf0b4231645f482e918a932ee3d787ab0c9a17ac2f784f304ea0bec65d957b1b830c146314cbb9b7e4c0c5df85a11b6e32ec6d982e98cf2493213ac4f311ca17ac32485f10c9a1eac85782e904ea370460b82ef1b29370613a87ab0c9a17c432485eb11ca13cc85782e905f60b9c616427589e61eac32685f10c9217ac47290af05d21d5c3bd87751b8209d417d8c6484eb1d5c3d5864d0be217ac279864911ca42bc174877b0eea370413a82fb18b509d63d5864d0be219242f588e509e642bc174875704e937066e08c171b7209ec6d542759b56097c135827504f63004b408be885d3368417487751ce2398c94f86af23d60ab492842e9988236841748e08a15f42bca1c8e0905ea3102857d0af05e20c143ab8c2d0ef61dd462d8dab18c9387e70f877b0eea3b8270fce1f0ee638a285ec4eb2b0d42be12f827504f651cc5f44dab868a161ca6f88c689e72394324864d09e6317c1828e6a89e736ac3d787ab0c9a17c432485ef11ca42bc91084f3217a0c14a8c84ed1d3942f63d787ab0be219242f788e50c9a36ac857922109e61dec85e85052a3142f6177979289e731342798c8f0ef60bc461c44f389da13ccbbb8c94a15f17c43d58dab058219342f7943b28e258cc1df83d9090a476486b90af2ee606fc3bd92b5217947669e6806300ca47d40df91d8ac6751c46d587af0f5617c430b943923c25df40df96f523f551c6a1d87af0c9a1414a38977921b951c632488e5189a1eac2f88dab2e260b04326803b05e25e44bc9543b8bde19243d587af287658cc3d787ab0c9a17c432485ef11ca36aca8c82ef2f261eac2f894391b5550ee3d787ab0c9a17c432485eb0bde23943ed943b1b5654642ea82f12f260a5cb43830517e648ec33d9470af270c1461c5519ae263134749951901020bd4708877b1d3a13ec86e9791811201840319704ac675ddc2848c949b5719244729633184736ac1828c22af1f2084b805633860258cabbdc2ad23a158ce32488e505fa3132a1dc8e50c923abc1828c9ea63b15a425548e58f5e1eac32685f10bd64c74472943b00fe58ccbbd51f7a3ee0efc8f956338c9a17c42f7931d0f5617ac472963328771f6c18082f51b7e50e471348e58f5e1eac32685f10bde4c74472808b1dab5df48ff848521ce075c8f648e591ca4c742f786490be219343d587af2f0a3b528ffd1ff21a13b56bbe943b1da95dcebb9978d837e42c2bb9d6cb21a24aa41df90d8a8775dcca1d8edb09ee5e2e0b78078aee711d425585690ae25dc403c4ed59daa01fcbb957898a96150425557878a8a167abb8c46508be3afa926d77124995e16326808aaf0707740eb91c4aeff15c425551ff83ae4742472d77f263a17bc2f8864d0baa1eac8ff808b2c6619dc33a807b21a242c48738037090a0dfc18088e4a3ff4c742f585f10c9a5e0a8f4d1e9037e47fabc1d7830116438abc1c1d723d15e063bd92b4aeff4c742f8864d0f5e022cbbed1e103ae437298ec16f2639068e00a81a2aee750ec86e5633811650ee0a190d1077e04ec86c93d521414c763d787ab0c9a17c432485eb0bde5dcca1d85d5263a01e4ba985712c654c762089221247e51c4910872523c2104401b818b1066219c98e97792ef7022c86e5779878604dc91693d5234951c68f0923f006e4c5c957d2af070d50eea38943b18be5de422b8c94a8775de433a923b0cea49348f4922528760efc91993d5027646aabbccc6f18aa118c6365771a47612149125471a8e2317c62a8675247648948f4943b249951c6045977100fa437428284fb18d251c46355771aee20dec2829220aee35dc491084592eed5dc61e89770aeef321c27d8569095611d4647577181165dc2a38c56928e15dd641885a4aee719343d585eb0fb6318c3248c9f02de118c64c577180fa4372b54c56b270a167a937c5690a1e49baa92c8a5104249b4abb954101425aa29efd5250d421f2c9ef576f84ea3d72bb6d5892b062294936879d2d7d5dae19882750cee52747ae57698e7a1f82bb3c69326052f465e89466aecb0d84a4657638c320ec2bb0c64707f15d7e2bf84f50b3152dea568725296d5d7603492f0aeb70d2cac14f018aca3c02ad6c7432b595bc619796f0a8ef0d2ca3b551b866a546a441c5871105534e03794d2871f0e3ca208024aeb3))))) (q (q (q (ReplayFast.packedGroup 6 0x39c7d841a7882e10549da8005034e31641be808b112e3efc7dc8f890f4e014424e8cba912f55347cf813727223fa202dcfbf1f72016c7d641a7808e0e7c1fe88e52c62045202dc7a700b6069c8ed88971f5e44147de48e5882e4ed40238083009a017c0ab88979f7e3ee47d487a7087a441a441d3c11f750e9e80f8c691106407c3e28c73000a31541d3871d18e2148421ccc6d08a6319a1d3cfe1203e1f14639855f000a4ed43e587bf1f0e400c82c8607074e4184aa685f70d423efc36d886e874f176c30386e90c7622ec45c886310d643b44728001087210dc1d3846f112e53ca801c95f0f961f24190832502fa17c42e9861b0c2e0b74801906b059230ba441d01f0f8a31cc2af87c718ea257c0028c55073e1f2c3e4854906420c942a6817d07f217c42e9861b0c8e185c16e8c7109ba30bc38e8c6b0692220a7d5cfdd2a9a3eaa93ed7610ba549ce327960099b717ec66d500589724012900cffd0eae0c8419282dd03960b2461c51698f961f1c1219710a2b3073c80350d783964e8a66dc7c90f8a4ed4b83874a85d3401c0e3901a800b0eec174800525ba45a2002c2e9000a0eec66d84cf22b1407e2a78543085a55342154cdb85d200148ac901f19b60ba4002939324023e5c1ef9036a03f336c2f883bb21ae195c32a8615203e5534b0a82170dfd48061e483c51f3545a60029158a03f153c2a1901f22e210b286bccdb05d200142a1854d22d2460ca1390d6a2d30c943a182bca03f153c2a186970861336e80f82e9000a0eec1928cdb1f3a40e48c184cf079a49cc8b4501f800a0ba41dd8325203e3e5c1e583c11f3648047c9501f800a0eec19283db079e0f8c80f9037240349f48c1463192fa4b72002c3bb0c6242dc0025025a5ee47d24bec54f0a86554413a84308c630f84992462f8f2e1f243e390250f424804816462d859230ea002d36925ee0eec7ce8f9322e2460c96e84cf000a18c42eb85d90c5a18bc7cf8fa30d2e1d0c64e4005a6d23e4c470861f1f4215241b9817d0a861f2c2a785fd26563e949418f8d0776133c24092dd082218048c182a322e207dc97b8f9d0f8e4e7c2d785b107ba1b8c7cd849f1f461e6439588c9119a232c36b88c1117619fc9bb800527ce18e43ae897ca73f05f49b48f930bfa4a0c7c688e10c3e3e842a483730a861f2c2a7932b1f4a4bdc7ce81770776133c24088e10c02460c15183dd0dc63e6c24f8fa30f321c1439588c911961ff445d865b0c724dde7cf81c92aa23e3a9b4c3d3264b417497bc17d0be247a28e4c7c90f8e188c8e452af805643b2941c7cb0f920dccb9b48b1917e22c433e523b89aa48ea93ec4cf24e71284ba04e798dde39e2928ccbb249b4aac8ff523b8f921f1c31282d90f2948ce3e487c7244d48a6303943ea44f18943c5521f8f921f1cb9d52018c4613443c5421d8f961f149278fc1043a564a8ffc5db07b64e7a8fbc15f1fcd47d6073900e81c3038480751cb8de6472a8f9d3271c4a0bc473651ed8eb641ba8f5d4e71c1236841768e6ca3d31f2c3e4837324e51e4e02182170f25477e3e5854f0a92150c816901f06e64caa8ecc7c70f2e1ea43c784d5206d106e20d8382a3a3127c3a551cf826e3fa28e5c7cb0f8a0864ac951c989a21e528b4d045079e3e6a8acd043078740cc1e18fa6a1af435c7cd90370786409286bd0d71f260f3480f50d7877e0f647cb50bd89461d2a857c7a120dd3f3e26994469d531f2c3e38ea89dab057c7e74ea98c3e1b6273cc6e32025379e30e86d891c31f2c3e4817d06e217f42e946eb8bbe121420a837e8c7b0dcc3e5854f0f9215242a1817d0dd64cac2e986010c3e18f4815902d0f424bda31ec5db27c218f43d090668dd717dc2fd88e10c123ffc80186eb26d12386470943f20c1367e88790030f524ddc7fd4cdba072409c1e18f9c9977176c1e0935e99730ac4a104bb38c1218f2472c3bd082a17841d280010705233e2b894010965069630481a4911f0d142ac976c906314042aa95888bab1a5c37f45a58ada52ea27fc0ff2e0221ec85e44f386a61fd2231d27d2d121b4a221c44308c64362276c2c32729131e26390dd0282426a263c143027a4602258d6cb03965e321bdc37b24320f449164463a4320f64916445982764282221c44321ba0f0c9104443877e0f34868437b878a0ef491042fb837e47c2177c02f055a0632174c3bb011509d610b917084e3085cb0a4205911e131a0c4c613119d014ebc285ef0f5e014c91087af00a643743d7864d04ea5de4029c05304ea13cc2f785eb0be217543d587970312050c10290e7216200dc24282ad2eea4c5a102c5ef028643420c4c18921c60f649124189828619dc33a90b121ce43442428189006e4aba029c2750bde17c432686170f5e014c8ff977d07b20efcbb990b10ef606fcb6590d900e206e2029c7af0f5617ac2f7820500a648841b484f30be2175430b91e1247e48ec0ba81d1037e00dc15686750cda19dc90591fb031a18fcb7a882b106648f43bd886725060e1c916871b0c1a1ff2029c20509e617bc2f8864d0baa1eac30b82710cee0ba491491d12ef607440df920123e64ecc992863f259a5bd48ac911f244e46743bd8053005e4a0c0c69219105612ec221860d10d60ea2174c3d104e909c613a85ef0bd617c430b922523d20efc03181b924661dec9414205af0a) (q (ReplayFast.packedGroup 6 0x1f1437886a080af40cc02b8415082e106c82a954d1f71106e8198057082e32ec20d903300ae105402d81df2021106e018903300ae105402d901f0f961f1c1be895920aa0e9e0e68ffe80af00c4819901f073e001402b84ed083641541d38381201e1bb475f81a707f90e9e27690550f8e0e9c12386d4874f45a47fe85e1000a1f1c7e5929f283245bc4368fb910c60e9a20dc057203e0e7c00288971d7e0ff401e8f2700ae407c44b803108361f1c94f8ef722de10f43ac8fa8912f015c80f84ed0dd2418a20dc0570062225c1c0c7cb064e0c843e386cf0daa18841294057806240cc80f80050702106caa6837d1f72015c7d4889780b6441444b8ff503c2069c7c6489780b6073c0e481a71f1d106e1c080312066016c80f80050f961f1c381895920ba015c20d8793039a3eba20dcfc51f52073c20d8f8a80af176c1cf843d00ae3adc43683fd10c6555c1bf803509023f847e181572e350e0636d83810e0641743acc7c70f9600c44ac9033000a4dec3ac886110d6225a4acc2430c421b6244bc797000a1f243e39007031212dca3c90ae8eb3181c2ed95428703407c1be85f700620e04803901b038a016a1c0c7c9220a54c453d843d1fa100c68349033203e10ec1c0803112b213b482a86e31dee407c819839f070210ec018800512b213b482a86e31d9a0ff420b8fbb0836225c03193c089db1f2c3e296bc8063407c81983810876016c3e587c90f8a05f4276954d0bee1aa41be8965006252c43ac8a7a806340ccaa6901f06fa259402d85c300621d6620b895e806340cc21d954d203e0df44b285db00b60e7c0028eb707fa00c41c188630eb125967dc80e5201d00c61be954d00623e1c4afc1df1f611d6621d860d000a21b41d2804d229513b680f90330df20e0621d87cb0f9205f42f883810ba629ec20a841709d90e062f8843b000a1f2c3e487c50c361d6435089591ffe4d04436889710c645bc7dd8031082e0e0475b83830c8e12042f2874b20c1225e193832104aa225a4acc4150dbe3bda44bcfff20221b9c1158d6e8eb3186c2f880050f960c9c3e4832102fa1b6c322866d082a105c65d8fff1f7645bc80882550456354a336cef71d6e29ec32285d286fb1f2c3e285f704321aa20d3c05f2295015e02b843d2839016e819901f06d600143e587c90f8a1f1c0be805b006a069c2f0837d0be2105462a8c7312be256c63a83830ba6218430086470c2a185c3228c7118de1b7c33690670eb21ff21bec1a700b600d407c901f000a150c2a6837d0bf612cc4ac90ed2556225a4acd059082a122c634437d834e178402d8035203e0dac00287cb0f921f143e3817d06fa256420a8c7312be256c63a838318de19b42e988610dbe180436b90570ffa4cec30e8ffd20b61d8c9ca495986fa069c80f84150dd231ba1bec1a700b600d400286db20ba1784303863b1176218c87641a780b603e480f839f000a1f2c3e4817d034e5c1c1be85fb19b61e5c62d8959090e31644b2927c92b31f2c3e487c5208e411435086430c9e25642e94c5b8a9e15242a1854d0c0e4fac88488e5a08e55347db437d80b603e40d39707073e00141be862b07f23164243848b20950df602d80f9034e5c1c80f839f000a326c7df848b18b225941fd83f91f0e23920d3c05b203e00140d38c5b18da326c7df848b18b225947c390551f762394021837c9f0f1f2c3e487c502fa55342fb8fb90ba619143504c9b81f2150c050841702ba31a407f8b1c98db407c0d38c5b00b6181c636841710de31a437786e30916405483291cb20c131b602d901f034e316c30380051f7e122c6348461283d316e3e487c50bf61d2c3cb87b120ba4424276ccbb20c5069e02d80f9203e00142a1854d096617ec0d38c5b09da31b462a851f18e131b60028c5b09da326c2238c6c99373204630851d18b9320628f851b192d31b663e851f18ad316e288850f18aa31742238c5689db1e5c00287c709da31b46408c5b0a3632342238c7699031f1c3ad8c650a36326c2238c8098db31d43ad8c6a89db17ec00287cb0f8a13b4aa686a9043231b47e080e5202d31b63e487c727a648cc3c5900f1ffa1874887905689db1f1c82a93d3249d069e24087cb0f8a181ca0f86db0d42418a02dd01f000a150c3e3854d1fc24ed40d384810956016c018841718aa257c63a83810a3e144428d886110c631c46358c6d0dae22ec3ad8f871f5a13b4303886f08a2319a7d6c7cb0f921f140be85f10ba6185c32286a1249d3e1e00288971f0e13b63e3905b24661e3c2768ffc80b73f849da854d0a86069c2558481203e00147d68fe900b610541bf88631176417444bc6070dd2506a02dd3b51f7e3eb47f48481008e001444b808b0a3e146c801954d10a6016a801d0550f4e181c63892d9192e111c8834897912e3e7c82a87a724a1225e002954d1f12225c7dc4fbfa0c255347df4fe98bb6179482c4fad808e3e1c1be854906420fdc8e996f927993e1e2f880050f961f243e3817d082a31544af8c750a3e14442e98c7118d6185c8f64897a49a48a220dc21726d50e9e018841a834f3f849da83a7082a105c0d3889711ca32eeaa68fc291cb17c400287cb0f9205f48308fbb22de404447285d30c3618547ff910f20bd23964ac896507ee12148234897808e0df62f8837d2a9a45bc7cf80e720210df67c48fbb29a2) (ReplayFast.packedGroup 6 0xf941f88601000a038420d86e90bae0e0431d8c95117221ac073845320164d047fa441b800605241f891f481c3000c335803103c20524470861d0c420fc419083250a42038417291f50dd20e0464e82f918710e0603a90b88063000c0a483f10cd600c428d93a512fa1c0a018c003029219ac018851f274a25f498740318006052401893dd000605241f8866b22e2460c9d2838104ea1c0a1c0c3270446573c143817283c3000c0a483e507e219ac0f0827512fa0df437c82e886fb1ba436f905685d33f0c11584191ded08ae834843b20850786073800302920fc41f280752016404c80780510bae42e48ed41498cd6000c8c1854f064a4b7426797472e81038630a870302be0e02018c0030062153c33580e1099e127c8c183252e8e0af2070c00322e200c42a785430cd610c405e80b512fa23848c185fd00960dc43e485490f8a15340be83e5071214643a580e10456052431281e082930c9c190832504aa035400a811505790386001803107ca0fc48b8854f0a8619ac21880b512fa238402583710a9215340be80e1029208ae30e81e1aa2e139a0a4c549064218a426a816881c3000c47085fd06e21f2c19387c90a920c842a6933b0c4a0964273806d25c604940d94031a5ba14449d24003883600c495a80710c4e4bdc001807506420c9496792c50806134ca95404f8a16223a018c03108364bdc001800501c247d437485d7029240247fb804f0eb21b941148ea92055052601880050006106c97b80e123ea1ba49578863117614c47fa81e10c79038620d92f720ba00c4001901f000a1f2c3e386e90bae03847fb8609039e013c2988759117208a436b93e7045610647d9916f0f2616d47e381490db240aa115c2c308364bdc0018075203e00143e38c5518ea100c27491c90c5e40b463887670a3231aa070c005000600c437492af10c622ec29890068063000c80f80e1006240a420b8fbb01ce40443c980dd1f9900c6070841b25ee0dcc001901f000a1f240be954d0bee0df427682e929624a0c30f8031082e3ee47de8fb11f5e176caac403182fa106c2fb9283203e0df497b80030062001481386eb23be40247fb87a1009e237a070c41b203e0c9c190817d01c240a437585f706fa1ab49419009094a09547fb822b180503862d4841b25ee0dcc001901f0b5a41541be80e11f0d16b6001802b00ea106c97b85a90806407c00287c70bb620bc43088630dae22ec2d68c750c7e13b443286db218518fe2ed85ad0836000c002863f1ffe18240278bb327ce0b0c3ae91c9249d18fe2d6841b000600140be92830bf64184aa3924f2476473a2d6c1e3000516a620d92f70006407c0028c55094a0df482a81cf259e3ffa252c4a508364bdc001817d201e40440e785f725063fd2252c41b25ee0dcc001901f0f9205f40f081c720aa3ff427682e90c4e52c21bfc6df276d000e018800325ee410a001c0030835016e7938fc88007407c0be80030b52016c7cf8f932a9a17dc1be84ed10ca3e249418f8f0db6180c3938f8c80b7019425286eb10ca220c25286eb00b62194823817d0f921f2c1b9905f0c3e174c2fd9061090a19bc2d685db203e1f1c20b937b10c622eca07817d0f921f2c1b9861f0ba617ec8308065000a18dc3048fff0c7e0dfa432c373203e1f2c3e4817d2a9a17dc1be84ed2506174c36d86010c3e3ef480990010e4f072443746eb86e61f2c3e4817d205240ac2fb861f0ba5129680f84a5205255341be8fb301ca4022252c6030dc600142ed805b0cde18dc45d886326f61c9c25286eb1f7e4ed47d547278a9e15242a1854d11c91bae00286030dc6176c02d866f0c6e22ec431937b00ca407c0be932d0002220caa685f706fa4a0c7d8955f1f5d19be1b9901f0f9205f43cb8cdb0cde1e943cf906120d613b41748623296119be1b987cb0a9e15242a1817d208e412c2fb8799265641322d6c5430a9a5c1c9da84aa80b7019401e805a8b53000c1b9901f0f960c9c3e4832102fa4154813954d0bee0df47dc92830ba6403c20b8ffd0c3e415c12a822b038a300a001c89700050dfe0be92830bf64ad43138c69258a02243d2940b1e0902260ef900c80b70fb404440038cde19ac1b9901f000a1f2c3e4817d1f3a3e847c985d70dd2187c1b484150ba617ec7d187a70b523e244329463117622e443188cb11a643b4375837f000600047cd88b10b5a25047c689591f1e085c9b382a30e4e073402d4959839206941148ea89283187c95a807105864b1425b84d10ed23e92432cf9d0c123e34038930921721c0c63745a9882a1ba42eb937b10ca218c46088bb0c6e16a4304867f1f1a07f403893091f1d19be36f88971f3a3e4c30189411f1e19bc7c4886f01b63e2c0e68f8d0482478a337cf93082a1ab480f8005064e0c848b787930b6a17ec7c58fa3087e19bc75b8f9b12b24b140388f8d04ba54ba4acc4d10a323e943cc8ef89283225c7c984150dbe1ab4335901f04be1bf485c8c6e912f01948a5466f8cde1baa3acc1cf009e069236ec143209119be43187a511761b722f0c14320a5106e018904285d31f2c3e2967080b7016c5f589410cde1ff202dc6710cf6256c3fe40578f9618543e386ce8063016c80f87cb0f921f1c0be803100ae17c430a93430ba600448c6841b0d9e0c9c37a82232036037c7e8910505d24f047d3441b8f96))) (q (ReplayFast.packedGroup 6 0x36600188e101121ddc02d800518c231f41c4844b18e1022602d82750c56000c4709183000a15242a692eb01b202240708c9118c208b61d584dc81c31e843d4904c8113036402d8003230609d431592eb034e00c447080050a92153407080890c6255441f4903b249e417c82384dd0f3e5552044c5490a9a02243d4821d0c4e137476e8f330712112c787421d83be1222070c2750062000c47080050c3e18840ef83a72aa2106c80640d984ea00c400188e120a608b406c861f086e554410e40d981b208b413a80310006417caa884a481b3414c25b80e101b110de30f81df086d08b613a90530f52016c00191830c564bac00285490a8631841c48c710b3e31f42238c9681c3069c00183e92859036602d82750c5600c4001918301c20874aa69551086e036481f879f097a3f9c0af86ad064e0c8412c8fc9045a4bac6b840d9897612e47f58fc101b23b5210ed03b0972493a070c43b087e40fc7e484bd23ed016e13a862b034e000c8b888e10bfa0dc43e587c90a92153427293a5265e25f4070933b0c4a39e488584dd043a31ec647805b0905087600185fd01c209d49d2897d0f960dc43e4933b043a12960ef9012843b069c10e805b8876016a241d03d20ce12e4824421d84ea000c2fe81a709ca4cbc9d2897d11c2038431287cb06e21f2499d85490a9a137473c91710c56442c79884370f8e3d140188483035a39043b380e50439120e1338d6e886f402c80b84b92019038600193a512fa17f40d3932f09ca09d431588e122e20c9c19080e11cf20954314910b086e120c244c1cd1fe910de3ab87c50f8e328463d8c0b086e1af43bb9049257a32743d290648907077c13a44378f7e1f143e38c871942327c63d8c0b191e157c2c486bd069611bc81e8f850fda10dca3540e180064e944be85fd034e4cbc272827511c2001430e8483206e40347fd904d0dde0382241c549000617f40d384e5265e1534470861d09ba4e944be82750c5600c48b8800506421f1c1928489090614c49da87a905ba1ee420d86ef03be32746488c3b194a1a5c3b3924e8913152400185fd034e1394997854d11c2187426e93a512fa09d431580310c02460c1519171000a1f243e284a50f761d2a241c549000617f40d384e5265e153426e93a512fa09d40189171000a0c84192848309120b7420d81df0b521a5c81d8fff2772493a20dd00b1fea106c80b45a98f8a1f1c37781df191e30e46508c9f28ce4a643e745319fb63f5c7ee8fdf1faa1a5c37784b90392323a252c53120c2405434b84a48a6317643d285310dde129431b8697117240ec7ff924f10d601743074531a0163fd480b805d0e0a183c9a4872a894b1bbc6438f4f039240147fc4275834e000c13a83f500624154aa8900f07e6411444b903911c2460c2fe917106e200143e587c90a9215342528ffd2676189482b905b09ba1b9c21d87a309723cc4799910b25d64e92252c1c52772443c82d861d20ad09d604581a78062000c0d382752aa23e7c0718fba834f3e9c01880e701c64044aa68fb081c30174473403180623e9c00191710cd60c9c07082230a920c840d3966c80b7000c04583e9009610fc02d438187ea022a070c031000623842fe80050f961f240be863104ea25f407083f525ee18547cb8f891f42106436f843b0cd90386001897d274a18c42a4854301c20df628d859e81c3000c8c1897d274a18c4018853101c20ba63a187bc81c3000c4be827506fa038447084a505d218741c092551eed14c61f98fa686fb000c8c1827512fa4e94ae7863122e20a1c1be851b02e50df600180e10c62012c20093ff000619ac470837d0c3a1be2276c54906421f1c192854d10a60b6c26f878e86fb000c4be93a501c209d48c180050a9e15242a1854d25d6167c1c0837d08323ed47dc8faf1f823edc20dc1cd27710e06857905c86fb3c5c0f0c4531df10386001897d274a09d43188031230617f41b887cb0a9e15242a1817d25064cac1f283e91f1a3e6c7c48f9d25d610643d481cd18e100c6335800311c217f41b880050f96153c2a4854302fa01d401880e10db6078431882750c8a1004941932b01c63ee47d797091f81078600188e103c24bdc30f86fc83c3000c47080050a921f1c2a681e10c2a185c30d86450c8613741be8ecf1d923b4c3ad80e7202d0df6193832104aa0df41c0843b2016071c7fc4381a026071c800437d8f8e300463280e70d7a404a0f0c00322e20c9c11180a100ea238400287c50f8e100437e92dd0d8e56fc1c08b1b18ae30046318c650ace0cf40a9814991f651da070c03100ea000c47080e103c240941be841b0802052220dc5490a9a185430b861b09ba106c073900d2016405c21d84b91e61106e2a4854d09ba404c81e9067209240040e384b9191d0df637686df201e185480941e1806201d400188e10c62078436f841b0802187c1be441b8c2a1b720f0c031000625f413a863101c223842fe837102fa078497b861505d1078603a87cb0a9e15242a1840125064cac900905a81c300c42a485430b3e03820a4c003000a18c485c8c5e81c31ba4315800301c209d41c08c9508a631ea070c5430a9e01d431586e90cd610c47bd841a8063000c470814907e20784310803101c209d44be84a50836456482e44a58dd2417220dcc6f08323f0a070c031000623840f086210292) (q (ReplayFast.packedGroup 6 0x2a4a20dc87b2a350dde393896313b20ddc2e885c90b860dcc00c80110b9a114c2328a590c9e020cb1c437785460ddc98882eb13fd0ddeb51859702d616ec2e6874d00460064008837102260ddc292837b0836020ca8349df88a6247a1bbc37106ee15c4259496392c629943e385c9003e27644e689ff2e560a140fa8d7c92c729944b189de93ff114c4ff4a6593b228ee1a989f5850e0d9a4e6c4531399277e3938453123e274e2bc89ac92c7274c229896293a71c9c4e989d988a628b24e9c5c300320b0c0dc814b002216ec0cc801906ea0dc400f80bf010610b4217853d29d64c0406a86f10de63b6406f90a48e4f117c39349c58ab6155c48d49ad8f8e58824cec69329e125f634a87da925b15dc46547a9acba522c248463f8c7e25f43d4816b125925b63ab92ac91bf0464b1747a980f25bb412f87a915e6274c4d689c513be0cd446f82872d4625b44ce8a871a1e029c2b281548f531f343d449d3869e0d9c1428078938b0a8c31f48df81f2237c31f816b12fb0bf451d496586e20ddc68c48df925a237c07e89df12b21ea24afc1990581256e2bb94ba857b1cf415e495986e20ddc3a38573096525063e2857b251123ee945815091cf0a5c472c34d05b523862cc858114f5237e07f8ac68f27114c55c42af855e4a22245cad3086e2492157c3712066000c192802300220abc240848b1fc20aec08c4485868a560a157c48500060c94157879300060c9415d88df11ca144447089c491cb1f1c4fa89eb0b8617343c591ed13b1237e00182ad1fe51e4e0018ff30f26147c46f88e1055a2712470c37320860dc400c8011010a0f0a46fc003064a0aea3c9c003064a0abe15782bb13a50abe0018ff30046004415182af02323f82242c3712066000c7f9803706e6410c2e1801906ee0dec33684ab20a64cb42428861158e21ac28584f7159e2b0c0c487930372401a469c37506ee41b42a8480b88a62aba336c66d1015232e1ba837129d916b62b687c50b5922c62b6931891570cbc93248838ada21962c6859e905f0a04949480b86f64c642b6856f14e610dc48b427584ea480a3f6c58b09bd1efe1a793348f5310dc57947a18ada162c2cf43e38b1e15421ecd379091d0f36b6c83cd07c60f6490b43cb8b2215421dfc3bf0796433a11bc73b06e20ddc11b479386e60ddcbab475d81fe0dd41b88eab029e0ce405092bf13451d662348afe8dcb114448f46dd8ad6543a307c60f06e60dd41bb837b0b3616741de90430aa10dee1b9837106f5183e1b9837106f60dc42cd859d20664a2221bc43706e6183c1ea83bd0dba4362307c37306e2486421b83bb06e20f2430790d08baf175cb8046dd8776183a337c8ab2a51183e00c801101090c6e0bc817b0635180614192928b5b163c9444531852e5202252d745114910de21b833d0ace19b42d686010dca19bc25286dd0a6112962b3833d0cda1804372866f0c1e1292372c4e90a32148428f8ad90dca2b1a337c6010c1e1d643378ac68eb319b4300860f0dd60cf428d875911da202cab847598ace217c31f46eb95da146c567460f8cda180430784e9067a159c4098ae10dcb11bc75580ff0c7b208c443848e8c1f14542888aed10262b1a300c66d09d2159c3008411088e18dc452863d0a32144430788131539180633684e90ace1d6445286eb0c7a146437245ad886e19b430085ad0a6212942b386eb114a1d66936954106e22084abb80a10cd610bc393c45314f51bae27485990c7a16042888a9c8a6319b428d8531150112965638a870ae212922d6c601086e19b42748567186e16b445286dd0dca146431e863e8dcb1b7433684e90ace204c57685990b022ad231ec63d0b311b7633685210a62204c547466f8022052c00f853101820dc454080a90c02447a336c37106e60fec00c8011010518fe03b89de8c7b16042bf8aa28c77140c2858ace8c6f0cf4410926d2da655da318c63114f611745574631888e1144545460f951e111c55a44ed86e20dcc1fc850b159e193c56584511539120e2298a58886f120c53284ed0ace183c4528a590b02111c2cc8a53086e18be2818a5e8c1f0cf41b8882124da55dcaa080a12da619ac2178a528c03105c20a967e8baf4a74aa045ad904249b4b80848b10b9120e241853114a516a638c80f92b8514c62b584a4890713b419e814b00220dc400f8411015255c4060882911de217438c853114be447c24191288a630dc41bb931c89db0cf40a58011003e13a42768a53018202a4ab8882911de55041b88415223d13b627684a50ad629942c08a5889db159c1b884a50ad62994a928598894b0dd41b8950f085a19ac244c0a12cfd120e24284872b8510de1ba837106ee15c42558091085a1c6433580a12921106e5398a5f122e30dc4e2438789160e1a1d3c61d0de64e7213ad209097e465210ec65d0cc209620d3c5b50b7e1a92070c5dd0c75022619d86770ab21f5202dc4ad292a12ba025c003230900c63bb84dc800b1ea482e40038006069c00283f30115001613a8031000623840448625000a0e9caa8821c800b09d4315805b0006460c3e380050112012c174878e81b3310c1788c2e8097000c47080890c4a1de431181a7009613b2002c00311c20224312861d0c4609d40d38031000a15242a684df0f12036407095510f52411a070c7a90f4e47648068d9f2091) (ReplayFast.packedGroup 6 0x1f243e38b8a886f4d6c25182b88557000c7f987c505460ab4155906d1fc21eb4a274419a59e410a20ac321064a1d5c16e932086f711d428784aa86eb057425684af008a17e4210839886e703fc0a7437186460ae2157c2af06060bf462742af982a0c246124237846e321427b8c82846f140c2788c8c845700442fb95308047008c20c84152239008e89384172439007e1398f5c80331d6ca574011889a0dcc00c863f0cda00442b7860f003e29642cd822b2511007e00c863f002219b42b785c90cda146c29085bb0b9a1d2c5408549055d004600c863f0b5a00441ba8371003e258c22a844b086e4aec36e80bf0d2e24ca00cc9bf004613a41bd8019122e142c49b96010c9e1b9200cc02309d20064506823689db193c3dc4019804613a400c84ed0c76043c4b244ed80461d0c11bc4ed0c5d006600c82fd1399008e011879706162552011c023003300644ec4023804608dc48f8b0a846f1d64182897e804725041a285830046170c139832d120e4c1c2aa846908ca237c3188acb046e2712318c6311195237e57f967b13fe29ca2e1c8df0b86268a46fc9bf120618c4234899e8c635a8c53245c3920e09e44a240238032008c12f827f04f218c446f85c312922294936897b0ab20cc43ea82f10cd6254417e86a910a2253246fc9bf120118c64df89012bea25c2011c941068a26fc011890d11be18c4456880d06c60cac3e282f1060a253442889508c6356242aa84650c62249411b89168c6357d453d8630921b241c48645c3ab1229ec2e1490d860a25ea483c3450b06156453548df937e241cafa84691361008e1a28583137e25644bb8023291e4c1c358832b121a57d44f24023804600444d089d311be57124d0d303046e1a544e2497792ee170c53d974a92b325644bb85c32cf6556cba54977868a160ca4793070d7a0cc455c4959ad661cf49478630928325dc58287c512b22b3c2aa9589114649ac4a0832b065a27ac4d082f1142621444d99477156925064bb8b0512b22b3c2aa87c5068a160c983826904e6250417889b3134221445094977868a160c2ac8331260e09e44bb4959937e24dc4ac8940937f165c00c92ca89db140c27484ec92b3043c4ac49ad8d7a523a4c4c58d0fe108de28f823692ab00644aa830912ed250600c8941148e0bf44f5494180320c2418189be92770d643fb480b8b2a4c0200cc01902de202a48fc44d018d246e1a692ac91a7160ca5447e5869e0a04951401980321d7614396ec8c5f13a41bd862e8e4f1c9c8e281dd21551c9ebc181d121891a960f181d92161122e98581d1037e5c9a241c64f0f750066241872702de18fc1ba837111a610b421793130d4a154c2bc85770cd600643f2848b13121664452882124da246c3ae893a8d4b0dd41b8842d0d4a10ba3f2c5830fc9246e3ea95410676240a241c48302de119431f448382de120c31f472782de1c9c31f48d382d64fb2375c8050fa91aa61938a9c8acb157c2378101296d1136226863f02da15922e4c59b12810abe15788d28acb113431f85650ad6290436e869706e20dd49f6842c8acb247c21b86eb123e1594226863f0cda29042e485bb0022007c2ce859b0182246c354928901520dc47dd84151f651bae48f8565089a18fc3368a410022007c2ce859b01821bac48dc28713591bae49d85c90b761aa4481867b01563eec94445658dd6159448d8567123e2a4a2b2c6eb0ac6159448f893a8dd71bac512844b145926b69448327127f000c10f4437923610dc54946eb8dd626b448f893e935b113431f89ad0cd9247e22685ad0c7d1bae226891f0dd6294c1848a8e94a7113431f866d0a42183c52946eb865e051c3e1863f0cda13a422d9571103e208c44383090dd629bc28b851d14c62abc52f441388de03fc20946eb828e1f0c31f866d09d2145429086eb15c22abe07f858708de104e209884e923f246c225891e9503166c9444a658046004400f857b2d7657d46c381191a351136226872693ff147c939492da17a0ae23f2c581157d1e4e2c187e4878301f486883c121b11136520837506e224b4226953f0f25277e3f59261118d1e4e3c9843713bd2626274850124e627fa226ca41125a19ac34b844d13be05ac53287930ab226243ea4a65948211344ef816b0032238c9358a6508a62afa532c6ad0b061fac1a289d893130cc419d8988889b29043788697125a10dc52080191622268c2c1814b06e60dc42268a7307f213a4a80444d889a258a520ca410c7e2994b5c4a41ad7226b454043c187824382352c5c90b7629043524933926610dc57f4aa386860d8a4d6c59d13592a760018220951703fc78041fd867207f40a9493f962210dc49f4a8780060c9c1408220950319b4405c80b0c7d29ee1ba83710af202f421647bf85021efa520c5770d4528362ba8cfc8eb300644d687590aee18c23acc019141a05ac37284370eb11b963728932941b11a4add801914820bc45064a6b86624c1a532c019101711a440549d38ab6155449249c588d2119453548e188d25dc21bbc7af2825006600c83768ba31c644be43778ba2299493c8a6513a60ddc53285c308be2a3c54989ad0aea2a04280957911da227447048cb8aa6232c4e24a65aeca0dda4ffc937086e2c124b1c91f086e2ae23a6c35f04b500660118019003e1654ac2835f0e5259ca2e1c5590aae)))) (q (q (ReplayFast.packedGroup 6 0x21403e816d1242284c07e9073014e02a44c8957314f9284e007801d017e55cc79c4a0d8ada462c34994a293ff2444b2e8a2e93d71cec7ad49e582fe05f48d888fe93b71644b2b41138042276400b89e5025e279c1a8929513d60bac2a187c50f8e279c010800f022605fc48489f113da050407f89cf0a263d6c7fd8719059205bc1eb89da93d7008400781131fc1279e17582f113752796010800f13b2044c0bf8181030627944f3832905d60bc41a889ba93cf3f541638fd293cb0bac4ec89e505920b1c2e285cf12120bc40a080ff1376273c1a891a5252a144c3e387951fd527960bf818103060bac178813313763f8c1a8832893b3003c010818302fa0aec15c87430229274e3e29294939b27b417e8a48938b250c05388fe937f1a044df87f70a7a4ada4dfc31f256e150433449b38f0624324d8c61927c5268ead3973f20e12686234845319fd267e2ac8bd692ff09643178252879b03049c043bf879a5b841e883bf219525ee12c95d70dd503060098009018125de2b483892576146c2a584ac92e3208484249659c8205b42298e5292c704f409b916a92b313dc2cc4955822e1fd24a8c57f1195253623e812309c1252600d8015107125163c1877d0831250627b9586926f029c79f950292670cc4a4e8362925b0cbc05396992e9124962c18555100a52b2115c1eb04a64a4c115821e923f20849368d8a8e9f03e4bc744ab895e1d3c255491787ce1ee2486c5910fe11ea62c6856d0fea045c3fb41038ac2040c3d4421384260ca2481c7dd0a7a1fd494a863a90fb0f1c235887d2839004604980410021183e2df82970b8216d43074901858245c474341178c3a4adc32e81168eeb1dd4ac648df80d60eca276c52109d9232e2aa8598917711bc2bf84c291730c943e2800305721d4a3c5c7910ffe1e2a41dc045236e0e742fc87e08cbf197c04b840e80230044938438f80220e3a41cc0112b6120de00895fa905b0044b49482b802249d23efc01127151e9e008966e8f47004479d479d802253823c6c0112d8d046e008811a8eb30044ab24539802214e2375c01122851b96008963c8dbb004488a46d78022590a359c0112add19b600896ae8c7f0044ae3463b80224eb2318c0112b1d18be00895308c5b0044a58460f802256a2303c01128851786008959e8ba70044a8b45cd802254822e4c0112a19170e00895268b770044a8545ad80224b2224ec011268d1136008933a886f00443ef41178022045a20cc0110ba500960088024882b4b5c2df840e87b716443b987f081c3184c02e9389093a03821ebc5590b06560c2cc830d2bd90f3e2ac85830dd50f0e2af94b6864300fc1cb42d98c365bd216bc5812b29072600181d503923fba165c7c90f8a17e48e842ab83aa06f47fe40cb81960aac6bf86af1b090aae35e86b31edd032e79b8d6b0d623cc2033c1351fd900a60458fa701960014165905d00ce00a482193d50b8500a60018ff30bba075c01483cf26be050c45d9053105a0aaa033c0031fe60b2c82e85dd01960014033808b1f4e075c837860505ae4b3c82183cf26be04dc09e88b91fda3f8443580ed27f254ca16bc2cb20de0b5c3da905d00063fcc0458fa703ae401c86b841510720f6c4169033263620dc7f042d785964174065800501163e9c0018ff305ae410c95a800500063fcc7d381d70c5a401a16bc5dd03ae00a41e7935f1c4a0bac8a642cb81163e9c2f080cb059641bc3d7844c8597032c03380031fe6022c7d381d700520b2c3d8906d262e20ac36b90d7200e186c0dc42cb802216ec06580050116000c3e587c9064a16b415d8dbd1b3a279c16482cb200e3fb430d973d0ba6410c2f783c2800b1e5c002844d20de1e743d1906d0b5a414a002c79700061f243e287c7064a417400287a7215e414c836878d0cb216d421b40cb8196106400880cb02fe1f2c3e482d720ba186c1eb85d285af022c7d382d70b850aae155818a85af181c0018ff30bba022c7d383cf0196075c01482d9215e4d7c0a1813d117622e48298fe1105a21ac98b818b2a6641b415184b70946148c0b6808c81970b0c0018ff301163e9c0eb802906421f1c192900705ba0b6c9ea9043272a20e44169317028641b482982ab09aa062c9e985dd20b9019e0018ff301163e9c0eb802906421f1c192806705860b5c2e4900705b604b40379043272a20e44169317028641b482993d30556032c82e45c98a920c84034966687af000c7f9808b1f4e075c19285ed0bde592483683c3055a305a16bc321064a0b7403682de80cf022c7d3806700da170a033c011009a005c3e5854f0a92150c80382d720de019c821806f2392487c9958fed20a6014c3de85f9058e41741eb903280cf0b5c837900700063fcc0458fa703ae1f2c3e386130b9220eca1b91cd04523fb40338fd1045e379c83445c9a00e184c16b906f00063fcc0458fa703ae00a43e487c710ce050c82985c920da4c5c41586d7286e47347f6806709aa3f443ca822f0c3a41a22e4c7c50f8e1eb432c938f089a120481991ff20b90b5e803804d00063fcc0458fa703ae00a49a28839107620b4438931720da1724033806f1fa2410c16b94188b93022c7d385c3826e3fb216bcfa705ae0f0c9c790528b5b000c3e487c5064a16b22ddc0031fe61f243e282a3055a41b43d896468b5b17b44969646889b) (q (ReplayFast.packedGroup 6 0x159c4a985c5001e005c0be8697146e23d4410926d2aee5c0442e80a101f21c6452d89bb13fe217c4d785712c76290c48f808714364b5c5148a3300fe0e848534a37a8ee28a24aecafd12520a1c0b9892912ba271605e869715c125764e2830512b9271622f96e686fb15a41be49999fa24a52494c00f002e007457f89c5125226144d38a3702da244405f80a701aa28a406790f09253003c00e836502d605bc94a80bf125226640538fc2938b05fc007801d160a0d940b59295017e401c4da8fc3037e2712582ca8f15ff0d841444afd82da299a579c71f0fe52586229896095db19d42b1834512652b860c0817d04492b6623a850f09c12b4e1ad85dc959f11d4289937d2f02137a565d5712a0633d2563c5750b5a3d6a561d2b52e651976380865d0e052afe0c7882c85ab0b541678328957305f401281f1093a46d40db4ab58ede0a7c16f4ab180a6598a557c4752a4529ae0068009025d26ae535951a9177098c4d548b98f9222e22f3c4eb1175084e001821286e715841b940198b0600621c3c035070d0bbe2f382ee9557000c8b94a9d8006479a51ec003230d27de2b489f694271bc46b649eb8ae627aa4a6c593129925260068948941b0d34974437b8ad20dea36bc31f0dad28164b28b788cbf108c32f49d38d1657024dac0031fe5259e3128966935f0cd493d475986aa1d624d5c34329dd1b5e19386d6935316444a287f492ab0d4c497494f853e1c5a4a3c46508d2317a497c95526012416947869f017a58bc9da95a091ff114c2348c7a91cb0d4c12d44ad88f212b23f2c1eb2d811d462ac81a588a631fa061c75101860694010816b0fca26d4472826d15f91f9612f818102fa087c05096e50cd659fc48288e504da24ba0d2c75104be5b9406181a504d209e44a345dd8f8a0ca20e4c0a92cfd06963358751039202840108a492cfe069448885cf9442117c0eec16d146d07263a8818102fa097c10f41a5814202f4b3f891081871d442e585c502fe06943f280c30f8e1b3c0b588e4834b06940bf800f002e05f44a981c503a2077404190a2834b1d440d2814b06c2299c0b941a58452172c2e285bd02fe06042e7818302fa097c01088ff2dca087c05e86a10db60d6c12a82530dba1bc40148ff30392417480383bb0bba057c0d280591fd91d4612f96ed0ea124864d789a90d5e26da061c34f252900863e2929512420d5c0108a81018606040be8695044a53c4509402180422812061c991147a00840618999154a26aca3a8af48187274c5558a9d13a62aac3a8833f0042275406188fd101a3d74229898e8187003c00e8a0d01860084b51894e93ab275457a4aab86ca5bb254ec021146e2a3e2298a28941b248450687c505120d6c94a4a3d86b6274a506c00f002e020c4e9816513451d46adc827904de2612183c56d0b3d00860b6816f060e008451e8455145100860b78307142600843a88a0d144100860c1817d1152008415c4a0d889628a2010c00f004204523a8ca8f0ada16f42e78693141a10bc3a887e095270d141a189b6860f2a3c3e2818103060ca41ab8306951f169404249218f8a2482540c46908a62aaa53ec5591265253e4a789a91556234c5524a7b82fe0d94803929494e705fc0be91b094df060c0be82b894d72084452894094cf2764184830512e5299609581f894c71624a5749e78e32279a3a7c567065e0d8c3a787f294bf15844964a5b830605f415f4a0f860a25e24ecc9d901091d3e38c88570e9e0b024a7cd1f28ee26ba183c30705e2283a183c2f3060e253a52cc58d2315294e2c694ea91ff0c1447f4a47a5625d7a520c5592d7d28be2859508945b43748d28131230128962bb9644942b140446549f78b16143c2cf49ed8ab216624f3c0f924dd27862c187ea93ab114c55d49cf814e05324e6c503119527062858ab0937315643f949918f8e0d7c94a498b8af6057217dc9e713720bf44fb42ab82fe05f417d91c6839305fc0be81c905563fc24c1c6df0fd5255e1e991d492430d4494a48e5801e06040be801d050e5574b72408582de0212173c17f03062392042c08505ce255c4e0422789f2055c989408582da02144e6822705cf0b9c17e8a2f0a3a24262b49318844f008400b801d121226ec4ea8921025e26e408f822713e250ac063912f01aa56144f0827f2331089e1a0856702fa1d9c4968227130524862b3817f030605f41ab95bb13e20d14496898329d2089e2c38dab295e097c11388f485cf02140bf8183124205b44c582e706ae56ec4ab82fd121227544f890850b0e207c93594e9295d0b9e042892102da262c17389910e4a27064f389b893230214490816d13160bf44f642e7932227b41738a1493230bf4ae18908931712044dd8911149227fc2b087251046221ca798a3312ae279c4fb495782fe060c1ab812b0ef60b92490c16d1241252e2b4851d0b3d248607f8101121102164588521001e005c04289210b8a145c1db851d0b7a0e6c010811902fe05f44ab89c1132203fc48495970f6246c44a549578a42003c00b80850b8a145c1db851d0b7a0e6c0bf817d020226444e790952126423c84880370bd24e2453394971316061c4ab49cf8a42145c28e85bd001e0e6c00b85c5076e0214080899100f6255a4c8c99107920f548bc4991a12a0ef4849492191621474010800f0232148400b89cf14b6) (ReplayFast.packedGroup 6 0x548c17889fa93071fec22d8a5c8a0f14142838a6c922324449d3495d93061474184895c930713a44bcc7fb08b629740b68975921224524aec7fb08b629b2494c7c306de0db42c4892891e709fc946480386ba19b23fdc58f10060c1c2c788030ff6167c2b5895d1521200e3fd880309d2148428a851b11e625e44ba834511222424560497992122b32390c721020525d6401890915a22b544b9c35f0cd924261b4836f0c7b158407f863d210923ce290898291230dbc1b585870eb62244a4347fb8ff613a4290851b11e6200c4ba891f12e523ce28d852109d2200c4b789848ff7200c4c387fb121225e41a288f30c9e46ec4c78a7f01fe35e4ae1498f81524a34b3f825f22cd23ce40188f306622b2413f9265153523ce61b898f13c623cc1788add124e282a4c7c27f118e25c64b8885692f3261c3fd890912f2263c54b844b1579264633586f8931f1d344c788f314fe112c54d498f9506112c55049798ad621944018ad5186e27cc4b784f115ca0bc450c8927852e35823fdc909130e200c4bc89750ff6162c493859f0a7e548c4c849278b16263a3fdc16d124e266449e8587100613c43e0836906de0dac1b6922d2442413c1f487fb21ba215c07388c69333200c2c687750b3e15bc4c8c2f1121d263e2b7859e91e713c44b74489871223cc38c96352f1219ac2449312930f2554401498586122b324c1c803061225ca4bcc5670abe25d60b6892292e705b449a4955860a0c244ba487590ea1072401c9550b1a05bc1af816d1226200c4418a4b12e64f9451849778e321f54335963492e725bc28384f1148a096c51a496f8ace0da41b780ff0c7a5642401c95502de05b4489836906de13a4290851b148a28c42b080ff091e222441482f92b2227e44018a4a92d3522c755495582de25bc5258a4f145625a42c489550896288a4aac56706de0db43e08147109e207c208833d0ace55dc0a880a101f203fc4aa496f82de28ac0b78a4f0f8616244b78455147d25be2c7836f06da525c1be898702da28c448985612b16051ca2e496982da244a4b3d6a316012586b9c950692bb112c55b4955946225dc5114953a94e286200bc27f002d24a6a359488924319d4aa0491f86d20dbc38e855f266255e2434c71d0abe1232401c3590cd90e162c994828597055cb6d8118831b01dc2298c4480cf172c0b44033923e05b403b855912420a5c087816b2b02120415189530ffe35f40018029136a3f8415f83bb00661c640339053059614448198ea30bd20e142cc8869114a200c936974f0319019e08789531afa3f84494806692a70a5c10849458a163a2a108d5cf021e567410882b89287536c15f492182da0c1403b95810612114c63e491f92420c1414b810f2b9e247c4909581125f0c246514929ab9e0a5cace872d01621782490c297021e573c48f816b2b023ac41858c50923f4d5c3a3962a839743840e591fc808707ac14e82210c02010c01248b391660aba488c36d06de1fea479c5712b86217407c88ed211650ba45ac64f08050f0e28194ad078623b4299889d139920ae17582f11b591ea6020965502291ca61a985770e511e9e2ac849b0b311e8e0f5825c8f3b215493583450b06260c53e478da4d6347a00bc675002d1d663ac80fd02022e523accb5d01fe36da002c005158d046e002811a8e53001449746eb800a2552368c0051351004600280108d6700144a24117800a045a336c0050f51183e002860e8c7f00148f4438f800a0e3a31dc0052c7118c6002882a8c5b00143d34607800a1e8a2f0c0050f39174e002878c8b9f00144b345cd800a1d6229cc0050a71172e00286ea8b93001435945c5800a19b22e1c0050c7d16f6002863a8b77001431845ad800a18b221bc0050c0d106600285e085f700142e942e7800a1732155c0050b9107fe00285c283bb00142dd41d3800a16b20e3c00511e506fe00288b48307001421b4181800a1062012c0050049016602c939682ff19acb42417dabbe152c27c40c383a642fa010c1c7216100160618021000a0aaa043c58b258901fe1a59276804300844a98afd12c225a2010c0052dd900760df91fc802f158c499400fa0fe07fc8714005803a021c010800500fe0a0c12f800f002e2bf4041817d15fa114cb73417d931e2aec552960d120e29dc27485091382140c52a8a990c9e4fca089c58b0a2e462a00ec00500fe0a14141898512a6003c00b801d0226244405f80a7010601ec83f4113800a01fc14281dd000a01fc1428a8e810f0014ac2807e8043001403f82850042283c524407f950201fa042c729285501fe03c808700fe0212043c07900fe00140bf800f002e060c0be84b110a64f1c9ac8a6f05f5021657e895280ff001401085c50b7a003c00b828102e2020c4ec865114e627944bc89432b5625ba002c07f010a5e2c042836500fe021c0bf800f002e05f40c0816b252a020c0898005096225ca0c0c4691411021e04289910b96171403f86d106ca0b9c53d815f252a2664834822f12410216147807f932224a4143802104be01fc52689b7161a2a4cae4885724da021453389d4810b271454a85630fe624cc38c866b15c2055c52d89f110be2c1c042845f15e901fe494828712ba269c03f89c50b9d01fe1438021149201fc488818102fa288479c80a92cfe19ac112407f850e00845248911067a))) (q (ReplayFast.packedGroup 6 0x232c48f82fd08a6272a47bc36906de1554247448d92ea1234269c45f144512364ba890f133a1232211c9751246108c246c469147d108e491890f131615ec3e28975000a134c2c9842308ea154432f94f0884758bc1a2898b0af61f142c187c306d20dbc1b6893d0b3218cc45288ad110a203421196f30e3212344c98ac888470da41b5842908464084264901c89a700144ba890f0b061f0c1b4836f06d60db44aa88f7107618cc810901d1fb2134c0998fe492ab27ac4aa4923921e00144ba892312aa269a49ec5551195248e2c194f7133a23dc41d89989197114c54d43d986d20dbc2aa83d91195247e23a8575123e1d1c9ab810f2b9e4ec425943db8b122a9a002c4e5121e00141ed892316062bbc58449398d8a26ca49ac59108ea0d7c17d95d302d207e4273851127f9248e272890f000a0f6c491816b0612292a495c581156d248e487816b121e0c245778a4e923f15ec23a8747021e247628884ae87b70f6c56f891d123e2b0417f89d700660be450143db87b62c240b58a4f123e0bfc56a89f300660bc450c43db87b6248c0b589a692470c244bc82f1142203361af87870199244e53c8a9b2aa6295a1edc50515d605ac51c807705fe2772002c90f09ca0f6c0028912923b05ac51a491995c623945254005800a1d345714005923200143a6886988a62a82002c505150a2b5c03b89dd0ee616442bc87c70a0a574c4348ac508ea276c28984dd2a3e1544094861f0c0e102c00249198a0a1d3422f8ad6922f160455e491588fa048c0829432922714144db8af687b70f6ca788aef152e1a4c580850508d22bda1edc3db15de141457b845788ba2c021edc4110a0a53dc173883b08ae2b5c1ed8af688af115c2238aa107b629d428c94fe87b71b141ed49118a0a05ca487c5051256242e229891c91f3504c26a84db245923de2aa855714fd23762ac87c106de0db41398633062e4c1a434c55f1305139627289750afe23dc08e811f1222248c487835711f2244c43489390f82156448c89352b7624f446e8757255a245419b890a91bb15fc1b7836b20322374403831729c524562ac85990ab21f041b7836d11462294427926d0fa61c6448b84651229245e1b4836b0a3e40d448b9020923321a449c85590afe0dbc1b58599135e228c485888b1352246a434c5731b0e24d4434893d0dd716543754869923221a247cc9110a0a23e2488c4e512ea23dc0b58911134d26be2ac8a4710bd244608e811f08be24442ac89af14fe2b444dd899d159126ee22a8a9a935f047c4d749b788a62af24d7c9b713760bf44f749118afe26bc48849bb806622a450b49af88ca26bc01989fd13f656b44aa49af85fa0da41b7836d1392270c1c489bb0c6626bc81049bb86d2408c4d7c51f12a926661b4836f06da40c48178632922328041ab82fd13a215fc1b7836b0b32228c445896d203123de272897513320dac1b7857f0986201c45385990ab226bc488836b06de15fc2618807114e16642ac89bb11ee05ac51848f78afe0dac1b784c3100e23dc0b58a4f28ce27e401989bd29ee0c0c52249c188d2114c55649bb95de24424d7c97506d60dbc2bf84c3100e229c2cc85590aae13944d789b708a62ada4dbcd8712a926be53f8ad12d4611a45644993aede264a4ccc36b06de15fc2618807114e24642cc498f8ae61baa48cc5570ab22462498c5950e51246648c89392d4624c4228891c92eb141444844e58a0a1394448c92b0a0a05ac4c78a3905fa277241dc57b1076262c0249111073a17d4b7944e59122161c24084b70a0a0da41b5855512ea1394810901d0a460fb44d78f9089cb22444ba85550b0e120425b850506d62664291903509ca26bc7cc49b594d22944b518a70933322444ba85550b0e0dac4cc89af8b320da41b7836b114622944458885098604c42474999933240d41f98f9493330f941f48f9889cb0194b9784e492eb15542c387c306de0db4319491182d6292a448c50506de0dac1b68891125624f42bf899912a21d5c45195d310f2222c35684c3023a50ac0648445123922464488975122126a63ab9018934f114c515499986de0dac80c92b312a125d62af898306d20dbc4ba848f110a22944a88505130f263c4ee49758abe260c282836f06d625d44ee857f130d25d64ba898f8a0a01da4bac57f11960dbc1b58974922314141b7836b06da2bc4587857f1196228c43c888b0986130408e87572856574c06486ad088a2ada448c36906de0dac448857f0aaa24442478987919625d6451888b12e924464429322912314145778af690d321a418b889091bb0dbc1b5891090d31f0c1b7836b06da161c3ad88dc8a0b05bc28247fb86d20dbc43445058a0a1fec50e844f145526162048180921349b4410970113ce2172282c3090a09141e2c58ad88a0b141427485070a3a24224bac133098524263fd816d12ea2614484844f123926162278a9a92f30bf44f445078ff629b42278ab28a0b141c2c7850523162a32282c58f0a0e1fec8c58a51130a2a0c4bc850514fe11d4a9182f113f925e628387fb14a201f44bc49858a0e163c8c587fb14a201f427d897986d20dac4bc497592ea29724aec3b1076616d400483988a0f141c2b4895d263125e686e9221286a48b2283c50712f1260e1b4836f295a1c94998450792ba1fec4c185070a0a13c453093190a7e) (q (ReplayFast.packedGroup 6 0x1408b855b028e0dbc1b6848d015a053c261898f0afa18ca0a7c0ad029e02b42468005022e156c0a3850506de0dac1b686331332414482083e50a562394291414f8afa1ca408b858108be29e2056c48d08ba001408b855b015a2b5407f88f7111220a40a780a908d2259c54b40ad88ba045c6c38b0909a6164c23a89170ae611743e28005022e156c0a3836f06da16643199595114a0c4c4f9882102a24d5c3a380f9015a12cc2128a9689a711746c38b09000a045c2ad814706de0db437585990c665654452831313e620840a8874705f203e44a9448d88ba045c2118d87091a142c584448d884616544c7445786c2117408b8b0f091a142c27b8456891b045c4958005022e156c2cc88a510420dbc1b681470c660c4c7558ad12ae21194548848d14e1115e48c8b02815b117408b80ad08ad108e22e811708461392261c57306d21f74818849f20a1117608b8583000a156c1b7836d0f86051c31984e90a16142422e84e514da2acc2238451151a2bec24496a31605117608b80050ab60dbc1b687c3028e160c31985090a06130c41484352a2a22944a084d309d211741a485ab0a76169c4e88a0102561dec48d453b800a045c2ad84c310520c340a980a102a203e42c1836f06da1f0c0a3863309d2203c4768d872d3e1dcc29d89ef2da627223b9c005022e156c2618829061a054c1a4858306de0db40a387c3101e23b450b96d313f916ae52e8a61155e27ea22ec117000a156c1b7836d0f86051c2c186330a12140ca8a880f11da23d43f585ab08ba29745348d870dbe5504538445d8b5611741b7836d022e0014a8a88f50b061fac2ad87c3028e18cc28184c3105210d44528941101e23b43b986df2a8221a42d38d8715c521a600281170ab6051c1b7836d2a2a22944a084c3105210d43e185830c66140c22e85ab0ee624a4284891315361d0c4e5477395ba278c5448ac90ed31d0caa945ab88ba0dbc1b68117000a545447a85830fd21d5c2ad87c3028e18cc28484e9101e23b436d85ab0e32217424189b488bb0dbc1b68117000a545447a85830fd21d5c2ad87c3028e18cc2848503101e23b422e85ab0e3221743b48a5d1b0e29c23b4c36f06da045c002951511ea160c3f487570ab61f0c0a3863309d2120a22ec117088e117455645ab822e00142ad836f06da1f0c0a385830c6613a43db44d3822e160c002855b06de0db4a8a88a50f86051c31984c310521da42d589410a1610d42848a35148a26f450e87432aa6134a3b4c1170b0600142ad836f06da1f0c0a38633098620a40a092588dd7045c2bf858315c902b600281170ab60da41b6866b0d2a02b235fc64b0e0516c634687da8a771d0ca5344c3800a045c2ad814706de0db43e185830a75130696283b900d650aa222c7b50c92253c0c0441d853e54da1edc7c5297655ec39e853f0a7a1a3434089030b7a0c7438b87f10d8a0aaa056c9a5015a54a443a8824840b1ddc3b68180822f14141028ac5000a045c2b38af11b0e2bac03b85b0822f14141b6836f022e2bdc3e18005028e0f6c427881f000a141435f43db8a0a045c1ed8af6840b141408b8af70f8600140a3836f06da158403b89dd2cba207c1ed884e822f14141028ac5022e2b5c278850500ee14141028ac5022e2b5c00289dd2cba2a9c20e881e840b14141028af1088a361c57544458a0a0814578857306121bac51c441d8b0a0dbc1b5836d10f2222c261811d2856130406487572baa1112176c47b2ca5045ea0985050f0e281c3b98aeb0f060814578800506d20db43b48ac50ac221a444886b305da2774b8781dd022e266c3ed8577067219ac54280ad083a220443b48918a0a1b0403c48698a0a16449808a390ee62bac3c382f3140d202636089be8ed314141028af10b22263c9658004840b14143b48a3900ee2774553835f0b2a1fd43fb87570d5a081417f8ad70ee62baa3fdc34329e91da6282876915d6239456b80c728261ab43ab8aa7040b00142b387c1028e0dbc1b5836d0b0a22541028809023a56642224205800a159c3e0814706de0dac1b682048ed314143b4871f130d1da6002964b0a0a00142b386bf886a261a2d8c30313b900162828005112116be2c982fb02d10016002890a8b57140c51845a78a0613dc56040b9816602e401244e58a06142c56644238a0613dc56a88e51581089e55984f711ca2a82002c227000a13dc4344227800a13a428485030a16089a188c3ad0709089e465845308ea27045598a5708be29e44898389044e1cc439f94ff13090016272890f000a25d4211816b06210f662ba847512390c461ec89a70ab20dbc2c18599114a22143fd836d0f8618cc18883cf062e560ca4785b10b56241c178876911aa235c45f88c30dc215642cc88ad101a16ac2d385af2b92237435f844b0cfd0f661ec891f14610f663e1855907b2160c1b7836d0c66166418888a524da1f4c38c891f08be288caa984651439247e2ac836f06da1f0c2c1863306221664452926d0fa60c5cac185b10b56169c17e888f05e24eac39543d98f86160c1ec845f15050f662ac836f06da18cc188846514c2123456083d902d603e451a962f11ba265a246c3891331108e272842315c625d4487845f150611a44ce8adc8847243c0b5842314960bf44f7830905e22c0c4938a16884700144ba8583121e108c07c848d07b2) (ReplayFast.packedGroup 6 0x1fec7878ef310263bfc1be844f1d751fee3fd8955861236024a4c9491abe3bcc13489551e26231c930947692ab1dd44a9c2f11c5d2526b50882110ae25242258d6a929f1dd41788d34929309a422588c705e23cdc3ba8e3c86d307b42f042c586be504c06386ad0d8a05b45d88369019e0b142d3493d86120bc4726491f923e05b4495c44b176124a6786960d1a21248e1848f0e923f05b45d1491d82da2d4248ccbc708c22e8a46ac8dd11a9245e68988131a0d244ead795911a0d244667d94771a2d212e290884a921f56ac725490b9ede533478948f99c96533471748f781fa03fc6f048ed8abe1c94b3248e383ce099410348dd82de05fa46ac7e502fe2e2445f88d51d3e204c7488e85089e232c73348d786b61a5c0f5828325ea1804a4986a9017610dcb0c897a91ab22fc8dd85211cce113c74248bf917e39da432c56b0a422192465c51b0911230e74e84551d0922fe2258e84912b193c276957f0df120f607290f0900b0fe431195e88fcb05b40bf44c38712147c45a417f898605fc29dce9b00ee0bf46f545338d2e02f4b1d44c38a761564261817f100a1394229845f08ca14cc7798ec90ee633ec13995851e6e160c1a288c72bde29f442d87190cd6227444a477385061f92299c46508be114c19885590f8214cc0fb82731ad63bcc76483432b92079c3f98a7d10aa215c42d87190cd649b444e88950a6e213414987730af21f1c1af88bf1e4a0e24b1d9257107a0ca245fd5792cee3cca44ac9ed139a13a4b1a8f24912357244638d848a67119422f84530ab233ec6b58ef31d92572434b80bd2c5e215c42d963b085e03e4442889d1e4a0de428189cd0a66123a444c6a910a1220617e8dec90f30bf46f94877860a324a407c3431b0920160bf8804857f000c15f480588a63a1207bc28303d60d6c97a94932dbe10dc12c897b020a586414c854d01ed16ae89a8297294e52d44a4862d0b963dfa261c17302ff05fc03b84c282ff05fc2d5958509c916ae0bf853b100a05acb7f85ab101d2016771817e8f4f114c22f8ef28f3b160c43442e98d8e57a20bfc53b02fe05ac17445059ed605646f642e985d2139224bcd132b563daa1dfc82124da55dcb80885d2a82028407c87190cd63a1c97683890a525c82174c2e9077e125c282815908a6375224bcbc906062d8a1dfd4130b2a4c0436282e906a2169c51d83be85ef31dc17b8e3c877f0c8ca0980ad0b2a4c0436087c7013221cc0fa942b00160274b9586f30dea566caf8962d25da125c24c83ff077e3aec2258ec88b4f524c3c5450588a63cca174c4e50b2a13cc3b880c7261a172436080ad0c92114c22f84651de63b240ff838b0c7610bcaf293c082ff14ec174817f09cb114c272417f82d61e742c1845308be11942d3817f100a141478781591b8d14162ac8877104222942cc85050f4d21dea8d8dd4900b15645e483690a1620120bfcbb11ad60cf41438559069621dc7878ebb0a165424bad817f1c5e1d5c322891b2cea283243bc87709d23d44244849a90ef00141a5833d03ee160c36d85592eb61664a4783cf114a1aec35b926d0fa6177c38293b7117a2a7c3fe45a78b062ec42d38ced1e1e21a628595008b4f160c67d972d2a7a540438c866b09d23d44b1a849a86d3169c5e442e985d20da40b5886890eb11a422f8f0c90d311a422f84651bda2f1c7868edb186e3d3c28f848886d31d741b4880f02d616aa407c4691a2116ae2d58583179a56ac7b7436982d61e5c3e0879d0b06114c22f84651762051c19e83692b5e5cb4a9e80a72a02207c41287190bbe19ac33884e90a06210c1538d5f1aaa58d46bb42a7800a49ac132834b03ce21343f587e9040205ec38486bb054e57421b4ccad06960da23cec4531e6d0ba61a8845308d20ba44fa8f3085d311a41748f6f1a22160c0b585aa85d3119422f845302d60ba46c28b51195a35542c1972d0c9e540438c84e90f790ba61748f370b060d2c1b495af2e5a540440f871909d249aca2a87b686d3160c19e855919da339c327879d139a16641b48d0685d315645e68b971676160c1a5864f06761e744e68599177a13a4174479d91462294935926d0fd61f5435689908ee7160c79b46eb92ee1f4a2d5c469178e5cb4a9e866f2a02119438c866b1e1a13a42818edb2c6a3d3a2d3c85f16c514ee2298f348a0b13a42448f5089cb11a479844d38c9e3aea261cdeb06023232260c50b0ab20dba246c5ad008511763b8898888af1d0ca3f836684d70d1413592632951108e28e918a81e703cc1b5432d868a0cb4a3b826324c505fe2ac83cf02fe523a1b7c80510bd0db6a3792b114290dae036812e86d313a424443138ace207c47181fd2a81089e08384f8829f1e744634117850e1902056c6230981001600280ad02962442056c45d022e00140568457062613a4211822709ee14245728a7508ea053c54b95530b5213e2113c11708a60c4c08b850b044d0c4e1b48313022e00142ad836f06da02b422b87c1028e18cc2c0857f15362a8440988e515650da61898005015a115c22e896f15a90c4e08b80050ab60dbc1b680ad08ae1f040a386330b02117455e80ad08ae045c002855b06de0db43e081470c6616040a7857f0afa29e455089c10ae21f1c23a8551081610241a9836906d653ac47c86d102d20e4406a806b2431053e22f8116815b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222638880f508fd21de2ad855717451a6e34d868903011396272807890cb3d44292920a901f09e41378cd88fcb2fbc1398c488d6b18943ca46798d6a19e23a7c74f17de09dc647474f84fa09bc68846b98bbe03ea35ac27304ee3a7233cccd904fe3442282c5051a8e09fc6bf450584d209b474e4497868a203a07dc0fb276d0dae06280a522310afe0f196168467454c0e69164814b029405580a91675029667680a71745028e2348f0a800b05fc002823301460afc7b680a51b0605bc75082731a2a235c17e8df0814b09a405242bf84fe02960b78ea08147001446e8ea102fe0afc1b58f6d14a63dd41a2823301460d8c42b8821014a163c211816d1ea642145e5436b800a05fc46e8ea11e6a028c9328f75014a001446e8ea102fe1dd41788e4e81470cbc05142bf82fe163c0028d83057e0d0c0b68bcb065e0d8c42b8821210a3d4c1be8edf089e3cd215fc00511ba3a82119c00511ba3a84119827304d234546c1830905fa0bc47b88df10b8a393a119c00511ba3a84788817f0fca2f2c946834506823dd47278775014b0c247b840a382da2f2a003c679225500160bf80a3000e001446a80a5046605b415f885510ae49ac410926d2b5e2f341a2874f0a0a2ec4448875703d21ab41988895089e2e5a15fc27306d508ce20889951a2e0d140b68b3b0466215442b926b24da550442e8cfb0bbe1624a4487eb295e1ad435c93b70e0a03ea119c8c704f22fba052ca53014a05b4178830904661dd424b8bc88467243c5ba40a5814a1dd41848d12814b0bc466540a3800e001446a817f014602941a2816d123e159c4968ced089633ea052cf132c1a345a051ca53125205b448f95ab299a33b2026c30905fa37ba003c17f11aa0014003804d014605b405286ad04660afc13f827910ca235c17e8c1e90cb3cc47b783450b120bf43f58ded0a6223d215fc2fd057e235c6ea8df3068a16244ef4233846607a21b5c8c710ed02960b6836b10ca029415fc2fd057e0d147b78df3111217144098f72857f159c17e833106c61fcc42b871910424214b8080f9111237b44288297057d22261988977119600a44288dd524ca37ca1b5c3051641028e46a8005000e0dac13f80a311ae1d8e17e82f11b310dae0bf8005000e0dac35688d5009a1d8c198836310aa49ac44488d705fa37544578df291232f344578bb0911323540bf8005000e01343b1833106c6215c410885524d605b43a7908501460cc44b7474f8e9e2f1a1b5c8d5000e0dac12f827f0baa028a1b5c17f000a001c46a804d0ec60dac432c69705061bfa3b1c345068239421b5c17f000a001c46a804d02da07ac49e833106c6215c936882110aa49ac3cb836b15b63dbc7258f31178e1624a5787eb0d720bf4842885d2a821d8c35a87fb8bbe1e3639588c511350dae42b926d10422154935835b0b1e0cc43a79577210a5c0442e954101f21c6405089770cd63a1c28e8393279611e42e5816906d609723a7cbcd1a3e2ec2282cbcd14c62ec217bc7c925dd062605e962f065232e4112404d94a607ac0b6804d127a1ffc0f482fd0a0a37bc40984671bc2232c6dc404d8eea0c140264007800a23540bf800702da062413c8c77089631aa119c2f105fa2dd42e28b6283130a0c529818905ee08cc1a2867f86123dca17bcba3179a2f242b1834505e22bcc4998b7516c619ac44441898506294c0c482fd04660d141a08df30b8a3942119c33106c64a6c42b418992562e8a003c17f000a05b446a8189014a001c4858345118e4a3442a8f0d0f1a3bca0c4c18904650b161848f6a84671f1c17e8309127a21446f741e986122f220c4c775031209fc051418986b650143b5858f29ca14e43ba81eb02da246417e8189068223e20c4c56706620d8c946893310ae371c335882103225a94b7740a584fe09e464740a385e2392a003cba3178e2bb45e6400591aa05fc0038005014632b413980a51122215c41095af123902960b68b510ace24b41a083091a6a1dd46c040a3814a572442a885724d6208448895af02da028a052c0c70d5a05b413483432b92215442380a50312159c92f891719f6232c2278ce683132ec4adb8b3a814b215c410816d0b1a108c4328913172e113c5d84005800e23540bf87fb000a029207dc8c1113102961828c06800b00140b6858f2b92215442b926b1042028c84280a50846232c4a79477089e3b82052cf5528ee3c92051cbcd28ee2ec2026c2f11869001606386c10d5a504c056826906861a5c36d81f70ad61044ae4885510ae211c410926d058a159cb7782fd210a5c0442e95410142028c05280fb0bbe10c4217840b0e9e0bdc0678233046a113c0bb81e90cfe22f443580050312013406a915e85ef3c9479983910b860bda3a7c58f084617246f085fd0e9d0b160b6858f1762113c5cb886506fa0b142af8bbc8ff7001c46a87fb02fd253e1848f328ff70cc43fd8d7f1ad609fc9328d85129e25523fdc16d0ff6259c13483312b92215442b926b104242144ba896f92de232c4bbcf2524ca3d524bacf6f28ee3cc24b7c46708aa3b224b3c16d0ff6572442b88210ace5bbc0508269068624cc335856b08621024aec49498b86504a3fdcbb108aa2f1a003c8d50ff605fa002c005000d226600288988b6700142d9489b800a226a3fec0050ff9247e5d1960d16751fee48f858f1292) (ReplayFast.packedGroup 6 0x1436099918089af164c012806710f20a9403593c880cf0d6c03344a388f6138223ecdb11d323ad41e1c1010785105623484531e890cae091812902c2057c17d82d3093a02c428642cb848212d2156c0470233117c0774107882a1542077c4531df9011e49e962f017a55cc08385050656128c1568165106207ac023800d01de0ca4001821f0482020c23e404783d658bc08c82cb0076011c120847d89620aba156c6ab017a164c2cb82a502d20c7418f833f0e3e245c3ab8913055a13a4295948f0d5a274c26b847d09ce0eac1f2869889af1c7c2c18599114649acb1780bd02320b2c023825f044a19ac34b84d71102243c22a8858855b0a944a682ac922f560c485c45311850ab6355962f017a0464165804704be0894156866b0d2e135a251c32b127a58bc08385052ae602f42bc85930946146401493cd122e261c4858165106207ac3b9832901de0464973891d008e10bc120869d040a139c96d91b1128d242e28c84e90b2605a419f871f2b061d5c48584e6922f152c23e92e70859242e28292d725b61704386c5b50ea61ed2251c32b127a58bc0839573017a164c3868165106207ac4858119008e128c112490bac5e02f42c980ef0652128c001822490631414b5b89168e1b58bc28280bd0af2164c0b4831f094608944b7804722961ddc08c847d130e137c10292d700a60e2c20144a38d3a1a2c10284e108f61d4c3db432b820e24f4ab9962f0b2604ac091816102be046497384a309d20cacb17803b017a10bcb48866b0d2e135c440846910b10cae2c9893d2ae6041c095816102be58bc091811925ce128c274811d0a3258bc08c803b25ce03e405e842f2d221a5c2c1871f0b32229c456881b101a0cac48f44a3ac5e011c01d84a30d5622cc156d3a1110248fc15691e089af0d141958a7d10b61f94485889d1061128e05e8579094613643b68777130e1a62251c0bd0af2128c9e1842c894758bc282857909ae261c3db84a325ae17042da8752894758bcab580bd0af20eac25184330e1a1a740c044a3817a153c19484a3085d1c7e2ac85551215128e10789a2820f24f4ab9962f017a15e42c98475021a041c4bb838509d2144c28884a3094200a42a8840b03a626243ab84d1129e0cfc1a2834b02d2172c6a68d4f1a461c7c1eb494f929e156423284531da126262c98579130e02f427383af00d605a418e89130d33060434e842e870b164c2bc8475130e02f4086962f020e25dcab981f9070a188c4c1898926b61a6434e85fb054a172cb5a49898c46554c96b806b054a11948f54987aa3e274a4c1c4750c0e08144bcc3912efd25de094815f05f625d624e942892df164c4a684e125ce5a6a4b3c51112ab1194229845f1d6d253e23a8593070a139c27487572b0524f6457880e92575a0c17e8dc4925302dc17d491f828a01f46d08e6f07863992195c345118e0d8c1958ddd08a237fa48ec1eb05964a4c10f815d042614fc48e877b0551247627384e10a322472455c58308a622aa48ed2cf27fa4a8a48cc40311c1245e99c811885b70a7416d491388f61c5a457c453115d244617e8dc2921f3a2ca2c8e0c9217114c79648f98d2a180246ec50b0a063d8a401c5551005230e28585031e5522fe17e8dde915f0bf422f8dc29157117c4e68ef0913338344288d42888f4b943f2850b2a1238dc2238e448a03114c22f87d11de2140444748819b5a369cb208d9290f34b9444088790a06117c784488185e2397a43cd75510f20bc469e4879866209a4983858108be3bf243ac2f11c8921661758964901f114c22f8e729007155c78447e588a63d1a3e8c45308be3be23d3c4531bb51d8e2298dde8cff112c62246799b46112c6d240c3818646fa29dc53b0eba013229dc0050b2e55cc0514505802a002408c40a3814621d47b3436b8c5a596c0f685dc858b05ac02641e99ea23d347b440e1886e1bfa026c00503d25a8c002853b03d20134a4b880f0fc9013629d858f01c207a43d388bf000a525c2b6859f009a0df41b58f13068a0b121b5c36b068a4a34495436b88963cda026c04d1d76113c779404d86d6149c454804c86d7169422d82fd1b710b166768eff14be2e8a070c00512e614ea01bc0370bd203820f4c1e911860b140028f3106d63dbc1a285892ae619e468887a7178e029c7ae885510b249ac40b87eb2a3a01ec64741e98f4e230c162853b000a0dac282876303d20cbc13f867f24ca0bf44548dd48ec7001429d82c511861e9c1b594a50a0b09fc28281e9065e1d8c932894e8ec719fc282c27f0b4a55cc45789770a0a15843b1887912591d8e68b926519f514165d892651799125e1c4851b07f50dae00287d1058b22fc24b82c5092e22fc13f87a706d614145d18ef311563c4a282c1e9065e19fc1a2850486d722fc24b8923000a14ec3f187a710060daa24bc8bf000a14ec2d28881000a14ec2d288bf04fe1e9c4578497113216943b18879868a21e23b1c8af0a0a21e224bc53b000a125c45f450584fe49944798bb0892f1dd42d2876286d722fc002853b0ada0dacb53849711e62f321b5c505051a0daa46ac0f304a51e9e0b6853b8f4e14ea462ca3d04ad16f65df85bc8f4f05cc00287a7133a1392457c32f06562d8a44acbbf018e2254a09489b868a156c49648999e26499477948958ed614e2113c479044d22460f894b51071)) (q (ReplayFast.packedGroup 6 0xc44119432589c60fdc3144219843210c4217854b09be139c997973100e50bb62e085c708f60bb40da86d909be1d5c03984e907ee0634b028233051e0c4606f95e28563164c0b4831f0215056e0238023226a24542c9816502b6082e0358311093a524a0adc047122a008c89a8165067e164c05e897700ce556cb17815b08fa127404f821f26a2097c34b890b0649056e011957300d2017c2cb8047122a008c89a8165067e164c05e89772ab658bc2bc815b056e0644158809f04265a24a29820b080e14ac267969b09bd101e2039343081a138c3ab86172166242c0c6440d89d210c42a584e70eae185c859818c880f11ec17684df0eae13a40c690b307e210ba0c6c5970ea2063424282f1187d056e0238915004644d42c980bd12ee056c23d829b09ce1c2c15d415b8b26008c0239135017a24544bb833f02ca019c0ad432588d2114c7a28f43120e3a220add55b2c5e02f42bc840728a6556c32c82bb064a056a203c4e70a9610c434b869d051e1d2cb2d82ba867f164c01180bd008e245489a89772ab658bc2bc94b3067e05a418f8501285218b420383ad075e0e6c9a1868b081210ca203c0232c5e011c05e833f0b26245489a897702d20c7ca14862d00ce1404152857902160adc203851909c6137c102854b0d1610c2203c08b00e653640da861b0f69042e10f810b04490cfe0238023296624542c9816506220cfa1c2c73d251d0c4689a962f017a15e4035862d093a102c04f82250d3a1a2c0c083ab00520c4219fc047122a008c89a81650b2602f44bb833f2ab658bc05e81910562084cb44820509c6139c28c969c867f011c48a8023226a0594a598593017a25dc033833f09c6137c9e487770a9615341c2815b2d1220dc38f87412cc10e16b1780bd0af20c4219fc5190052011c48a8023226a0594a598593017a25dc033833f0f5a0aec3bd815a867f00a42c98023017a011c48a913512ee58bc2bc84e70a960c46216949f0861056eb1780bd0646596c0c4810b8d2e0a3a011c10b0046056c234845308be51ec77b410b8622150c34c8311008e0e14011815b02ae245405880b7004a042c972859300ce103403584e309be4f243ab846d067e135c74c8e811d1e3ad42818581080e1f048278632881b0c4402383850046056c0ab8915016202dc012810b0b26019c1528955075a138c3ab833f0d41042e39e96372ed1008e18880230216262c2a1415d86123c82085c3110b2e008c206852b0b260e1402389150216019c0ae84470a85124638e8490888f059407c87c51076565c23e82b50e6a1d1441b805f00d603241fe8645051e5a44b4680e3226505762c98385008e2454085806700460c44152815d088d1386234845308be3bda206c385008e24540118311081a059427085428ba716b4112454388a6117c40787d10232230c4478efa89c31f1441d959708fa0ad439a874500d6017c41b84e30c2e0ffc4aa440d8b260e1402389150216019c0118311054a21e40aec593070a05a418f8047122a042c03383112b2e20d410f82250d2a0a3a011c699004605742a1853f008e0c441c285932a4613843ab85d3045203dc08c88ab081a228c1a2834924d6226494b8e108ba7046419fc8810819008e34c8593070a011ca59802302ca0cfc03584e309be1ddc2a685d306465a1c41b45d3808e0e140118165067e01ac2718593122a042c033809f043e08942e9828e867f011c48a810b004605942c9838500ce127404f9351043e0a3c37b85d30f75027e001896a8047011c08583850b2605a418f89150a02027c3188311073a0cfcb5d94b300461a842c188ab081a228c3ab926b09c61fac1d783ad0d5a4d0c47085ad0cd11a862c9806709ae2472011c59302d20cfc2a5802309be0eb447040238b26152c10484df0eae174c1d6840d09ae3a04bac8022881b160c97d88aa813f027c104840d0409140618e9686870b0c440238915025604a40b0815f070a140423e86a102ba150442c8447031e07ac07b87b904491a8648a812902c20e1423e815f0256042c316849d10b2153c20683290562089422380f70d4216d494f93bb04b9111e22388be8a031a6428047b9a6fe0b02280c3850a0205740238915025205840af847d0f7204ac188891310f3111c43c88dd1d1e245c6a84447888e203a280c047122a04a40b0815f070a11f43dc812b023a0c4407c810b0c5a127442c854f081a0ca415882250a0203dc35080830bd617d448c45018a0222fe43c8eb305f2385a280c8ab114e206c22393a12252458c06b8144888f14042234881868a22fa3dcc047070a2454094816102be11f43dc815d0a82216409583110b26244c4408879123b3a647478d510a06245e0679162922724541c2854110b2063c29f812b0b2607ac07b82251586500c12e48819102203a45fc34b1a55220645588a324d6160c0ae853f295e1d5c26e8955031e52cc1d597170e8206040f796df044a1a14147485982520bec24e809e8f7352cc48a8129070a04ac085862d093a027c2a7840d065255ac3dc820500a61ef23dcd3c30f721c7c96d447d9316042cacb849d056a17721c2c0b112510c462cb8047055b24542ba810d2cd6573c05882fb004a259c23a83112e69011e0238385055a55cc23e8453117d0e161568047070a1444418c46508a63b4a38fc6470c9a060234cc51912a9) (q (ReplayFast.packedGroup 6 0x142476944dd8cce103a154c2a909b9204632287008ccf199c19443758a960dd23b7c811107913ae275895084230c8c108434d869a4cfa2b2c4f10ac914ee011853a883b1dbc20e48bf87d250d2307c05f278117961aa860e870f17941c348b78bb6255a1bac54106e90c9e19392f28fe70d6c4bd4777867224da135c26b12a90cb640488ab03ba14fc3ed868d05561accb29426b88be09ac1968519101e114c6ad8efb068609a42ac95c909c21fcc42a864f0e9a1c649358efd2daa5c72206c331065e2eaa135c45f101e103428c826b09c2361c45b440d88be0cb64078453106d09ae3a68519065a356c5cf8efd065e0bf42c1826b1b863bdc3278776865b1d3445f851908a20cb46c3864f0eee573417e8dc51a4a374428189ac865b1d342c98f1d1ac62e9c1a286bd065a156c17e948f19e2372c28182f1081a249c71648bf86860d146b348b78c9e0b9c41d94fc916754a466a48ab83ba1f723bbc73d296655ec3d98777055522661a182631eb9223e3a287da90f303fc6d34859861233ca41ec83d1a9609dc654483d84da099466e483786123be241ac3091e8d20aea5987410301204613f826904e632c23e8c62d13151c3eb788152853f07ac14f43ffa4da0ffa01ec03d0e1d17eeb7d85fa8e1f00ec1b8946c8d37535410245f9807e0e721ffd48524d1081615296c907fd008e387869b00460a1c2fc9573040a05ac22984691e823d0c5da881308c63ca23dcc38d07f91eb6284850b1aad1e1e2858bdc8f07156c517473b8d4a43821d4c613075117e62fc870fadda008a36cc50b0a063c1236ad14122aa070c8a742ed85da123607380df21190c46188883d22ad0a7e0d58329053e06b424646d183561efa1e5c7c70795155e2ab85551e09136e26d8d708d430eac30b84e28c9b14f49c245fba78e452c16044df88020fec2f7932889b735d4a848d3087ff0a94b6885ae855306ec26f420580465bfc011875d040a088e28c810c840b008c10296ec801b006c00696b70b5d066e0cd8222839b07343de420f8f92056c35440318a7e14f401841cd87f2100401f9742803b00740e681d9237d081634d802306a20a1c47286d5040a0aa432384e12aa6274c303420580460a1c47286d50d36164c102820f07de5b3c38f89d309c1083e102802306a2164c9fa81690d361eec42984db27f50816011828711ca1b5434d83510b260ffc32685f913a61c7c10287c92d9e1edc1f3870f06524e34107842e8bf3008c14384e087ff164c3dd87bd26e61ddc2fc815b13a606040df85fb07fe0eb426d935102d117e62c98403080217e41ce84db179e05a200ec01d23c91a6e011828702191a6698f84dc855311d4a9185930f761ef43bb8ab10c0e1d0c3e581ef05525adc6a4468b81824ef2342c7010cba1b6232ccc05181e52b45fd44b5a10e482a096c1ab025a12d22a6c54d2d560ca2154c20505525a222d4c4370b5118a622984651cc5129625289cc8aeb114c2348e88857b1cf42ba82bc8b8f0fe401f84008b530a0c0f586010442462437d80c1031e23122c8c7010dfe190c2d64575ac364c522a1c7410c921ef2295c74912f1140613f826904f2302a206c513296611d49ab840d0d360eac01844d781fe3c2223ec71d0fe511ee93095c888db09a45514463aaa616a4364444788ea144ca91440d8a2611d42b9873b13d64c0c947936287b3144c0fc833f8a261ddc4c1432b872602ec21742ef83d62b4a176d15701ba4322156d0dd01af035c894402380465232085c10b016a0092105c50d2349011e40882ee8047011c3a68022821b11a42329332808f011cafa84e12bea2412023c0230b22011c1af82ad0f8e11d42ba8551021a082c176809b126a103c3c385b72d124d6ca6483d9266d0bb6a15832b2825082e0118047055a1f1c2c884750aea1544086840b126a1e1c19f820b05da384a156c5972ab60ab2023c90b008d101eaa587f6867f082c2034047808e0cfc459440786120bf46ce433f80460334023833f01ee0c24203834304d210342ac8331260e1604219c2f11c8510361788e5c880f0bc469c433f804603341af87c7018e504c3be878308c60c8c0c4832586121f4215fd105031906260ad8188808f008c02382bf04164c44176c3031b250afe6d68eb107863a5215bc2b71b5a3ac43928e94856f4d846d7871d1b4d08ce234845f1cf5011e023880e84330d7c34286910da1011e48a802306be16443e38579017a58bc89a89772856019c02382190d2e074c1949689093a579403482330d660644b82964923620ac662782f9185508cea4d84e684330d7c3e380c728264c443be87832a96056c0f7818884170be441541d3864656920c6c29705c9056e34e868b0301042e4ba802480e7102c0e94047ac5e041489a820a8047165c25b8593008e245401180bd2c5e556c89a897700ce0cfc0ad82a502d20c7ca14862d043201cc03283af00e20eb4295810b056e064432a81cb2ea6063486e91fb116e48fa0e5c2bf03950636ba9818c84331a7c9478835044901ce011962f008e02f40ad85970b26245489a897702d20c7ca14862d054a0cfc033955b043214ac04596cd00e50866011962f008e02f4aad8915226a25dc2c98067067e056c0b4831f285218b41588191056e0a942bc82ed04325b04adf86d512161a2c9a189a300c60c943ab8617031a) (ReplayFast.packedGroup 6 0x1c6414b891b141a1ed4b0d8a9d0575115e4ac88a51042228c93584d70a6255dc300946708ad18060538cc489af53e467a400f93a62564452926d1042228c935815309ee117c4ba84d7175a2eac5af9467124a0cdc5b78ba1079e1f4c08b866b0e32244c00787572eb61e4c5a586ad1329003e06287b70f6a147ca248b91011601f400790b089af10d46e88dcf28ce365c08b89d482a7117c4e988f902a61f144ac88a3114a49ac41084d71d022e0c73e895722ea0a5c6a0954529f2334a26bc959114649ac22f84d7175a2ea4a33917516de2d2c2e8c2850c81135e4548959114a221441088a324d613dc2bf845f0c023c2426b950129e6174467b46019152117c300948722ea0c347558ee31ab9180627b857f08be1d74a808cf282a723e44ac88a3114a49ac410926d02a63a045c18e7d1cfe45d4abb95411a820284335860107af56bc669415392b2228c93584f706a2054c5d68ba91756519c3ad917507ae2dbc5a587190e3a0a5ca538ba1057652d4b0d810913af027c0f8802482a72564452926d1042228c93584f702a63c84791970110ba03e438c94a705f238e20a9d26d1042519c4e5948722ea0c340a8815301f202844eb8e371aca5a5456549d7879e21743358719294e34bc30095af1989272e78f85311c6923e64eb8959114a208449a88f9139525d64ba8b8291f32564451926b290e0c348ba88a5104213dc2bf88f913b70c0c5af48f9886a054ca808d25014223e465e49d792b2228c452926b104249b449a89d9086a37446e79175067a275c6d149d9975626bc5af49d7886a054c6e78d2501425504335882f13ab56bc48949d388be03bc7898e7706a203bc22f8ba30b06165c4e98f0f13aa10d46e389f5053205fa4eac821114a273477f8d870009274e5d185830a165424aca85991c5e371c45282971042520478888a91dfe14ec052837288af115c14395af19ed274649b891293972eb421a8dd092fb3ca472087f1823e4a122dec80928f625f45df85bd0a7a1fc24e4c88b2acd22564459284857f031ca09861d0b2a1f141a895bb057e16f444a939d03de5a243ed93d11a91104e40f8413104522ce4598b84936f031c360958528260d7c3e3870b0e2625f419481f52bba26da4e2ce0d07423822130c2612dd5270e08f87672509104e443814708250a661a88d870e7a55eca5d836716a61bdc29e829905361ed43de85fb0556148c31183fd274a4cf416049c18e7a55ec14b8b52937f1c94b62404385060d5c0f5804286d30d5c14b94a72c360aecb449687013e10641b449598afe25623f8c72f0fe21b140c049bd8b4e26ee04c81f5136f3d5ca1549b5aa961b4c3108a0c936703bc2cb8005058a02944c780c51ea21f462929128816f002c00480b70fa126b617c8e0c9353063c8a34903831e50e247bc2971cb11a2647b8b6302022ef215fc7c70e7a55ec5df86891205064693688212c51063e3e38d7d03da0d6414b96890322063c2e185e12ba60afca15499b8c3a169a4c4c5c5133524fe0f5893f2a89177614b83570bba07b4b448988853f1cf414f976886d30da42d149a7a4da0cc43ea866b24d22c5a4d2ca9d25d10a7e6be866125a6576a021c04305ee02c634885ad086e5bda021c28303d60d5c30086a901620a7c194825301a6010a4cdc03310a2149482949998e7a529a45cc357052e5a1cb448419255a0484093811d25d201ec0a280f9294e0ae43a188b9031e2ae46be49978ece52aa4cac2850dfd264e3a394a693230c2c58949898e7a5a1cb0d84190bc24ab24bbd5f90eb6384a16fc7bb05be0b743219674929f49ac6a68eb328ee3a2a192c85506263d72096c46912c903be22f894f01de0bc44c340ef88be253c0778977064a04b44b3c30505fa30620c9c2fd12cd04b63bd83550bca0a5ca5991bd025a4e640c081250b9a36340c98025057607c404f498788a638aa4c1c2fd1b990c96192894f929e203a4bdc3031b4525e619d94d728de368c0198e7492ef253ca464975886a368a4b7c8a5104242141788e2c854f2e0c7408cd31cea160c153496b868a22944568821101a49641b182f1028238dc66281fd079d259e1788d9692af39f45178e0a929f253c2704955a9f233c24a8cba71e3221a4678494f9dc603ba4a6c45308be370c1758e2a928f114c6758ef910d22e7a49ecb5f06022c7249bc4352b16371249acba9086a3732489c91316690b2e152812b05961902494c2eb16f9247e1aa933e923b4f1c574481181562cba363c6c71021069e2bd94f1034e22aa48cc003053d245e74683c31d051d5615783010ea924162858bb691bb3df40124457aa365644b808dd11e1203e422b48c58a322412413c147104e53e2077c45f01de114c6ad426b918a4d2a077c26b08be03bc2ad845311b9244e21a8cbc854f273443d958a83c31d5c095891a81df117c13581e1054e239407748e18b020cec1b642a788be07842298efd1df24c4417c8e2a83c3008c22f826b054e07840b588e10a06114c7788d871df50a9e22f89130b061f0c011826b03c21e5c0b588e10a060cec2298b9f028e53e4b96953d014e207c41285df0ce2210c15349138046114c67549058ef6120a470c34b0b06523c35e8ceb2a022e7a0f0c8e10a160782470c34b0b06008ca4786bd19d6540446ec16b173d23166c395cc907b3be45178e2a8ccf)))) (q (q (ReplayFast.packedGroup 6 0x53e0b580ef08be003c027814f02ba07f46c3826b0426256445188a524d62084a3388d316de38b4697958b2dfe3312109c4f70b0638cc5d38f03023e1d9c07f9285111a224c410881d06e6038c0a241fd81de117c007804f029e057427b858303fa084c297855b06de2dba109c45f12b2228c93594671c6a1d6c94b883c83fb38cc78c8783174d0576786816b1c5e0d2443b8a2f1e1e361c77f8503291e1abc779414f829e013c007816b08be11a40ae4191a6ae1d1c33082bb04264b4a0aecba70ab625044528821086a372c0ae85dd12a905765d38941114649ac2c189511e325a548ba8d62829f03bc007845f1e1a013c0b58583174605747878d871dfe140c29d814e82bb2e8c43b85830a161664451926b11a6357cb4a814faa0233b2027c45f0b0603bc027852f0ab23c4427b814f289618cc972934b0ab200cc17e8dce829f013c0b5934a809f117c00780ef000a13dc4ac88a3114a49ac936946702ba064402789651c6e053c705404f88be07f422f8959114649ac27b88a524da22b4406804f11a603bc2cb8089029e334c6a0898908be1e4c6d1404f8b0639ec78d83450662013c983848514820bf478c87570e321c6c6e5419182d60576077845f001e00144ac88a324d6519c452926d09ee05740fe81911c16053c71941fd90e239fa0c8d26d104207f44698089029e2e0c4ba8d4119a60a5c4288003032107f673d8ba7081a0c2417e81fd14823c646e58cf1062f1c641b4415d81de117c007800512b2228c9359467114a49b4410815d16de38dc7199577113e550446980a1198a19ac4178d2e82bb117c00780ef000a25644528821114649ac0ae8bab1e36135c46996951ac905764ac88a508be11a44108ba7086a14c46e5414f868a053cb6b86e1291d003e22f8317001e05742ac8f23100653dc790816b1d02155c1798e388aaf117c18b800f02ba200c0b58e810066225218bc31702ba15542a9800f08be155ca5d94f702d624aa2abc00f02ba05ac2f3855706125a0a2f3c00f062e05ac22f80ef02ba0b1427b85e70df61fec3a395968ff71fec17f957d023e365a3fdcdcd05d638d237dc52f0a5a382c4bb8bd08bcf003c22f85e7061200cc4c145e780661fea18bc0ef08be05742ac8f1109ee4b94297852d001e179c73f83171e3e0bf46e795810c6738dc1b7d467023e265a18bc2ff2afa373c08f80331c6d057622f831706de003c2f38e8105fa3744b5d815c862f003c1b7845f062e18ccb5d86fb09ee12143ad8891860a31c237dc6fb001d18ce45783168883248c27b84850eb6260a18bc5830f86117c07788912d760b1427b8959114649ac445946702d6382c73e88f70eb6521c4508e75062e11bc3199019088239ca448c0ef058a2564452888501de117c16287fb29ee565c0b58e750e325b146d147fb88be05ac338cda3060639f21b7c00f08be03bc1b786711e263c8c4ac88a5115a49b44068a4105e21c6471c83570ff63c84453829706d2529cb0d82bb19ee027c44c88911acd229e22f889585fa37423fdc9af2af237440198f088ce30dbc007845f01de19c445782c509ee256424288a5115a1d9c936880d0ff621c61828c728ff712143ab845f120e290438c8305185e1c6e1ab82970b460da4a53961b0576178404f81f12b9209cc65546fb81de0b12338c3450ce213dc4ac8485291e22943ab875b0ece1ab49368f1f1c6a0bf44838a412dae0d5c6e6825f0e3219ac14b86fb0576586c4d292ac8ce33c440278f0e86df117c1b78e810bcf05ac007436f801e0dbc22f80ef0ff60b1427b895911462294453926b24da206ca33816b143e39fc705829706ae00cc73a889519a60cecba783cf0e32177c38d8671294e0aec07c809f2c3616cc4488d408b6713dc2378959114a221424788a71036228c445926b2eb651dc3ab8765255a16cc08e88710bce54140a248959172310a3fdc00f06de117c07782c512b2228c452926b24da519c0b58e7f1c1639f44bc917519a603dc6a0436f88be0dbc0b587938602310a1b7c16b1b450c96285836e801f117c00783250ab64d2cae688a907af0bf45af4325801e117c077832507ae2e8c5d684f7090a1d6c3b38ba916de0bf45af84d3ad6627021ebc0ef08be003c19283d712b22294410925901f20bc4842830912ce134c4cc8d8712dd134e71a845793263c121ebcf130b060c2417e8f0f1b8e5acc45489c11dfe25bc4e64325864a0c1458e4325881a0c941eb830518e90f5e206895905e222944108435210a49b427b857f068a0c242429307291e0c143b0876504be0f5c63884571c6e269c4b54457a4da0d14a4783d708ae31cc1a2948f079e07f43e9865b131a1fea22bc3690e8614c478343d7938e373c1e787d30cb61fea192cf131e22254c1848f0f05fa371c2c184a51dfe1d0c1a2836919da0c94935971d0eae07f4274850909a64baa0fec3450b064c1cac483cf114a20840fe400f88be003c2ad934b2b9a361c45489db1751054e44a881e801f054c4e9845f01de165c4ac88a3114a49ac410800f07ae5acc4548299054d0f5e4ba8d87127a10d449b8dd1197a519c08b8d96801f274c4ac88a524da2084451926b02a6117c00784571d022e0c73f946710ba382c38c836907ad115e4ac88a524da228c93584f706a23b8c4fa8457175a2eac5a58b3528ce5d6cba78b6f0eae) (q (ReplayFast.packedGroup 6 0x26e4983845308be19ac38c84e909ea3d4424d96351df10bce179826906860d842cb80ef0b2615e424287c10ab20cc4ae48a7d1372215442b885b0cd61c64420889d08a6124446189ed0a6e131423e8f2f095e33e2262c5791e923404257c7c706be079c42682930652587c21880a102ae250a248c4752cd6573c36480292d61121618487e485e7114c134859705e605fc051848504d200cc248855906625724483885709d2126c93686ea89230c240278e5c85e7114c13480ef05e61216461890710690bce2c9845304d20d0c1b0859708ea59ac01995cf0d9200a4b58871913723d1c1798e4484c7114c5dd4175868a24b207dc46901f605d413180a3090a0dfc2bb82970e7a0e14a9c448581f605e4131c0a32d46098a239c4531ae5098e18281a482eb03ec0ba826306ff114c6ec426384c6256c051426385e2396a0bcc4531e8505d605181752d4605de2298ddc82eb256c1788305187903ee0ba81772b7603ec08cc4531a4d03ee05184110ab21f342cb892702fe256427b88a524da046452083050e32177c1b480fb068a304207dc57f06621564983971504e6560ca4789810eca1d8432d80fa82eb05dc1a195bb014610442ac87cd0f2e165c13495c9137229f442a885710b649ac420889d12b205d40bf89270ec505de17881770e9a165c3e6817f0ab22564456880d2b920c145fe4177aeaa0bc41828bfd014610443cb82692b9226e453e885510ae216c9358841113a05d42298e4682eb177c19885830fd65c744e686bb0d6e1c1439588c9119a1ff4460817902ee05d41bf91dd04c6036c100445d8e0e05ec2c187eb139a1aec3c644578f0a1dfc0ff83d68883073c89f440d8ace5daa1ebc42f25da0e444c243cb86de5d421c3c243235d0dbe1e883dd07be433a024c04907310daeb12974281db03b499e43598c3a06020d8c57303610afe07f856124cd069e2c389c2829f069c06382bf0d8a053a1a9c47507950cb60f992a4864f10bc21883930816009218ec31d06460a6c4bf42bf92720cb215ec46f09de1c82155c46f09210a9e3fb87f5279e1874aa587910996547a14fc649086d0a662b484ae84d71924348870282071c9408142338b86563210ac735055506460c883b0842715b445541fd8d8a11720eec0a721e506c63f093572381064eb9291c08323237c30f92cf04ad0576201861907f5053ea0989b70f21028e007815d15de523400cc15d001e2bbc0a7815d001e22a422f95cd28261d5c00c80a30afe256408f88a311164a1417a8c68814703bc0ae800f0b2a053c2cb853b13660a64051401988be00644c3415d801e165c077817f08be00640ae819103260bc4407419389ee15fc71b8e0b13da0cc4456880d08da34bcac2812c832352340aec16b0032117c4c3815d05ea31ca0aec45f0032261c0ae82f5163905762cb80ef02fe117c0078019029e261c08f857f09ee4d2c4ac88a3111616540ae84f30eae1314239956706a61e5c452926d10420a8cb80954110ba03e42ef87190e560b044688867070e0bd409e85fb18d24374868851f25b9057622f8019130e0be417a8c70829f00644a640b78032117c07780b7029e013205bc15d001e165422f801901de02dc135898f09e602343ab81910afe256445188a5111620840c989d10b7a0afa0c9cb6f0fe22e820c8c53b0d12029406290fa82bb117c00c80ef0b2e05fc0ae8d9705ea30620aec9ab05d62dba0a7c14f0326368a0a7c9ab029d006600c800f08be56ec18488908033006440741198ab25b5a00cc16b001e117c07780192b7604640ae819117520c245c14191ab7606444a088a5104206c492c908501f20c2422b41b182ba56ec73e830b1885069e40480c728261b143bf85c30556223a0c8c04d02bb1f1c6be880b282619943c285c303ba223c2fb95da8233006400795bb0b2a117c07780b70232084a0a7c2fd17050466add855b02322564452882112ea0c2449a41199b8e3c3caca85811de502de007845f01de165c4c786d90a4a02348c0808981122d7c0808ba0811303f407f8dc4803352349a5800f06b21f1c22f80ef000a15fc4ac88a5110a49b4add8019052e35f405b811917562ea40448b35120626a4b4481ed0e3203e49438ba102221d242f085c31235046614b95bb110a208416189cb2902135c14b8359120626a4b44871901f24a1c7838749129102de14b95bb269602dc5d38a3b128d02de41094811e3628ec26b4019801e56ec9a580ef08be00144ac88a5104224d44ec843506163062007c119001e053c00c845f01de01340278e3308be013c2288e2a809f13dc2c183490ece0dbc29795828033003c02787c5003215ec05b815d0bba0a7a0aec00f029e117c119815d08a224420aec2fd1b9502de027845f001e053c00c857b0f8a53c4acb835702ba0a5c6be8661034e22ac94080b7042a0c9c4c5836b03625c120aec6710612260a00cc15d003213dc0a7804f0f8a003c22f835703fa0a5c6be85dd03220a9cae682bd12da12120fec45f03fa156c109c3d7170507f64ac88a3114a49ac410897505fa0d146e594891b8500660a7804f001e117c07781fd042622a4ae68959114622949358821081a1d6c00c92971ce5103673e8ba9210a3c12109c2130ab62e0c5d482ff16bd084e4ac844110f625d20fece7b06123c620aec00f08be03bc78684511de5) (ReplayFast.packedGroup 6 0x7d4a15845705150616b7680912826031c360828d0c3a1654394816b04be0e9cb2f820103090a3630e835f137908063e392e10efa1acc20583d70e924fbc05f41858ff2031c2cb8bc308a614bc46182012a0206142bf8293051a05fa100cd011a06204c67c418583ce540419c9503014e14d4412882710860d1c1008c31030a007224cc9b50cca0d321bac9a12a02117a172c45308be3d0479488131e850a362ca835f0f8e0ca423880990cca4b84a1581f50517002cb1640918146031c2ca84f305161d74aa586630b6e0d7c3e3816b06ce0e9cabd8f3d11ca0a343a192ed22de0b0424c8090851b165c0bf8bc30afe1d5c4ac88a31116114c234897c8517028c2cb859509e6031c1af8367074e0a2c042c35f06ce031c472859509e602b43b8930d02d617242a186c12cbe1d042fd863b0a46579c1eb973922260212066c0cb01f60b94066828d00460a9e1af80c72826552c30e81ef0b4d0a362cb8173019a0a343b7859506be1f1c06394132a96187433285a70ffe03bc1ba8579054e482a066c7c70b2a053c2cb8173019a114c27b857f1d163a3429b80a30ab23354baf833b114622941b6888b24da3a0cba780332b9e043c38c8e0d2d621d7c08f9626819b165c0a7817f019a114c2d9c9ad1d1514de27b857f1d163a3405185592c5e556c2cc80f90a6e3a0a1bac0ef09d24e8408786c906ea4b82172c0cb01f60b9227ac46918990b96add82e5090b114c70642e588a60bd462242c989ea12120bdc34b0ab6560ca4787610eca1adc0bd4231a8ee170a0cfc58306d9032e06580fb033d07860af9440833f07840cf80a32d46117a0cfc16b0996028c0f0895b11524e840cf804d0696114c7458e830eb61554ac1419f9152008c9d084530696160c7458cd51d06079c1328555142a5d6c51788a30eae38344238357052e0a9409580c9033e0b920f0c1e1014617742f386330b661f64b0980230696160c2298e8d1d06335428189cd06765d6c45188a5079e211c936866b2e9e1c643ab913519aa09940f389271c1a08c4064865b0f6a4634b894231859208c232dd1350af216bc05993f68b6700142298e8d009e114c27b80a30af244d42ac89592eb622943ab88850cb6289c7068e8306ae168c2f085b3016623aca7945b3869613dc2ac948f0d6e5d6c3b087190e46529c07c85b28cb700cc70646338c66008c22989451d1a15642c18599114649ac7458cd5121e0cec019836d1d0518ce0028f7908a6013c319975b0eb63a2a319c5590aaa38540198e968bcf114c5c245dd83c2132e2298e8e83c305ac0f084cb08a6249c297cb7105ea2c7a265c453000a13dc297834b01461e5c1a8804f0bba1d742658bb916e21564ac189590eae2294974891b24da59d4ba787192b95177600284f70b0617742de41e18a5e05ac0f085e70009182e3ad860b2eb50786229890517722edc2ac8a2f2eb607845b845e788a60d2c2f389590c1715645dc45e7914649aca438bb68bbb228c93585c391a62ed22dec469133e1662297c4530a5d14de9bc82aa8a5f05ac5dd451988d22f62252c5930a5e1f2c20492e088e3153c238445d904249b422e8f652b16348222ec55b067a12943ea8d0d0cee3d8218dd26d10420cf4abb97010faa028407c866b1201032e22980cb001d05ee2c1855b0b32229441095010c6a0c6a065c0fb01965a8c1c284110b2e146427b853b02fe14dc0f383390696160c3e186db0ab6540c0538265104e207c41288210eee05ec9358843114a1fa44f082010c161c2435b85e30ffa22f433e972d0f36117229bcd030a0614242e18cf88a330d2c36d855b291e5d6c35b86bb0a3214ec2c1855b0b322294936882102965404179833d0fa61c1418d45198ab60d2ca4786bb0d6e5d6c3b087670b06156c2cc88a50db6540428c831b0eba3a3218dc5830ab61664452926d291e1f0c0a3833d079e1f4c18d86b88a3320840a582f30a62331a1c2ce8f2d463d2c28c84f707091466b518f4b0b2e14ec0bf8d052e5a1c642328ed308c63cbc4098f490c9e14643de43858afe2504a8088a51a0a0a1c1ff40cb8b7a032c1c285031152177a1c2c34b0b06156ca4785990a6e1ac44518cff24d614ec1c291751e81032e2de8597019614dc28184f70a1205fc2ee85df88d23ca22eec4691e86118c76645378b065402065c5bd0b2e032c28184f70a1214ec0bf85371a06170e2318ce481970d2c2ad948f0d623d0c67f8023019516f62348f448ae71d0c1b4455788d23e0a29bc4691a1514ce2c184a488af115ca0940f5a882042407a93ca88a32f042288bae87b7160c2c08bba829f0f6c0a7452f8b261d0c28983d908ea1da419f86990f65032e2ad86bd0196256402788a50a62390226bc51f0dd5132e5a08b3f16862cdc2ac86bd291e142427b850316662cec3b48b38835311a42298d6e81f706a407d8309098b114c6b844af8646520460741a9835203ec248c3090f4d12163ad958288bf11a42298bb48353117c0d495730145117e0d480fb2eca0c24242845f1132216c44e84910aaa114c795449188a6230c23495891e82053c7a44485a6ae573c33580a11176117e2298d0085e7340ca818bb8835303ecbb282f30a7615fc0118269068612142ac833108d24c1c229845f035213d47a8849b0a663be2179c2690686165c179817f0afe12142ac833114fa))) (q (ReplayFast.packedGroup 6 0x4c606880d30c5a460400781310af243e486e412386360294151802306b6048ca158169035600cc00782a3004622a4aad821c83570d6c25b942b06fe05a429e85970a4a3d448d2922d097e49043c783a3052e544412b9399035a06ac455862d24250dfe9ed837f04ad048e05284b70b2e0a8c011831b02d6048c7a8852508ae1382091c35b2cd600cc09182111b1a4e6412983bf04b1115e89a8853096910ce24d852907af469491684bf248108762a384b70b2e0874191825304b24e04031929f254e577c24d85292e05087610e965116a60e44326421d8a8e087432692ed095219ca18dc31b29190d36a09824b0d9a169a18dc2a32dfa008a168c8a51042228c935855b29f255dc66794671a410b3e275958708a10a2e89a8172845b1f7c1a68a6a83eb5c6466441e988d22c92091c32311a9029616880a505463b8c01140a58b2e14ec09180ef058a001406280a5115207a43e841238a76048c0028597115207a4162828c82470b4415180230636048c06880d3045a07d408641238546008c145812302190a2e168831b045b05ac14541f58a221b2416783d6824711d41ad8d09024604a42c9851103ea554c167852b27321cdc0c085cf04590f6e20585ae877f524c22643ab88d2321a18dc2d10a7615dc18d87dd256e1d1439a86870302057c1df810d0d420eac20085c71e4d0efe168853b12620efa1ebc10900490c6e2bb893111521f7495b87450d0e22ac08682a300460d6c684812902d60eac1df95f301d65c2c12e8323123a0c6cb1643bf82d613a41d3c4150b060dd21c2c3670482072a1bfc25325424a7c30f86d6843b0874b01436da2c610f4916431b871a0572172c30908650b4615180230b2e013407782c902e50b3e23a8eca85930d6c48a91350b963dfc2d742a98b7216d43ca42a7a9ba0b02100c4631d9d07d636482b52aa506d632186f50dee4c140c0419f83960074b278ae882f71bfc380864303fd04660ff925681f74b0415440b78ab215547964085a44e5c12040d6a30145008e01180810351008e07d8081016e04642cb80a3010a053c2ca93010d8a504c1af80230b4e28ec2ca93010d8205ac0fa89ba804705ac011820108e605ec262881302ff114c6b4417b96aa2d3459688e1169d02162e4875d0d1e021207dc08101f602dc0bd8081023105ee00785972d4606d40bd817f0afe067c6c88d8f09ee013c69d816b16ae2504a8088a5196a1a5c14386a9069a0c2c257419f8ab2165cb51817b02fe06d40b58959114a067c34b828724d226445aa419f8ab22564452926d104213dc2bf819f2e02217407c8719294e5404164419f89ee0d445968b59033e0cec02783cf168a19ac14b84712bbe11945a4417bad4606d41a88593004605ac0bd8d9116ae363c3ce8cb4833f2cb45ac8b55169e0cec0cf417b8ab2008c153817b08c61eb401492e12c3e0d3422984da859332dc6598a2f194d0a9e2ac83db165a2d645aa833b0a1628bc1b683cf168a2d3c33582970ae211d423885512bbe00a20dac5972d4606d40bf816b0eba11cc2ac8959114a49b40db84ff0a62217438c831b1af6013c69941b788a62d320dad6a308e605ac252817b88a62d341c285331ad102de04080fb0123114c6a1408181220a4c04080b71476024407d8184816f02040db80a30b2a02440da948d016e1ca40bd84531bb63774409820508ca118c6da41b581f6024404081b50b2a165c3a68173016f165c05b872902fe15fc27b817b2a02114c65f417b88a62d82040c09101f6020415381b50a7605ec16484691c010b261a584691bfa0b245b3417b836a14ec0118597001e05ec7028b6b2d46250470388a510260efc6f4417b88a60d2c36d800f09ee5a8c0bd82c90c1505ee701817b16d10b262ad82c8854f020404881b70ec6160c2298b61197e21a46ed408181220204149c46906fd0a362cb83750afe1392102c4531ba506ee2bf8374836f024407d81b582d606120d9c48b22da42ca040c0fb012206143ae80812d46003a0cac4650369020604882050102002414682a727b64bc40db91450b8216d4ae587bb0ea6127c28f808b078206d2040c205012203ec0c283510366057c2cb817f09ee3c9c0ca828d09625c0ca6a975d156a2aac04041b38122065414681b30116020c3278063003906ce048828d032a165c102817f09ee003c07d818502d60d4425881bb0a92058c14981b3156a5c0c040d3db001e020428f83fd07161d4c3da82d10b76106433286f88103165c29181b50782020425082a1a14204cc84d41b588a636d20d9c1b3036a004c00a85c10b7e0a849c142938c864bc40da9739156a07fcb4541bb82d2531c0dd806d2cea178416792f10b8216d4ae5840b05be2aac24a8752840b0a4c5e780fb012206141a88205051a0a9e153916d0116193c00e42a7896251240e542938526057c2c980fb012206141a88f27032a0a3425894d5159e4974bae8069036e2ad4386429381f602440c283510b2605a409482a501221a6c0ca808309620a362298c1a830b114c6d24153905a566a066c1531d55032e2348a048123032c06681850046024451d82a6830b06140514201a826031c36086b30d1e18742ca8200830b504c2ca872901221f1c06381850932552c33188d925c205ac048828b88d20b920c2c16b030a07d606386c10f8e0a5c1a6809910e6) (q (ReplayFast.packedGroup 6 0xb2489a809f02463dfc3278105058a165c11b80f6820b1ed441c82a903325944aed829b086e5a3c3ca40f792b6193c38c87410e6610dc37c80a58cd60692018c2a30046000c46b802f014a022c15180230006235c018913502460bb2052c0e1261e1ccc14d8b52809f30b40278c6480a714fca4d40318546008c0018ee32919000e00182a30046031c366835b005e4bf4add87c712b600c40b59135020a014c148823d0311014e01794130546008c1ad92fd018e14e402987570e9a56ec07b80a4820b0d6c06880d304961f7a07bd413285657c496690b2814b00142bf85970ea208dc1d585991146222cab3811f08d230e2018c02f0e9a00142bf94130546008c1ad92fd018e14e402987410eae16542cb8bc302e60d9c27b85fb048e090c2cc942b0396228c08e89c90755000e01785970546008c1ad80310006027e14b835b0b564e642e64003852e17140b983672732173407b82bb000608fa047c7b10581015e1398bf2806300bc151802306b600c40b5913500ae07ac05e962f2926027c08295a10b96056c08581af0196058a02bc031226a15e40b582a300460b24017895b06b60a44091808f02521ed402b80a504b104a6154965106460a6cb568258811f0a8c011812302d60a44162802f06b61d04399808f0f6204a416c81308253095c12986150dad048e06880d30c5a054a047c2a3004600bc3a08199011e1ccc0b5829106b608b40b4854902c6048c0d786dd056a02ce4b182a0811f05ac14896c3025e02ca018c2a30046165c01896ff02e5015e19180d6806300bc4ad82a300460d6c2cb817306ce023c018816702be090411d88ff00ae17ec258809f025a1edc09484e903760012096c7af098d04a611187b680af00bc151802306b61d043d587b100ae138c00284f707ad015e31f83b506520acc2584031811e00bc4ad82a300460d6c01881691a1214f400284f7059e229402b80a501ae0c8c12e80cb037200240d1918d0581035eb249650814b1854509945728a21b3c3db83f124ad015e38c80a48063023c01782a300460d6c018805701ee0c8c12e80cb00da06e202bc08f005e256c5099457253e015c9f7838d085d015e98a895e8063023c151802306b6165c0b98367005e256c3d880570062001427b80d680630d6c094803104ba032c0dc40318f621eac3998741064607cc36b962d0e5a580c30c93c3006210c202bc02f0f621ccc3a082a300460d6c4ad86151426015ca2b86dd056a131ca0a83f5085d023e151802306b6165c0b98367011e034c12088ff003a452c1c2408f8546008c1ad802f025a05a4684853d0a8e15f404787b528a20aa4b28819f05361ad2047c02f12b600145e182a300460d6c38c87410e66023c0cf81f50f2a07820fac719000a2f0c31281e18f7613a42cc80a51149067e151802304ba0c8c0cf88fe811f001495384310142023a096c02f025a4b343dd822314d603ccb16412d825a01848a58163803a23fa096c1cb11fd03deb0d962c8197191ca2b861b04b902ce27a82f1025902962bf80b3009e0292059d26d1786155c22e974f168502965e18959114a221441080cb2a0607d2047cbc312b200ce16880cb009e1462017c2a3004600bc05280f7011e028c1418597050a05cc01995e7096e56143c791f92b9e0d6c89a85cb015e02cc294808b026313dc15640b38506579c89a85cb06b60e24098864d02d102be0599135050653440ff86f3015d04c61c482832bce00cc0b193f11b12078437a83fc811f028c2cb82a3004600bc07b828502e6561405291350262165c1518023005e03dc1428173226a029425b85251ea2414c141808e826312dc7a885970a4a05cc3c781312e06057c156413190a6020c032813083572be48ab40f781460c6c01782a3004603dc05284b70b2e44d40d580330a4a3d44829808f923e07c414b94b5011d06ae05284b70546008c01795850f1e0c6c2cb84f7043a47e40708529032206ac0af8456843b029425b82a3004600bcac2878f043a057c09893e30d8e0642156c4c702ae0ab2070c6c703fe1afc070412f94d6214c097806d216508b69c0832303e258443184225806605ca0f0c35b226a567410895e70b96019c079825c834b15fc3a88599114a49b43e781a48247018c8a59381278e0dc2057c1572c220dc4b47882c811f18b4acd402f81460a8c011802f01a6023c05795cf03c202e2057c08f0b2e02bc0b981230546008c017823b01a6034405284b706b613dc829822d0fbe4694088850c815f165c0b982a30046048c14084e903760292047c2a30046048c017823b01a6034405284b706b6165c2928f5120a6023c89a87de811f00bc05284b70b2e3d4409182a30046091c063817305020e9a017c02f0145011e0e5918d096100be09180a5096e0a8c011834d02d6052c208835b0b2e0a440fb81eb2ae6556c05e962f0a4a3d4404f905322c644a48f0822524fe023c017869d26ea02bc023923e869b048c1a680a4847f0a5c11f88e6869b15fc15180230b2e05cc14084f706e90ab6156916281af3d5c535916302e64fc414090dd017e035a10ec0a5096e165c43280a5096e165c2928f5101be458a0d5c4b70b2e10ca098c4b70b2e14947a883d682470c6c091815f0546008c06980a5096e04c4ae794410172028a098c1ab0b2e14947a88131234906ae1ad834d018d) (ReplayFast.packedGroup 6 0x10dc011c28303d60d5417b81f3035a24642d68220801b0064011800d001e03ec04889ab000a11cc1e1846508a608e405b4091801a02440db40fb801a02040d4409182d6024205bc00d02fd024601182fd0122003601182a3003208ec3e185830696003c229812306a20524040812d016e13a427b85030a1214ec002800d01f6058c2b88475040223d43f4875703f212ac38c822f17263b44b968ce4845f13e4b2c84c284030064007882124da546c1798b930ab20cdc26b4163975e3b1c67c81472a360cd446281e7103e0a5471d40fb89ee0014284850b0032003c485822d04023d1a05bc12d0246052404083510476114c00c800f004602dc118823f000a164c23a851320a6548c97080fb081247ec1ec833f02be058c8b1822f247908fe4d58301163d08c62c1822d13565654a80853b1a0108b65dc8211176d02de2c180b7045a16620a4c23b08a6160c011812d0292273411884e90a16177c0848d8702f211a40868bb4846316642ad845e8293228c452926b1042546c118412d82d6048e11d84530032003c2c18023049608fc153814908ca048c27b850b05fa0ab2091c5990ab615645c281232ece04b211fc28b049608ec011823f05fa114c00c800f1d1a084474582b380e618a2145c45300460a2c28182fd1d050a2e11d84530b06008c11f80b70516166211fc23f049508b645188a524d62084a3b951b045a2ee2156ce85170a3a2c7318d8708c63a320a4c583054e273417e8e8302922e1a153c8a3114a49ac41094772a360bf45c2428b914649aca3b82fd122d08ee0118019001e08ec3e683c305160a9c002826104c60aae231883084c7006413142a7866e0f0c2ac8019001e26bc4d5895917ba2f145dd88a524da113c26b8b9c851705ac14542a18032132a145c02300320bf42654261803204a211dc019001e08ecb51825d88a63d2a125c02305fa15d211fc019133a003a11dc019082905260a4951a8473118c6a9422d87862eba108c5590b060c920facbbb003300640fa9585004507d600180190525058e970851308124f0c30f9370821b058c086401985fa006410885951e7a07d2108c30305fa00640a9c4531d150066001801902a60a4a00cc59500321ca4051401982a605ac00c88e50472001200cc16b0032054c11c8005262208443f2822d05f22df2116c469045908e64d5845e8213114c084422d9f020b5c7a1421188be0f0c0ac846508d23d7c2318ee882f311a40bc415382d602040a995852b7623940028023135608420a9c0030102561401181530606114c5db4153ab0a008c4d5800501de546c41488ef045a11942298ecf1e8e118c0a9422d8606008a113d40719a502e607087312aa501ce32784c30712147c11383f900ca02e498980732d3d089613088248447079cb94421d8c9e147c1c48805090506760ce8d48842308442298b1e84230bd4082c45316e10296052810483eb0bac24241f385064a8a0f0c879020303f40808b86820711bc08140ad815a504a0ddc8811aa20d1c70b41b18d2a06c20dcc571064d064e1918192836b157c15541af8ac25c620d2c68f0d7d067e2af89be831b008c69441898abe11f20b1c48909c104164088b6e80d301a408241539bb652b4795413196fa52b45b9412f916639ca096c2ff176d04a62298f2e8247114c5dc410f84de2caa084c4691e81041695a81b90c36100207bc73b03ae1a948f240cb81962fd207acbef2a022c82079c4bf21b1032ea818b26815f54b437c40a58152180204fd5a3131501b60d6818c809f0ce479f9748808f495c367402f8dae07fc21b93048007028c1518023005e5bfc00185972b6500ce28f94fa805f028c2cb82a3004600bc0018033008e3b8c1128743009e3b8c14580f70b9601b2027c57108f2042407a804f096501b62b88ee30e860d6c03681692cd61514153406d86b61d0c771828b1eae027c8b8804f2bb603d4012806d1092097204fc35b0ae205ccae7810f0422524c25980af2b69019e2128702808f00cc1518023000600bc2cb8ee3044a15c43a1835b02e6043c89a821102460b04a619171008d013e8b884a10581011e57384b28067028c0178003006656b40864033863600bc00182a30046579c05285cb006650ac1c395f1008e23fa019c2a3004600bc00180a501ee1d0c18d95e7013e013c082829b0066019c1c882a91d4a10ba033c3230b960d6c03392ed0d464a9c2df825d0f2a1ed43db851f2a7500ce019800480cf0c8c2e5835b0a8e1024033818101e6032c12e94510f690416b2880d7055258fa019c0a10afe13dc01989410b7903de3a1835b0b26144c3b480f50052172c1ed92e0814b1d0c1c9811127de233a04fc35b052e52d4a5382bb2c36275a027c8a90007000c0514031879248aa001c2a30046000c46b802f1dc6256cac2835b0b2e52341649135058a027c0918f7f0062022c9ff864f020a1c643a08733033210dc00e86f9046e0292018c2a3004600bc0018ee311ae00c4a46913502463dfc04f82c9058a56141ad859701ee00a4291854303320e6c02784b10472524c3ef81b5035e533a027c5970a46013cba98443288e5c0a07bc2a3004600bc0018ee311ae00c4a46913502463dfc04f82c92b0a0d6c32781050e821ccc21b86f901ee07fc0e58aab047206bc3ef40f78546008c1ad802f0006561446b8ee3291a))))) (q (q (q (ReplayFast.packedGroup 6 0xe1647d846c86df0c141858eac83b71a741b741c183b642248a881c12291076e0ed9083038642020edc1db08810dfe331843086eb0d9c1e390da86e310f4846436f87164d921b3c03107ba0f1486a403187c20f7c018434987da50b2158c34905610d7625c84bb234d0d36182830b05ea384a06cc0d9060a0bd4705434986120c141788c3a80df4ea40379506868f492c3749244825b0cfc73d816f02590cfe1828c6e83df163418f81eb03de101ca024335a8de1c744748887035d0c9e90786e924190c9674794871d090c6e5b690851c390bfe7378e6112422e0217bc2fd03f50bce0b681a885af143c53241a983520b5c1848b30835306a459f858f166e0bcc59a918b0a42113c59942f388962cda16bc16f0351081e16b82850019055619c8155040d0b5e0f9807306020632023d2d1008d0b4613381e8847708ec184830300e608b211dc23b05fa01cc10f42cf8bde17d438142cb87ea00fc1cd42c98c4e503215ac90d076101b61aa878900d908862c78517060d07ee110816f1845000e00181fa8567000c43e42ad80063202155c0032bed0a9e00196068543000caf5429d800632ba14ac00317a50a4e0018d36851b000c5bb428b8006366a140c0031c61098e0018e2084c3000c707425d8006395212cc0031cad092e0018e48847f000c734423b80063a9a11cc003198108de0018dc88463000c6f1422f800637aa116c0031b5108860018df4843f000c6fb421d800637e2108c0031bf508160018ccc8403000c68e41f9800633ba0fac003184107ce0018c0883d3000c5f841b78006312a0dac003193106a60018b3c832b000c5cc419180062e920c2c00316c905fe0018c8482f3000c5914177800631720b1c003192d054e001846a8293000c71f4131800631e2096c0031e2904a60018dd68247000c773411b80063af2087c0031dc904360018dba82130ce44e741059cc20bf46d940fb81f62e442278b9e81f7116c2258b9281df48f41d1924081971b5c12c40b98f921f2c0c040b786ba5012051c5f10ca10206001962280f30f2c1b783e107aa486a03bc0032bfd01ce0018076805f19dc33a8cd2803313bc0da400d80f2000e001800c801f07ac49f8abf043d003605b800f1dc60032007c2930102003c039800d01de1e5c00c80a3005e02e427b853b000a032c07d846308a61194672889b055a0a143208e1b05ea315a07dcc37001a1424a8d82fd1052048c477828508a65504335930f1d8d032e040800f01de028c01780b909d2043461b84530bbd02e600684f7000a05e4281850905fa114c7688f2d1d1a0a1405c402f814603bc040800f00e613dc0028131005e14242298b92805f13a4006850301960e24aa994ff0e7e1cc40178606819701cc2298bae803302040078019014603ec0658c3709ee0014130846308a6199a07dc07304c503d6a3083f881df020400780ef0146142c27b800512161f94231845308ca3b3a077c07301de114c1164081816e02040078d8701ea140c1758301186503d60068d8709d2165c32082cb050208dcb7180a3023617042df8779035a1eec258871f0115020600780810a160422077c0190f0d003e077858302a603bc2c180fb01ea003c039810f0ab20cdc2cc88a524da1f4c38c8105000a028c23a85710252144c2558301162e0d24ac1875703f104a62c1810f0ab21664452926d10be01cc1758b7a820b03d400780ef021e15642c18599114649ac03994670209043e039892881df03ec07a800f0032043c06589ab000a0aac077410f80e60064096400f81f603d4007810f135605fa087c55b0252043c00c89ab000a03bc231815908ca3bba094c55b0196043e2c181488197006412e400f81ea03ec065810f001e05fa087c0b7001a0a14087400f819603ec25b8019001e01cc006810f043a06440458301163e2c6c03e83a121b1043e180807303d1032e0b1855901f603d405b810f0b061664452926d00e6217c19b83cf0cd604a441080ca8253006400781290019058e07a807302c5043e039801917be0cdc0bb8bdd021e05fe2238004821f01cc00c8bdf0ab2003c0068959114a49b43ea866b02522d0c28c8285261e2e7403e810f2db904a6543812882ef01cc260858103e904c6039845e81970c0406540fb81f6160c0a9807301ea2f0c07d85830b322294936817705d604c20bbc07301ea2f0c07d85830b322294410951b00e6003417e8177170e1744228417781ea01cc07d892502c70c04594412986aa07ac4178329017602d414e85cb0da2009207dc0f501f600640a985811e960f0c09440fb80e600645e283c317bd03d607d858300e603d40a9830105d62c5a07ac0fb0b0603d40a9c55b0293106c2cc40f5829214ec07d858300e6003405b815305960c0407a415380e60c041818b268293028c25b95732d4601cc146412d85d62dfa07dc0a300325a8c20a40b7a91a01ce0018019001e03ec09680b7029201cc0ca414982a6000c05b8490825b02dc001812d0a060812096c12d02a60064007800d01f61dcc05b8003029205dc483827904e62f8a0a9c16b016e000c0c241498032003c4ce80fa825b006405b80030ec503ee05b8003052502de17e816b0032003c2ba80fb016e084409182b302a5048e1e184531d0503ee07d830118a103ee00c800f133a15d205bc16b054102460f5835505ee) (q (ReplayFast.packedGroup 6 0x46c13d8345002e04141d18195065e0d8c42b882110aa49acb3e957301f1041608283a31735041619f81b3023609ec1a2836310aa49ac42b967d1da200a41b08105029a0134a33966904c6354c4288364829b208419f89092b223b1a08dc33f18ae59f419781b281f30cbc0148345067e0d84672958b29f2029c763852d029a1fa407c8757023601343ad94a5021d046e2c792e108ea143c283840b258e0e4c17d4105868a3b442068ce4802f0cfc0d982df07b2159c1a28017023604121ecc34511e63b0a1d1c16d067d0d9617e8db485bf0cfc16f83438612043a19fc36100e60e8a11ac33f248e08d4929433f867e1e643d29240867f49243cd9238846b1e7c91f410f846a3bbc19f8e6d07b20654197810f1dd259f4767410f87b2065411a8eef067e39b41a2810f19d20d94496410f87b60cfc73682351dde043ca4b8eed0686355c1df8ece86870cfc73688d706850f6e1ec8195046a3bbc19f8e6d068a3b04946827918c10f660b6810e86cb159c2b08eed1dae22a41a1c2fd1b7908d611a8ee908aa3b3a11ac10f14a6355c19f8e6d04d20d0c0b6835f2826031c0ca8ecf0d5a187419780cf08da215442b8847104208d484281e51dae27dc17e85a71b790cfe0b7810e83ef00a4428411b9042215c1ec811b05be0c247604105868a0cbc0a596a12dde046c0fb8105292e0d9419f8362820b5a841ec8857101a0f6c47e810487b7162475b41059d8652bc08295911d710f6676188c704f23152082cec302360d141b0926d1212217402687190ece521c1318ec106d2041219fc85710420654b50856d2dde07dc19f96a71d890cfe42b8821032a5a84b7781f7292e0cfc1b2832f24ca3ada1b2c27f01520cfa173ce611cce2aa473142df86c20bf4142d4a50b4a36dc6d081b3013e16940fd9085103e49ac68f8db4836705b40ca4123824606cc0b78e70846313c407f94bf1d5506ce1828c6482ef14fcbc3409fad461f3404f82590b4a06cc290816f02ed06ce3e6809f1162096208bc30105ea364a04fc1170ada163c04f859f0f621f7204fc117013e1a4c269816f0d1a1a0420c87bb0a4205de0bb83050602368422d8da282ef05dc60c845b182d05de17e8c4108b6310a08bc09f0d2a1a4c26981171b0e05ac0bb411789a608b204fc09f292e045c8d9409f813e1be411881b329e2027c324864303020a1414481730dae15b4a3286690f62151c2cf42858c92190c11881810366027c95b87db050a0d942a087b10f560b7c191866884631cbc20e853f0fc106cea788641257205ca04fc7cd0366096404f86430dea0b9c1ec409f813e53c43e681b304b208c408b8172845b0f6c182830104590f6e0db82fd03e908c60d9809f2d461f3412c84d3260653c40bbc003011a031405590fa813f1f340d982590de6190404f94f702e5027e3e681b304b21bcc32086950d2605dc2698173046220ec2bd809f05ce187c87c83fc84631f340d982590de6190434686810832148c0b982e70c4204ac17041778f9a06cc12c81770d1a1a0420c87ba82ef1f340d982591b0e134ca78800329e208c43e681b304b2361c269808d0116043403e909707ba4262086c10d060205da118c3f507b6361c1fc84012d4617e2001c003046206121edc7cd0366096430f82e707b655cc34985a1144a15dc39781810cc610c43dd97390ef651821fac7390b610f6e30f87cd036609646c387bd07b61eea1b5c36b2bd10f6e3bd836b100906ce2b6931903661bc43d89464836714742908221292e16940d98a252b2e519404686f3282e0f6c3ac81f7018a022c83980e721e90f6e28e852103662894a3291b907b506ce0d986f3257106ce11085210e5e1ce4a0b851d292e169432e8703089a1a4c8dc81b307b631542258c5687b7022c1e041f783ee338a1ecc64102e506561ec8b8102de06521ecc30516350efe23d9476870b1dd41a0c2f104c50c6e1af80c7282618740f785a684c70c6c704816f04c50c6e18d83d91c490c6e18d83f51c310c6e1ed8e271c360d0418d84551c450c6e3f182632826387c3b580c70c3a15ac2c687c114b2108c0ff8e1b02da13a470e858516da0c6c2af846f028e207c31e94bd109d0d06198826306820efc71183f51c3205b42c78b6d0846159c70e82fd125a03fc6ca8cc3070a235c69643f58896386a1dfce2906620efa1edc26302de38241ec8e250b4a0bf46ca43d986c24c9a1ebc315009d0f3e5c08e6d1cca204c73743cb8dde490a1e1c14b0eb25c046df434186820d1471443bfacfa386a1d5c083011601941fc437585f20a34039828b02b209621b3d65d253a23b216dc06b28c1027613584370b21020604e832880ef020403b40ab870e02ac0fc409f9b0e2674282809e84b30b6c1b38258833b0674194436780e60bac10e42db80e60b6a196c16b03090b6e00696a305b60a06140844b02910b6e00696a305d608dc2258128837b178416d802480630d9c018837521a5058e129832d04ad030e06183010606058a061c3ab03e90086061971f037a00821d5c30b043d010e0218172815702ac053819083ef07dc1c380a71721089e88b90f5026a43fa0f0c387044e029c5c1410183c204045ad4347868e1b7c3719242874f0bc417e828a84c308b417582608747043417e823e846303fc1184387815202ac0d442d184ca0b42061c0c323e1) (ReplayFast.packedGroup 6 0x42614380ab2d4608040da820702d60a54053810881570a1c12f80ab02d605bc1038073043a07e4039809f018508760c883870ac608740bc81e901fa079c33d8154843b0c040c841f9836a0c0410e419180060cb2055c16b015605bc21c401981fe0062055c28706ba05bc0fc80ab0322042619c800301fa061c112810886bb05bc10343598a42462a19dc5150f410a6619e833b035106fea2d81bf05310d463858358837f18740df434b93361fda02dc56900b507d61a581f504da2ffa1a5c1f518990d0e6a28267188d0d061dd8382867f0eec1d2401788b6005a191c467002d0c6e1ea8016862b0f4c00b42ff87be005a17dc4fb002d0be61e4801685cf0f1c00b42df878a005a165c3bd002d0ac61f08016846f0f7400b422f846e08ba058d2d5016100061e38000837b0d5c0de409d8506027201bc3c7006d028e30d80a283775d540dd428b89b22222142c5ef059509eea4c807284eb19b4039412982521f82132c55d082500de0e1803684c702e4372425d860a096e17e82f118250956a16976300f1060e02681830009094e1e8801683f707ec7578c37171908fe95b800483375044974819a84771db4251423984ea12ec25c9196846f0d748d184bf246d08d68c98275097a4812117d19f245612f491742298ad60f8a092c4dd0aa101f603e8016810f0494a2040718c4e01c4043422182be41d210fc01f27fa1c020fac27903e908461088beb04e6310a108c26f04f2334a0fac27d04ce352a0d3c10d10a21d5203cc0790806005a0cac1471d3d063627e8efe82cf5c14086415386de31341848c9c825315b403940b1a7b64f8c12940a18742005a000c153056621fc0009562804707ac058400380e64b2c01180032dfe0632001c0732596008c0068003069628ec108402380e608e40948023043a159c00680a700060c5496581f500f609bc253804f089e033c3358017040e4c3c0614023801a01cc0118128800701cc0948073000608740068023ad46112c11b4003801a01cc0ca823902ce008c0a58129089608dc34b81a711ea2084abb97010142000cb1d8213889e005a0d3c18d28ee08420cac07302ce06541084167a59601cc011818d001a165498086ad0252033c0b38a3b0471059e13294c0804700340d392cb00e6561410881290b1207ac114820706a24a6c47a87eb0fd21ab43ab946904aa0344011828b28ce08bc0af8167256a153427341a780e600340d395850421069e0398239032b56bc4128817103e49ac05381f504de01ec07494a10251063e13297228263005c2278301026105360f483010471051e27e84f11d29043e1ad815f298503e607c816f021903e611d816b01f104361a682b081f301cc1ba825d05d6087a04dc073018500c62008031002d02562a8809b02d1007e1fe83c1002f005c086801f1ce20d7c04a8e672622096c8f94095802e043407c814d012a0f3c00b810d01f2043c25b80951cde007c738823f029a06540a38e6b02b256ac6d0831b19a1051e00b810d003e39c41af810f1cc612dc11f8a532826031c69f861d0d82033c1818da1028e33442d39327064625240c794c4828f005c086801f1ce208fc5298d3f029a065404a8e6f014e0994253807b188103e600b810d1cc616140a68195012a39bc19e823f003e39c42c6877504c6047ca098757019a252c7324095802e043411f801f12e639c200fc01f002e043411f8e632376005c086844b1cc1007e00f810d002e08fc28e810f0616310200fc14d032a043400b80f91cde0cf404a801f1cce161c11f858f1cca1f0c0a38eab1052462c17340f9821a005c11f88b1012b043400b801f047e149c04a82850602310204ac14d032a043400b8e65047e03fc00f85270b3a13a4733846f0b0e15843e181471cde0cf4ac8881f104a208c445884f1086221c0d38405035e067c24782630e3236841bc80f906d239ac66880a704263984216842b27de19ac2dd80bf11c61ed400d80951a7e1bdc50987f28427043400b801f1cce39940a681952b2213a42c385610f86104a07cc14d032a043400b8e6501fe007c73385652b8656ac6d0871906d2334200fc017021a03e4087801f0606368200fc10d002e007c11f80f9021e084c17c8262842715b495b87c506ae04ac6be866104261e2495640f9803e043400b8221047d007e0868017003e334473780f9046a043a07cc017021a03e47308113047d03e60a680f8803f05340ca810d002e39bc19e8e65047e08d4087827b01fe3aac41488ef186e175c6d0866b0226005c086814d05fe007c735427b821a005c69f8e6f029a065419e8e651d56207c93594771cc508d608680171cca05344098194821b05bc08641b3a7b208d2086c073021905360b6801702d608fa091c47527bd005e1a1833f070a005c09140f98cde065200fd2f5296616a200bc017003e0c145f4401f867e03e41a2801f10ae2084ad781b281f30b7c6e04017867e06cc16f80f9002e3b0c1a2928d04f2318a00bc2fd05be03e46df80171dd60cfc0b688d717363564236885524d651dc76840f9867e03e40d9411b8226013207cc34101f20cc4014834506c214c442b836310a247ba07cc33105fa0b7c1a2833f182e09e494683631b66215c07c858f1042043c21183c2820b1a5c38140f9868a0cfc1b0885510ae49ac936948710ba0134484947c802f))) (q (ReplayFast.packedGroup 6 0x141c58c878902b24db460a808700d70e3c2e581112a2500f600c800f012206dc6238c4f00d6015c01e8c4d02b2533460a80d910a2232c014406b836e01ac0b68b1880d7097c007801900d62f9c0db8a5318a654f40ac972d062619ac60a871924d60a5c45086ad01ae1bf2035c1b706ae07ac0b68b1902b201ac60a409380ee010e021800c812309cc00c800f04be0244184833681230d5c1848bf503d60bf4612806b90a2524c011c0230d510066150858f0122006410e894b06120b4200cc06b009a024413c82a117c207d4a4b8269181e003c0b68b132b2213c4081882317f6221c00c81af062e0b42035c09104f20a845f081f5292e09a4607800f02da2c4c12f806b043a564441488ef2af20b44493865881230a840078be102da07d4a4b825f050e024c628833d012201340358c472b2220a447780bd0a2e51bc16840bd8542003c5f0816d03ea097c048804d00d60a94b5b8bcf27ea0454263406b82560a942c783570ad2143ca41850708ea01ac31187810b5a1aa40ee40918542163c04884f109fa08744a582d08123024404980bd01fb19fc62140bd85a20a840078be102da0a1c0fa80930b1e097ca4b8105017a08cc622864b042502f66288bff18a645d447a83ff055d024604982a1001e2f842c781f506ae097c04881690cfe310c34b918b020a5d743d7819a81230a840fa80e717c205b414394970126314419e811d012202f46218637103102f6150800f17c205b414381f5292e024c628833d0462051410e80fd0ae63052049c267012602f46a0410b8142434a05ec44b1a85024e1508093009a044c18582d081272f840fa86970542003c0b68287292e099c6a7833d00f6163c1ab809102d202f410e832b012502f627881032e1a348a049c2a10b1e003c1ab8be102da0a1c03d81f5292e099c6a7833d012205a4793825f0d2e1aa4b5b8d430602348c6be849d00d6125c109409197c207d434b800f023a049c0908231043a0cac0dc85e10126042a033d2f5012100f60b68011963209f45c6400f854e019c12f8011007a043c04193c1001600fc08680bd27ea057402b800f04b50576290864f05d25822034c0df00d2057425e84bf22b50576aba9136821f004402f80bd80ce097c0868521053609440fa81eb021d00f62c580670a2a462c01e4069a2ba458425d913a8023123403380bd00d2024c008826b275e131c28f82aa802312340348093017a019c28d801103e2130c07c4011891a019c05e851b0ad201a4049825f00ae087c1c480bb07f6057403c806b041e0094256847900225dfc1149507284608220f8d3af098d02f605e806984be0a9c24680e501ce019c086829f053609440349079058e088205ec03d04d60a7c2468067007a097c12d810d05360cb40fa80d30176024c41680bd07f646dc3549544817b024c05d882d017a07c415d835b25a90aee1079544853f019c1538521021909aeaf0807684a3193cb04884b0f7609ac32e8350807b037c072806704be0a9c12d810d0a42094414d803d01063c9c030829f01820aec89c814102ae44b215dc13b0266055c898429fa1de04ec875429b80ce097c5f0820300ad0946153821f80ce043429080e501ce123410f907b0276088210fc2e3098d05ee17d811f80fa437206cc12d04fa310a033c0d904a20434153808b04be01f41ae8517009a0d8c24688df00ce047c08281c505ea583c4e290b480cf022c15380d906c61234086835d04b6097c5f0836502120a6c2cd8066821305ec14f82ce80cf04242a5840900ce190c32487af0e2e0602033c54f0a96019c10f410982120aea1b2c7b10e660b3a1b1c25104260a521aec0d923760a9a06cc01701b1047e153810d04a230ac089804d023e022c246807d02be4282128c27904d209cc13f82f117ca2ff461c810d04b607ac045825f091a027400b949301b209442ea425b822e09e412d4117822e30ac1758c14859f087c38082cf086d080e04f8a530a425824327884b0d8e4c3c36193e926e620ac303820286870d6c2c7966c866f0cdc64e82791d590cde13f827d189d0b1e0e282c7185609fc61c410f84be0d6c08781690b1e0a9a196c8b508524c3a18cc0c503d60f32168d56904f2099c6a642ad8e32212a14ed07b046e41f214acc4504fa3a220f9c2d103e609bc14e4215842a09ea119c2330d8224ea143cb1904ce2d1a112ccdf292e3ab2111c05714a62f820f8c1f103d602fa10ec34304d209e460241f58a0207d202bc05704f209f41378cdc80af015c13b827f17cd015e02b8c4c840f369c13c8c1c8403080413f8279190d0806749827d188d07e64fb81770b1610948dc41e980ca4f020cbc1770fd9061e02c82cd11b505f60ab81a282f300241cd4155875601e20a6c4c7222201e2098c16f015504268b8944d2a9a4aea055c16b021207e4151820701560a1c12f814d02f207a4100856703ce029cad78155105219ac4778131030e05f4a56817e82fb097c0bc828703d2029c0fc81090262159c10381e702aa19ac055817d06060ab20c3c3192c7602320a6c19703f20a8c14381870299077604a80d4832f04240fc83370546081c055828704be065c111821d26aa58c4b2c830102f207a410081dc8447038c03d817903d2088cad7421d83f20a1c18082a302f207a410080a7211e0c6483b420181fa05e20fcc0730321) (q (ReplayFast.packedGroup 6 0x896093810e844701f42168547021d045e08b8223219a0b2c869422385f20c6c90a4107825a11546334097817e031404b81f080b708dc16f8253242d002e0a1805b0016041a110c07d2521087610e821f825a1154739421d88c2112c744412382e2048a108c5f32579048e0a18122841f083c90a82e72435083e1658315245508269ec93be80070b5c0014207a572000a0dfc1bf000507e60fc8002840b0d0c0014197832e000a101c22500050806119800283fb0d6400141fb8676000a0fbc7ed0005016e02d800283eb516c00141f38406000a038c0710005044e089800283e3513400141efa932000a0c1c183000505de0bb800283cf1e8400141db9296000a0dcc1db000506de0f78002836b0c1c00140b7816e000a0d9c1fd000506c642580028353242400141a786fa000a0cfca590005066e276800283270dec00141919106000a0c7d6a90005061e8c58002830b5634001417fa92e000a0bdd34f000505ce95d800282e3162c001416f8a1e000a0b6c51d000505ae28d800282bb145c00141498a2a000a0a1c569000504fe29080028273163400141278b1e000a092c16f0005043e2cf80028187167400140ab8ade000a04dc56d000501f62b580028087010c19340738b36000a035c0030c4215ac317837f0301019e4fb800280af000c2b586152736495c3694047800615ac30a8046809f5c0c0a18458806728b40199679214100ce09f813922d5008e0329460802305c4001400da2e24292001c06702d601ac00182eb001a015c1098148801b019c0b580570022003403580030046159c21a809b105223bc055930f0cd60d9cb32871905d6092c14080e108ee00ca008c0730022030a011c05704b1004603980110046043a008c057009e019c0398010809f003412c8067024e049405582050292079c0b580cf00d6159c053818f009e56f403e412783e60496033875d0019008e092806b02d60b0c011412585d6000a090ce832ae6112c73a411b88de13c431e411785fe0b7c12990ca82230d7c13a410f80ae0a4a085cef50d4d040e2c3834524c652ba02bc05700cd0206040812481fb05b4039816d02d608b2079c2390469036612e811681af0c0c5ad40d38c22061a02ec05d0751034642c8cd2811b1c0416d801e802716d4046801325ad02f684c82e7212902c618d919a8127024c16582f921a1024e86c831b2431020604085508123335c66c833519bd02362db8391081d02261a587f4810f005c044407780ee488418d90dc80ef094c17f90d080db4b6c0d992d680d705cc0398057051a0bac0c24057801a04c432040438dda0f2a01ec3ed07d646c2011c3a704c100461758190801f097c01e804300ee09e413e826f001e015c0088ce1013e0c2c1124011802219ac0b681a91026337c98780868023157c0b681a90532204cac88cdf105223bc04382ad0fad003e03b827900860064007825f02da01ac008802310a20c045ad406b80ee09f413c80430032003c12f808d00d61aa4428806d1d5e15b405882ee80db525c036406b811a010c03b82790122525c0358e8c8123023403b827d04f23abc34f812d08960a52046c019007a003c12f9591105223bc04680d110a1023601e9591105223bc021816d00ee09e4048808d0cd61a5c4768678812300f43e6807704fa09e40fd408d807a1204021816d011a01dc03d827904be03fc61b88131b5a4c3c045909a80ef010c01e8019001e097c03b809102da2c640498c512b2220a447780bd03d60d5c19480d1a90a1aa205ec297186e3052058c1930fc1024e0f587c510a25a5c07e409180ee015c0488c512d4603f2048c03d00ee2f9c0488b192b16208c443804300ae003c4098c4f01263054493804d035e1c6442582131889024e01e958b1046221c0218333033e046c108409182da010a03bc043007a0064007827300ee088c02b8bf905e60d1407f8561210a207c411882924d6206c477830917ea027c5fb82fd17c65afc14b89270bca1c6402694b51096161c278808b00fa0edc3f480f3028901de13f8019001e097c03b85c510a2008c0a940778086006413f803d04be0bdc0b6807705fa2c5203bd49714a61584842881f105249ac47782fd1852309c60d83450b121facb6b86ad0cd61bfa021c0770032010c007403d8032003c049803d0032003c12f80910162080401188510602081a058c091007a02c4007801903ee09e410983011b49008e1ab87c9004502c62c7837c8123163c01e826f04f2335c1be808784263352036c3011b5d01ae34b844b1cfd00f600c800f04be00f4035806d188e31443e2808703d6525c4289697189a310c2248294810f024402b406d807a09cc036808717da2fdc048c8a9013e1d52043c06d00d6163c01e8019001e0d5c12f81eb292e322c63f8087088e147402680b106fa022c17d807d0215021e01e806b00da525c497406d84fe01ac01e801900ae080464f87c5294a069a035c03d0032097c03b817f036a07ac0d8800c807b00f4033c073045900f601e800f0b1e019c223804d0a3a0df4045817a80cf00f40078019188e09cc5f685c505fa081a01ec019001e00f40268091012609cc3aa8019001e0a94068806b0402019c5f6406b825601b415280d101a6164c2b4850f2906021c035936c81230a9406880d30256164c0db8c47189e05b42b4850f2906) (ReplayFast.packedGroup 6 0x25409c81a700ea02940a480c72826582c0a780ad0de208440448201034a17d42fb801f0582031c36080fd00765524078801b020102260448139012a01d40a79413018e1bc436280a5029202b4b0595850f8e57f43c880f90e2201f42a884250442197c00f95e501aa0c42044c139012a01d4a0980c70d8a1b04052814906be1a5c2d680890e2207b408040f982720804a9a952d26a61e44ae940c1884a0e72052c139021e02540d380c1018e086436286f1014903060cf8191012a54b409c81a700ea043c09280c70de20294988810c812b025409c864b0157080403a80f8812b02ac0a48139034e56143e380fd28260d7c060816901865adc5e781152996025406a805f01650306060870302621be4360807501f6046c0dc89490219046e38180fb0272069ca09828b0156052409886f90d821f1c03a81011eae07b46be8754820304e43e3840f04d503ee38181312b0a0a22074c30305fa39f206bc0db01ba41fa060c7030262561414480fd0e06083410b817f0156052437c86c50d8204e40d387c700ea504c1af938d04ce1c4c3558d490302444c2ff80c0815f030c04040ab8e0604c4055931100ea0432055c703026204e408794130156067c0c886f90d8a069c03a836b03065894af480ad06f205ec9d280312bfa4ffcaf281bd0036045416080af01ae051c08082b722fd035e08d830905fa3792057c131015e0c2417e8b68815f035c5c740758026193c03a8139033e1d340d981db06d606c2052d62525be57a203ac1b1002601d409381db030e05dca91864f027d027609381da80eb193c0098155015e01d403c80fb006501d60578113029a004c0b881550476027413480ab018a065c1d6864f00ea03a409893c7014a4404892813521ed03a60f9814c80eb004c0aa80af032e044c0a681710476027413480ab075a154c327809f03e601d4062825f0262452c9e3835b1a12032412386f90cd602940748161102a0764410926d0e1e2ca414c87d482c343cc886813521f902be0b6864f002605340bc88050552027c0b0828303624fa40e380ae82c3193c00988050d8e58940b041798c9e004c3dd416d824e07f20aac64f002605e45358127030e076c0b6819b2e8605520b6c2a902da20120bcc64f002606841dc95f282db29ac0b0c17b0449053600982250026193c0d880ab00fa05348e180130c9e1eec0a1807d039a0ee43118685026206c41b581611a120c7c0a6806522964dcc2e98288814b078417880a482c3004c32781b127ea05320aec32f06622f6a09fc7bb0ef20daa083c107038104ce0a192f8825f08c416f82532235042600996a30411041e06d80dd053903ee08991110361021e04382130009005e91a82f921d1000e3ab8002800b001407d8109025e04940938e73002e3a2c2408813020e3a32097c005025e0494739412f800a005c0928e83024e069a084c12501f600140478e73002e027c7468635105223bc40f926b024e069c741864f0fc619bc0e48c3710ba33543358da50e321c0c37c819b06d20a0c356875703761f9a002c08f0212004c04f8005024e076c116808b00ed042607d834506c204bc41b400581f60cbc1b0808f002605dc09381a702120014a9181331d56208442b887506c2003c463413385e238ea084c34502123bc4097c00f2519042625b864f0026046c1bc88050f75041e07e87c3011e027c0bf81fb036a01342748587020e39cc7418265025d041e2c387c306123be479582652d4103ee07e808f01f604245dc8125020e2e12084c125170a0d145cf8127034e2ebc2ae800f118e24ccaf7818910aa19ac38c8bb724d6066c32787572dd21be2083c09f06122eda05ec215040d023e092821d060a041c225846118f50166302863911e20162029c12702d1004e05e815d027e004cbb180530125004e029813f02ba05b4047801f1f9e004c099813704de0ecc07e81a2811f05741a4808e81b30c548d440bd827e022a047c13f00a6096a043c213002e3bf2029c13f02da05e4029832125f2593440080bd01fa021a029c179027e014c045824a80a705b414293930166014c1bb813f02da587402285ef050a04940b0815f28ae194c30d82611345014e321815d027e05b4b0e8045050a1ebc3d880c3011e29ac0af80530dee268a029c43100a61024222408f824a4e4c09f816d099e023c14287af00e603641ab82e102d22ad4bae93b3021105e60ae816d027e05e2137d093062a4262024c049234109ae0618550804b10242058181075e0092134c1710292043a0adc15b031d02f605e826905f245f2134c2b10179098614887a3051d096e12d82cb062a48c2058c12504c1004e00982b101610986134816f02d65d8c0b582610116024a134c26102d6022c0b6816f003e1d540868357052e4aa4a69970484c30494130426782720222125c24b04ce0be4870426785ce092a130c16d093e128412e9183294e043212ec2c10ea9096e90c82e72445096637690c881a71e64069417987660ec42da817884a30494026424ba4620ac486c423985ca16ca11ac35502c508ce11990dd05f248b2119c2ff05be4362069c70501a508c688e82cb22410126165919c8027427418a909e801708b44ae802908ea05c40a1855100260e640248009001508b697c839506420e5c2da95610061083e03392f880b7016c107422980fa)))) (q (q (ReplayFast.packedGroup 6 0x44f401cc0fd0071011685080e32206037489e82e3027a45aa021c10b018900fe0e7919080770fcc85083e5234201441f891a902d605247f68073007e10443dc80e301ba039c881913d233200ec21391ab0dd20acc21d91ad048e5adc07e816508fe4d7438a938c807f0fcc85080dd227a42840719103008a03f49a6403d809e42841588149007a4f6c8c8403d85620f948ce802b02d6052402081e30c563fb430480c300e6055c0be87a901e210442a888b728c2197c1a3402192d206ba00ec357010a168a00ac25101420012008d395270e0172006c229002a004400e801f024a00b41c5801d002a0084006803d22e245bcb02806b039500f600e801501ed00361c5801501c21c04082870317c218bc0064021805a004c010402d803a0054008824a803b049401e801d016204240168013007e4e4c12e403f807a00740088015012500b6009803f0cae004c016403f81620054008801d099e024a00ec3f1003900f60098657005b0494010c07b069a0054008875506de00b401e84df029200fc010862100964f149ce93290085012e3aa801500220d34016803d09be052401f80210c420dbc025818501d64b44021404b8eaa0054008834d005a00f426f8149007e0084310836f244e1b2c31d805501460964393403f852e0a3c1218245047a0b7430e878a807b0dbc3aa803d051e0a444288f9708763e8201ec03d08761b9c860403da18e07440ef81c5215a437c05190ba805b0c141858e8a804342cc9eb8020802b005409393f5024a00b40b483570452004c086402d802a4fd40458853071a50542178125002200b4002869705122f840d5402d802a4fd4a0a8125051e0c42012c0130049007603a86450c96027200ac07d011609a400a808b024e0d6c0168125040a05a403093f110a6452c1c6842f02e6153c01e803f03fe06b400e403f852207ac16a801c807b0fdc111402d824e022c01e801500be452c120801c802b0054025803f0022022c9ff80831e4e0fcc1c5825700c210dc29c8069009a018c01680f280d301f4134406384ae0134034802d846a5ab200ac04b007e004400a834f00c6022c9ff80831e4e0fcc1c580e10f7e095c03081990a72058c271802d03aa08bc3a74063869e012c01f8011002a01f4045963127fe020c79383f307120e2c07087bf04ae01840cc85390daa058c27180f3047e0b1406d84292a92089a025c125009610bc307820480970054025806300be452c24540638096095c00a848b288a55341ad822a8097022c008801507f2004c025875500c64f1c8a582c10be60c7415c404b80c64f040b993c72296022c008801507f202c40098249049a012c2a782c10be65094086404b80261d5200ac38100960054038825705b2186c1aa80ca80e3183c0b98547007a022a025c08b0bd6193401ec3f7030d005621b8539008d004600a801107ca08a2008c0150022012c038803d044501c603e826927b500460f480150022012c04c804b030e01c4258401180f2005403e83b507ce0fac0088088813b01f40c081190ca10046008826912c1022600a83eb07ce186403c804b00fa02240c092570d060a4404e8071030d02761da802081130fac1f385eb031d01e600a808900f218641f5815a80f307a4044804b002a01e404cc1490131022645f804b002a0f9c03e80bb016a0f941c58421011202669ed91b0811305c4a5c83ad01722372025c015009601f430c83e70be2060420492572a9a05ca025c01500960fb40a493db0395012e44b807900960e2c1c690b322de5344b458186802b005404492cf216e072a044c015259e022c8d840258162149a00ad7630c3205c401285f10029009604c8654802b027496d8009002a5d8c05292c303e210bc04480250cae17b4098819302fa0972052c3b5259e008204ec09d2ec605c4052409d815201f404e80ab0bfa133c8b780b12d16043a055c8bf259e46c204ec07d083e02ac014809c815722fc9679551276242a405588df020d02ae17f88bf046e3e740fc40a9917e4b3c85940a581324ea204ec0130162132429340998026061a046c3fb022d016e10980048017050c04c4005824a002c05880a9013a1e5c0028e8f0016006c29393110471001600296a301fa0494046806700b60272046c12501fa027402680a9170a0294741808d057a05fc6d28cd504f6562c38c82be81530c2404e40a58162002a036c1270369002e005809d024e03f409281a7036a016e184808c801702743cb800b024a016c0cb812b0471016e005806702e2061c11681e7013a01dc3cb8065281201b2005c09d00165d8c02d8229022e0c2407e81250d162e1473980a9025d016e0058127021e061c099400b824e043c0c38143001608b4a16805a813b025405580a500ea004c04e82290459027604e8094814b01d400980a4815701d43a68113010d029612a808b022d025604a81251d150266058810e812b0c1463e408d9d063a344098b84801701e400580308113004c0c7403ba36e05ac9d8401b812a031c378960b06be504c00d8139034e1f1c01d83b905160b4c04481a50bea02bc1fc4089827202aa01dc095018e1bc436286c12c160d7ca09801b0272069cac287c702d22f3c01d81810d661c440608805011a030caf281dc8077031c378960b06be504cac281390f8e17d43488099033a4c449fa808c8037) (q (ReplayFast.packedGroup 6 0x7e000812d04da350200ec16b0911006e3e28d7c80330d5c029401782de048a00ac00102a5003e0a18352801b026cb53400b80023132002c27b1b46087c04f80e8800304940048075002e5614093835b034e008c086829700021f1404d81fb036a02f4b5185c10102133400e4001802e0024000835b0046001409381a700ea03f4ac2800b001a00545938c8917ea313c2b08174801b0c246238b1910263142005c01701fa002403a835b024e069c0008023000a0434182830b00f63ac45c78cdf1d2a0a644228eab01fe03244118053054a206c08e81950289001614192f50d8e19741314001801200141f58001001200141f783eb00ea03f400b835b00a601bc15282290016031414183188017002400283ef0031001600b800b000a093c1ad815f001201d40064001824e00240d380fd02be0004b8d804e800b0024005801706b601d40af800504820032002c005001e006a006c1670ea9002e00b800b000a4dbc0068009003e1bd437b828307e202c41ad805301fa006406282712722025c20891d7004e075c01182a3004a062c4198867068204f48bd40258bd2178c9124023801201d43aa401f80164dbc176400b802e0d6c029800b282a0c440058381002e0d6c02994150446049c0da800900ea03f4002958504be0a0c08681a7054a01341b684fd028e13c492d8f6302ba040c25c912280170234093801706b6014c00580fd01da131a00dd2110876481a00cc01901ae038c846401981ae43c200bc125002e008c01280190612314a00cc0250012008c00f8127003606d400c800500520c245ff40298b12112ca3b80cf0d7a23d403f8821061e3aac1848c51188e12246214025804600a400b8127003606d46528c0d189e00946514023861600a418280231cfa112c0024023803e049c00d81b50052005c02d83051d620cf424480231d29007e00f802980ea002200fc01f002e049c00d81b501fa2e3c5aa8bdb17ba00961df8004803f0c2407e830b1631006e07e801f00362c64009830b171d007e00d80b1003203f40128029188e03fc4098c5102fe0a245f39177014e007c88c40298616009600d80b100261b6c74a801700460cf419c82031d61008e07f856102a2253c40f401b8162004c00d832f06120c146068c8912e211b200dc01301fa0c241828b268013022c011800900260094095810c802f006ca09808b0046002426a8024801f04940074015994a0c14759401181223382006c37121b10006000813b04150026045804f0002002400682b1062a4344315824b0026004429384cf096e134487492cf25ae46c485f938f01a6439a008c06707610036004804f00020ac4315824b0c46189c30f85c10052439485f90e9062a1b8c868800d21ce17643cc8059005a4b748d8400d8b6a1704009849f0e96149c1ca809b040e107c2644009809e000401590e100121864006809301624be2004c02b21c2013c00986570012004486c976300564384004804f0026195c00890d909a2005415a8086802b4ff437a82ec80230e7c00a820f0125002601590e1009e002404993930165002602780130056438432b800925b65d8c002936d00ce423421f90e50de210bc0be80b2801b170430d86150c32185c00690bf21ca436400b82cd087612fc008402b826e0002011c23300ee008c08f823705fe4382011d76302e2019c087807d25f10006000919d005600c4011943d0076013a018c001233a00ac01d8033234200c42e38035000a10f4793913c806746a40158001233a0fa4850803b006600f40719102806b008c047402b8056008e000919d004600d401b91a105f20e048504037806a008c000919d00134b6cbb1800900ce587201ac023000246748d482b105ce4284a1a91a0804700048ce803b04510006011800106f20c6c02483b52141008e01a90a1000200dc1f591a1007246b4009802306f2010421e913d007e1bd41238056808300e48d68051004610440008379000a011c02b80b70082463c41f886110d60cfc06e861301ce44f48c882412331010601c91ad0fde00042f88f58807f039c8cc403980461044000843b0c1a541407380e310da4664881886304e220fc8c74037806a4284011806900020de404689b101ba44f201ac02300020fdc1144023811e0114000802b0046017c1fb817707de07dc8d2837900ea4f1c9e0916b03ea440c2438417031a3c12015c08b0089008e89e83ef234210f4002808e800346a40118055233200ac89e80db2206000436d86e923561b8c10d8043235900ae8d48023008a00ac02a9199059246443048065011e00e436d9103229621bc0e1918e8057008c02291a1011e1b6c0028001087610f488191ad227a03948cc824727e9008e06c91a906f2008c881842f02e6038c07280db0a8e102c8509199227a061cab683ed00be03548c791a1048200dc8c8402381b201a48d485db06f2000437486ef0dc646ac8cc91ad043600ac8b580352a9e46449c491a105b6008c89e80dd214100ae0ab9739003e05ac07a401f80825d3405f400181b246a41bc804b082201a400090a1003e00ac06e913d05b646b430188b727b600fa000c04b0452012c20891a901b20fb48d08001087a183c89e404b81b2011402e83ed011e00148d0843d0095017602280d906f246941fc806502824f1c8b54055808a039488180df0097) (ReplayFast.packedGroup 4 0x4007804d024200345458823110e00740d7400d802a003c02680010052048415e87c50016368c0068e810b0e00445ea811d1c16006400d8851019207946a0801f092500ae00088a912f500a6000800902d601b200ec71903dd004600a875b0b0e4a140668807061a538a007c0110069001e13f827719a9000eab98001802a0c240008e8d08aa002a000c00b06460054009800b299a0074001835f000e05646d188131cea00040168266800305ac23a8001001e1f1c1af81430062031ca0992ff0056074c0df4003802a002c40994cd003a39d40b58e811ce61abc2c48029035223d4a2f92970006382a014c0150026013427e875b0065007600a800b1026002400e801788aa3a0a008c0690011001e005814b004a004400394cd002e00741914007802200940058ce1000e008c0044011804a002c0178011000f00a40a580c5014e56ac0038016805f00540128cd710263382008c013004a5bc4005832308aa01a400895ab1d19002e00a8309002a0c2c005402586120052011c16b0451005e0128e7f19a62e0c017953c800f33840038022802b0054009c035002608a200ac09508aa049400a40018002005a01ac001011d00ce00080ee8063049c040402d800206da015c1272a3d00a600086a6804f00045c64025800204b2011c0011d5d))) (q (ReplayFast.packedGroup 2 0x46007800500120134011800300161c64008801680270004007804d001200140118003251e048438c8011857e0dca001c0a70016000c22a8cd48007000c002400d801611546d24005801611840128005002239d2002c013001a034419c8025001e013400080210e320012008c015004a00aa006c0250052) (q (ReplayFast.packedGroup 1 0x2e12000c0150612005400083030019000600a8009000a003c000800b0222000c0118013002204a433584551d0615841b9881f24d63354192800707ad) (ReplayFast.packedGroup 0 0x928015061203f4000802708aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38333 : (runProg 6 (evenMask 217) (s38333,get4 s38333 0) p38333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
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
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h28 h40 h64 h72 h76 h79 h80 h84 h94 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z6436,(R u1 Z3 1)⟩,⟨Z1116,Z4487,(R (R Z7651 u64 64) u128 128),Z1116⟩,⟨(R Z1869 u104 104),(R Z5330 u84 84),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2575,Z5649,Z2575,Z2575⟩⟩,⟨⟨(R u12 Z161 12),Z3691,Z6734,(R u12 Z161 12)⟩,⟨Z1229,Z4596,Z1229,Z1229⟩,⟨Z2136,(R (R Z5396 u84 84) u103 103),Z2136,Z2136⟩,⟨Z2762,Z5724,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z475 12),(R Z4128 u84 84),Z6926,(R u12 Z475 12)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z4719,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨Z2254,(R Z5485 u103 103),Z2254,Z2254⟩,⟨(R (R Z2891 u104 104) u128 128),Z5797,(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4313,(R (R Z7277 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1734,Z5138,Z1734,Z1734⟩,⟨(R u45 Z2384 45),Z5574,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3041,Z5869,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,Z6541,(R u65 Z31 65)⟩,⟨(R Z1143 u94 94),Z4518,(R (R Z7753 u64 64) u128 128),(R Z1143 u94 94)⟩,⟨Z1957,(R Z5347 u84 84),Z1957,Z1957⟩,⟨(R u113 Z2614 113),Z5667,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3756,(R (R Z6778 u64 64) u128 128),Z247⟩,⟨Z1304,(R Z4627 u103 103),Z1304,Z1304⟩,⟨Z2177,(R Z5414 u84 84),Z2177,Z2177⟩,⟨Z2781,Z5741,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z550 79),Z4162,Z7002,(R u79 Z550 79)⟩,⟨(R u93 Z1492 93),(R Z5082 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2285,Z5508,Z2285,Z2285⟩,⟨Z2962,Z5815,Z2962,Z2962⟩⟩,⟨⟨Z941,Z4360,(R (R Z7369 u64 64) u128 128),Z941⟩,⟨Z1770,Z5158,Z1770,Z1770⟩,⟨(R u49 Z2490 49),Z5598,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u28 Z3061 28),Z6016,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R (R Z6599 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1180,Z4540,(R (R Z7832 u64 64) u128 128),Z1180⟩,⟨Z1989,(R Z5363 u84 84),Z1989,Z1989⟩,⟨Z2654,(R Z5683 u103 103),Z2654,Z2654⟩⟩,⟨⟨(R Z295 u72 72),Z3813,Z6820,(R Z295 u72 72)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4651,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2210,Z5438,Z2210,Z2210⟩,⟨Z2815,Z5758,Z2815,Z2815⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4253 u84 84),Z7083,(R u28 (R u12 Z581 12) 28)⟩,⟨(R u29 Z1554 29),Z5100,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2315 109),Z5533,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2987,(R Z5832 u103 103),Z2987,Z2987⟩⟩,⟨⟨Z992,Z4430,Z7502,Z992⟩,⟨Z1821,Z5174,Z1821,Z1821⟩,⟨(R u113 Z2512 113),Z5616,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6096,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,Z6680,(R u65 Z116 65)⟩,⟨Z1202,Z4567,Z1202,Z1202⟩,⟨(R u40 (R u8 Z2046 8) 40),(R Z5379 u84 84),(R u40 (R u8 Z2046 8) 40),(R u40 (R u8 Z2046 8) 40)⟩,⟨(R u113 Z2714 113),Z5708,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3868,(R (R Z6873 u64 64) u128 128),(R u8 Z365 8)⟩,⟨(R Z1410 u92 92),Z4684,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2238,Z5462,Z2238,Z2238⟩,⟨Z2844,Z5778,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z4282 u84 84) u103 103),Z7156,(R u80 (R u79 Z756 79) 80)⟩,⟨Z1606,(R Z5119 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2336 45),Z5554,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3011,Z5849,Z3011,Z3011⟩⟩,⟨⟨Z1008,Z4454,(R (R Z7551 u64 64) u128 128),Z1008⟩,⟨(R u40 Z1837 40),(R Z5313 u84 84),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2528 49),Z5632,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3209 u94 94),(R (R Z6232 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,Z6456,(R u65 Z19 65)⟩,⟨Z1121,Z4498,Z7671,Z1121⟩,⟨(R u109 Z1905 109),(R Z5335 u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z5653,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3715,Z6742,(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),Z4607,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2152,(R Z5400 u84 84),Z2152,Z2152⟩,⟨Z2769,(R Z5728 u103 103),Z2769,Z2769⟩⟩,⟨⟨Z495,Z4138,Z6949,Z495⟩,⟨(R u28 (R u12 Z1432 12) 28),Z4727,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u12 Z2260 12),Z5489,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u49 Z2908 49),Z5801,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z906,Z4328,Z7313,Z906⟩,⟨Z1749,Z5142,Z1749,Z1749⟩,⟨(R u45 Z2396 45),Z5578,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3045,Z5956,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,Z6552,(R u1 Z38 1)⟩,⟨Z1148,(R Z4522 u103 103),(R (R Z7767 u64 64) u128 128),Z1148⟩,⟨Z1969,(R Z5351 u84 84),Z1969,Z1969⟩,⟨Z2626,Z5671,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z262 8),Z3762,Z6799,(R u8 Z262 8)⟩,⟨Z1317,(R Z4632 u103 103),Z1317,Z1317⟩,⟨Z2182,Z5420,Z2182,Z2182⟩,⟨Z2785,Z5745,Z2785,Z2785⟩⟩,⟨⟨(R u79 Z556 79),Z4170,(R (R Z7021 u64 64) u128 128),(R u79 Z556 79)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),(R Z5086 u84 84),(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R Z2293 u76 76),Z5516,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2969,(R Z5819 u103 103),Z2969,Z2969⟩⟩,⟨⟨Z962,(R Z4390 u103 103),(R (R Z7387 u64 64) u128 128),Z962⟩,⟨Z1791,Z5162,Z1791,Z1791⟩,⟨(R u49 Z2495 49),Z5603,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u28 Z3072 28),Z6032,(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,Z6640,(R u65 Z70 65)⟩,⟨Z1186,Z4546,(R (R Z7842 u64 64) u128 128),Z1186⟩,⟨(R u40 Z2033 40),(R Z5367 u84 84),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2665,Z5688,Z2665,Z2665⟩⟩,⟨⟨Z300,Z3842,(R (R Z6828 u64 64) u128 128),Z300⟩,⟨(R u28 Z1369 28),Z4659,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2217,Z5447,Z2217,Z2217⟩,⟨Z2822,(R Z5762 u103 103),Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4260 u84 84),Z7089,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1566 29),Z5105,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2320 109),Z5537,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2992,(R Z5836 u103 103),Z2992,Z2992⟩⟩,⟨⟨Z996,Z4435,Z7522,Z996⟩,⟨(R u40 Z1825 40),Z5180,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2516 113),Z5620,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6136,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R (R Z6700 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),Z4575,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u40 (R u8 Z2050 8) 40),(R Z5383 u84 84),(R u40 (R u8 Z2050 8) 40),(R u40 (R u8 Z2050 8) 40)⟩,⟨Z2731,Z5712,Z2731,Z2731⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3876,(R (R Z6883 u64 64) u128 128),(R (R u8 Z374 8) u16 16)⟩,⟨(R u28 Z1415 28),Z4696,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨Z2242,Z5470,Z2242,Z2242⟩,⟨(R u40 Z2852 40),Z5783,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4294 u84 84),Z7174,(R u79 (R Z776 u77 77) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5124,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),(R Z5559 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3023,Z5854,Z3023,Z3023⟩⟩,⟨⟨(R u29 Z1057 29),Z4459,(R (R Z7560 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨Z1848,(R Z5317 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z5637,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),Z6276,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z6476,(R u65 Z23 65)⟩,⟨Z1127,Z4503,(R (R Z7684 u64 64) u128 128),Z1127⟩,⟨Z1924,(R Z5339 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2590 49),Z5659,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z218,Z3722,Z6751,Z218⟩,⟨(R (R Z1253 u72 72) u84 84),Z4615,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2159,(R Z5405 u84 84),Z2159,Z2159⟩,⟨Z2773,Z5732,Z2773,Z2773⟩⟩,⟨⟨Z505,Z4146,Z6955,Z505⟩,⟨(R u29 Z1471 29),Z4732,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2270,Z5495,Z2270,Z2270⟩,⟨(R u113 Z2933 113),Z5805,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z927,Z4342,(R (R Z7331 u64 64) u128 128),Z927⟩,⟨Z1755,Z5148,Z1755,Z1755⟩,⟨(R u109 Z2420 109),Z5586,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3049,Z5989,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R (R Z6567 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1169,Z4527,(R (R Z7786 u64 64) u128 128),Z1169⟩,⟨(R Z1974 u104 104),(R (R Z5355 u84 84) u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2644,Z5675,Z2644,Z2644⟩⟩,⟨⟨Z281,Z3767,(R (R Z6805 u64 64) u128 128),Z281⟩,⟨Z1341,(R Z4638 u103 103),Z1341,Z1341⟩,⟨Z2186,Z5427,Z2186,Z2186⟩,⟨Z2796,Z5750,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z567 12),Z4175,Z7046,(R u12 Z567 12)⟩,⟨(R u29 Z1504 29),Z5091,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),(R Z5524 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2975,(R Z5824 u103 103),Z2975,Z2975⟩⟩,⟨⟨Z982,Z4408,(R (R Z7397 u64 64) u128 128),Z982⟩,⟨(R Z1812 u103 103),(R Z5166 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2502 49),Z5607,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3092,Z6056,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R (R Z6651 u64 64) u128 128),(R u1 Z92 1)⟩,⟨Z1194,Z4555,(R (R Z7850 u64 64) u128 128),Z1194⟩,⟨(R u40 Z2038 40),(R Z5371 u84 84),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2676 u84 84),Z5697,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u79 Z340 79),Z3848,(R (R Z6847 u64 64) u128 128),(R u79 Z340 79)⟩,⟨Z1401,Z4667,Z1401,Z1401⟩,⟨Z2223,Z5454,Z2223,Z2223⟩,⟨Z2835,(R Z5766 u103 103),Z2835,Z2835⟩⟩,⟨⟨(R Z694 u16 16),(R Z4268 u84 84),Z7101,(R Z694 u16 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5109,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5541,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2996,Z5840,Z2996,Z2996⟩⟩,⟨⟨(R u28 Z1000 28),Z4443,(R (R Z7530 u64 64) u128 128),(R u28 Z1000 28)⟩,⟨(R u40 Z1829 40),Z5184,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2520 113),Z5624,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3180 u64 64),(R (R Z6168 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,Z6713,(R u65 Z130 65)⟩,⟨Z1214,Z4583,Z1214,Z1214⟩,⟨(R u45 Z2090 45),(R Z5387 u84 84),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2743,Z5716,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z441 65),Z3880,(R (R Z6900 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z4703,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u12 Z2246 12),Z5477,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2867,(R Z5789 u103 103),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z819 80),(R Z4300 u84 84),Z7209,(R u80 Z819 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5130 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2360 109),(R Z5563 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3030,Z5860,Z3030,Z3030⟩⟩,⟨⟨(R u93 Z1082 93),Z4466,(R (R Z7577 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1858,(R Z5322 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z5641,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3258 u128 128),Z6380,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R (R Z6489 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1134,Z4511,(R (R Z7740 u64 64) u128 128),Z1134⟩,⟨(R u40 Z1940 40),(R Z5343 u84 84),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2604 113),Z5663,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3737,Z6758,(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),(R Z4622 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,(R Z5410 u84 84),Z2171,Z2171⟩,⟨Z2777,Z5737,Z2777,Z2777⟩⟩,⟨⟨(R Z509 u76 76),Z4155,(R (R Z6981 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u29 Z1477 29),(R Z5077 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2276,Z5499,Z2276,Z2276⟩,⟨Z2946,Z5811,Z2946,Z2946⟩⟩,⟨⟨(R Z932 u84 84),Z4350,(R (R Z7342 u64 64) u128 128),(R Z932 u84 84)⟩,⟨Z1761,Z5152,Z1761,Z1761⟩,⟨(R (R Z2458 u16 16) u64 64),Z5592,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3054,Z6001,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z6580,(R u65 Z62 65)⟩,⟨Z1175,Z4535,(R (R Z7822 u64 64) u128 128),Z1175⟩,⟨(R u40 Z1982 40),(R Z5359 u84 84),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2650,Z5679,Z2650,Z2650⟩⟩,⟨⟨Z291,Z3793,Z6812,Z291⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z4644 u103 103),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2197,Z5432,Z2197,Z2197⟩,⟨Z2804,Z5754,Z2804,Z2804⟩⟩,⟨⟨(R u12 Z574 12),Z4183,Z7061,(R u12 Z574 12)⟩,⟨(R u29 Z1508 29),Z5095,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2306 45),Z5529,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R Z5828 u103 103),Z2983,Z2983⟩⟩,⟨⟨(R Z986 u84 84),Z4422,Z7494,(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),(R Z5170 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2508 113),Z5611,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3102 u92 92),Z6080,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,Z6664,(R u1 Z102 1)⟩,⟨Z1198,(R Z4560 u103 103),Z1198,Z1198⟩,⟨(R u40 Z2042 40),(R Z5375 u84 84),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2680 u84 84),Z5701,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u8 Z356 8),Z3854,(R (R Z6855 u64 64) u128 128),(R u8 Z356 8)⟩,⟨Z1406,Z4676,Z1406,Z1406⟩,⟨Z2231,Z5458,Z2231,Z2231⟩,⟨(R Z2839 u103 103),Z5774,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4276 u84 84),(R (R Z7136 u64 64) u128 128),(R u80 Z710 80)⟩,⟨(R u93 Z1592 93),Z5114,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2332 45),Z5549,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3000,Z5844,Z3000,Z3000⟩⟩,⟨⟨(R u28 Z1004 28),Z4448,Z7536,(R u28 Z1004 28)⟩,⟨Z1833,Z5189,Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z5628 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,Z6193,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3680,Z6718,(R u12 (R u8 Z152 8) 12)⟩,⟨(R u8 Z1218 8),(R Z4591 u103 103),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u109 Z2116 109),(R (R Z5392 u84 84) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2750,Z5720,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3884,Z6912,Z459⟩,⟨(R u28 (R u12 Z1423 12) 28),Z4708,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨Z2250,(R Z5481 u103 103),Z2250,Z2250⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z5793 u103 103),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4306 u84 84),Z7248,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5134,Z1712,Z1712⟩,⟨(R u109 Z2364 109),Z5567,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3034,Z5864,Z3034,Z3034⟩⟩,⟨⟨Z1101,Z4471,Z7612,Z1101⟩,⟨(R Z1865 u104 104),(R Z5326 u84 84),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2556 113),Z5645,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,Z6416,Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,Z6440,(R u1 Z6 1)⟩,⟨Z1117,Z4491,Z7653,Z1117⟩,⟨(R Z1870 u104 104),(R Z5331 u84 84),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2576 49),Z5650,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3707,Z6735,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1231,Z4599,Z1231,Z1231⟩,⟨Z2149,(R Z5397 u84 84),Z2149,Z2149⟩,⟨Z2763,(R Z5725 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z478,Z4132,(R (R Z6931 u64 64) u128 128),Z478⟩,⟨(R u28 (R u12 Z1429 12) 28),Z4723,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u12 Z2255 12),(R Z5486 u103 103),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R (R Z2892 u104 104) u128 128),Z5798,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4318,Z7307,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5139,Z1735,Z1735⟩,⟨(R u45 Z2385 45),Z5575,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3042,Z5871,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,Z6543,(R u65 Z32 65)⟩,⟨(R Z1145 u94 94),Z4519,(R (R Z7758 u64 64) u128 128),(R Z1145 u94 94)⟩,⟨Z1960,(R Z5348 u84 84),Z1960,Z1960⟩,⟨(R u113 Z2615 113),Z5668,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3758,Z6793,(R u8 Z249 8)⟩,⟨Z1307,(R Z4628 u103 103),Z1307,Z1307⟩,⟨Z2178,(R Z5415 u84 84),Z2178,Z2178⟩,⟨Z2782,Z5742,Z2782,Z2782⟩⟩,⟨⟨(R u79 Z551 79),Z4163,(R (R Z7008 u64 64) u128 128),(R u79 Z551 79)⟩,⟨(R u93 Z1493 93),(R Z5083 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2290 u76 76),Z5510,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2963,Z5816,Z2963,Z2963⟩⟩,⟨⟨Z954,Z4364,Z7377,Z954⟩,⟨Z1787,Z5159,Z1787,Z1787⟩,⟨(R u49 Z2491 49),Z5599,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u28 Z3062 28),Z6020,(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R (R Z6600 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1181,Z4542,(R (R Z7836 u64 64) u128 128),Z1181⟩,⟨Z1996,(R Z5364 u84 84),Z1996,Z1996⟩,⟨Z2659,(R Z5684 u103 103),Z2659,Z2659⟩⟩,⟨⟨(R Z296 u72 72),Z3821,Z6823,(R Z296 u72 72)⟩,⟨Z1360,Z4652,Z1360,Z1360⟩,⟨Z2211,Z5444,Z2211,Z2211⟩,⟨Z2817,Z5759,Z2817,Z2817⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4254 u84 84),Z7085,(R u28 (R u12 Z585 12) 28)⟩,⟨(R u29 Z1555 29),Z5101,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2316 109),(R Z5534 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2988,(R Z5833 u103 103),Z2988,Z2988⟩⟩,⟨⟨Z993,Z4431,Z7506,Z993⟩,⟨Z1822,Z5176,Z1822,Z1822⟩,⟨(R u113 Z2513 113),(R Z5617 u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6100 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R (R Z6688 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1203,Z4568,Z1203,Z1203⟩,⟨(R u40 Z2047 40),(R Z5380 u84 84),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u113 Z2719 113),(R Z5709 u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),Z3873,(R (R Z6877 u64 64) u128 128),(R u40 (R u8 Z366 8) 40)⟩,⟨(R Z1411 u92 92),Z4687,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2239,Z5464,Z2239,Z2239⟩,⟨(R u40 Z2846 40),Z5779,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z4284 u84 84) u103 103),(R (R Z7157 u64 64) u128 128),(R u80 (R u79 Z757 79) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5121,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z5555,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3012,Z5851,Z3012,Z3012⟩⟩,⟨⟨(R u28 Z1009 28),Z4455,Z7552,(R u28 Z1009 28)⟩,⟨Z1838,(R Z5314 u84 84),Z1838,Z1838⟩,⟨(R u49 Z2529 49),Z5633,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3211,Z6244,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6460,(R u65 Z20 65)⟩,⟨Z1122,Z4499,(R (R Z7672 u64 64) u128 128),Z1122⟩,⟨(R u109 Z1906 109),(R Z5336 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z5654,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3716,Z6744,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1250 u72 72) u84 84),Z4608,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2156,(R Z5401 u84 84),Z2156,Z2156⟩,⟨Z2770,(R Z5729 u103 103),Z2770,Z2770⟩⟩,⟨⟨Z502,Z4139,Z6950,Z502⟩,⟨(R u28 (R u12 Z1433 12) 28),Z4728,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u12 Z2261 12),Z5490,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2921 113),Z5802,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z907,Z4330,Z7314,Z907⟩,⟨Z1750,Z5143,Z1750,Z1750⟩,⟨(R u109 Z2409 109),Z5579,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3046,Z5960,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z6556,(R u1 Z39 1)⟩,⟨Z1155,(R Z4523 u103 103),Z7776,Z1155⟩,⟨(R Z1971 u104 104),(R Z5352 u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2628,(R Z5672 u103 103),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z263 8),Z3763,Z6801,(R u8 Z263 8)⟩,⟨(R u28 Z1321 28),(R Z4634 u103 103),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2183,Z5422,Z2183,Z2183⟩,⟨Z2786,Z5746,Z2786,Z2786⟩⟩,⟨⟨(R u79 Z557 79),Z4171,(R (R Z7030 u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1501 29),(R Z5087 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2294 u76 76),Z5521,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2970,(R Z5820 u103 103),Z2970,Z2970⟩⟩,⟨⟨Z979,Z4402,(R (R Z7391 u64 64) u128 128),Z979⟩,⟨Z1799,Z5163,Z1799,Z1799⟩,⟨(R u49 Z2497 49),Z5604,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3080,Z6036,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z6644,(R u65 Z71 65)⟩,⟨Z1190,Z4547,(R (R Z7845 u64 64) u128 128),Z1190⟩,⟨(R u40 (R u8 Z2034 8) 40),(R Z5368 u84 84),(R u40 (R u8 Z2034 8) 40),(R u40 (R u8 Z2034 8) 40)⟩,⟨Z2666,Z5694,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z303 8),Z3843,Z6839,(R u8 Z303 8)⟩,⟨(R u28 Z1370 28),Z4660,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨Z2218,Z5448,Z2218,Z2218⟩,⟨Z2828,(R Z5763 u103 103),Z2828,Z2828⟩⟩,⟨⟨Z671,(R Z4262 u84 84),Z7091,Z671⟩,⟨(R u29 Z1568 29),Z5106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2322 109),Z5538,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2993,(R Z5837 u103 103),Z2993,Z2993⟩⟩,⟨⟨(R u28 Z997 28),(R Z4439 u103 103),Z7524,(R u28 Z997 28)⟩,⟨Z1826,Z5181,Z1826,Z1826⟩,⟨(R u113 Z2517 113),Z5621,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6148,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z6704,(R u65 Z127 65)⟩,⟨Z1210,Z4576,Z1210,Z1210⟩,⟨(R u40 Z2051 40),(R Z5384 u84 84),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2734,Z5713,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z6885,(R u1 Z408 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z4699,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨Z2243,(R Z5473 u103 103),Z2243,Z2243⟩,⟨Z2853,Z5784,Z2853,Z2853⟩⟩,⟨⟨(R u80 (R u79 Z806 79) 80),(R Z4295 u84 84),(R (R Z7187 u64 64) u128 128),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5126,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),(R Z5560 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3026,Z5857,Z3026,Z3026⟩⟩,⟨⟨(R u93 Z1070 93),Z4460,(R (R Z7563 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨Z1852,(R Z5318 u84 84),Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z5638,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),Z6288,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,Z6480,(R u65 Z24 65)⟩,⟨Z1128,Z4504,(R (R Z7686 u64 64) u128 128),Z1128⟩,⟨(R u40 Z1925 40),(R Z5340 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2591 49),Z5660,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3724,Z6754,(R u65 Z221 65)⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨Z2162,(R Z5407 u84 84),Z2162,Z2162⟩,⟨Z2774,Z5734,Z2774,Z2774⟩⟩,⟨⟨(R Z506 u76 76),Z4147,Z6956,(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5074 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2271,Z5496,Z2271,Z2271⟩,⟨(R u113 Z2934 113),Z5806,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z929,Z4343,Z7334,Z929⟩,⟨Z1756,(R Z5149 u103 103),Z1756,Z1756⟩,⟨(R u109 (R u79 Z2421 79) 109),Z5587,(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3050,Z5992,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z6568 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1171,Z4530,(R (R Z7790 u64 64) u128 128),Z1171⟩,⟨Z1975,(R Z5356 u84 84),Z1975,Z1975⟩,⟨Z2646,Z5676,Z2646,Z2646⟩⟩,⟨⟨Z282,Z3769,Z6806,Z282⟩,⟨Z1342,(R Z4639 u103 103),Z1342,Z1342⟩,⟨Z2187,Z5428,Z2187,Z2187⟩,⟨Z2797,Z5751,Z2797,Z2797⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4176,(R (R Z7052 u64 64) u128 128),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1505 29),Z5092,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2302 45),Z5525,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2976,(R Z5825 u103 103),Z2976,Z2976⟩⟩,⟨⟨(R Z983 u84 84),Z4412,Z7489,(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5167 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2505 49),Z5608,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u128 128),Z6064,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R (R Z6652 u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1195,Z4556,(R (R Z7852 u64 64) u128 128),Z1195⟩,⟨(R u40 (R u8 Z2039 8) 40),(R Z5372 u84 84),(R u40 (R u8 Z2039 8) 40),(R u40 (R u8 Z2039 8) 40)⟩,⟨(R Z2677 u84 84),Z5698,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u79 Z343 79),Z3850,Z6849,(R u79 Z343 79)⟩,⟨Z1402,Z4668,Z1402,Z1402⟩,⟨Z2224,Z5455,Z2224,Z2224⟩,⟨(R Z2836 u103 103),(R Z5767 u103 103),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4270 u84 84),(R (R Z7106 u64 64) u128 128),(R Z695 u16 16)⟩,⟨(R u93 Z1583 93),Z5110,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2329,(R Z5543 u103 103),Z2329,Z2329⟩,⟨Z2997,Z5841,Z2997,Z2997⟩⟩,⟨⟨Z1001,Z4444,Z7532,Z1001⟩,⟨(R u40 Z1830 40),Z5185,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2521 113),(R Z5625 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3181 u64 64),Z6172,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z139,Z3651,Z6714,Z139⟩,⟨(R u8 Z1215 8),Z4584,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u45 Z2095 45),(R Z5388 u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2747,(R Z5717 u103 103),Z2747,Z2747⟩⟩,⟨⟨(R u65 Z446 65),Z3881,Z6903,(R u65 Z446 65)⟩,⟨(R u28 Z1420 28),Z4704,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨Z2247,Z5478,Z2247,Z2247⟩,⟨Z2870,(R Z5790 u103 103),Z2870,Z2870⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4302 u84 84),(R (R Z7214 u64 64) u128 128),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5131,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2361 109),(R Z5564 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3031,Z5861,Z3031,Z3031⟩⟩,⟨⟨(R u93 Z1083 93),Z4467,(R (R Z7596 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1859,(R Z5323 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2553 113),Z5642,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3259 u128 128),(R (R Z6400 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z6492 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1137,Z4514,Z7748,Z1137⟩,⟨Z1943,(R (R Z5344 u84 84) u103 103),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z5664 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3738,(R (R Z6763 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),(R Z4623 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z5411 u84 84),Z2174,Z2174⟩,⟨Z2778,Z5738,Z2778,Z2778⟩⟩,⟨⟨(R Z511 u76 76),Z4156,Z6992,(R Z511 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5078 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2279,Z5500,Z2279,Z2279⟩,⟨Z2952,Z5812,Z2952,Z2952⟩⟩,⟨⟨(R Z933 u84 84),Z4351,Z7356,(R Z933 u84 84)⟩,⟨Z1762,Z5155,Z1762,Z1762⟩,⟨(R u80 Z2468 80),Z5593,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3055,Z6004,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,Z6584,(R u65 Z63 65)⟩,⟨Z1177,Z4536,(R (R Z7826 u64 64) u128 128),Z1177⟩,⟨(R u40 Z1983 40),(R Z5360 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2651,(R Z5680 u103 103),Z2651,Z2651⟩⟩,⟨⟨Z292,Z3794,Z6814,Z292⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z4646 u103 103),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2198,Z5433,Z2198,Z2198⟩,⟨Z2805,Z5755,Z2805,Z2805⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4184,Z7066,(R u28 (R u12 Z575 12) 28)⟩,⟨(R u29 Z1509 29),Z5096,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2312 45),Z5530,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2984,(R Z5829 u103 103),Z2984,Z2984⟩⟩,⟨⟨Z988,Z4426,Z7495,Z988⟩,⟨Z1818,(R Z5171 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2509 113),Z5612,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6084,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,Z6668,(R u1 Z103 1)⟩,⟨Z1199,Z4562,Z1199,Z1199⟩,⟨(R u40 (R u8 Z2043 8) 40),(R Z5376 u84 84),(R u40 (R u8 Z2043 8) 40),(R u40 (R u8 Z2043 8) 40)⟩,⟨(R u49 Z2682 49),Z5703,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z3857,Z6863,(R u40 (R u8 Z357 8) 40)⟩,⟨(R Z1407 u92 92),Z4677,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2235,Z5459,Z2235,Z2235⟩,⟨Z2840,Z5775,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z712 80),(R Z4277 u84 84),Z7138,(R u80 Z712 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5116,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2333 45),(R Z5551 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3005,Z5845,Z3005,Z3005⟩⟩,⟨⟨Z1005,Z4450,(R (R Z7538 u64 64) u128 128),Z1005⟩,⟨Z1834,Z5190,Z1834,Z1834⟩,⟨(R u49 Z2525 49),(R Z5629 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6200,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3684,Z6724,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1219,(R Z4592 u103 103),Z1219,Z1219⟩,⟨(R u109 Z2121 109),(R (R Z5393 u84 84) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2754,Z5721,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z460 12),Z3885,(R (R Z6916 u64 64) u128 128),(R u12 Z460 12)⟩,⟨(R u28 Z1424 28),Z4711,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u12 Z2251 12),(R Z5482 u103 103),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2888 u128 128),(R Z5794 u103 103),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4308 u84 84),(R (R Z7256 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5135,Z1723,Z1723⟩,⟨(R u109 Z2365 109),Z5571,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3035,Z5866,Z3035,Z3035⟩⟩,⟨⟨Z1105,Z4475,(R (R Z7617 u64 64) u128 128),Z1105⟩,⟨(R Z1866 u104 104),(R Z5327 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2557 113),Z5646,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,Z6424,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3331,Z6444,(R u1 Z11 1)⟩,⟨Z1118,Z4494,Z7658,Z1118⟩,⟨Z1871,(R Z5333 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2577 49),Z5651,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3708,Z6736,(R (R Z189 u72 72) u76 76)⟩,⟨Z1236,Z4603,Z1236,Z1236⟩,⟨Z2150,(R Z5398 u84 84),Z2150,Z2150⟩,⟨Z2764,(R Z5726 u103 103),Z2764,Z2764⟩⟩,⟨⟨Z491,Z4134,Z6946,Z491⟩,⟨(R u28 (R u12 Z1430 12) 28),Z4724,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u12 Z2257 12),(R Z5487 u103 103),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u49 Z2895 49),Z5799,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z883,Z4326,Z7310,Z883⟩,⟨Z1736,(R Z5140 u103 103),Z1736,Z1736⟩,⟨(R u45 Z2393 45),Z5576,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3043,Z5938,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3455,Z6544,(R u65 Z34 65)⟩,⟨(R Z1146 u94 94),Z4520,(R (R Z7762 u64 64) u128 128),(R Z1146 u94 94)⟩,⟨Z1967,(R Z5349 u84 84),Z1967,Z1967⟩,⟨(R u113 Z2616 113),Z5669,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3759,Z6794,(R u8 Z258 8)⟩,⟨(R u28 Z1309 28),(R Z4630 u103 103),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2180,(R Z5416 u84 84),Z2180,Z2180⟩,⟨Z2783,Z5743,Z2783,Z2783⟩⟩,⟨⟨Z554,Z4164,Z7016,Z554⟩,⟨(R u93 Z1495 93),(R Z5084 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2291 u76 76),Z5512,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2965,(R Z5817 u103 103),Z2965,Z2965⟩⟩,⟨⟨Z959,Z4367,(R (R Z7382 u64 64) u128 128),Z959⟩,⟨Z1788,Z5160,Z1788,Z1788⟩,⟨(R u49 Z2492 49),(R Z5600 u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3066,Z6024,Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3533,Z6632,(R u65 Z68 65)⟩,⟨Z1183,Z4543,(R (R Z7839 u64 64) u128 128),Z1183⟩,⟨Z2003,(R (R Z5365 u84 84) u103 103),Z2003,Z2003⟩,⟨Z2660,(R Z5685 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R Z297 u72 72),Z3823,Z6824,(R Z297 u72 72)⟩,⟨(R u28 Z1362 28),Z4655,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2212,Z5445,Z2212,Z2212⟩,⟨Z2818,Z5760,Z2818,Z2818⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4256 u84 84),Z7086,(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1557 29),Z5103,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2318 109),Z5535,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2990,(R Z5834 u103 103),Z2990,Z2990⟩⟩,⟨⟨(R u28 Z994 28),Z4432,Z7507,(R u28 Z994 28)⟩,⟨(R u40 Z1823 40),Z5177,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2514 113),Z5618,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6120,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z6692,(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),Z4572,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u40 (R u8 Z2048 8) 40),(R Z5381 u84 84),(R u40 (R u8 Z2048 8) 40),(R u40 (R u8 Z2048 8) 40)⟩,⟨(R u113 Z2720 113),Z5710,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z3874,(R (R Z6880 u64 64) u128 128),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1412,Z4691,Z1412,Z1412⟩,⟨Z2240,(R Z5465 u103 103),Z2240,Z2240⟩,⟨Z2847,Z5780,Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4288 u84 84),(R (R Z7162 u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u80 Z1640 80),Z5122,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2338 45),Z5557,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3016,Z5852,Z3016,Z3016⟩⟩,⟨⟨Z1042,Z4456,(R (R Z7556 u64 64) u128 128),Z1042⟩,⟨Z1846,(R Z5315 u84 84),Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z5635,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3232 u64 64),Z6253,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,Z6468,(R u65 Z21 65)⟩,⟨Z1124,Z4500,(R (R Z7677 u64 64) u128 128),Z1124⟩,⟨(R u109 Z1917 109),(R Z5337 u84 84),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),(R Z5655 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3718,(R (R Z6747 u64 64) u128 128),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R Z1251 u72 72),Z4611,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2157,(R Z5403 u84 84),Z2157,Z2157⟩,⟨Z2771,(R Z5730 u103 103),Z2771,Z2771⟩⟩,⟨⟨Z503,Z4140,Z6952,Z503⟩,⟨(R u29 Z1468 29),Z4730,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2262 12),Z5493,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u113 Z2927 113),Z5803,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z908,Z4333,Z7315,Z908⟩,⟨Z1751,Z5144,Z1751,Z1751⟩,⟨(R u109 Z2411 109),Z5580,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3047,Z5980,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z6564,(R u1 Z40 1)⟩,⟨Z1158,(R Z4524 u103 103),(R (R Z7781 u64 64) u128 128),Z1158⟩,⟨(R Z1972 u104 104),(R Z5353 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2640,Z5673,Z2640,Z2640⟩⟩,⟨⟨Z267,Z3764,Z6802,Z267⟩,⟨(R u28 Z1322 28),(R Z4635 u103 103),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2184,Z5425,Z2184,Z2184⟩,⟨Z2787,Z5747,Z2787,Z2787⟩⟩,⟨⟨Z558,Z4172,Z7037,Z558⟩,⟨(R u29 Z1502 29),Z5088,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2297 45),Z5522,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2972,(R Z5821 u103 103),Z2972,Z2972⟩⟩,⟨⟨Z980,Z4404,(R (R Z7394 u64 64) u128 128),Z980⟩,⟨Z1800,Z5164,Z1800,Z1800⟩,⟨(R u49 Z2499 49),Z5605,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3081,Z6040,Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z6648,Z88⟩,⟨Z1191,Z4550,(R (R Z7847 u64 64) u128 128),Z1191⟩,⟨(R u40 Z2035 40),(R Z5369 u84 84),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2668,Z5695,Z2668,Z2668⟩⟩,⟨⟨(R u8 Z306 8),Z3845,Z6841,(R u8 Z306 8)⟩,⟨Z1380,Z4663,Z1380,Z1380⟩,⟨Z2219,Z5449,Z2219,Z2219⟩,⟨Z2831,(R Z5764 u103 103),Z2831,Z2831⟩⟩,⟨⟨(R Z692 u16 16),(R Z4264 u84 84),(R (R Z7094 u64 64) u128 128),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5107 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),Z5539,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2994,Z5838,Z2994,Z2994⟩⟩,⟨⟨(R u28 Z998 28),(R Z4440 u103 103),Z7525,(R u28 Z998 28)⟩,⟨Z1827,Z5182,Z1827,Z1827⟩,⟨(R u113 Z2518 113),Z5622,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,Z6152,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R (R Z6708 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u8 Z1211 8),Z4579,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2083,(R Z5385 u84 84),Z2083,Z2083⟩,⟨Z2736,Z5714,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3878,Z6887,(R u65 Z434 65)⟩,⟨(R u28 Z1417 28),Z4700,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2244,Z5475,Z2244,Z2244⟩,⟨(R u40 Z2856 40),Z5786,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R u80 (R u79 Z807 79) 80),(R Z4296 u84 84),Z7202,(R u80 (R u79 Z807 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5128,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2358 109),(R Z5561 u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3028,Z5858,Z3028,Z3028⟩⟩,⟨⟨(R u93 Z1076 93),Z4462,(R (R Z7565 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨Z1853,(R Z5320 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z5639,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3237,(R (R Z6292 u64 64) u128 128),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3393,Z6484,(R u65 Z25 65)⟩,⟨Z1131,Z4506,Z7734,Z1131⟩,⟨(R u40 Z1936 40),(R Z5341 u84 84),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2602 113),Z5661,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,Z6755,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),Z4618,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z5408 u84 84),Z2165,Z2165⟩,⟨Z2775,Z5735,Z2775,Z2775⟩⟩,⟨⟨(R Z507 u76 76),Z4151,(R (R Z6958 u64 64) u128 128),(R Z507 u76 76)⟩,⟨(R u29 Z1474 29),(R Z5075 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,Z5497,Z2273,Z2273⟩,⟨(R u113 Z2939 113),Z5807,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z930 u84 84),Z4345,Z7336,(R Z930 u84 84)⟩,⟨Z1759,Z5150,Z1759,Z1759⟩,⟨(R u109 (R u79 Z2424 79) 109),Z5588,(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3051,Z5993,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z6573,(R u1 Z44 1)⟩,⟨Z1172,Z4531,(R (R Z7796 u64 64) u128 128),Z1172⟩,⟨(R Z1976 u104 104),(R Z5357 u84 84),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2648,Z5677,Z2648,Z2648⟩⟩,⟨⟨Z283,Z3771,Z6809,Z283⟩,⟨Z1343,(R Z4640 u103 103),Z1343,Z1343⟩,⟨Z2188,Z5429,Z2188,Z2188⟩,⟨Z2801,Z5752,Z2801,Z2801⟩⟩,⟨⟨(R u12 Z569 12),Z4179,Z7054,(R u12 Z569 12)⟩,⟨(R u29 Z1506 29),Z5093,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),Z5526,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2979,(R Z5826 u103 103),Z2979,Z2979⟩⟩,⟨⟨(R Z984 u84 84),Z4414,Z7491,(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5168 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2506 113),(R Z5609 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6068,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z6656,(R u1 Z100 1)⟩,⟨Z1196,(R Z4558 u103 103),Z1196,Z1196⟩,⟨(R u40 (R u8 Z2040 8) 40),(R Z5373 u84 84),(R u40 (R u8 Z2040 8) 40),(R u40 (R u8 Z2040 8) 40)⟩,⟨(R Z2678 u84 84),Z5699,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3852,Z6850,(R (R Z349 u72 72) u103 103)⟩,⟨Z1403,Z4671,Z1403,Z1403⟩,⟨Z2225,(R Z5456 u103 103),Z2225,Z2225⟩,⟨(R Z2837 u103 103),Z5770,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z696,(R Z4272 u84 84),Z7112,Z696⟩,⟨(R u93 Z1590 93),Z5112,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),Z5545,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2998,Z5842,Z2998,Z2998⟩⟩,⟨⟨Z1002,Z4446,Z7533,Z1002⟩,⟨(R u40 Z1831 40),Z5186,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2522,(R Z5626 u103 103),Z2522,Z2522⟩,⟨(R Z3182 u64 64),Z6184,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z6715,Z141⟩,⟨Z1216,Z4587,Z1216,Z1216⟩,⟨(R u109 Z2110 109),(R Z5389 u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2748,Z5718,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z447 65),Z3882,Z6905,(R u65 Z447 65)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z4706,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨Z2248,Z5479,Z2248,Z2248⟩,⟨Z2873,(R Z5791 u103 103),Z2873,Z2873⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4303 u84 84),(R (R Z7226 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5132,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2362 109),(R Z5565 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3032,Z5862,Z3032,Z3032⟩⟩,⟨⟨Z1091,Z4468,Z7602,Z1091⟩,⟨Z1860,(R Z5324 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2554 113),Z5643,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3260 u128 128),Z6404,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3439,Z6533,(R u65 Z29 65)⟩,⟨Z1140,Z4515,Z7749,Z1140⟩,⟨Z1949,(R Z5345 u84 84),Z1949,Z1949⟩,⟨(R u113 Z2612 113),Z5665,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3739,Z6769,(R u65 Z239 65)⟩,⟨(R u93 Z1292 93),(R Z4624 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R Z5412 u84 84),Z2175,Z2175⟩,⟨Z2779,Z5739,Z2779,Z2779⟩⟩,⟨⟨Z512,(R Z4159 u103 103),Z6994,Z512⟩,⟨(R u93 Z1489 93),(R Z5079 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2280,Z5501,Z2280,Z2280⟩,⟨Z2958,Z5813,Z2958,Z2958⟩⟩,⟨⟨Z934,Z4352,(R (R Z7361 u64 64) u128 128),Z934⟩,⟨Z1763,Z5156,Z1763,Z1763⟩,⟨(R u80 Z2474 80),Z5595,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u28 Z3056 28),Z6008,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,Z6588,(R u65 Z64 65)⟩,⟨Z1178,Z4538,(R (R Z7829 u64 64) u128 128),Z1178⟩,⟨(R u40 Z1984 40),(R Z5361 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2652,(R Z5681 u103 103),Z2652,Z2652⟩⟩,⟨⟨Z293,Z3810,Z6815,Z293⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z4647 u103 103),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2199,Z5434,Z2199,Z2199⟩,⟨Z2807,Z5756,Z2807,Z2807⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4187,(R (R Z7067 u64 64) u128 128),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u29 Z1510 29),Z5097,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2313 109),Z5531,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2985,(R Z5830 u103 103),Z2985,Z2985⟩⟩,⟨⟨Z990,Z4427,Z7496,Z990⟩,⟨(R u40 Z1819 40),Z5172,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2510 113),Z5614,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6088,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R (R Z6672 u64 64) u128 128),(R u1 Z104 1)⟩,⟨Z1200,Z4563,Z1200,Z1200⟩,⟨(R u40 Z2044 40),(R Z5377 u84 84),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u113 Z2708 113),Z5705,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),Z3861,(R (R Z6868 u64 64) u128 128),(R u40 (R u8 Z360 8) 40)⟩,⟨(R Z1408 u92 92),Z4679,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2236,Z5460,Z2236,Z2236⟩,⟨Z2841,Z5776,Z2841,Z2841⟩⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z4278 u84 84),Z7143,(R (R Z722 u77 77) u94 94)⟩,⟨(R u93 Z1594 93),Z5117,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2334 45),Z5552,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3006,Z5846,Z3006,Z3006⟩⟩,⟨⟨(R u28 Z1006 28),Z4451,Z7546,(R u28 Z1006 28)⟩,⟨(R u40 Z1835 40),Z5191,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2526 49),(R Z5630 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3207 u94 94) u128 128),Z6216,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3689,Z6725,(R u12 (R u8 Z159 8) 12)⟩,⟨(R u8 Z1220 8),Z4594,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u109 Z2122 109),(R (R Z5394 u84 84) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2755,Z5722,Z2755,Z2755⟩⟩,⟨⟨(R u12 Z471 12),Z3886,Z6918,(R u12 Z471 12)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z4714,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u12 Z2252 12),(R Z5483 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2889 u104 104),(R Z5795 u103 103),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4311 u84 84),Z7259,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1730,Z5136,Z1730,Z1730⟩,⟨Z2382,Z5572,Z2382,Z2382⟩,⟨Z3037,Z5867,Z3037,Z3037⟩⟩,⟨⟨Z1111,Z4479,(R (R Z7622 u64 64) u128 128),Z1111⟩,⟨(R Z1867 u104 104),(R Z5328 u84 84),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2558 113),Z5647,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z6428,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3333,(R (R Z6448 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1119,Z4495,(R (R Z7659 u64 64) u128 128),Z1119⟩,⟨(R u45 Z1873 45),(R Z5334 u84 84),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2578 49),Z5652,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3710,Z6741,(R (R Z190 u72 72) u84 84)⟩,⟨Z1242,Z4604,Z1242,Z1242⟩,⟨Z2151,(R Z5399 u84 84),Z2151,Z2151⟩,⟨Z2768,(R Z5727 u103 103),Z2768,Z2768⟩⟩,⟨⟨Z492,Z4136,Z6947,Z492⟩,⟨(R u28 Z1431 28),Z4726,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u12 Z2258 12),Z5488,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u49 Z2902 49),Z5800,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z894,Z4327,Z7311,Z894⟩,⟨Z1737,Z5141,Z1737,Z1737⟩,⟨(R u45 Z2394 45),Z5577,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3044,Z5942,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3456,Z6548,Z35⟩,⟨(R Z1147 u94 94),(R Z4521 u103 103),(R (R Z7765 u64 64) u128 128),(R Z1147 u94 94)⟩,⟨Z1968,(R Z5350 u84 84),Z1968,Z1968⟩,⟨(R u113 Z2617 113),Z5670,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3760,Z6797,(R u8 Z261 8)⟩,⟨Z1316,(R Z4631 u103 103),Z1316,Z1316⟩,⟨Z2181,Z5419,Z2181,Z2181⟩,⟨Z2784,Z5744,Z2784,Z2784⟩⟩,⟨⟨(R u79 Z555 79),Z4167,Z7017,(R u79 Z555 79)⟩,⟨(R u93 Z1497 93),(R Z5085 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2292 u76 76),(R Z5513 u103 103),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2968,(R Z5818 u103 103),Z2968,Z2968⟩⟩,⟨⟨Z960,Z4378,Z7386,Z960⟩,⟨Z1789,Z5161,Z1789,Z1789⟩,⟨(R u49 Z2493 49),Z5601,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u28 Z3067 28),(R (R Z6028 u64 64) u128 128),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z6636,(R u65 Z69 65)⟩,⟨Z1184,Z4544,(R (R Z7841 u64 64) u128 128),Z1184⟩,⟨(R u40 Z2032 40),(R Z5366 u84 84),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2662,(R Z5686 u103 103),Z2662,Z2662⟩⟩,⟨⟨(R Z299 u72 72),Z3830,Z6825,(R Z299 u72 72)⟩,⟨(R u28 Z1368 28),Z4656,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2215,(R Z5446 u103 103),Z2215,Z2215⟩,⟨Z2820,(R Z5761 u103 103),Z2820,Z2820⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4258 u84 84),Z7088,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5104,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2319 109),Z5536,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2991,(R Z5835 u103 103),Z2991,Z2991⟩⟩,⟨⟨Z995,Z4433,(R (R Z7511 u64 64) u128 128),Z995⟩,⟨(R u40 Z1824 40),Z5179,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2515 113),Z5619,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6132,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3639,Z6696,(R u65 Z125 65)⟩,⟨(R u8 Z1207 8),Z4574,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u40 (R u8 Z2049 8) 40),(R (R Z5382 u84 84) u103 103),(R u40 (R u8 Z2049 8) 40),(R u40 (R u8 Z2049 8) 40)⟩,⟨(R u113 Z2726 113),Z5711,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),Z3875,(R (R Z6882 u64 64) u128 128),(R u40 (R u8 Z372 8) 40)⟩,⟨(R u28 Z1414 28),Z4694,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2241,Z5467,Z2241,Z2241⟩,⟨(R u40 Z2850 40),Z5782,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z4293 u84 84),(R (R Z7169 u64 64) u128 128),(R u80 (R u79 Z759 79) 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5123,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u45 Z2339 45),Z5558,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3018,Z5853,Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1044 29),Z4458,Z7558,(R u29 Z1044 29)⟩,⟨Z1847,(R Z5316 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z5636,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3233 u64 64),Z6260,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3361,Z6472,(R u65 Z22 65)⟩,⟨Z1125,Z4502,(R (R Z7681 u64 64) u128 128),Z1125⟩,⟨(R Z1920 u103 103),(R Z5338 u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2589 49),Z5658,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,Z6750,(R u1 Z195 1)⟩,⟨(R (R Z1252 u72 72) u84 84),Z4612,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2158,(R Z5404 u84 84),Z2158,Z2158⟩,⟨Z2772,(R Z5731 u103 103),Z2772,Z2772⟩⟩,⟨⟨Z504,Z4143,Z6953,Z504⟩,⟨(R u29 Z1470 29),Z4731,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2269,Z5494,Z2269,Z2269⟩,⟨(R u113 Z2928 113),Z5804,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z926,(R Z4338 u103 103),(R (R Z7319 u64 64) u128 128),Z926⟩,⟨Z1753,Z5145,Z1753,Z1753⟩,⟨(R u109 (R u79 Z2412 79) 109),Z5584,(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3048,Z5984,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z6565 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1167,Z4526,Z7785,Z1167⟩,⟨(R Z1973 u104 104),(R Z5354 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2642,Z5674,Z2642,Z2642⟩⟩,⟨⟨Z272,Z3765,Z6803,Z272⟩,⟨Z1327,(R Z4636 u103 103),Z1327,Z1327⟩,⟨Z2185,Z5426,Z2185,Z2185⟩,⟨Z2795,Z5748,Z2795,Z2795⟩⟩,⟨⟨(R Z562 u76 76),Z4174,Z7039,(R Z562 u76 76)⟩,⟨(R u29 Z1503 29),Z5090,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z5523,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,(R Z5822 u103 103),Z2973,Z2973⟩⟩,⟨⟨Z981,Z4406,(R (R Z7396 u64 64) u128 128),Z981⟩,⟨Z1811,(R Z5165 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2500 49),Z5606,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3086,Z6052,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R (R Z6649 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1193,Z4551,(R (R Z7848 u64 64) u128 128),Z1193⟩,⟨(R u40 (R u8 Z2037 8) 40),(R Z5370 u84 84),(R u40 (R u8 Z2037 8) 40),(R u40 (R u8 Z2037 8) 40)⟩,⟨Z2671,Z5696,Z2671,Z2671⟩⟩,⟨⟨(R u8 Z310 8),Z3847,Z6842,(R u8 Z310 8)⟩,⟨Z1400,Z4664,Z1400,Z1400⟩,⟨Z2220,Z5452,Z2220,Z2220⟩,⟨(R Z2834 u103 103),(R Z5765 u103 103),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4266 u84 84),Z7095,(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),Z5108,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2325 109),Z5540,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2995,Z5839,Z2995,Z2995⟩⟩,⟨⟨Z999,Z4442,Z7526,Z999⟩,⟨Z1828,Z5183,Z1828,Z1828⟩,⟨(R u113 Z2519 113),Z5623,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3179 u64 64),Z6164,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,(R (R Z6712 u64 64) u128 128),(R u65 Z129 65)⟩,⟨(R u8 Z1213 8),Z4580,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u45 Z2084 45),(R Z5386 u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2742,Z5715,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3879,Z6894,(R u65 Z440 65)⟩,⟨(R u28 Z1418 28),Z4702,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2245,Z5476,Z2245,Z2245⟩,⟨(R u40 Z2859 40),Z5787,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4298 u84 84),Z7208,(R u80 (R u79 Z813 79) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5129,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2359 109),(R Z5562 u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3029,Z5859,Z3029,Z3029⟩⟩,⟨⟨(R u93 Z1077 93),Z4463,Z7572,(R u93 Z1077 93)⟩,⟨Z1854,(R Z5321 u84 84),Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z5640,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3255,Z6352,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z6488,(R u65 Z26 65)⟩,⟨Z1133,Z4507,Z7735,Z1133⟩,⟨(R u40 Z1937 40),(R Z5342 u84 84),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2603 113),Z5662,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3735,Z6757,(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z4619,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,(R Z5409 u84 84),Z2166,Z2166⟩,⟨Z2776,Z5736,Z2776,Z2776⟩⟩,⟨⟨(R Z508 u76 76),Z4152,Z6975,(R Z508 u76 76)⟩,⟨(R u29 Z1475 29),(R Z5076 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2274,Z5498,Z2274,Z2274⟩,⟨Z2942,Z5808,Z2942,Z2942⟩⟩,⟨⟨(R Z931 u84 84),Z4347,Z7341,(R Z931 u84 84)⟩,⟨Z1760,Z5151,Z1760,Z1760⟩,⟨Z2435,Z5589,Z2435,Z2435⟩,⟨Z3052,Z5996,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z6576,(R u1 Z45 1)⟩,⟨Z1173,Z4534,Z7821,Z1173⟩,⟨(R u40 Z1978 40),(R Z5358 u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2649,Z5678,Z2649,Z2649⟩⟩,⟨⟨Z290,Z3773,Z6811,Z290⟩,⟨Z1353,(R Z4643 u103 103),Z1353,Z1353⟩,⟨Z2189,Z5430,Z2189,Z2189⟩,⟨Z2802,(R Z5753 u103 103),Z2802,Z2802⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4180,Z7059,(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1507 29),(R Z5094 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2305 45),Z5527,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2982,(R Z5827 u103 103),Z2982,Z2982⟩⟩,⟨⟨(R Z985 u84 84),Z4418,Z7492,(R Z985 u84 84)⟩,⟨Z1815,(R Z5169 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2507 113),Z5610,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6076,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,Z6660,(R u1 Z101 1)⟩,⟨Z1197,(R Z4559 u103 103),Z1197,Z1197⟩,⟨(R u40 Z2041 40),(R (R Z5374 u84 84) u103 103),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2679 u84 84),Z5700,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u8 Z354 8),Z3853,Z6853,(R u8 Z354 8)⟩,⟨Z1404,Z4675,Z1404,Z1404⟩,⟨Z2230,Z5457,Z2230,Z2230⟩,⟨(R Z2838 u103 103),Z5771,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4274 u84 84),(R (R Z7117 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5113,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2331 45),Z5548,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2999,Z5843,Z2999,Z2999⟩⟩,⟨⟨(R u28 Z1003 28),Z4447,Z7535,(R u28 Z1003 28)⟩,⟨Z1832,Z5188,Z1832,Z1832⟩,⟨(R u49 Z2523 49),(R Z5627 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,Z6188,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3679,Z6717,(R u12 (R u8 Z146 8) 12)⟩,⟨(R u8 Z1217 8),(R Z4590 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2115 109),(R (R Z5391 u84 84) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2749,Z5719,Z2749,Z2749⟩⟩,⟨⟨(R Z455 u77 77),Z3883,Z6911,(R Z455 u77 77)⟩,⟨(R u28 Z1422 28),Z4707,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u12 Z2249 12),Z5480,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2879,(R Z5792 u103 103),Z2879,Z2879⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4304 u84 84),(R (R Z7237 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5133,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2363 109),Z5566,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,Z5863,Z3033,Z3033⟩⟩,⟨⟨Z1095,Z4470,(R (R Z7604 u64 64) u128 128),Z1095⟩,⟨Z1864,(R Z5325 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z5644,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),Z6412,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3451,Z6536,(R u65 Z30 65)⟩,⟨(R Z1142 u94 94),Z4517,Z7751,(R Z1142 u94 94)⟩,⟨Z1956,(R Z5346 u84 84),Z1956,Z1956⟩,⟨(R u113 Z2613 113),Z5666,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3741,Z6773,(R Z244 u77 77)⟩,⟨(R u93 Z1293 93),(R Z4625 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,(R Z5413 u84 84),Z2176,Z2176⟩,⟨Z2780,Z5740,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z522 12),(R Z4160 u103 103),(R (R Z7000 u64 64) u128 128),(R u12 Z522 12)⟩,⟨(R u93 Z1490 93),(R (R Z5080 u84 84) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2282,Z5502,Z2282,Z2282⟩,⟨Z2959,Z5814,Z2959,Z2959⟩⟩,⟨⟨Z936,Z4356,Z7364,Z936⟩,⟨Z1765,(R Z5157 u103 103),Z1765,Z1765⟩,⟨(R (R Z2482 u104 104) u128 128),Z5596,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3060,Z6012,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,Z6596,(R u65 Z65 65)⟩,⟨Z1179,Z4539,(R (R Z7831 u64 64) u128 128),Z1179⟩,⟨(R u40 Z1987 40),(R Z5362 u84 84),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2653,(R Z5682 u103 103),Z2653,Z2653⟩⟩,⟨⟨(R Z294 u72 72),Z3811,(R (R Z6817 u64 64) u128 128),(R Z294 u72 72)⟩,⟨(R Z1358 u94 94),(R Z4648 u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2209,(R Z5435 u103 103),Z2209,Z2209⟩,⟨Z2810,Z5757,Z2810,Z2810⟩⟩,⟨⟨(R u12 Z580 12),Z4188,Z7082,(R u12 Z580 12)⟩,⟨Z1553,Z5099,Z1553,Z1553⟩,⟨(R u109 Z2314 109),Z5532,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2986,(R Z5831 u103 103),Z2986,Z2986⟩⟩,⟨⟨(R u28 Z991 28),Z4428,(R (R Z7500 u64 64) u128 128),(R u28 Z991 28)⟩,⟨Z1820,Z5173,Z1820,Z1820⟩,⟨(R u113 Z2511 113),Z5615,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3105,Z6092,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,Z6676,(R u65 Z115 65)⟩,⟨Z1201,Z4564,Z1201,Z1201⟩,⟨(R u40 (R u8 Z2045 8) 40),(R Z5378 u84 84),(R u40 (R u8 Z2045 8) 40),(R u40 (R u8 Z2045 8) 40)⟩,⟨(R u113 Z2713 113),Z5707,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z3866,Z6870,(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1409 u92 92),Z4683,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2237,Z5461,Z2237,Z2237⟩,⟨(R u40 Z2843 40),Z5777,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4280 u84 84),(R (R Z7144 u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5118,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2335 45),Z5553,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3009,Z5847,Z3009,Z3009⟩⟩,⟨⟨(R u28 Z1007 28),Z4452,Z7547,(R u28 Z1007 28)⟩,⟨(R u40 Z1836 40),Z5192,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2527 49),(R Z5631 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R (R Z3208 u94 94) u128 128),Z6228,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3690,(R (R Z6730 u64 64) u128 128),(R u8 Z160 8)⟩,⟨(R u8 Z1221 8),Z4595,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2133,(R (R Z5395 u84 84) u103 103),Z2133,Z2133⟩,⟨Z2757,Z5723,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z472 12),(R Z4126 u84 84),Z6920,(R u12 Z472 12)⟩,⟨(R u28 Z1426 28),Z4716,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2253,(R Z5484 u103 103),Z2253,Z2253⟩,⟨(R (R Z2890 u104 104) u128 128),Z5796,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4312 u84 84),Z7275,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1733,Z5137,Z1733,Z1733⟩,⟨(R u45 Z2383 45),Z5573,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3038,Z5868,Z3038,Z3038⟩⟩,⟨⟨Z1114,(R Z4484 u103 103),(R (R Z7626 u64 64) u128 128),Z1114⟩,⟨Z1868,(R Z5329 u84 84),Z1868,Z1868⟩,⟨Z2574,Z5648,Z2574,Z2574⟩,⟨Z3319,Z6432,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38333 ok38333)
