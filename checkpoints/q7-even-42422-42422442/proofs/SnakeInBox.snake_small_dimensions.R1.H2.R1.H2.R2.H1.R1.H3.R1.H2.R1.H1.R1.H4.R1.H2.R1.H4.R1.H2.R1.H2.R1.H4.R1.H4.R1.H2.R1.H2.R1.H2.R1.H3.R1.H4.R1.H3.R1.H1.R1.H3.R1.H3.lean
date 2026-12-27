import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s38569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 1153018272636338212) (lf 57349)) (node (lf 1556622) (lf 963875879145439267) (lf 1556622) (lf 1556622)) (node (lf 11806208975238779568176) (lf 7822320306140008218676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556818520) (lf 972852292208754696) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13745036271623) (lf 3342691) (lf 140750642249784) (lf 13745036271623)) (node (lf 24741897609229) (lf 7822194185559232315408) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 1130485979371716622) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257863) (lf 9529917454) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 1008913528579162128) (lf 1099008067020685416) (lf 11745222791)) (node (lf 106114751783085) (lf 7822230218754297856024) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223377) (lf 1130494776941264932) (lf 6510223377) (lf 6510223377)) (node (lf 16443662517) (lf 1062977065341222932) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957885309074) (lf 954857684640227372) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 31339772813337) (lf 7084333445201925619756) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804116164759) (lf 140754334302278) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304358772929) (lf 11811618864) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204363) (lf 3506497) (lf 7305793449980110340134) (lf 1204363)) (node (lf 12148056197) (lf 963880277192015939) (lf 12148056197) (lf 12148056197)) (node (lf 614467) (lf 8265096208204882935862) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 8560226073697495678984) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370117) (lf 3211639) (lf 1062958376864497732) (lf 110511187370117)) (node (lf 130304007577741) (lf 7896017190651223769104) (lf 130304007577741) (lf 130304007577741)) (node (lf 128107132035269) (lf 1130493676355878932) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1153029266276384782) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750792) (lf 900809545872900120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308953267) (lf 9371954879332323426328) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130522264866586662) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 6494001593950499291158) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782161559) (lf 954870335063883822) (lf 118209782161559) (lf 118209782161559)) (node (lf 11584834534455200006170) (lf 7379562415175108132908) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 48933972287513) (lf 1130534363923857512) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178761) (lf 1933368) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3440973) (lf 1107982273275691056) (lf 4630814725)) (node (lf 15503646887) (lf 1144031964036055126) (lf 15503646887) (lf 15503646887)) (node (lf 1026930679425286276) (lf 8265105225299742343240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 3408255) (lf 140753327652932) (lf 15944059559941)) (node (lf 61026049777679) (lf 9371846788543219826704) (lf 61026049777679) (lf 61026049777679)) (node (lf 614411) (lf 137998776074262) (lf 614411) (lf 614411)) (node (lf 8523735087) (lf 91269397528596) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 783712101566103580) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 8264925057125391384604) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1130537658700693552) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248985305) (lf 1153030366324899862) (lf 17248985305) (lf 17248985305))) (node (node (lf 48932092846101) (lf 900827139937992756) (lf 48932092846101) (lf 48932092846101)) (node (lf 532541) (lf 7896017207143898185774) (lf 532541) (lf 532541)) (node (lf 15101272277) (lf 7231790284410349322248) (lf 15101272277) (lf 15101272277)) (node (lf 3408153) (lf 127556637229126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8560262124484747264048) (lf 2617368583)) (node (lf 127554490237064) (lf 9371630615761105649680) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166964805) (lf 1130522262853320712) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547813) (lf 129751767777292) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907479523466) (lf 810737552788455440) (lf 9002983999846767853648) (lf 774704907479523466)) (node (lf 8781442908838841073806) (lf 6641602569237720039448) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040730823) (lf 16845930564) (lf 16040730823) (lf 16040730823)) (node (lf 7986913395) (lf 1062946279015186452) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 1008895937198424092) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633159703) (lf 7822284264148849655836) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130531062973005892) (lf 48934106488855) (lf 48934106488855)) (node (lf 25502318652) (lf 118758262374436) (lf 25502318652) (lf 25502318652))) (node (node (lf 221203) (lf 900827140072210486) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 108860778528776) (lf 1810635) (lf 1810635)) (node (lf 3260711) (lf 135254426697816) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 1153030367264423972) (lf 155659)) (node (lf 1351843) (lf 1008911876090232867) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 8265105214304626065460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345474265) (lf 7305793433487435923464) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9739988966106397196292) (lf 3309929) (lf 1044949469739221048) (lf 9739988966106397196292)) (node (lf 11068316686594672508940) (lf 6641611572038928285712) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 99135754491495030974873608) (lf 1130500273023090702) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911015) (lf 127552879132686) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 734172511369134104) (lf 140753462198382) (lf 9346855575561)) (node (lf 106114751783057) (lf 8264961083723387158552) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436416017) (lf 1130512369127571492) (lf 5436416017) (lf 5436416017)) (node (lf 1103514964915290292) (lf 90170020102166) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 9371729710346070769708) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1108004270019068054) (lf 1130534362313244752) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3219847) (lf 118759067680816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3195205) (lf 7969930279830390702118) (lf 1597587)) (node (lf 125906229502117) (lf 1144024267454660680) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 7822320312737077985344) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1062968268442763272) (lf 1876163) (lf 1876163))) (node (node (lf 13490069641) (lf 3449251) (lf 8560226106682844512324) (lf 13490069641)) (node (lf 8707709976289488486564) (lf 7379517363785671557136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595131529) (lf 1130511268542185492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9002947934765865107470) (lf 16040943787) (lf 16040943787))) (node (node (lf 97316511015049) (lf 954846689523949592) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 7084324429206577840156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7305703369191469744150) (lf 16577650871) (lf 16577650871))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 14429642887) (lf 14429642887)) (node (lf 2056381) (lf 9371810775139363586092) (lf 2056381) (lf 2056381)) (node (lf 12691792317210304249880) (lf 17181802523) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 2097208) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 7969876242132420296752) (lf 13221568645)) (node (lf 11879637157) (lf 1144037459110920259) (lf 11879637157) (lf 11879637157)) (node (lf 12027736550504451858498) (lf 9371954912317672259668) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047258149) (lf 107761535320076) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020038157) (lf 3539327) (lf 1062963874556936262) (lf 3020038157)) (node (lf 91277957943850287122169870) (lf 9371909838938003128336) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436432453) (lf 1130531059885998102) (lf 5436432453) (lf 5436432453)) (node (lf 17114718439) (lf 108861583835156) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 819744752848519196) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675319574692) (lf 7379508363183486566428) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704738771093) (lf 138001997414456) (lf 134704738771093) (lf 134704738771093)) (node (lf 140753999134952) (lf 1153035863883120662) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 10330573028832560988180) (lf 963869282075697204) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 7379517380278345973806) (lf 4094009373) (lf 4094009373)) (node (lf 14564368537) (lf 1062930885046861832) (lf 14564368537) (lf 14564368537)) (node (lf 3440925) (lf 17181491270) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1062977067220271152) (lf 4765048839)) (node (lf 3154485291) (lf 6715317483540607893520) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 1130537656016338952) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 7969930265536739541004) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448974183116652550) (lf 864780748316999696) (lf 1071986467645800528) (lf 9961448974183116652550)) (node (lf 1450033) (lf 8264916047727113371672) (lf 1450033) (lf 1450033)) (node (lf 13624729743) (lf 16846028880) (lf 13624729743) (lf 13624729743)) (node (lf 16577880275) (lf 7674728321559367811092) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136283283) (lf 1144000075715338268) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 7822320292945868685340) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151174) (lf 1107993268392067099) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1720444884563509310) (lf 135250937036836) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1279055281468424204) (lf 963877534855512118) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8523341871) (lf 8265105211006091182126) (lf 8523341871) (lf 8523341871)) (node (lf 2056395) (lf 15838806024) (lf 2056395) (lf 2056395)) (node (lf 3391789) (lf 134155988795496) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 140753327390756) (lf 1138821)) (node (lf 1351717) (lf 1144019866924613667) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 7822284278442500816950) (lf 106115624304816) (lf 106115624304816)) (node (lf 123709823844560) (lf 1062957273326321672) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 9740205143287027277830) (lf 3408241) (lf 129757942186040) (lf 9740205143287027277830)) (node (lf 97318390292621) (lf 7822203192758487072784) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 1130522263255973902) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 17181032462) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 783715955561054232) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460881) (lf 7896071238244798824472) (lf 12953460881) (lf 12953460881)) (node (lf 15101206673) (lf 1130537657895387172) (lf 15101206673) (lf 15101206673)) (node (lf 69826975031351) (lf 114359276273686) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 1144008871808360492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 8264952087519248678956) (lf 499763) (lf 499763)) (node (lf 53332287348821) (lf 129756868313115) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 134152230699056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1153040263003439142) (lf 1409359877)) (node (lf 56628540203047) (lf 963886881576763476) (lf 56628540203047) (lf 56628540203047)) (node (lf 6778691653) (lf 7896161332227578953792) (lf 6778691653) (lf 6778691653)) (node (lf 1892547) (lf 1071986462813962248) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3391869) (lf 9076734940747651481668) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 9371765723749927010320) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8560262142083443769540) (lf 138004548190228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 9076770939857856561166) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114910844559501) (lf 1008889885857701912) (lf 114910844559501) (lf 114910844559501)) (node (lf 64325255864357) (lf 8264916049926136627228) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610133) (lf 1130511270421233712) (lf 64327403610133) (lf 64327403610133)) (node (lf 9372058511608756486326) (lf 1153018271696814102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466539) (lf 8265096202707324796972) (lf 1466539) (lf 1466539)) (node (lf 119311441764505) (lf 140754334629998) (lf 119311441764505) (lf 119311441764505)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 7969885249331675054128) (lf 11074183301)) (node (lf 15637815463) (lf 6420151563962208682000) (lf 15637815463) (lf 15637815463)) (node (lf 14430052551) (lf 9127026696) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 15838838796) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 878285499884830736) (lf 1153040265150922822) (lf 95118293049483)) (node (lf 97318524477583) (lf 6641530511643681980440) (lf 97318524477583) (lf 97318524477583)) (node (lf 182524299526212) (lf 140754333909014) (lf 182524299526212) (lf 182524299526212)) (node (lf 7449944145) (lf 15838904340) (lf 7449944145) (lf 7449944145))) (node (node (lf 29139004465171) (lf 878307490923020316) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675319459988) (lf 9371756723147742019612) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834406084) (lf 16846258232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753864818904) (lf 1153055655092715542) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 119307280490633) (lf 1144013272338382900) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953559213) (lf 9371765740242601426990) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 7674521149379438624776) (lf 14564270233) (lf 14564270233)) (node (lf 3178789) (lf 130855843250256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 1153055656837546032) (lf 13355786375)) (node (lf 11745468587) (lf 7895909104260166680592) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 16845471756) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1062968268711198732) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 1062977069904625752) (lf 9731956871)) (node (lf 35737416622097) (lf 7084333434206809341976) (lf 35737416622097) (lf 35737416622097)) (node (lf 114362766901390) (lf 1933339) (lf 114362766901390) (lf 114362766901390)) (node (lf 2007157) (lf 7969885233938512265236) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 810742495423397932) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968320663) (lf 7896161312436369653788) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1130522267014070342) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304358953151) (lf 107763280150566) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120956816359564) (lf 1144014369366499382) (lf 120956816359564) (lf 120956816359564)) (node (lf 17114341567) (lf 7379517383576880857140) (lf 17114341567) (lf 17114341567)) (node (lf 14832803997) (lf 1062939681140015112) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 16376496244) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 9076590809066900946982) (lf 1138823)) (node (lf 10773348927598900822020) (lf 954873083104755784) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441906352) (lf 7822320307239519846454) (lf 140750441906352) (lf 140750441906352)) (node (lf 843877) (lf 8560181037701221892104) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3195253) (lf 140753863868472) (lf 110511187370119)) (node (lf 97318390243469) (lf 6715425569931664982032) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906183) (lf 1130537656418992142) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 7969741115451901263886) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398541) (lf 819738699561877528) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282405043) (lf 8265042148516679974936) (lf 12282405043) (lf 12282405043)) (node (lf 7718232147) (lf 137999849816102) (lf 7718232147) (lf 7718232147)) (node (lf 17114783987) (lf 134150485868566) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893319) (lf 864786790463569966) (lf 10268893319) (lf 10268893319)) (node (lf 516139) (lf 7822239236948668891180) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 1108004263508508699) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 13288128568) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 882802288551723056) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1144030862041055299) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125907571875973) (lf 9371909865326282195008) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925283) (lf 1153055654153191432) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506557) (lf 1153040265016705092) (lf 11476787339)) (node (lf 61026184060967) (lf 8265006115321614434320) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 10066550806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1957999) (lf 82473304375316) (lf 1957999) (lf 1957999))) (node (node (lf 936845489248256136) (lf 1144021517937393688) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93091568025198314593337380) (lf 7084333436405832597532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486623764) (lf 1130531061630828592) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249001705) (lf 7674728322658879438870) (lf 17249001705) (lf 17249001705))) (node (node (lf 48929945346057) (lf 864790088998453300) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548349) (lf 9371954890327439704108) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 76974940848136) (lf 14564384969) (lf 14564384969)) (node (lf 3522835) (lf 135253084520516) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 7969930285327948841008) (lf 1006706695)) (node (lf 15637717129) (lf 7379382255796850196496) (lf 15637717129) (lf 15637717129)) (node (lf 14430036103) (lf 137997836550152) (lf 14430036103) (lf 14430036103)) (node (lf 16443613413) (lf 1062939681408450572) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 774708755769425936) (lf 1153055658313941062) (lf 95118293049477)) (node (lf 131403384971407) (lf 7822122132363240767512) (lf 131403384971407) (lf 131403384971407)) (node (lf 182524299477004) (lf 16845766704) (lf 182524299477004) (lf 182524299477004)) (node (lf 202317522337872) (lf 17181081620) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 29139004465157) (lf 954852741669879836) (lf 29139004465157) (lf 29139004465157)) (node (lf 65424767508519) (lf 7896026204447548293148) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002017000365523092) (lf 891820483057057819) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3113076) (lf 11006312484) (lf 3113076) (lf 3113076))) (node (node (lf 972861642219094152) (lf 864791188510081078) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12684992669) (lf 8265006131814288850990) (lf 12684992669) (lf 12684992669)) (node (lf 778267) (lf 90169080578056) (lf 778267) (lf 778267)) (node (lf 3326245) (lf 127557845188696) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 972885277557686328) (lf 11208417415)) (node (lf 15772016811) (lf 6641602564839673528336) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 1130522263121756172) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798631) (lf 1153003977508569102) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 963849490866397200) (lf 140753327816792) (lf 11745239183)) (node (lf 4362477613) (lf 8264925054926368129048) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 16509747227) (lf 1712209) (lf 1712209)) (node (lf 7852564533) (lf 1062963871201493012) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525670533) (lf 878307491996762156) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 9371909845535072895004) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441649815) (lf 1130537660177088582) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153061709118554302) (lf 15839051814) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 12819030159) (lf 900827140743299136) (lf 12819030159) (lf 12819030159)) (node (lf 1564847) (lf 7822284277342989189172) (lf 1564847) (lf 1564847)) (node (lf 8523604055) (lf 1062946278209880072) (lf 8523604055) (lf 8523604055)) (node (lf 3424565) (lf 17181818990) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 140748494667812) (lf 155653)) (node (lf 12751913102) (lf 963875884313002048) (lf 12751913102) (lf 12751913102)) (node (lf 11806208975238779568176) (lf 7896107282434980642868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556818512) (lf 1044909887320424456) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 40133315338247) (lf 3178857) (lf 1044943972181000248) (lf 40133315338247)) (node (lf 26941055082509) (lf 7895981161854204739600) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 16845488142) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 107761669537806) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171591) (lf 1144003925214478352) (lf 140753327947880) (lf 1171591)) (node (lf 97318524526737) (lf 8264952076524132401176) (lf 97318524526737) (lf 97318524526737)) (node (lf 663569) (lf 1130500274499485732) (lf 663569) (lf 663569)) (node (lf 16443547861) (lf 140753327259668) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 963864889196724268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 7822203208151649861676) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 1130522267685158992) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248821441) (lf 107763951239216) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1335435) (lf 3522881) (lf 7674728331454972461094) (lf 1335435)) (node (lf 15369412773) (lf 963880284506996808) (lf 15369412773) (lf 15369412773)) (node (lf 680003) (lf 9371900852629469298742) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 1062963870396186632) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3252619) (lf 9076689904751377694788) (lf 13490004101)) (node (lf 130304812884133) (lf 8264952072126085890064) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455598217) (lf 1130494775867523092) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 7969885230639977381902) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 900803493190197272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308920467) (lf 6420241642551826022428) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1130531060959739942) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 1153012774138593302) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 963865983540813870) (lf 12282159251) (lf 12282159251)) (node (lf 1564861) (lf 7822284272944942678060) (lf 1564861) (lf 1564861)) (node (lf 53332287234073) (lf 1130538761970434152) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 15972810808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 140749299974192) (lf 9463472261)) (node (lf 100617059360903) (lf 1144031961552699459) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 91268860657676) (lf 1876069) (lf 1876069))) (node (node (lf 24740152582149) (lf 3441023) (lf 1153055658179723332) (lf 24740152582149)) (node (lf 91276186993368266130636814) (lf 8265096187314162008080) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1925323) (lf 1130511268676403222) (lf 1925323) (lf 1925323)) (node (lf 17114718443) (lf 96766955749396) (lf 17114718443) (lf 17114718443))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 9371729701549977747484) (lf 134702859460757) (lf 134702859460757)) (node (lf 121510599237829) (lf 1130538758212337712) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443580633) (lf 7969930271034297679894) (lf 16443580633) (lf 16443580633))) (node (node (lf 48932092846089) (lf 954862087988478004) (lf 48932092846089) (lf 48932092846089)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493337) (lf 7305577260705321746440) (lf 123709622493337) (lf 123709622493337)) (node (lf 3424537) (lf 15839313990) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 1062968271127117872) (lf 4764852231)) (node (lf 127555161342088) (lf 6346382602065745772560) (lf 127555161342088) (lf 127555161342088)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 140746884055052) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907278172292) (lf 819744752043212816) (lf 9076770976141740277840) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 6715389545532692463640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027382927) (lf 13288128539) (lf 14027382927) (lf 14027382927)) (node (lf 16577896691) (lf 1153018271562596372) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 1008892084880957468) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 7896071240443822080028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 138004548583492) (lf 65426915254295) (lf 65426915254295)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 954863187500105782) (lf 1286173) (lf 1286173)) (node (lf 8523358271) (lf 7896161322331974303790) (lf 8523358271) (lf 8523358271)) (node (lf 2056413) (lf 114358336749576) (lf 2056413) (lf 2056413)) (node (lf 3309863) (lf 17181638744) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3277113) (lf 1062968270321811492) (lf 548883)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 9371909858729212428340) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 141302345474257) (lf 7674728314962298044424) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 79791760533807327459983364) (lf 3342697) (lf 129756331376696) (lf 79791760533807327459983364)) (node (lf 11068316684945203691532) (lf 6715398548333900709904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 137998239203342) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 15838855182) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175854093) (lf 702645109250031640) (lf 26939175854093) (lf 26939175854093)) (node (lf 12953460909) (lf 9371765728147973521432) (lf 12953460909) (lf 12953460909)) (node (lf 6510223377) (lf 1130522264732368932) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 10066788374) (lf 2023543) (lf 2023543))) (node (node (lf 47832447000599) (lf 1008900880973979692) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937331224) (lf 7084360466799689891884) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108004270018969750) (lf 1130537660848177232) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3260675) (lf 127555160834096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 1062963872409452582) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 1144024264971190339) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7896107289032050409536) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1153040260990173192) (lf 1876131) (lf 1876131))) (node (node (lf 13490135177) (lf 3187075) (lf 1062963874422718532) (lf 13490135177)) (node (lf 8707655931444491223180) (lf 7822239221555506102288) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668971721) (lf 1130512368053829652) (lf 128107668971721) (lf 128107668971721)) (node (lf 9224444023324234301610) (lf 9076734911060837531662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 7379472334386467536924) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1130538757541249062) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204310421687) (lf 7969786155846221561878) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429905047) (lf 1144009973803499566) (lf 14429905047) (lf 14429905047)) (node (lf 1564851) (lf 7822320301741961707564) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 17181925612) (lf 123709622509781) (lf 123709622509781)) (node (lf 3162383) (lf 108864805060676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 8560172052492199690288) (lf 10000375941)) (node (lf 11208532105) (lf 1144037463741677664) (lf 11208532105) (lf 11208532105)) (node (lf 12027664485213765386246) (lf 9371954913417183887446) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 108861046964236) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 123158389325859) (lf 1153035867104346182) (lf 3020136461)) (node (lf 91277957943850287122137102) (lf 9371954874934276915216) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5436432397) (lf 138004548206614) (lf 5436432397) (lf 5436432397)) (node (lf 140203773452463) (lf 114359142055956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 945853788350218387) (lf 819740898585133084) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1098981675319574676) (lf 7822230220953321111580) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206597) (lf 138002668585016) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753999134936) (lf 1153040261929697302) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 84122774184073) (lf 1008905283517022260) (lf 84122774184073) (lf 84122774184073)) (node (lf 499757) (lf 7822239238048180518958) (lf 499757) (lf 499757)) (node (lf 15101272265) (lf 1153002877594271752) (lf 15101272265) (lf 15101272265)) (node (lf 3473693) (lf 118761215164496) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 1071986465498316848) (lf 9597689991)) (node (lf 7181017131) (lf 7084252365015470014480) (lf 7181017131) (lf 7181017131)) (node (lf 44535120453641) (lf 1130538755527983112) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 8560226075896518934540) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 864770297789153296) (lf 1099008065410072656) (lf 9731956875)) (node (lf 35737416622125) (lf 9371720692151699734552) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681615) (lf 14496235547) (lf 16040681615) (lf 16040681615)) (node (lf 16577880243) (lf 7969876226739257507860) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657349) (lf 1144021518205829148) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 7896107269240841109532) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1130538759554515012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1720444884026638398) (lf 17181212708) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 103914386137229) (lf 1008906378532118582) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 9371909855430677545006) (lf 12953575607) (lf 12953575607)) (node (lf 137453719142602) (lf 134149546344456) (lf 137453719142602) (lf 137453719142602)) (node (lf 3457325) (lf 135255500439656) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1153056755543883812) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1144019869408149568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 140750441922748) (lf 7896071254737473241142) (lf 140750441922748) (lf 140750441922748)) (node (lf 140752589652184) (lf 1153029265873731592) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9740205143287027277828) (lf 3457393) (lf 140753058463800) (lf 9740205143287027277828)) (node (lf 130304007577771) (lf 7895990169053459496976) (lf 130304007577771) (lf 130304007577771)) (node (lf 119311039013063) (lf 1130531059349127182) (lf 119311039013063) (lf 119311039013063)) (node (lf 1621353597059760200) (lf 7969732108252646506510) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398543) (lf 810737553325326360) (lf 44533509398543) (lf 44533509398543)) (node (lf 864788446912544912) (lf 8265006119719660945432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085524113) (lf 1130538757407031332) (lf 123709085524113) (lf 123709085524113)) (node (lf 65427854778423) (lf 118757322850326) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10268893331) (lf 810743601377476654) (lf 10268893331) (lf 10268893331)) (node (lf 499755) (lf 9371756731943835041836) (lf 499755) (lf 499755)) (node (lf 48934106603593) (lf 138004548747352) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326211) (lf 135251742343216) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1062977066549182502) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1008922871206674499) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5704818693) (lf 8265096213702441074752) (lf 5704818693) (lf 5704818693)) (node (lf 1892515) (lf 1099008060578234376) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3416479) (lf 1153035866970128452) (lf 9597722763)) (node (lf 1433647) (lf 7379562399781945344016) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 1130534358286712852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906717868) (lf 1153040261392826382) (lf 15906717868) (lf 15906717868))) (node (node (lf 114910844559497) (lf 1008913529116033048) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864341) (lf 9371720694350722990108) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1130512369932877872) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 882787994900561942) (lf 17249001717) (lf 17249001717))) (node (node (lf 31337759301653) (lf 819754092724666420) (lf 31337759301653) (lf 31337759301653)) (node (lf 2056371) (lf 9371900847131911159852) (lf 2056371) (lf 2056371)) (node (lf 123709622509769) (lf 1130538762775740532) (lf 123709622509769) (lf 123709622509769)) (node (lf 3490065) (lf 15839297604) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 8560181059691454447664) (lf 13221666949)) (node (lf 15637733513) (lf 6641512492847125954576) (lf 15637733513) (lf 15637733513)) (node (lf 13490512007) (lf 16845438984) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 134149814779916) (lf 16443580645) (lf 16443580645))) (node (node (lf 86321394720901) (lf 734172510832263184) (lf 1062977068696666182) (lf 86321394720901)) (node (lf 131403519221927) (lf 6715317487938654404632) (lf 131403519221927) (lf 131403519221927)) (node (lf 1495239061718728716) (lf 16845668388) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7449944113) (lf 130851816718356) (lf 7449944113) (lf 7449944113))) (node (node (lf 29139004497941) (lf 900809546141335580) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 7084369465202851627036) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 138004682096696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089211) (lf 1153056754604359702) (lf 2089211) (lf 2089211))) (node (node (lf 84122707067016) (lf 1144013269854871604) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 7379562416274619760686) (lf 12953559197) (lf 12953559197)) (node (lf 8265118743802991411352) (lf 8559964864919107715080) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3195173) (lf 134154378182736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 1153056756349190192) (lf 10134610055)) (node (lf 11611234443) (lf 8264843985735028801552) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 1130494775330652172) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 1062977064804352012) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 954852740864573456) (lf 1153049062452035672) (lf 96216999387271)) (node (lf 4362477615) (lf 7379481339386699038744) (lf 4362477615) (lf 4362477615)) (node (lf 130855844003982) (lf 2056428) (lf 130855844003982) (lf 130855844003982)) (node (lf 7852679253) (lf 8560181044298291658772) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235077) (lf 819749701120606252) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 8265096193911231774748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748167) (lf 1130531063107223622) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304358887615) (lf 108862791794726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 120958896808084) (lf 1144021519950659638) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 123160135106716) (lf 1153011673687425032) (lf 123160135106716) (lf 123160135106716)) (node (lf 3408175) (lf 16510713974) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1153018272770555942) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 954873077803057219) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 8265042165009354391606) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 1062958372837965832) (lf 942181) (lf 942181))) (node (node (lf 84122371432581) (lf 3277173) (lf 7674737355146901635140) (lf 84122371432581)) (node (lf 130304007577765) (lf 7084360451406527102992) (lf 130304007577765) (lf 130304007577765)) (node (lf 119310502125705) (lf 1130538755930636302) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908965) (lf 936826793187803150) (lf 1908965) (lf 1908965))) (node (node (lf 44533509398537) (lf 864780748853870616) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148170899) (lf 9371900836136794882072) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1130511269750145062) (lf 14430150867) (lf 14430150867)) (node (lf 16577880279) (lf 135249997512726) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 878307492130979886) (lf 12282175639) (lf 12282175639)) (node (lf 516123) (lf 7896026213243641315372) (lf 516123) (lf 516123)) (node (lf 48934106505241) (lf 1130538760896692312) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 13959299128) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 891809487940681776) (lf 4630618117)) (node (lf 12282355879) (lf 1144030866671910996) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 9371954901322555981888) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990851) (lf 1153056753664835592) (lf 1990851) (lf 1990851))) (node (node (lf 13624270987) (lf 3539325) (lf 1062977068562448452) (lf 13624270987)) (node (lf 61026184060943) (lf 9371810759746200797200) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443753096) (lf 16845553686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8523735147) (lf 6493929535256949604372) (lf 8523735147) (lf 8523735147))) (node (node (lf 936845489248239752) (lf 774708756574732316) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 129754183630875) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001689) (lf 8560172038198548529174) (lf 17249001689) (lf 17249001689))) (node (node (lf 48932092846103) (lf 878307492533633076) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575925) (lf 6715425586424339398702) (lf 4362575925) (lf 4362575925)) (node (lf 119311441666201) (lf 1152998479547695112) (lf 119311441666201) (lf 119311441666201)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 8560226095687728234544) (lf 1543577607)) (node (lf 15637815433) (lf 7822104113566684741648) (lf 15637815433) (lf 15637815433)) (node (lf 8486466154191170060422) (lf 1130511267736879112) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 7969741114352389636108) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 774698305241579536) (lf 1153056757825585222) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 8264843990133075312664) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027415751) (lf 458779) (lf 14027415751) (lf 14027415751)) (node (lf 202317522141232) (lf 792714902036152340) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 46732801187861) (lf 954848888547205148) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 1130512371275055172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 25502318652) (lf 107763145932836) (lf 25502318652) (lf 25502318652))) (node (node (lf 118757524684936) (lf 878307492667850806) (lf 118757524684936) (lf 118757524684936)) (node (lf 864795044384964764) (lf 9371810776238875213870) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 680011) (lf 91268592222216) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 15839461464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1044942872669356088) (lf 13355901063)) (node (lf 15771984011) (lf 6715389541134645952528) (lf 15771984011) (lf 15771984011)) (node (lf 48933166948361) (lf 138004548124684) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 90169483231246) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 963877532305375248) (lf 1153052360986968152) (lf 11745222795)) (node (lf 3288702993) (lf 9371729699350954491928) (lf 3288702993) (lf 3288702993)) (node (lf 6510223433) (lf 16846340214) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 8560262109091584475156) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136348821) (lf 900814494413422636) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 9371954881531346681884) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 135804250415255) (lf 1107994367903711259) (lf 135804250415255) (lf 135804250415255)) (node (lf 1148555360443678910) (lf 130853024677926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12751913102) (lf 954868685058244672) (lf 12751913102) (lf 12751913102)) (node (lf 17114325167) (lf 7896071253637961613364) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 882780298319167496) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 135256305746036) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286727) (lf 3506487) (lf 7305793448880598712356) (lf 286727)) (node (lf 303139) (lf 963875879145463872) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 8265042163909842763828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556769360) (lf 129751499341832) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 40133315338245) (lf 3211625) (lf 140750776483896) (lf 40133315338245)) (node (lf 11068316686594672508964) (lf 8264916043329066860560) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 57730333745161) (lf 1130493675953225742) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577847527) (lf 108861181181966) (lf 16577847527) (lf 16577847527))) (node (node (lf 1433743) (lf 1143993478645571600) (lf 1153056760107286632) (lf 1433743)) (node (lf 12953460911) (lf 9371756720948718764056) (lf 12953460911) (lf 12953460911)) (node (lf 6510223433) (lf 137999715598372) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 1153052356423565332) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 963864884029186092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953542169) (lf 7895990184446622285868) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108004270019068102) (lf 1130531063778312272) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 141304291655872) (lf 108863462883376) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1153029267886997542) (lf 1597579)) (node (lf 15369281669) (lf 1008916274136809539) (lf 15369281669) (lf 15369281669)) (node (lf 1614019) (lf 9371909859828724056118) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 1153035862943596552) (lf 1925349) (lf 1925349))) (node (node (lf 10268844169) (lf 3277175) (lf 1153030369411907652) (lf 10268844169)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107668906181) (lf 1130500273425743892) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 7969930266636251168782) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929043885775664726162) (lf 6641602571436743295004) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309182611) (lf 138004548337702) (lf 16309182611) (lf 16309182611)) (node (lf 16577781975) (lf 792716001547780118) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 1548467) (lf 7896071249239915102252) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565912) (lf 138004683128942) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3260681) (lf 16375513144) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 7305793455477668479024) (lf 10000343173)) (node (lf 127005875364007) (lf 1144031966183538774) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 96766418878476) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 3473791) (lf 7969930297422576746566) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 9371900831738748370960) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1663115) (lf 1130512368188047382) (lf 1663115) (lf 1663115)) (node (lf 140203773485231) (lf 9932570644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 14161191059) (lf 14161191059)) (node (lf 134702322458773) (lf 6715425576528734748700) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 140754334122032) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248887001) (lf 8560226081394077073430) (lf 17248887001) (lf 17248887001))) (node (node (lf 10330428896601853558792) (lf 954862082686738484) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4094074909) (lf 9371756733043346669614) (lf 4094074909) (lf 4094074909)) (node (lf 14564368585) (lf 7674512142180183867400) (lf 14564368585) (lf 14564368585)) (node (lf 3375389) (lf 134153707094086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617434119) (lf 3473755) (lf 9076770958549554233392) (lf 2617434119)) (node (lf 127555161325704) (lf 6420169578360718196752) (lf 127555161325704) (lf 127555161325704)) (node (lf 40136939708425) (lf 138004548091912) (lf 40136939708425) (lf 40136939708425)) (node (lf 9003074085041038983332) (lf 7674728317161321299980) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 774704907479523460) (lf 819734301515366416) (lf 1153040265822011472) (lf 774704907479523460)) (node (lf 8781505959783715618958) (lf 7084324427007554584600) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 16845946950) (lf 16040730767) (lf 16040730767)) (node (lf 16443662547) (lf 936830091722686484) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339626131) (lf 1008913529384468508) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317907527) (lf 1130534361507938372) (lf 65427317907527) (lf 65427317907527)) (node (lf 1720444884563640414) (lf 15839035428) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10478020865789331144716) (lf 954863182198366262) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 8265096203806836424750) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 118756383326216) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 15839592552) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 1153040262869221412) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 1008911876090257472) (lf 1400995) (lf 1400995)) (node (lf 141300197744817) (lf 9371954894725486215220) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 7969876220142187741192) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 9740205138888510980100) (lf 3285391) (lf 140751447654456) (lf 9740205138888510980100)) (node (lf 11068316686594672459788) (lf 7084333429808762830864) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 119310502125765) (lf 1130511268139532302) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 130851414065166) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898509) (lf 774708756306296856) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686289) (lf 7379562404179991855128) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 138004548321316) (lf 15101206729) (lf 15101206729)) (node (lf 69826975260727) (lf 107762206408726) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10256632912558071889926) (lf 1008913530458210348) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1405158271937314840) (lf 7379508371979579588652) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108003719927611542) (lf 1130538760359821392) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3285391) (lf 15839133744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 3342661) (lf 1153035864956862502) (lf 1089541)) (node (lf 1368103) (lf 1144024269602144328) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8265042170506912530496) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 1062977064535916552) (lf 1925351) (lf 1925351))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 8781587035567761784900) (lf 7379382255801213173892)) (node (lf 8707709976289488486540) (lf 7896026197850478526480) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013001) (lf 1130517865612050452) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906717924) (lf 1062968268845416462) (lf 15906717924) (lf 15906717924))) (node (node (lf 114910844559503) (lf 963853888912908312) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 7822194192156302082076) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 140754334040102) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310323383) (lf 1062946279149404182) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 1144009971319988270) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564843) (lf 8265042159511796252716) (lf 1564843) (lf 1564843)) (node (lf 119311441764553) (lf 1130537662861443182) (lf 119311441764553) (lf 119311441764553)) (node (lf 3244303) (lf 114362363281476) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 1062957276010676272) (lf 11074117765)) (node (lf 15637733541) (lf 5756068777307456864272) (lf 15637733541) (lf 15637733541)) (node (lf 12027736542807803314182) (lf 1130484879457419272) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 118756651761676) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 734170311808974864) (lf 8560262136579375169606) (lf 86321394720907)) (node (lf 97318524510351) (lf 6346382606463792283672) (lf 97318524510351) (lf 97318524510351)) (node (lf 5033730061) (lf 1130534358420930582) (lf 5033730061) (lf 5033730061)) (node (lf 17114718383) (lf 118757188632596) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 7896017197248293535772) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330671253) (lf 138003205521464) (lf 121510330671253) (lf 121510330671253)) (node (lf 135256306680024) (lf 1062977065475440662) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119307280507029) (lf 1008905279020490804) (lf 119307280507029) (lf 119307280507029)) (node (lf 499741) (lf 7896026214343152943150) (lf 499741) (lf 499741)) (node (lf 123709622395033) (lf 82472499068936) (lf 123709622395033) (lf 123709622395033)) (node (lf 3490077) (lf 127557308317776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 1099008063262588976) (lf 10134560903)) (node (lf 3154468875) (lf 7379400270195359711248) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745223) (lf 140754333794312) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1062963870664622092) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 878307490117713936) (lf 140753327751248) (lf 96216999387275)) (node (lf 26941189365777) (lf 6641611576436974796824) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040648847) (lf 16846094424) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 8560172037099036901396) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 783720904101576748) (lf 99516339658901) (lf 99516339658901)) (node (lf 135801968418967) (lf 8265042150715703230492) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 140754334285892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884494345342271550) (lf 96768163708966) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 121506572181645) (lf 1008913531129298998) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 9371954891426951331886) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 135249057988616) (lf 15101305045) (lf 15101305045)) (node (lf 3506477) (lf 17181769832) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 792724797640802342) (lf 1335429)) (node (lf 10773348927599370608674) (lf 1144019866924638272) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151792) (lf 8265006136212335362102) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589652176) (lf 7674737322161552801800) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9731907719) (lf 3482023) (lf 17181802552) (lf 9731907719)) (node (lf 95119232770189) (lf 8264925050528321617936) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035271) (lf 138004548141070) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1153011674090078222) (lf 15638257865) (lf 15638257865))) (node (node (lf 26939175837705) (lf 810731500307120152) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 9371810764144247308312) (lf 1466419) (lf 1466419)) (node (lf 123159329702032) (lf 140754334023716) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086116386390102) (lf 127553416003606) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615582834835) (lf 819750800632234030) (lf 100615582834835) (lf 100615582834835)) (node (lf 499739) (lf 7084369473998944649260) (lf 499739) (lf 499739)) (node (lf 48934106603545) (lf 1130534362850115672) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 17181311024) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1099008062591500326) (lf 4630585349)) (node (lf 10847144912193109418018) (lf 1008922877850550356) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 140753327161352) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3441021) (lf 8560262135479863541828) (lf 11476770955)) (node (lf 26941189349415) (lf 7822284257551779889168) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 1130537656821645332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 130307833233580) (lf 1062977064938569742) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 792713258540826760) (lf 1144003925751349272) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308436063486623812) (lf 1130517867491098672) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577896681) (lf 936831191234314262) (lf 16577896681) (lf 16577896681))) (node (node (lf 48929945346069) (lf 864790088797028387) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056363) (lf 8265105209906579554348) (lf 2056363) (lf 2056363)) (node (lf 15101272279) (lf 140754334679156) (lf 15101272279) (lf 15101272279)) (node (lf 3522833) (lf 130855037943876) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221798021) (lf 3424599) (lf 1062958375522320432) (lf 13221798021)) (node (lf 11879620745) (lf 6715299469142098378768) (lf 11879620745) (lf 11879620745)) (node (lf 118210990497927) (lf 1130493675550572552) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 135249326424076) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 702640711203520528) (lf 1153049061244076102) (lf 95117487743109)) (node (lf 131404458762415) (lf 7084252369413516525592) (lf 131404458762415) (lf 131404458762415)) (node (lf 182524299526156) (lf 16845684774) (lf 182524299526156) (lf 182524299526156)) (node (lf 7449747505) (lf 134150351650836) (lf 7449747505) (lf 7449747505))) (node (node (lf 46731190542357) (lf 900805692213452828) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 7379517370382741323804) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 138005084799032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056435) (lf 91270471270436) (lf 2056435) (lf 2056435))) (node (node (lf 972861642219094152) (lf 1144021519816441908) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 7822284274044454305838) (lf 12685058221) (lf 12685058221)) (node (lf 778323) (lf 1062931984558505992) (lf 778323) (lf 778323)) (node (lf 3260709) (lf 135253889826896) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 891820483057057848) (lf 11208351879)) (node (lf 15772000427) (lf 9371648630159615164432) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 137998104985612) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 140753327194124) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 954842291477438480) (lf 1071986468182671448) (lf 11745239183)) (node (lf 3288719377) (lf 7822203197156533583896) (lf 3288719377) (lf 3288719377)) (node (lf 130855843971214) (lf 16846274670) (lf 130855843971214) (lf 130855843971214)) (node (lf 7852679221) (lf 7969930269934786052116) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136316053) (lf 864785697394393132) (lf 117110136316053) (lf 117110136316053)) (node (lf 1107989974220161190) (lf 9371900838335818137628) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 119311441748119) (lf 138004548599878) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619886) (lf 114360350015526) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 120958896808076) (lf 900825489529700416) (lf 120958896808076) (lf 120958896808076)) (node (lf 1564855) (lf 9371765743541136310324) (lf 1564855) (lf 1564855)) (node (lf 6510338135) (lf 1062940780651659272) (lf 6510338135) (lf 6510338135)) (node (lf 3457327) (lf 2097388) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 882796790993584166) (lf 1335431)) (node (lf 12148121765) (lf 954873085252239432) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 9371846809433940754486) (lf 565315) (lf 565315)) (node (lf 827427) (lf 1153030365385375752) (lf 827427) (lf 827427))) (node (node (lf 9731907717) (lf 3309941) (lf 7969885260326791331908) (lf 9731907717)) (node (lf 103915728511117) (lf 7379508356586416799760) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 9932333076) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 972855590743638030) (lf 1908937) (lf 1908937))) (node (node (lf 10035244958226898321416) (lf 864774695835664408) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 8265105198911463276568) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130512369261789222) (lf 16309199059) (lf 16309199059)) (node (lf 16577880247) (lf 17181098006) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 900815587818102830) (lf 14429659287) (lf 14429659287)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 53332287332425) (lf 140754334449752) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 14496235576) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 972874282441310256) (lf 2483200005)) (node (lf 11745419399) (lf 1008923970718318659) (lf 11745419399) (lf 11745419399)) (node (lf 1026937276696404162) (lf 8265096218100487585864) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990819) (lf 81373255860236) (lf 1990819) (lf 1990819))) (node (node (lf 909820592747806859) (lf 3359103) (lf 1153049061109858372) (lf 909820592747806859)) (node (lf 25841409253391) (lf 7822320286348798918672) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 1130493676490096662) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 1153003977911222292) (lf 7449960495) (lf 7449960495))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 7822203199355556839452) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 138004548419632) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577798361) (lf 1062957274265845782) (lf 16577798361) (lf 16577798361))) (node (node (lf 31337759285257) (lf 900818892459933748) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575917) (lf 7084360467899201519662) (lf 4362575917) (lf 4362575917)) (node (lf 14564384921) (lf 1062927586511929352) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 114362497499206) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 1062963873080541232) (lf 2617319431)) (node (lf 96768164659336) (lf 7895891089861657165840) (lf 96768164659336) (lf 96768164659336)) (node (lf 1646665) (lf 1130512367248523272) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 7674638245168773726220) (lf 15906676901) (lf 15906676901))) (node (node (lf 702640716170477700) (lf 783715955024183312) (lf 8560262142076933308496) (lf 702640716170477700)) (node (lf 7010555477762724118670) (lf 9371648634557661675544) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730827) (lf 2056248) (lf 16040730827) (lf 16040730827)) (node (lf 1657385142991847472) (lf 7231916391796985692180) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 83418980840614172431630340) (lf 963859940924637212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633258023) (lf 9371765730346996776988) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 1130517868833275972) (lf 1761367) (lf 1761367)) (node (lf 25502318652) (lf 108862657576996) (lf 25502318652) (lf 25502318652))) (node (node (lf 118757524668552) (lf 900819991971561526) (lf 118757524668552) (lf 118757524668552)) (node (lf 1564735) (lf 7896107279136445759534) (lf 1564735) (lf 1564735)) (node (lf 1558297153620230170) (lf 9127264264) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3211559) (lf 130856380121176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 129755525972024) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 7084324422609508073488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259970569) (lf 1130537656284774412) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 91268994875406) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171595) (lf 1008895936393117712) (lf 1153055659521900632) (lf 1171595)) (node (lf 4362477585) (lf 7084360455804573614104) (lf 4362477585) (lf 4362477585)) (node (lf 663625) (lf 2097179) (lf 663625) (lf 663625)) (node (lf 13724904574675183108148) (lf 1062968269248069652) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 6641530511650192507012) (lf 900827139401121836) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 6641611587432091074604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249067233) (lf 135251071254566) (lf 17249067233) (lf 17249067233))) (node (node (lf 1228942) (lf 954868679756505152) (lf 1228942) (lf 1228942)) (node (lf 2089151) (lf 8265006135112823734324) (lf 2089151) (lf 2089151)) (node (lf 1585320401457315920) (lf 891787497708126216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 17181868148) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548871) (lf 3178809) (lf 1153029267752779812) (lf 548871)) (node (lf 319523) (lf 963877535526600768) (lf 319523) (lf 319523)) (node (lf 1441187619047702576) (lf 9371846808334429126708) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 123709890961617) (lf 140746615619592) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 40133852274697) (lf 3260777) (lf 972891874627551288) (lf 40133852274697)) (node (lf 11068262641749675245580) (lf 9371720687753653223440) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 99135164195684672269221896) (lf 1130494775464869902) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 114358739402766) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 1099009166800748654) (lf 1187857)) (node (lf 11879702673) (lf 7084369463003828371480) (lf 11879702673) (lf 11879702673)) (node (lf 53331750363153) (lf 1130511269615927332) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443416757) (lf 1153055654958497812) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 1008900880973791267) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1405158271937331252) (lf 8264925065921484406828) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 972895731106496662) (lf 138004548681808) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3187075) (lf 114361021104176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1153030367398641702) (lf 1335443)) (node (lf 99517413499013) (lf 1008916280780783688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 9371954895824997842998) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8560262102494514708488) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3342711) (lf 7969930296323065118788) (lf 110511187435657)) (node (lf 6936768500368374268044) (lf 7084369458605781860368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502109321) (lf 137998641856532) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1062963870798839822) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 954852741401444376) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 6715389547731715719196) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 1130534359494672422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577781943) (lf 7231916392896497319958) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159239) (lf 1008901980485607470) (lf 12282159239) (lf 12282159239)) (node (lf 1548459) (lf 8265006130714777223212) (lf 1548459) (lf 1548459)) (node (lf 12691760790363645214744) (lf 138005085782132) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3293449) (lf 16509747256) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3539277) (lf 7674728336952530599984) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 1144037461594194016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9371909876321398472788) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 9395699724) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946296333) (lf 3506559) (lf 8560226107782356140102) (lf 1946296333)) (node (lf 91277957880799342247591950) (lf 8265105194513416765456) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15772246155) (lf 1130522263792844822) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 810733699330375708) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 7084360458003596869660) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307415701) (lf 138001863180344) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153056760913527000) (lf 1062963871335710742) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10330573011789929414664) (lf 963869287243235380) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 499765) (lf 7084369475098456277038) (lf 499765) (lf 499765)) (node (lf 119311307448473) (lf 8559955857719852957704) (lf 119311307448473) (lf 119311307448473)) (node (lf 3391773) (lf 135253218738246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3490139) (lf 1153040263674527792) (lf 4764917767)) (node (lf 1400875) (lf 6641530507245635469328) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 1130534357481406472) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1062957273594757132) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 864770297587589136) (lf 1062977069367754832) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7895981166252251250712) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681671) (lf 13959299099) (lf 16040681671) (lf 16040681671)) (node (lf 16443662515) (lf 7305793440084505690132) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 1144003926019784732) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 9371810766343270563868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426780905495) (lf 1130537660042870852) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884563640382) (lf 130852890460196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1279055281468424212) (lf 963870386754863158) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8523341879) (lf 9371900848231422787630) (lf 8523341879) (lf 8523341879)) (node (lf 2056403) (lf 127552476479496) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 130857453863016) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 1062977066414964772) (lf 1106053)) (node (lf 1466531) (lf 1008913531800387648) (lf 1466531) (lf 1466531)) (node (lf 141300197728433) (lf 7379562420672666271798) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214430691536) (lf 8560172030501967134728) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9740205143286557491204) (lf 3375473) (lf 129756868313144) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 7379481334988652527632) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147973) (lf 1130517865209397262) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 135249460641806) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 774702703288090648) (lf 26939175854089) (lf 26939175854089)) (node (lf 106114751766673) (lf 7822284261949826400280) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027399313) (lf 1130534359360454692) (lf 14027399313) (lf 14027399313)) (node (lf 69826975162423) (lf 108861718052886) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 10256777027746147745798) (lf 1144008874291871788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516157) (lf 7822230229749414133804) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1130531064315183192) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 130853695766576) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3162439) (lf 1062968270456029222) (lf 872488965)) (node (lf 30239724199943) (lf 963886874261880899) (lf 30239724199943) (lf 30239724199943)) (node (lf 5704851525) (lf 9371846814931498893376) (lf 5704851525) (lf 5704851525)) (node (lf 1990887) (lf 1153049057083326472) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3375485) (lf 9002947964452679057476) (lf 1138699)) (node (lf 8707709974640019669132) (lf 8264961079325340647440) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 1130522263658627092) (lf 128107132035209) (lf 128107132035209)) (node (lf 130307833233580) (lf 9002983963562884136974) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114908697043081) (lf 963877532842246168) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638464533) (lf 7895981168451274506268) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 138000520904752) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310192311) (lf 9076590800270807924758) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1253401) (lf 1144021519413788718) (lf 1253401) (lf 1253401)) (node (lf 2056383) (lf 7896161321232462676012) (lf 2056383) (lf 2056383)) (node (lf 14564384981) (lf 1130538762373087342) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 118760409858116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 1153029268558086192) (lf 13221601413)) (node (lf 11879637129) (lf 6346364587667236257808) (lf 11879637129) (lf 11879637129)) (node (lf 98531217821732469624815622) (lf 1130485978969063432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 127552744914956) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 684626312694005776) (lf 1062968272603512902) (lf 95117487743115)) (node (lf 105015240155303) (lf 6420169582758764707864) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436383245) (lf 1130538756467507222) (lf 5436383245) (lf 5436383245)) (node (lf 1144045712696983726) (lf 127553281785876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 15944596496403) (lf 864776894858919964) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857884217955877012) (lf 8264952078723155656732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 138004279394360) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753999036632) (lf 1153049058022850582) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 119307280507017) (lf 1008913530995081268) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 15101272217) (lf 7231799291609604079624) (lf 15101272217) (lf 15101272217)) (node (lf 3522845) (lf 15839395920) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 140753327489072) (lf 11208302727)) (node (lf 7181033515) (lf 7822122127965194256400) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 1130484879725854732) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1153035863212032012) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 900799095143686160) (lf 1153055658985029712) (lf 9731956875)) (node (lf 3288719405) (lf 6715398552731947221016) (lf 3288719405) (lf 3288719405)) (node (lf 130855844004038) (lf 16846225512) (lf 130855844004038) (lf 130855844004038)) (node (lf 9224480056519836713138) (lf 7674737328758622568468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108525703317) (lf 810742501865848876) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 9371846795140289593372) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 1130517868967493702) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304358953199) (lf 11140530214) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 103364630315148) (lf 1144014371850010678) (lf 103364630315148) (lf 103364630315148)) (node (lf 1581247) (lf 7084369478396991160372) (lf 1581247) (lf 1581247)) (node (lf 15101304989) (lf 17180983304) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 15973843054) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1062946280223146022) (lf 1597573)) (node (lf 10773348923200854310916) (lf 1144021520621748288) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922736) (lf 9371810780636921724982) (lf 140750441922736) (lf 140750441922736)) (node (lf 140752589619408) (lf 7969885227341442498568) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 10268778631) (lf 3539313) (lf 140753461166136) (lf 10268778631)) (node (lf 130303739125901) (lf 9371729694952907980816) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1130534357884059662) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908967) (lf 7674593210272011567118) (lf 1908967) (lf 1908967))) (node (node (lf 44531361882121) (lf 819744752580083736) (lf 44531361882121) (lf 44531361882121)) (node (lf 3691421747) (lf 7822320290746845429784) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1130500274633703462) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 15838920726) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118207768879251) (lf 864786796906020910) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 7379517379178834346028) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 1130537661385048152) (lf 53332287348809) (lf 53332287348809)) (node (lf 3416479) (lf 13153894456) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 140753327407142) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1144030864524427348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853765) (lf 8265105220901695832128) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 1153052355618258952) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3473789) (lf 1062968272469295172) (lf 13624254603)) (node (lf 26941189316623) (lf 7896071233846752313360) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 1130538756333289492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906668716) (lf 1153055654555844622) (lf 15906668716) (lf 15906668716))) (node (node (lf 936828446616682632) (lf 1143997876692082712) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 6715398554930970476572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544182333624451366932) (lf 1130522265537675312) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577896665) (lf 140747555143702) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759301641) (lf 864790095440904244) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004373065187498) (lf 9371909854331165917228) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 123709622509721) (lf 140754334695542) (lf 123709622509721) (lf 123709622509721)) (node (lf 3391763) (lf 134153572876356) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1105927) (lf 3490135) (lf 9076689893756261417008) (lf 1105927)) (node (lf 15637815461) (lf 7084234350616960499728) (lf 15637815461) (lf 15637815461)) (node (lf 15503909063) (lf 1130494775062216712) (lf 15503909063) (lf 15503909063)) (node (lf 15638241445) (lf 17181016076) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293082253) (lf 878287698908119056) (lf 140753327669318) (lf 95118293082253)) (node (lf 131403519221903) (lf 7379400274593406222360) (lf 131403519221903) (lf 131403519221903)) (node (lf 182523896823820) (lf 11811553307) (lf 182523896823820) (lf 182523896823820)) (node (lf 7047094321) (lf 135249863294996) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801155093) (lf 900827138327379996) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 7822239228152575868956) (lf 31339772698647) (lf 31339772698647)) (node (lf 9002984002601856041108) (lf 138005219033144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056427) (lf 96768029491236) (lf 2056427) (lf 2056427))) (node (node (lf 118757524684948) (lf 864791194952532022) (lf 118757524684948) (lf 118757524684948)) (node (lf 12685058205) (lf 7896071250339426730030) (lf 12685058205) (lf 12685058205)) (node (lf 778315) (lf 1153003977105915912) (lf 778315) (lf 778315)) (node (lf 3309861) (lf 17181573200) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 936856480001851448) (lf 13355835527)) (node (lf 11745452171) (lf 6420241635954756255760) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 82472901722126) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187983) (lf 954870333050617872) (lf 1099008065946943576) (lf 1187983)) (node (lf 35737416605713) (lf 7895990173451506008088) (lf 35737416605713) (lf 35737416605713)) (node (lf 130855441318030) (lf 16846323828) (lf 130855441318030) (lf 130855441318030)) (node (lf 7852564565) (lf 8560226080294565445652) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339626117) (lf 864785690951942188) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 8265105201110486532124) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415303) (lf 1130534361642156102) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118619838) (lf 118758396592166) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 990895282651824268) (lf 900825483422752832) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325175) (lf 7379562419573154644020) (lf 17114325175) (lf 17114325175)) (node (lf 8523620447) (lf 1153012773199069192) (lf 8523620447) (lf 8523620447)) (node (lf 3391797) (lf 135255903092846) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 140748628885542) (lf 1597575)) (node (lf 11611185285) (lf 963880282359513160) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 7896161326730020814902) (lf 581699) (lf 581699)) (node (lf 942183) (lf 7969930263337716285448) (lf 942183) (lf 942183))) (node (node (lf 10268778629) (lf 3162487) (lf 8560181070686570725444) (lf 10268778629)) (node (lf 130304812916909) (lf 7822230214356251344912) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013061) (lf 16845537300) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 7969876223440722624526) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605750796) (lf 878307490654584856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12282388627) (lf 9371909843336049639448) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (node (lf 17114783975) (lf 1153011674626949142) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879239) (lf 900827139535339566) (lf 118207768879239) (lf 118207768879239)) (node (lf 417819) (lf 9371765739143089799212) (lf 417819) (lf 417819)) (node (lf 53332287332377) (lf 138004548878440) (lf 53332287332377) (lf 53332287332377)) (node (lf 3547567) (lf 15570108472) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 129754183696432) (lf 4630683653)) (node (lf 12282290311) (lf 1008923977362178134) (lf 12282290311) (lf 12282290311)) (node (lf 954873085387358340) (lf 9371900862525073948744) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1597603) (lf 1153002877862707212) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3383707) (lf 1071986466840494148) (lf 1155085)) (node (lf 61026049810471) (lf 8265042144118633463824) (lf 61026049810471) (lf 61026049810471)) (node (lf 876619) (lf 1130500273559961622) (lf 876619) (lf 876619)) (node (lf 7449927727) (lf 90169885884436) (lf 7449927727) (lf 7449927727))) (node (node (lf 82814444134824463330082835) (lf 783715955829489692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 7895990175650529263644) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319301) (lf 1130534360165761072) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248985321) (lf 1153029266813255702) (lf 17248985321) (lf 17248985321))) (node (node (lf 48929945329673) (lf 900818886352986164) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362575901) (lf 7822230230848925761582) (lf 4362575901) (lf 4362575901)) (node (lf 123709622493385) (lf 81372987424776) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 1153035865627951152) (lf 4764803079)) (node (lf 127555161342116) (lf 8264825971336519286800) (lf 127555161342116) (lf 127555161342116)) (node (lf 44535120453701) (lf 1130517864806744072) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 1062946278478315532) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 878297594512916496) (lf 1062968273274601552) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 6420241640352802766872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027415695) (lf 13153894427) (lf 14027415695) (lf 14027415695)) (node (lf 202317119488048) (lf 7305703368091958116372) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 86321931657363) (lf 963856087936163868) (lf 86321931657363) (lf 86321931657363)) (node (lf 65425170161703) (lf 7379562406379015110684) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426915254343) (lf 1130522266879852612) (lf 65426915254343) (lf 65426915254343)) (node (lf 3113020) (lf 114360215797796) (lf 3113020) (lf 3113020))) (node (node (lf 237595) (lf 900819985864613942) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 8265042160611307880494) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643)) (node (lf 3227943) (lf 134154915053656) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1107993268392067128) (lf 1122313)) (node (lf 1417261) (lf 7379472327789397770256) (lf 1417261) (lf 1417261)) (node (lf 57730333810761) (lf 1130484879860072462) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577798375) (lf 96766553096206) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 1008885487811190800) (lf 1071986469256413288) (lf 11745222795)) (node (lf 11879702701) (lf 7379508360984463310872) (lf 11879702701) (lf 11879702701)) (node (lf 794705) (lf 2097403) (lf 794705) (lf 794705)) (node (lf 16443662549) (lf 1153040261795479572) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822122132367603810436) (lf 954857689941966892) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558581) (lf 6715398563727063498796) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 140750776483867) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067201) (lf 17181229094) (lf 17249067201) (lf 17249067201))) (node (node (lf 1556630) (lf 954870336271843392) (lf 1556630) (lf 1556630)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 936823494652919816) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 17181884534) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p38569 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd94915c8c3100322a44005229884a197c22285f10a9e07ca8c9c3f923252c062988b00a44f02cc06e451d8a3a1bba44cc8ad1131489610682730055482602f9208a4470d6411c52218f421e1e3c3882f0899487e00e8640a43b19ec226c41f0899486e20f8069089d48663ea889b911a226a90bc319076d485610586890c81484e89d87a0a42305242ba8526a41f02343e9c7d3241b22b43d1520ba276220a904c41f089a0234903c82f11561e82902cd55065e32d2901c535240322d4426c8a9109947fe21284a723fb012422151fb8c821d5437485eaa3f3081401c8649043547de1d0881923eb22fc40651f387c2100a3cbc8b10f2e21b430051f187821d6a8f7c41f089147b6455882e842f081410b51eb80da02b211ec25f04ca08f405651e9878e1d6a372c7550dca17aa8f3c32f0c9200f410c51e58c8e11e434951e3871247863ed88ab100d477e0a0817e81cb0ff43bc40e181c20044072514187ea45028e2d1c50c0147761f091cea3b70f2c3af51d9878217d48ebc603238b101c8cac87310ea2082744c27106020b8a743c7530f0210661f88778830f130c3ab86c30ef20eb435541818302004c0c3441788320e8c20b4e7b80a610fa73bc52309c6161a443c0b701bd202e3a987190eed1f6630187c38ed61e36893886a8f130c048b3436f91521f0a167c3fb2391020e32a843c800b016c02e805f00b2041c0418081022a46541678e851e1e3e147b982d106de199c002477b8c92085a002c2511f82001400082491eba1dec7cc436f80ae09447e0820b000a00041238f9904920dc47ae8fc70c9219ac1b742cf822e016c02c82cf1e22138c73b42cf822e017c02c82cf0f123a1c8cc8fd08f130b3c02c84e309c23a32167d195022a045c0408083020e017402c800500020b3c7c38e871eea0b441288fcd049219a47cd8f5f0ef719241b7c693110a221c3c4878d0fa6202c10b838b04fe0ffc18942cf80ba01648e282cf235209442718e88859f47148ca80810106017402c82cf235219a434886b9084e015c347918f06e20dbc2718c831d023a3c3ec845b09b615742bc857f0ef617aa167d1c5232a0204041805d00b246a41688c83059e1a3c33486910d72109c02b8e810fb2116c26d855d0af2160c2bf85eb1d1e1dee3bd91d707160ffc3a7860b0f091f662458e830fb2092473d454b86ee162418c851b030914fe29f854b0bd5475e403880b0f0e1e3444f88870e2e186c34951af800e00048d751d58e0e1d328e9c31906e947460298182a39f0f0420351cda36e20228e5c8ab110521763c6885d0b4d47263a9877aa38f22344055195a32a0d4c08a808300ba017c02c8057000a00047428f851ee60b4410582470c4618b4333868304923f047ae86490d2622143c487d3042e09fc3588fc2a32b045c02e8059232a3dd48d4c4e31cf946561a98115022e016402b918f232a3e1c1688e86a32b015c1a9918f022a045c02e805f00b2471c8d4919509c60bfc745865b0d6d471e1a98057231e020c02c91c505a60b4412882491d1a3a243ec8e7aa38b045408b805f00b246528e1c4250889470632d843ca37f196c222489da3761a4a3c8c791113946f626d857f0bd546ee8db8884a373198c02a844090b7216c8dbc8ad0fa546d62978b16a36705048d8c051068a060a3ecc6690c8e001400086930192222c10b87958f2a1f628d7c6470d2645ec21a51ad911a21728d5c4e309c20b8a8d4ce831f060b447b851a78ea6091c344868d0ef546961058246a34717bc88d51a184e20bfc171519f87b2102a8cec17902ce00aa0b9c16302e600aa8cdc10504e20b8a205c5f10815466627284ed1f79465e8c28602a32b3e1c73f84e31f09464e0828200a3231d4c3668778a31f082c3478246a31b0f4420947fb8ba244323ddc88d0f751e7e3cf87faa31722b4414518990d6214645f8850a30f1f1c43647e991661fa28c2d12910d9215e42888bf115d215643a88568f331e6442a480590ae21d4402518387a607d28c0c82b10d21f5a8bfc69d097545f6138915ca2f720a44568884a2f30bf41798a8ea2ef1a843575175860a104245ec8bd0db545ce3fc88a9116945c613882dea2df445c45c516d8dba22f645e88bf111d224e8b588b70db61e6e3cd8892a2d70f243af5169a24e22ba8b3c3d108214596106820f076d458e13882aca28b0f7c8a25161a29e10128afc81b0f8f22cc3e347b3a29e100a3cec79d0f65457610e83d5054d456e19d87f7903622cc3fb5159885210ac2f551578a2e15b2895d12b0dbd455618c915384e20f541db41e783be079a8a8c2f905fa29fa8a7d129103545361eb816d03e5452e1ea821d055d45260fa81f107ae060a8a3c3e107be2f228a2c31706c9450e0ba81dca283066c0ff513f8cbe110a89ec7d1227722ac3ed51399192100c411c79f104521e63c388790c4144de3b588c5918a1fd644a87f4a26b0b2444787f1917e1fc2899c141005544c628d8554a25f0884130512d8db61d7c895c891225322cc4585127917e22f2892c411074a0dd2891c3cf082144861ea82a8a23f101c88ec8bd117e206288dc3d903e944661f083bf03be0bac20380c5104207a488bc79d0f9944560ef80c503d2444e08f91118f8e22cc3d7440b82de07ca204c40b071e1022887c1df077e079a886c0ab03b9442e1c183df0811) (ReplayFast.packedGroup 6 0x85610282148437081410d4213840a084a10cc205043107a60ef81e883cb077c0f2482586fe4512119c2070465113e20f844e846f081c11b4235840e08d209fc825027d1f3e41287ce8f6b20943da480f90ea203a422c87510e5205e43a88448f27205c3c947a9902e1ea23c7c8690f1d20d6434883490872254421483b912a20ea3d8c8950f611fe645487f88f7322cc3dc47b791661eda3c5c8b30f1520fe459883e902322fc40847fd917e1ff2432c88d11491886440862090c721fc310486190fa18822eec8650bb9204643085dc901f219c2ee47b990c617721d0c81107411ede40783a0827f1ee409f478b8f6e04fa006c78b00191e3e3c7800c8f271e4c006531f8c6a1aba166c06305994c762f78610a63716ac937527b80f649ea958c06925610dee213837a914f11bc45342478416091a92bc20924ad14763aa851ca42310ac908521d80d2487273dc4251cf51e261f6878888331d4c20c51c1884a47028dfc425237d020e21280828ddf1d54377427d841a09f23bac7530ee91dde3a987768ef31d4c3bc422b841208aa21fc425087d1aae3ab86aa88b7109c22d4325841e0c92293c42b0a4d4c661e6875c88831094220443d884a10f2973c68b25cd0a4e106829281cb1d4c072518f80fa463a8dcc42523714a561d883ad06e91126336841f252a112298bc51b0b094c560c9802aa62703ac015530988f24c2211cc66f040e482c11c42b1867e0eda155c2ab074e0ac2988c5e109e54a2623c9288a61f1ca42c4530d8936109c2bb837aa397178427847db8cda1f6c8e5925aa2ab196c960481387e645523e6c7cd074221d4409530b864e060a3f2c8170fc920be2ef85848fb7081c20f87db105e08e422783530aba06b21c6c3ff07194c2601f91e522f64a22983c0932417482c34952438c8e19b4921530590da212e459884aa51310743239288a607082c13052f5883e4bd2980c6e50bd60524293454d828a17aa2a0c54d0a814bfe10382c1046d10d620e8434a5fb081c11c52c3840e19bc96142938d4a0a4a955c207059a0b0495552218cda488297dc109011948de03c820b06e248da97cc66d08994bde01881bf011d4bd62b0844ea523081c94852f38cde4ab2978c0b70bd54bbe322925aa5db1a84356488b91161ea2975c6cd059d4ba6414808e893301ec24c52e7884e01ec2c1845aa4e7019493952e5914a22343f08092a5c7014c22052d180ba4b423ecc5f70fb14b860de833311554b7e32585330df922ae1ac91e301251eae45587aaa55f19542a392ae901b22fc40683a0a5bb1a6c32052ad840e4ab294dc56125354b6e32891768897107c225529b883e19ec94d92d986ae4ac296bc1d125ab011405652d38d3a02b2953c069254e4ac2968c67901261b8443dc71710f61f922adc72906f1155e2ab85df0ab54afe03492bea59f01a404992a7a54e1f92966c3d1054d4b2e94e928e88871094221529ba536113a964c5f103e14b1e2f28584a58b0fac1b983a508211ef645587bc8c3b187430c92c386ae08e2960c425009e110295fd2a52536024a954c05f24f34aa40474093840e024a24cc681084e126493c529ba53620d295ec57d0bd50b36339844c85270b3414980b904f94aee0d081da915b1c6432048a780be4a9243dc817114d20ae456887b0c411e463c8882a913f22ac44f400380060642911c20700ba024e33c9222812302440008092a573107401a8434a55f109495752b78cf64822906c279076d20a69068828a56b00d494752b3840e19e41b08238a55f014c95752b1840e19ec11c52af894a110a956c2b7046d4aae41a929b046d4aa63d492a7902e20dc90e52a5883e19dc2af844ea5470ff40ff52a191121a4a94fc357066649d68f19274853b0a7414883b6a53b462c418529b90d21f8a3c3c787104d4a6631a86cea52f0a8406f45758aea17aa94ac693252747b44415291857208da947c41d0c9614b421a51fd884e12448fe528d8b624a2e28d85888dc71b8c32f8640a51314bc21a52878cbe15148ff513f884a44fa942c36124e94a0e92d805f11124a0604787a790d21e9a1bdc68b00e2116a1bcc37907560dea93fc043024a48ea8f3c20523cd49d61039274a4fb06b400980f70159228e3ef87ad91461eb293dc63b0c5e49e62bc845aa4ef081c11b9213011d49d63378065047149ce103813d03660d5c11c81910fc21efe44687be86a31444308434d86a20e941a6527188a21612937c5ed0c2149b60ce8588a4d705bc2f88554a3230fec8c8526987820f2c5c55267a4ce3b140df8f9ca4cf06f40e18ecca4cb36fc6f583351bb1498e9318ecd1f3a06cc7895263a4c63b140dd8eb8a4c707040da8f0aa4c305040be46b78b964922359c5ed0b7e1842312c6b70c4a1aca92fc0c923b60a2492ec8b70fd722543f547ef904a1fba92dc66d0d25496613482c8a4af198c11545418a8217aa458c8b111661fca92ac6a10d9d494e285912ca4a30e8c100524f81fa00aa123c3f507f2091a926c3f306e5492e31186250d9d49263c18616a26f44dc164488b902e222a923c65b22ed4916337806924871a4c920c787110548fe0a08182a47b05ec1a5523b8166037a8fac3a123ea22ba91cc20b246f1a341234e8987da3a2291ac611246717842774445884a17b422252318616105a917c8c9102b0e844128814a45b)) (q (ReplayFast.packedGroup 6 0x52de2e78350a96b17bc3be946aa967213429c40ef898a03ba121c243249952c63c78862a95f0f8c3b454ad87d61042a55c5ed295317041a854a781f20b72a52c3c70df61d72a51c8550ad9515645e86db0bae515444854a18d8244b2a4cc0d52931527e138830301f21b341fd82e2a93b08741a3549b8d821daaa4cc0cf005503be07780bca92f0c3410e825ca92b02940ee549386320d2aa48d14f0eb9523e32d8442909f203c45c479f86761e7c427548d847e0dcaa45c4032913453c3af4805900a0d92a43d42b09a148ae1b2922b0ed152162f68350a90717bc8d181f3009603440af802aa9030c5c8b9c3c722e551fe32f8440a8fb0f64a3e451f8a3e052aa3ec5ef284d51ee1e6875ea8f305b41a55477843a0d22a21c3d10602510aa3ac51b0b0d51ce22b8640a8e31bc41a5546f81ae07baa36c5110c2d51ae2888614a8d316dc30954678b6e1842a32c1750695518e03a802aa8c31b0445e541f8c4e507aa2fc5ef0f06173c309545d8a0644b2a2dc8b9108a17f2a2cc6fb22e745cc3af545787e21dfc20a48bd917a1daaa2ac83f09a9514e92e8284a45f1c4418b922ea86f0fe4a1b545182a6079a8b9d1730675513e1a783b1055151361d682a8a89702fc0f2544982f607caa23c8550ed951162da8612a45f48bc3b6544387da1052a20c7110ed150fe3c19434a87b50b4269543b8786032ca1cc15b03c950d62e09434a86f03d410054358bda184aa19c311082d50c6a1681e4a85f16ac309542d90861f2a42ac855118d50ae40b88b8a85322dc42184d4a84f035c0fa5425854e508e13a86aca843014c997541f8c6a1ab2a0ec70b06ed506e11d82dca83317bc8c154178bde07d2a0ac3eb0825481e02e846f0cf6023c903844ea75b193c9d6533d893a4cf2a09d3bf06624ee2a08c059021e0222a07c1bd27561f4c048518180824efc8c0928ea81b012c0c281ed0bd5502e32a925ea26701cc899540982360242a03c67b046d483e9d68115241d50163d38090a703050c192533380ea4e023fac64900661e8c3d091b722761dec10c9333078609a43fa54038066045490793e4800b023c00280908feb19bc02e933325fa0c5c1d0c3e505921fd41d052e9806a070c974928ea51300c497b882925114d462999350a803041c90453ff8cde1a4a9fec66f23c94fee40687e705114fe6018847b27311d6e40688af0eb506363d087bd06ae06329fbc40d076d4fd61978212a7af198c9eb53f38c9a0cd404493f18fa60862985c64f26151b9e3738324a7df1e9c04453ed90a615a29f5c04f087d4d3e246934ea7d3043c90453e7806206f488a53e58c924eb29f1c66300aa470a9f0c3eb22454f7e354827ca7bb00d404753db8bd6051429352fb805e016497d53d98af2123494d53d780aa110a2b9c5730bd51eee3dd8218a5431e9c95053d585824cca9e9c48b25814f462a38e7aa79f150c29e93cd89be17aa9e5c64f042e09fc91d53c98caa1284960533f80a64cfa9e3c8430bb94f1632693aca75f19549d753c389d217aa948c67525214efe19893bea78322ec3b053bf8c9a08629dec31906ed4eee10c93b9a39a0e223ddc7bb02b94ede0a081fea76b19d411b53b38cea017408882c1011a484c11b53b181620b0407453af891e11028f5c1cf23d5042e030810aa75b00e41418216a75700fc9d4c32f04314e9e032835725f9042e058810b26014e7e0208463273e08629d2d38711094e8e0cb814aa7430fb4891539fa36e221492d539d8a3617aa9cdc0410c9e4e64197882d905a1e5410c53998a5e10d29cbd3590fa14e563838556a727011c155539187a210449c7c3ad05594e36917876690bb4bd42b0885d10654e2e3379389a3ce192444e5387a36e08623ddc7bb0fa94e163379356a617010421a82190a524c2a9c1c67b00d20ae43f2538185b61a248d2531382824c4a9bfc3f506ed4df60dd838a831b04f40d9818ca6cb4d948f752f580ce4bd29bdc6010f7221b29bcc319068d4da60e89368a6ef194497653758a9e470a9b9c62d0d594dc635480b504f94dbe1f78414a6db15440c1536b87de08029b4c52902fd4d9e1fb83b6a6cb46b441952c380ca4b0a9b1c2a10c494d862f68552a6bf0ffc9aec5fb0f094d6e4419359a3da48729abc6470d254d563238238a6a7191434953518c9610d29a7c54708854d360249342a6030adc980534b87a607ca9a4c3f503f54d1e1ab92a6a68b0c6c0a553438caa11029a0c441087e197c2aa4f099eba3d842b08f08a67f153c89f533d80e24a0a99dcd090bd54ce62a7874ca66f004c99ac06d25b14bce03092f2a66719bc11b53318d0e116a977c06325dd1f963f2921ca65f196c220532d82824b62995c5e509e14ca61f98374a64f033401553258f06105a991c8c1225245aa990c77d0c2d4c1e2f781f0a60303a44518236a5df487433d82b70fcb20dc3f28236a5c74c4430852e187fa0802006c7bb00194b660d692d187ea0802955c73f082d4a6e347845aa5071a0422d527da396184293bd1592601497e21292e2a34f01cc93e514580ba49da88ac471250522fe1e49114916719bc98348a98ce64aaa452c05d11552256034929a911b0f2c92f48818416469a43fc3cb051121f623692ee90eb0d64968487380ba4b82434c05d25591876032861c8dc71094371486780d24b623bdc2050ef5) (q (ReplayFast.packedGroup 6 0xf741ef8c27063209143ab86a510260edc5dc83d72a422dea122c6410e4e09141ba560f9f520e0cb058c26ac1b0ec4157560b86324f52b04c5d12c0f1a743a856058de21d72393c71d0e4e1902b01c0c90511580640b87ecabff1fc440c537f86324dfaafec3d703e557ee10e8264abf311442c5418d80ca0632a6cc3e929b14fce01e93f286d3118c1b451b588f646d2ac7c05d2b1d55061e09540aaaf0174aab555b88de556a944c47925114e7e327939ea6ab11e49aa524388c6490a91ec707247957de32f843ca9370fa4a4d55df8be2577aae4c5f52b9156a6322955cab131934ad4554b80be5622a73c3f729cd54761e3951caa1f148ca8755258a365492a3cc0312a9551461eb9478a7eb0f14a284005805e00129eac3d528ed4e6601e93f4a55b01749ea403f807e4e6294bc04f252d078603092ac827f078409f478b83c21e2a94fc1b3253d57d61e49544a8830f9ca20540780d2501a95ac47b25694d4601f9350abe70f2c3b0542787b2509aa24c5f128914d3e029934ea7b301ec9ec556587a6102a19fc65d2ac9050e19f8142a6eb197c9ba534d89524d3294dc07d2535495e02a9256abe30fbca9655ef89fe180aaf6c40522be5512af5c1f303ea02cc8ce55e982f207da91ec319247951c61e687c72252079ca389318abcf0554af2c3cd03cd493611d924ca88317e4a204f8b9f2a3d5c7c187330e7e193cad78f931f162214aae55e387f2041410155e18bee1802aefc17b0e0e1552a41c3d92905518e18d9462abbb035ca7055db87ea0c640cd95d98e460ddaaebc5f50c0131e663c85eaabab06ac9a455d386320f54a4e435da24e1dac3b385d906ba2032006c0b1006e0032ae8c0f7026d573e2cc8604917f0bec45f55cd81ee0802ae5c6010f1a1da2ae4c59122ad506e1f9941aab8f0ff43bb55c583360fd41b955c387620e9410e82a8a8c70b7c17180b328c55706364871f0ee956fe281811eab7b1f3c45d875ea47301d491c548f80a61504a4755bb8d861902adcc3cd03d156de06381e8915b1c7c45655b587fa080aab2c04d054a08aa1b4c0350c8e4454336864724b600d44428883231647b421a85952ac90d9e1b4839706cd56ce12381fe8bbb0e542ee55b180661b9e32491148287050c37355afa31646dc985537580a64dd224ec49d269956b6020864f086956ae0368141039606b2ad4c335043155ae32d956aab4f0d5c11c482d8c9e010441655a586ee463a3f2c0690fc922a603488a8905b4d4419a882cab4701043278216a43f007c90f5281a75606f494087d68fcb19ec3f251b5837e46d2a07c64f281d4eae32793aaab435684529815514cd56860ad81571499567e3e887bd03215676087808cab3701fc13255998cf621a2acbc48b265d565603f8262ab27122c8dc5197a32e1d7a8c2d1850ebd1e463c892deab2306840eb52f785a213da414c82925ed1eee32683350f75563e15b81b706ae50449098232ab1b1f4c8f3558b8cbe55aaac4c4650899561e0db8090ab0b011c157415d86c22f32006c00d02b9560e2668810ab031c842c2557f88de2252903c1b90ac2481aabec65b0092128c2205573834255caa8ec1572a3955e63159578aaf729b40658a7eaaf318e435a55778cba1ab2aa6d54d27e955d61538624aae71ca41bb5571aae20bcc1778a7caae329dc17c8a8caadf19cc904530180c24c02a9bc0512a6d55b647d859111ed55ae24f95698a8a10f2ab3c05324c1559602f844eaac71a8490a55618412082c12f555f884a109c25b555d8cd61a4a3c3c7870869556e02f9556aab3157c51855578386023aaaac6510d5d554e19883591361554631686b4aa9f1e54310554d8fa60222aa5c05b03620222aa4c05d2521053e0a7878e896b02a425a55478cda4822aa2c0cb03d1550e21584270b0d55068b0875eaa7f1ca40d585888d4f1d5c35385eaaa7b083410582dcaa7717c405d80b30bd60ea40fa5539834a06a40155537868a544aa9ac3f5035607faa99c5f50bee30e2a98c3f5033607eaa97c19d03f954b60ce81feaa570fd40d381faaa5354848c38600aa4f54848c38602851b17942c44287851a0e4c14355258b625402a91c0e709ed54861e480c503d1547e8548e2108ca431aa8ec6fb0ec2480429c551b8b6a0d42a8cc5b50c2114e628b85950a71545e39183f70eed54560b6834caa0f0ef41759506aa27198411555118bb6132429b42e58e421dda170c2e5075a0b82a87c1970b7a1622a86c16f259153861eb94e0aa171c849755509a8b6476aa83c2690511541611d8378aa07213c3af54e78e5e539aa80c16f0aa553fe2f7914ca9fb230c3b454fba23a1da2a7cc3f10f02535aa7bc0bf03dd53d613482ed111953ce1f69174a9e31e0c30954ef8f06104aa76c2ef04d253ae0658288a9d34b9c94d8374a96752cc45a54e783420ddaa72c3291019538e26280bca9c305b40f754df89fe22f2a38c14d28e14f061e4943b0df61f3c9e052998c5e4a62a6ec5ef06a14fee13493faa9b71ba429354d985de5182a6bc3cf082553563c08614a9a720343f38284a8d717bca35432d865a0792a68c5cf0c2d533e06484d4a99b45bc0f2542f8bda50baa65c77f2321532626a85d70bf9531e3608766a98b03e417154c387a6104aa60c4ff0bf952fe13482ef051152f63be8612a9770c5ca5cc6fb22e5) (ReplayFast.packedGroup 6 0x46dc44286930a121394b3d570184c21a7439e8c2d0b3638aab58c3cd2d615a8602182a6ad1f048436e87b5112d58161f88412a91b0f541db968f02e248923e0c84b0f81518e00981aca2a70c2c891480b86324f541ea96a50e02202a523c0450699202eb3486410e4e09041ba423d834e52320e2c3ff2d6a041cb5083271016581413881c507aa087417f82a922ba036411e86510d5a1d5c31b86390d42518c8a993d507f60bf452356678bf2526ab02c3c12cce5812b5ac3c12ccf0bf4b595605838a0f54b508327020e202c10e966706324f541a3814d02f60bf41e09605116a22ec1b788232c5a101c57c8bed17be2f941ee80870b421c8cb5a81c6adff0f04a4556fd81b20a9a8abc59522ad5bee39496f983560ddab71d15d07620d1ab17c5f12c5d071617e81c4ad2b0c64b5288130eaa5b8ab45c3df070610120e2c1c52d165a840e283e30ec65bc440d87852d420f047d496b12d295a2e18c83e30782101c40d91292d155bdeb7981acadeb5aac20456afa4321bf20e2d193038922061fe8880838b5abc10e96a107aa1d4c1fe81ff22ca5bcc0e283190e460edcb5293d5068e58c41ba82750e0e1c043448641002e05fa0e2c3d5043a5a841fe81ff2de6080403996452de206b439081c4ade70c6c0a08346838b0ff40ff818904020714b1856f18812101c1df9694838b5a8440d81c52d2a0efcb58569595b60e0c5ad41c5903a0dbc40d81072d420c9c1e0880b2d6213b4b4a8adb16da3e640a681c908de0712b77c7210e6606b418d8348addb0ec41a756eb81ce0b22b74c3ab06365b9e9278200857f0afc3b356e5a31e4ccc27756e38632204c1f9875704895b862de819d03ad5b7e383817506995b761fe94e103fe080406c96db8326493ab6cc70504460d3213cc2792ca9593eb278586adaf03941fe820109ca3f5ab6accdb0f6d59aeb3595b6ada7031472256d184420d1ab67c22106995b360639112ad970eb415756c9877e56dab63c06b00e60752a48d491080d5b16b0c8bb8ad871c2c2de874aad43464cb5056c1ac1e2d6ab5fc45109e9518e1d583b128c55af63e382f71036101ab5dc20f2ca55ae60ce95e2ad6f45bcadc56b583120ddab2bc6cd2cad5ace1f19616ad6344a43e381e7263205343789662ad5f2fb4b56d1dd2d57206cb54d1292d4f0f043af56698eae59a2b52c3d504521c141a4568bad161d72b51c35d05891e763ce8120a62b066498a56a1a282599aaffd5ff2d3f2e1cb078b40ad3b09a4142569b8782585ab4cc50922595a5eb3581e6ad2b591417e83c1080e206c89483c12c0a598aaffc3e1059657fc8ee569387fa5a460738200ad1f0f541db8347044e4892b46c2290e0a0d32b45c6f127a95a263919630aceb59d45ce56878326147a927c103249d49ae2d8851b24d50afe1ce82bf06c55a165d382fb17b22236134888cad070c6c8a95681879a59e40f3567f8e0a1d32b2ec1012cb959f61138171069959ee8168f4906ae4232b3cd16f263159de3f587caaceb54845ad5673ab6e2d02b38c5f30bd559be0b28177005559ae8af8406abf3066caf14a4baa7207fa405d1931496202c1e082fd2bf21c8cb3548819102589e03a8200abf30bf41e0966b07ee47227c5c5b92bf1202e8c99627101659bc38283c107aa08a41a482fd063259aa405ca4b2c4e464c4058f8b2cdf0bf4b36c3c10ebe22ec41191dd2c322e1a7c5c7730ede1d4c17e8f8b2ccd59aeb2296169f170f5418c837706ea01e410e93d50d3a0d1c38087412cd6557c12781cb1f1559ae344820b0c8259a613a83b69f17050434e845d04ca028c1db9225084a3e2ab28c69d0e99099e13383b69017202c34c96510e46599eb2289a9878226a2405c80b2ccb0bf4b1b480b8d3a202a4d4c2fd2c2d202e1ea875307fa571c8b2880b0d0a1c8439189a90ea21744361921f0c8200a44f68a3f126606b41c1818b1e6d598e10e834c93531a141ea875322ca0f0437886c30c820bf44d4949123b9598631286aaacbf0ec41d38348acbb03ec015565b82c200aab2cc31d0ddd1e463c89350931326244c68640acaf0fec08291a0859f1c84167565589861aaab29c31b0055594638287488e5b02fc0fb472b8e5a1caa3cec79d1041593e2f284eeac9707ccb2581f4ac9b0bc417b8b86ac8b0f84b22564b8096037ab24c1f503e6012c91d564785ee5862b22c3df179d590e059915cac830c741db560dac1a0d3ab1fc3b722ca09d4320563d80f22202b1dc04f238558e601081acac6f0c4c7ca5635817209f2b19c227055558c61fe91c8ac5f05ec0fb46cb8d961902b13d627149558b617891dc8e571cac32055eb8be257aab15c69d096d589e5fe83c105fa589c5e19629a9124772b13cbfd05fa0f043af88bb1046101c1ef8bf32c4b1c8c975562387be4582b10c8230809587e89e92fcaa03171ca80561d8f8e56da525ca4b1819586eb078b7aac330f048ed888d11760e644118406ac2f5224203561587ea0edab08c7eb2a0d51261eb9448a257140c895875ea21705d42ab4a4b98760f043c282fd1fea291c5258bb92c1e2decb048b212c22309ca44910aac2744a43af561187ae0f0418c83490cba1abc3af87570d4a22ec1db882307ba101ab07d16b22de5482525cc3b2c12583c5904a478782292c52387050e02581445c88bb222e208c8ee840717da)))) (q (q (ReplayFast.packedGroup 6 0x1db6388876c848b0c643828701048948363ab920caedb069c0d1802aaed701e416e5767817e538ab20c7552c815d56025804d06995d1606480c716614f7e05c93deadcf148c2f556d187ae05dcb68566da2b25b9a86dc3bd080d22361168372810b436cb3682f5111a021417a96ad174d59b60428b8705f6436cb368bd8a1b7436c3bf9754a1b75d543c283ef2e8a5d9c1eb841105d2223486d57698d82369286dc3ef010a2ee41f490daaecf5d543c283ef2e8a0f5c20882e9010a2e1c1e5875f116e1ec40428b870402039c06495beaecb1bc40a68538a8e713cc27a84c328e55bee1fa96faaec717e438894410b2a145c0c594a2aec302b413057538e0e17c4ba9575f868e19841a5575d8c4a3e32baad755010a041c189964d1f295d6e1fa8374aeb30f5c0bb834d009a07bababc07b03595d2692e8760847b0fd411e561586325852b26d64d2e922f62baad74507ae5c3aba9c17b2e815d460648286ae9f097c132806f23495d361349732ae9717e427c94d8ae930bc41768ba6ae8f59dc1445745ab6e02145a094f516615cd634d8260911f2cc41e5826905da2dec1f486c107de223c16496130fe5223e36083cb04d20bb4073888f224e5a8cb338b5b2e622dda447c7e7111e5cd2b51c3e90fe25a8ab67c1712d9d52c61f18406846308c411794b0857f0f9489387fd057e2032ba1c77f2a2d56de1e6973f2b6d5d062d79130ae7f0f34ade573d87e21dfca6b573b8f0a3e52b94c2ed04d20314b9456f986325be2b9cc3e92e6f1b04164573590fe043436d572b818a09a417a972aae670f2caf9925d2c055cc60d58202ae5f0f941f48c2686ab0d54406572d915e449cb33572baa425ca63e587eb10fd5c9eb608b9ca2230314888572587ca077c3e65523907e1ec426a811f097a548ab91d15f08095c8628a8fd6a8ab140c17a83e90d825152b8fc69104c15c760cc81fcae37039c08f5719877e5c5e0aa81e6ae2b0a641a356a187aa089cb505713802e00a40bf570f87de104ab3cc6890d9d4aae34496690d9d07163608b40810b02141fc81c4a297034405e4247879a56da0e2c08507fa452c0e292ab18762f6404283ab07aa08749ea83470de259e4589970f049e1e143608fa91bde3fe40db86891e3a01e4123570f838a4aac5ec878505ea3e52b3cc16d2e1e59e45b2514b838a4aac61d8bd9010a0f741d683ab07aa0fd460a821d068e1e143608fa91efe5c247fc876706ae3ffc94c86850d9e230478e87310d425ac42c0914b16ca07b43535711a49e07f2b87c14d02da57945b2570d8de20d22955c08507d60eb41d583d506164aac10e93d50552196420b873f04ca01bc9b991a4ae17148438d87012cb14aae1858085075608749ea92ab04bd5c267bf83591f5102168c98084ae0f16f42c5570588c63852b80c4ed0b155bce1e69612addf0c641b956eb885e429ab71c1b51b955b760ff80730401589e1ea817701b207baae0c8af224e510273fcf6d1cfe0b047c7554fa49e07eaa46c5e109ed0af61aa82bc901711442774085838a0214a4683d5038a10445058a0f1015523610e948d2a9e099434196272349553e1ea8411291a282c507806f2a9e07fcb6d821d07aa5bccb8195c104015b6e10e964387aa011402196e2ab8354e49129642aa9f0f54208809f2a9d52361ea8411291a2f62addc0430159553e5058a0f0dcd523610e825f020e1a7461682f50a1214547c3538d91825102888d5b922220472006c53100194416ae095bb0ef1436e36090138a0644b436d8393111e08043f896ea9ea70cf41db4e3b8a12048215ec3e506b20af49c64e37844e0d32504c2752ca91b9e0ff96db0401028e1ea822702ee0d1a042c0a3049e09440e2830b17b2283c10e83d51c763d4c61d87850d82021418c823f04820d1cb3481610d9e36c4a464085838a2f6461d86c10f0a06bc5068a0904fe0c9c60a918f2dde38dc3a785bd0ba230dc6168711010a404c88286e721b53d4e3a988812ba60c6411f8161291938ee051824f04a207141858bd9043a0f54b6e8c3b0f0a1b0471d8319048259a43678ff89c772f6461d86c11626283450483d504fe0c9c60a918f2dde1d3c71b8087185a16e461b871103163d4c03c96f69c6f38bc71b8df31c3a38ec32486890d9e19b438682150d3e553ab77d237247207eab6ec30b1416283c4058880a2db0c6439183749e4716f40ed40a3838a0c2c5058a0f101607141858bd9043a0ba460a8f230d82028c03f82610d221a746168509010e1b74589888f1122449cb58944116ca30dc3dac16d2dc1028e1858f230ec61e140e28bd90d8230541f2821d05d245b43c281c5043a0f547d48f7f06ae3c7410096f301ce028c3da516d84c2381c6fb86910d3a0d6461687670a1245b2791c1c50616282c507821d05d20f5461d81ff04025bcc07397011e465b745b296b10f5e2244090807f04c21a4436f4f23838a0c2c10e8c3b04020f540ff96f32e02039c0398bd905d22c4c79196ef23921ae4b8287b4ae0314240519700912f1a7413047b582421ed444b86daae0b01fc043970184c21a7461640a39416283c2848c2d0146493a791c30b2b8e1c8461b8c15043a2c4c0c58f2304c25c0434e808718593c8e10e83d504fe0c9c12d8f232cf75bccb814f239e4608c4b3d570380da06b2b3dc0e52b6a3d3c78f8649042a) (q (ReplayFast.packedGroup 6 0xbfc208500385ea56fa3b6c5f90ed938ee1df85a88deb0f4418594ac858f0efcb3542bfaa6a30da0e2c987058e07140428bc317b22f3c1bf8b41077e0bf4b3941c5858e1bd44c38085038a2dec6138c0d18760efc1bf82f10802206c3e397a918924fd459087850b920efc37a82f10802206c3e381e7225238ec98c86f1066a1d4412b9002838b261c3c2908d058e1bd491782f10dea021415f8b4f038a31161e3945c857f0efc20388191036449c89482bf26321b04b3386f10ece5b0c60442bf877e101c40d91290f8e206489397a9057e17242de8c44857f449c1df81df25560c5c1bf928d057d4aaea63928da6321c2cbd7522f85e20214b78881b225244945a7916f878e1d7a892c7c72d9142364c3908ca12f5ea48b794a4a11b02145fe8b65078a407e17a9798988b599c6224e3b85e25ddc71d962c9cc70f347314f2d870a5c8c9fa4b73843e027c13242c7858e2dca731c8c111920cdcb104e3b866e206a5b9c9872e761c3617e82f517b10b1e4c3808505d21e141638b7b17da303461d83c723ba206c3e39129066e5ea40f393f5263231240a68b21066a17240cd8e62858f261c0608785058e38ec14f8ff4858f261c3c282e9010a066c1638b4117862f641e283e3080e206c3e39129066e5ea40f393191e5a2f92163c19b130e0ba41fa80850e1a2ff48ee86c1103207ec89387f101ce599c1638c09045a156a386c9870e1a066c3c282e9203e1b048468b6523ba206440d91272252599c3b394a516ee1c2c9468b72a11b0f14360819b05d20cdc460881b2cce1d9ca58870b186e0de42de82510e9d407e0cd81af130e1e141fa83530d82425c0fd84ed09ca42148468509254e407c1288249049e424c80195b11c0d3cb60a683350b92398e801825503b138ee4c380c1010a3ea471d8bc315f20e145ec4e3b87ea0d4c3608ff903fe080427684e51f923f5c28492a71efe0dac9554bb5808603725d8c6230d9d261e43c80c0911f0fbc208487986160fbc8b3485f831648b2401c26710190c7e18f8376900316bc94547cb80fe0844b8f479388de19ec8a2476182b638f2136c25f04da098a16bc0e505ae4b82387c6810c811c361f083e918751be6a5f96772a891bd6b978bcf07ce2fb22d4d4892c590d8e0cd9504866f0f3437a4159863e4932060c0c102b22cc4bbd961916c90566bd88159066e0f34bbd97850812587440d4337af0a0dfcb93423185b24f7a0acd77b07ea05640cd82310e4656d48e4950506f2039cbc286b9045a57fa118c3cd2ef6041cbd8961b2f0a52c440d87c72252079c98c83332bc60c4cbbb4159aef65e14bd897a30f8e206c20483852ef905461f286c10bf248ba060c0c102a20214ba182312f620cdc4478b4105f60c1411d826f02b21ccc39d87390e522b6c12f826316ee495c023951d04562dcc32e8557207e418c93081bb1e590cdeb07815084df08ec18283ef224908c606097432f6a08c44478b4084db011ca89423181820544a9087cb0fd60314b4f82ed045f09a443f415182a22cc20acc19b258905460428b91078a4504ade97a2818302148c9876116622e745c8898713162e1c0ef83c5062e0f940ac877f177203045da95f115d25e8c3c981530f8a1f2415f94b92f3e3b1440687f90e161c3c3868bb10df209bc19b88790b5e146c3e88589042e00b493040c18d820f9418b83c503be599c2fc87111182230c893922f0f8e44a440097b304da09bcadc81e726320d8c0608151046105665ce8b87010a2e4459883ef05ea398caf88417176a59d444080e52b8e4b840ff870b01ce06240ac822f0f9e22ec98c94a50de20cc45d88f6b0b92095c3a8422f878a079cbd4814d065e2ec42e4910d03ba2eb4276825504b63d747b0846d1ec505660d783e5010a2e4418b83c503be262c4c38f6f06ca08bc3ff88030f8e1edc3d881e72f5209b40a681591762217c2e48f9d03ba16a403f8e3aaceb2ee4b338fa9224e5eca731c08517222ba41c08e628ec3464c042876117865cac5a74761a3261d843bf969f111e5e74b6047618796464cb3a8317082e0ba4b928b41111e09a41f280e525c21ae407382c90fe61fa489496d52d3a0cc43b05725862e5c94b4f5675979e2d6cb949674a45b0f9c388922d28815ed618284168f275df41c0972682b305440ac87928a3b0c8437f851caf670f3404287c5115e54840f3931906662e42165c6c1212d0b1e1658399058d5ec60428b4f2c1e2e42bd7c6f10e955eb60d0928c8deb1f1c89481e706664c62118c6f50df208c2b39cbd92c8a100440d87c72ce55eae19a9318af530f140ad81e6a973056ca5c57a790365e961ef8404af474fd4a908ae8ae8b01140be4e63820e0384ba28e62af4319fc39854c7984e5cbca63579f95d2054c8b9579d862e5c9613483cb2e4a5482bcdc7030c815e6628194a0af2f008c00a80dcaf2b10ac2128550af2701340258346af230ef414246cb8d8a1b2aa31d78928c6037abc7c4f708a21452144c3bd05115e36007817eaf170d2c0288348af13006400780de810b464c04257878ba212eabc2d60f174d5e0e1c1948aa8571364a1591daaf031e14bbfc6251fe95df6574960f15b5586eb0d8bb8aef70bf417d8ba6aef3069c12157778f0a410abbac6590d5d5dce13b94e2aee3083410582dea4bb130c9ce428ba4ba0a2abb7c65d0d5d) (ReplayFast.packedGroup 6 0x9e63638278b04f00cc7af47db80d21f6a9e5c04127950d761f3835caa070f04a81531380e64c4aa74c07b29d16096c128c290b3e2c32c12c5a30b3a2c3ac11cc350b3e2c52c06c3bf3019608607b8138b03f1ca42c247c38bee1f0c300581d8af2601ac0dc3e307c20f7c5e858199c1a11d47135817a67e0d1ac0ac3c903d1603ec078a230b222872113c171044e0d1ac09c68b0e6160462e885bd08b5603e2cb859d14616036b9181e8a74705849d1580ba3b629f2c04c5e909e5601e03d845aafbf1a3c3204abdafbe2af213dc27b0d5537f66fd84631bf9420e83d846521055836b06843eafcb5f8cbf258058bee475ac01c3bf23ad5f9670697e51c4d6006311845aaef75dec46357ff85e20bdc5c457fd985e167461a57fb87560802bfcc3ab07460d22bfbc16d03b95fd6010801301bd5fce3838558afcf0824bf345c78b8e12e2bf8c55f08915fbe2f484eeac5f0f5cb1757ed88fa429aaf6c3c92bd92af655e8a58afd759bc0f957e9877e07a2bf1d7e3216a119486657e7841a0aa2bf2c4631c2d5f8e238847d21395f86973874ca9630f04a5857df8b46167452d57dd80be490abaad75524755f6e52b859f15694e8e29193a2afb35f6459482f116455f6617b82ed16715f5eafa87cf1176476a736c2831cd95f568dc843d1cf6197c1a657d38442014c1a657d196ce031c55d57cfaf9e2c3c2cc8c30af9f167c2c88b10af9b0f8ca4857cb950e2a5c1758abaaf9317dc1f183c12389583602a960cab9717dcae557c787ae05dc02781eeaf8b0f5cb5d834b06920824b37530384124c0abe1c68d246e56cabdcc2092f715f0622080150c814e8e18d93a2aaa3188caa857bfaf260372bded63107fa4b9c0ff563f87aa58fabddcf891f961b5c7ec565b8096596abdcc20b04b95ede86290dd08e2387aa27c3d5289d5ed67ec866d1f7d58ee32d963aa6cf1d4c18c9366af670194ad357b182e20584927560d87aa013c029960caf5f116c3178526af5706742dd8586af3b146c9ce84db0b0d5e6e1eb9653a2ca594c1db578f85760adc7bd577b908a180aa48c3c1292159061eb86352c6a5902b9bc67524e55cd62f284f6957b167c55e44878b46021c28384868f3b1e7420457318bea15a2b1cc0192c715cae5728af129ea295ab10c5f1284d570e07b952eaa4b03dca9846ff8dfe5e6a8afd5f522be436a9b7c3f52b99463607b92e08df3032c37c42c5878e0b123ffc5c902e607721b2c0cb050d0af6a1982bd0182545c5578aa30ffe07141b247ff920223f420c86c307e21ddc1c08a5f0ffe22b21b2caa314e6545c5579191152a240447e83f10eee1c2c20c86c305ca22b4563836514be1ffeb9a82250dcd0d960ef83e5062e062c1b287ff2c4246345425281858a526a3f9c3ef2b990af615e8416859708eca5342c5a2d21d7a15ec3ef01820c44185830515460ba40608a85152a09a456583e90d820f0c16595bf11821fcca4d96672e6e0b142ec8ac701ce0af4b988aaea03f0c5cb1047938be25492386c03525011b162f881f48b5301e48d242d980661e4a14ec3c10b51051e1e996048183407c1fe81ff25c2030414e936f01ca571c3a9972b0e1a5dec36282d907b245941db836d028e589cae1924f0c521ab2b95c29d203e0394b9592e0adfb087cb7e572f8be2154ab95c4e50a06417a14ed78f05d2407c07286b907fa03043a981072e565cbc97081ff07b20a748b2979d249e5e8e06c979f82d607babced6d5141d5cae80f83fd01821d4cb9596dd03fe0a74bccc3fd2a2e0b940d6429d87b2051c0a0829d03dd5caebc7901f020e5cba1b6c36d2e555e3e0e280c0ae6b571c38c914101ca4b8499983fd0dce441404f9734af0b13b427284b0aefb197c3845777864a0edab97c2d706255cae0a386eaa99b088404f825c8dd71bac19251e984d20e8272cce5906620cbca6691e8ae531a6c04f822504c150e61e29438ae4f177c9385725832a056289cd13928815c7e1e0837f294a5c768a791f2adeb02fca2a55bd8e0e51920a8c26902a10b2e16595bd212957a62f883d901b257a2b62c3ef03fd1db61f3876c8eb70f0c140833106521d6ab59d5c505a254c219dc3bb0675407e80f96b307fe0bf4b9d8085181a0eecb6282ff0b522fb2b62c2fd2d895bc65e1837f179d5b561e0945cad870bf4b7a56c1a9121022b59d6b5203d5a7e1e096b2acef1c6c2908584aceb17c49ce5673a49e5c7401551fb8d1647eab35c1570a71588613483c30f6d4dbe1e9936eac3b5e3c279561b802200840c155ff8b72145280fd01f018156fe1e59612ab7b45dc3508bb0a03f02140e2919317fa0f1c61d901f17b1261e3728708838b0f4cb8740c181820714b2b898683cf3d64bd581e6a97352e49fa5545839e07fa4c3c9872b6e2d945a082f1010a2d3c1dd9628aa7b0efcb0b551382a605f4761488d87ee1cac36191c8873b0e7418a888d0585531e3908800a9730f14ade545787020d929efc3d10616515a395c6410e561b248e45171ade6206a737c6ed0a460c92190c32106e90ce618b83389b770bfc11d83f322e11bbe24b80ac8a4b149437741199cde046408d8dbaa5a70fe4082953ca58b4b4c12e4e6f9cde045471241c5a3260712955c02100260372946c02101b93a260828e88a11b0fb484651738df6055c8b9522f85fe09c4082941aa11b))) (q (ReplayFast.packedGroup 6 0x1904333868726ae40363698d649ea319743308eb70cde349275bd3531b4d3a861da83af1d423adc8048f5105660b7480686d709ca347a806d3530fca356c6bc93fd1ae21d046c04f51a0123d446a48d190dae352c27292ef19154026336866f1a393d463ab87531ea21a143674f51a6a63d448048d6b1b664ff46cd8db78e8236da804c35927fe191c9538d5a9ea334746e58d1a9d6f011c3ab87550412109433186410d0a3adc692957d1e3f1b5c68f4eb79d6e3c7c36b8f51257e401e6ba957d1add3d467f9957d1b193c7e36b8e949d6f3adc36b8e789d6f129c2204ea19d423ace3698d769d431b4c6d28dcb1aca55f436b8d889d2b3544abe8d4a9cf3364cabe8d829c7335cc6b0846518c5389633d81e11c0f44f4ad145738c0e15ca6fbc65f226137ce27f91969b97191c231925a9a2b0f4c0f74b018a5a192c37e48998abe19dc38b433d867a4e023c8c3330f21201e26d939c8afb0f84179840707260b221c5c6c10fb1086e1e59196823300f4326821a80071ce4001811904a63dfa08cc11908ba612439e87390716381c85c93051c550e2e39c873d02321874859984f0006612439a838b0afa0944818847b1bed1876c2798551c3915f639c873530920464001873d309e42cc1c584e31bde00d423d985321fa40c48339411049a1e8c80691b7277d0e2e86190251c264294126825109c6401c8278ea1006650443e993be80071ce408c8fbb0e721cf439a98490232000c403845d08c20e2c9738fc887171ce439e873530920464001880708f60e2c2be82591bdd0e2e39c873d0e6a612408c8003100e118423d822d21b243bc7a88e3909c60d5c03281bb04b64cf475b907109c21ca415b82e104662bbc3f080a5238e2a2c17e838a8afb1ce439e873530920464001880708c214b42be90091e820cc430e457d8e721cf439a98490232000c403852d0c9611ec2be804106624efc30e87d10faa3d246eb913b1136138c12d86fd1cf23cc430f81e08afb1ce439e8735309204640018807045a345478f8f5f1be60d5c0dd84e304b64cf474a900109c21ca42be82b709b60b845e585eb15de17b4052961c900f08b422e90b921fa4394403984f1c56434401a930525ce138c7a5985306ae615ca0982572019201e12c825b201a419c02093bf0fa244ec40392e721a219ec03481e12522617a403d3bf0fa244ec7a5886706ae019486894130466138c15b985c8007117427c90b3308e096412d8253267a4b9c2ae8899000642e487e900d20ce3d2c020835700ca4efc3e8913b252208cc87d82b709da3aca001c4732186401cc228f3f100e0d5c03281bb0f7a000ca094899a04a11cc818411988ba612439a873d0e72616c44c8119160243f48188253049a09448658e2b201a419c9739863275e06dc08d805b00a64fcc77f4b018232117423384811b96618471292e730c606ec5804e2584b209346fb4dcba196094c8134b01893a120422e8df71be64a6c9d783312fa6014cc2c8dcb03b244c4580411988ba4394877902d04a6093412890cb1c4a609c7af905f25ce4ebc0e193bf30c6013c3eb805b02324fba44cd85b0e7222647eb461d8376187244cc7390e7a3f8c39c889908ce3f2244cc7390e7a1cd4c2d98613086117497398633092127444c8e2b201a06dc9eb85290c3a0ccca058efe91331ce439e873530b66184c21845d25ce618cc2481bb113212048dc8f5e9133127439c873d0e6a616cc30984308ba4b9cc3198491be64f5c294861d0666502c6e5461d86ae0e24403889922761872c30d0fd21de120424e8e38b0871ce439e985b08ba4b9cc3098629133202440388992276610ac31cf491e96120424e8dd6b0c361241ab9860b0b361640ec850516056186c24845d0d361cf439c849d088200b402998592825616e22e985b09c64b9c0fe585ba69a616ac2eceb3037639e2c2dd85d30b5617e75984e521f5617639c873d1fc611bc7e4585b8e7237ba8f1d1e32561432ec2d90cb21a211ac87250cb88de1204865585b9c5638942338e1cb0b3616471581c11b9561660e181bd1dfd611ec2390cb214a11cc8684f07865e0cc4783585788f600d481890672b1e3d2ac2ad0a508f64342c29ceb308f63a82859d0b31c2638ac2398e24a167614c240847b2165614e85c847721c961460199412b09f613c71584652171613e230846f1c25611ec2390b908be4392c23c44708ce611a804d0092019613603580acb09700cc04658498e723ea290dc67b2435611e85984612195611684090c3200e3cfc81281bb06ae0cc41c458438dfa187c9d35219a4320862772c3351dc96106020821ab07f1644aeb54fb87c617e4a7d94b0b07b17b42a8583b829a155abc6c01b2f19381e70381c308f64202703ce131c0e11840dd8e1d25ce375a982c465036e43449738f4aa013402423090068a7317d429c93050bfd292e1f78a4ab07317bc0fb51318bda16ac89858378022003c05087feb06b173c924485f862e217ac19c50d0c2160c617c90dab05f17dc1e0860310d621b48939129295e1d7438586f10e99519618c9464b05b0f44a56582b87f24b840ff81932cb960a61e082f92912436abb9c6db0f3621c2b43c2f9080556261bf8402a967529437d94b2aa0317c4a80555b8066556a0b1c1632d0d48f61eb923c8d8f00f4ac4452581fe5dca191c3230a49) (q (ReplayFast.packedGroup 6 0x331668f8d1b2b263472646c757191932fe15d8c9b8eae3194646c29b2edd3226320865d18c9313e23e93dc93d3363c2388c60892f0aec131869704120ecc1d783730576098c32b84970eae1d542f390250c82109c2c68c8d0e861d1434e8c89193632fc6c089e908ca330c6a38d670ace21d24f4cc59189e0d642b389e8997f31ac6be84651ad5326e62b8d1d08ca346a646c42719021a74644c5e7084e16341d983af06e61d4c4f08a23145a1c446ab8d2b06ae333a640cc8118c235c42328d5e9903320462d846f1ab53206230847b18b9125e3ab87550ea619fc39886410e7a550a15dc7570bd2178c104824b04aa0aec24b8cbf1936320464484270d1647ec812865d194a13846464ca59b62357c23a8d82991b35dc23c8d62991332041d983af06e61d543a985e70b0e1cc43428c891d6634ca644c46d1aed32069868c89204a0ecc1d783730e761c946408d44991332342318c8899031d543a987310e761a146404c9b997e125c15d845d04aa092c12c83a9075e1d4c6648c9b194a345c6628d811d43183473cc4110f0933162318ce09937402422e8c93193635c49eb8d491a3a33146be856324e64ce46554db188f211fc6ae4d4b99da11fc6744cc9892e09546648d4a9b47198c9a74d4b99d21b5c66c4cc9892e09542708cd90da633d265fc2bb08ba092c02383af076601b465f92e706ea352c2bc91eb21664cc466498089a97352c15d845d197e4b9c213849704aa09643ab875504121d3433086410d0e368c23c8d769b4740346984d4b997e125c12a90250d0e352c6bbcd370da636526a5c3b504aa32fc812868705761174023866323fa4b9c24b8259075211fc6bb957d25820ab46a54d779a6a1b4c6c44d4ba3aa08aa65fc2bb197e125a691c7250b0932fe65f8ce108c6339268bcd1708d211d46ad4d179ade118c6ae4cc9875e04ac1004cbf88ba329602386630881326e2368c9988d239e2649cc9308c611b46af4c939ae211e46ad4c8d8e763602644c73b1ad932063698db0892f096467742bb84b20aec64084971ae5320615d8259204e092c9ac8d22892f0aec12c90272276353c1258d2304aa34e424b8cc90eaa1d4c6408c93056e01840f082330126199c1a98ca51b45320612c824b04aa0aec69c8427204e44ec6a78d230eae17a42f1820909da368433a82b9046a32041ac91fb1b45320632e8d9e892f01944338357252235cc1198f511b410aee81391ed2276095412583af0766322415d8373092e19bc9798c8d190201949d392911916354c6a692f509da3522640c7550ea6179c6608c811932333c64d8cc50b0e01a439892910d0a333264dc7570bd2178c104842723f619746654c99998e0d6495f8c9a991b4bcc3378c8d1982320464c8ccf06b24ac464dc235198a0ae42768ccc99334c3490e8cc4991b19bc9d392851aae4c3490e8d48892f092c66a42bb849609548138c891d4222148c582bb0cce19bc24b90088577092c12a9027191244ec3aa87530576323497992fd06a6326464d868b194b160c3984c9ba3da44ec94892fd06a61d543a98c9b0e621a1490e8d76993715742278ce49933409c89d92911932322c6a984ed26b2352264cd02722764a448f68093193636bc276921d1af9323615d824b204e47b4646844d1a3932361258255204e322475088852316125c3438ca4892f0ecc1d7824b092e0dd421380470eae1d542f185e7041240943208d1b0cc2088c6949351194656ac0e581410af24db224bc4270eae17a42f18209197e47ea15dc259049609548138c891d4222148c5913b0eae17a43aa85e30ea6082400082bb092e109c345930d0b064b9c8fd90250e6219841a98c8d1a42346c9478d28991b4bcc11a82b91a2e3244646928f1931345ebc28cf4892f092c24b4c9585ea295a15dc24b0576125e672806919a90aee1258255204e322415d8c95092d32963698d26992b138c78f84e3192a325e36b8d4a992b0d6436b8d8c892f0aec1258255204e322489d8cd525e6326c1ac8c8a8577109c1d983af04960dd412a9027191244ec3ab83b50eaa082465282dd092e0aec97982b9192e1a1c320865d19290aee21387570eaa082464382bb1a4e1a1c3208cbf8cba349224bc2351792321c24b80a91a3e044c5454ca58496409c89d8ca5046a3352652c24b19aa092c12a902719120ae41d983af06ea42cc2f38ca5092249c427695ab1b2a35949848cb2994b096412583b3075e0dd48598427008e1d5c3aa82090e9a1984320842708ae1b9c8d34c89a2760ebc1d98d171a5e19bc9618cbf205a22148c5905f06ea350c1ac8093256208d40308d3319123294859c49b0af2073c8d34ca58ea634dc6528d31092213b460e86c11a7d32960008047261246bc9478ca50a5235041a281cb247d417e8f687570bd2178c104921d1a6640c621391fb0cba34f2816c66f041240b2813c255049609641048883204e34e468b8d2f0cde40b69a98d41205a350c81887371a6d40c633793531a821d5c9fe8d310dc634f4342957d1a7e1b4469a502d8cde4d4c6a086930c8e34f46989025250e55f469b8d35257e1b4469986871a7d409e4418255049609647508ceea04b1d5c3aa8209084a198c3204f51856e13b46494ea1808e1d5c3aa82091d42109c7a886630c821a1c36986d71b4a565c6c44f51884e1d5c3aa82091ea2) (ReplayFast.packedGroup 6 0x1e4641384aba3da552a226cce508e2314a166cd731ac2117c6c242bb9ae232646c74005876a0ebc1d982bb059a0934124800508ba12ac347929b204a1e444548c6308ee11ec6c2844d1b1d22a622e929b0d1e0ed41d783b308fa11e423a8c61089a317a3c8c45d25361a3c1da83af0766316c6b08483090a35746af844da35660742bb95a4800b0014255422580b606dc627400584120b34637865d049234f410482cd18de19740028d87089a1b4c2708da4800b00141668249049a0824112866118de31cc6b9467d8dc21e42255c00519c9089600282cd041208943318c6f19c908962268c6d11520b341248c750cba08941118d511ac634f46d38eb702362214444918b0f4e12ac9a89587012214a4658867d199531d62268005059a09241048c6f18e71b5c6994c6f8eae1d5421397de98db001416682490eae17a42f1820918da1b5c3358d332062350a636c005059a092412687551a7235cc6cf86d5084e1974ab18da09153001416682bb0eae1d541048c5d084e1a3c6444005857600143ab957718c91c3e2bd88a6800b0014226c2cd049a33ba002c2cd04921d5c3aa8005084a198c90a8757089a1b4c3568da4889b1d5c3568d3c867f1b5c3688d3e800b11c402f82cd04921c3c0028d2f1a8e355419f8221043a372c01a88890f4e02340838115021e31d491d8c8a800b017c9218004867f19843aa87090a52372c8bd84aa800b1c3c6b38005035e070c0de81b71abe32a46618549236500163878d6708e219b402f844d106e1ea40478005006231dc6b18ca9068a0cfa453c7550ea61a341b887308e1f11c4336805f198912ae323847d25710b3625582cd19dd19f60d7923e8caf017408493b089571a5c10486570d0a095c387867d05761d5c3aa90250c82229c6ad8035095632043a28d80895734cc25587391b0112ae68e805d075e0ecc1ba8d7d24460d643f189e10f4e555c0468d71023612ac6b748a7875e1d4c1d985e7114e1194454837518da1a7451689e106b21c446968a230e8a1612636cd2b1a860ed41d7869d1a3e0b7c6d782b9133d22a645384650bc6179c39c87350e7a1a742a88a1d1b3a14b46da48a7914e35ac39c8d6c914f346c91187e3106a229c6af87451ad91c3e166867d0576082463186570d2e409462d86850e1e31ac39c8c6c8e1f317462b8359254e10b4640874518d91a163ab8755084e1c3a166c2bb0d22098c1668cbe8c3f013414c8497824e48ea166c2cd05761a44131849700be490c30f4497859a0aec3488263092e187e6468d62892f0aec34882630c8e11f424b918b110a4ffc6374497892e19f44548c7308fa191c95c85290d0a1e9c444869327fe187c6948c7b0f22328a342c4970cfa22a4639847d18fa1a1463f8d2926a2328a63fc47d0c8e1d543a9805d0472313c1a981bd1a8a32ac2bd981298fb191c01a847d257214a424b867d115231cc1048051028231ec02e8cc90472313c1a981af0306088c67287570bd2178c213975723f615e46cd4c7b828201443ab85e90bc6082468e8d291a56109c95a92e723f634842e88223030531ce23e8647075e0ecc385866b06ea1a4c4428883231644ec9118d1d1a5201ec95a93511a42328c2bc8141039a06b2454c47d0c8e1d5c3aa8661115219ac34988851106462c89d92b9244614a4384821d0d6a3492454c66108fa191c3ab85e90eaa178c10488a9084e19048fd86670d262214444918b0f4e4ae43428529068a1c22454c47d0c8e00d468e8d7d27fe22243d38cc90e6e35c2342cd2b196e01740de8c4e859b19f415d869104c631ec64d8c8f18e6125c4548141059a1a1463e8645191a369a63ec02f08e24ffc88a8889035e070c3d387db25f601cc6484c739152153c9f1468585761a441318685204a191463e8da705325542342c67d05761a441318c7b1936323c45482cd08e24912166c471204a34840e18c7f005e31cc14c92572a6e34a443e8883111247b43d388a7012234ac08386851a4e0b34baa8c8698ff34840e18d25222a0a6c32295371a5122a64548c6f991a3492454cd4508e2017c81288a924f211c40188caf195a4afc65b86850da232ca454cd4508e2409402a8d4f006231bc657813105324afc91d8cb718fe1a144548cb29a8b070c0de8cae871b0e341894c8f98f6326c238805f191e351469487411a5935168128667198b49049a94c8f993631ec81282bb0d22098c24b8cc50d0a1cdc812866707520ecc647834b24ae0a6c6a24d4f88e24aa2637c02f006231ba6a2c4711a8a369a647c471204a199c0a081cd0a8e4f5c24f8d4f1b12362c4548645191e01cc3ed4d4f88e24d6444193530da236b2662cc7b193611c481286670cfa33146db8db31a8b4d6c9a94cc588e24b3a64dc2bb0d2232fc1314c7b85761a441318c9b05761a44131867d191a35d433184250eae17a42f1820923f63fcc81286871b4a198c21686d1198a361c91193d309161f8c63d93d70f4e00bc6648d931b46151465888731b4d332624295568cfb19f46a3902519921a5c6a74ccf805e045c046467d9a32333c6a4867d1a9e0aec62c805d248519f615d8c59199e35242328d1904ae34bc6bb867d1a8935de6978d191a3e35169c18d529a3f1d5c3a986cf05661f92667c7570eaa08242138cc91a9e195c3874cc985761a441318c8d1aa1125e24b8c8d19e5))))) (q (q (q (ReplayFast.packedGroup 6 0x53e058810b12ca13fc21384250966053c258441b87f208020a7c69100fe109c7de845d2466472c35c80e70152235cb4782f50fca094c7ba410b816218dc3148427084a053c20d810b0a9218242f786ad09663ecc7e784cf0a06394446b812523951526058814f0836042c2e5814f0c21042e08589570bde15242138ce51d6e18422a4c10b1ade18dc3188427085210ac2f597ef09e21b3c16d8d1f19a9106e0858429085633fc30b85cb12ae17bc2f5414f8a1a042c05889570bde10a421585eb0c6e18a43568cf2816323dc058810b8216053c2138ce508c62264677414f829e10a4215841b0a9218242f54549884e2264644441b885210ac30585ea829f042c2138fc9204a11844958fe2821732fc213842519c23eec7d584671d6e3eba058c4250216109c7d588f7204e22647d8846d1a9e2c040858425084e3eac47b902711323ec42388ddf1f5a106c4658e851ab604cc0958f831d06018c05880a512663c3c2a48ec7006e053a2a4c8f7084a042c2138fab204e22647d884711bbe11b47d78e851ab63eb409980a5139e2c0405f81e32e2615246ce4f0f8fc61f5c97993e51ee2092c7ad4e85821610942138fab11ee22647d8846d1f5e11c46ef81e3064e425c51a8f0f1d0a3b1a787c029002e07440be4e8582a617244994b01821610942138fab11ee409c44c8fb108da3ebc2388ddf1f5a117400f95b91c921f1c3e7812f10da22ec96b860526323b1c6ad83331f2d042e47b810b08c6226431b86290d5a3f92085c8f708ba109c8138fbd11323f047e4847d1bc211e47df84270e761d047e38f991f8a1b84335864703c6109c5808f5d04aa092c7c28f730216109c00f801725ae47ac764929f1e1d042e213812f0256392c0858e849603109c014801700820cc49df87d511364b7c37e93691d9122662138899205a3f2439f80030e8a3f147e38fbf1f321b8423d8de104b23d741988b00a05b22642328461205a3f8c6f780030e863ffc7fe8fa904b2094c7b58f7f2e120104958913d277d40b644c846108ca000c39f87451bca3f7c7f08f9d0cee09641298f611eee010403483592c3e4efa44cc427084a3eec7d5873f00061d147db8fb91f5e3e5c370867708de377c1298f7100d20d6444c92fca04f23dc2138425204a409c3a2902d1f56119c7d7502d88e6117c7df5027884e10948138fab08d23ec2813c45f08ea3f02812c427084a3eec22f8fc891331f8443288989b4311f4b824d9d8c6e18c4314863b28f622e488b95e52bea05344c483d5043a5bb48ae4d81ae7e57926b9d0852102118c8494d4390da1812662c9072c5a285a659c2f323b923eea43947a91ef32cc6ce8da111f635cc47b8a35212e33146ad8d811a8628d40f184270052005c21284b3014e24cc0bf81551de936066b988fb11ee367465981e31a86360476585d12e25360651a81550ba224ca6a1c8fb11ee35cc51a90971ab6143c65948f79b3a23dc495cd4319d23adc7eb48f7925632cc47b85130c2124ae6b981e30052005c65988f7084e109428984b3014e05fc6d08d9d204a33144958ecb03823e6a47bcd731b4236746c09025198a23da812cfcb0c163f8a6c0cda11b02331467691589b0335cc47bd5b711ed35ce6598d810b7e35ca806c3cf063251c2804c30d043a0aaa6c0c8fb1b02367465986370c52143c3568fce9ea3109c21595809463163c213842b1462560451d48fb9ada367465986050c06163c2fb85f5084e10ac6d888fb0b0a1c84adb890691f756dc47d4db18a1e36d26d0cd9d196632fc6d8850f1b423602795c0c728793c7e21384251d671a7405584b69b430f346f9875f0bae521a65fcda1197e10943058ce122b136c66ce8da1884a3eb26ceccb3079a36846ce8db10b1e16e42e585d10b8a28fc4998a350a2e3aca75bc60922b136d621384291b693aceb8b81551b6f1f2442685369b6336842c796f31b6136d607b84f09b6321b42dc8da39a5a18026d0c4f9084a109c6c4c69d09613606adb89009ab7240404289ce9a5b17d427c8427085213c407b850b11f532ce6c08a271b4223c42858d81144e356c213842b1966180c2fa85f7144656045164cb39ab6109443687c7225232ccaf29319029a1bc42ab8a1d1b1234b26d0cd81144e0f346c78df29b3b133c6644d8f8bee46345164d898f8e44a4af28533263136066ad8d73143a18dc31484250d5a3f6c6628fb29ae7109421585ed1ae6154c6bbc6f1029a5a026b9c425085660f26b7c75322b1356e2c78d5a9adb5bcc4364d5b884e10a46ad84f101ee56dc4784d5b9ab6350c5134d5b89f2353e1e68d45a30a18126a1c60d0c0e34fe67f91589a5b10947d74d27817e3326b5b947a998b14b42979680997f10947dd4cb3a2521f1c21293192bca1bc40a685310aae2872656d0650ace3caa580c64d008248645804ca98212022264dc05b006606dc0474c9987a657aa644cc891fb23f2c2348fbe9923324478785631f8d32462b0855f1e35323e6478ec70a5a3b52647c5310a5e3eda646c55328fe1552644cc891f9a11b47de4c8988fe119c7e04bb18d422ec43564c87808210d2640d2f5198131fe1e6916128f531f6947917b23c931ee03192f890bb06ec42e4c7786a61574ad54c7580be4be2639c88323da31b6336954a98c7017c01881bd011d317e03488b291531d5c3a982d32cf1) (ReplayFast.packedGroup 6 0x10ac2f897f29c73417c0a68e39120226344999081146a055c4e783d71f4a07bc31b862901ae1ad46f450d9946a055c86c5081829a10ac21285f10ab243bc8a78fa5931a24cc0a68425085606f487d8fa5146a17c42ac85c5144e1d0c213842521053e964c6893321f606f487e916d131a24cc29481bd084e109451390830e8a3e94840516d931a24cc0de8427084a43f45138743210543f634e8f9ea1f7109c212892b2c56289a71cc14d020e38e487790fc9c73041c4c6893321f605342138429084a10ac2f885c50ab2289c3a18e390bd5453e3a18de6a22b263449981531ab543f64c6893321f728d40ab8d5aa1df1094215972e9f4b28d42998fa4a1b357f44e750cb879e524a816c3fd2a5937f63af88b7108613626a7c31907ee576251fcdfd08e211f483a498d931a029481685d1144e109c2128a3f1f56377c2388d4e947f40b42e88a270b9228d42998a3f0e822262861cf991bba11c47cf4fe988ca379a51fc427084a37ac8618fc4931b40b44c681cf1ab640b42e48a350ba2289c2de8a3f0c5218ec19387090df6109c2128f191f6e3f1423185671fd21cf47fd50c388ca3eda4c6c14d03a640b42e88a27131a283c0cd89ed084e10946ad837f1bba3e5c2328f98931b263482fc0b112c926360a686370c521ab468a80bf2aca28d4212905f144e10bc27e90ab09b2145442180d7116e476c4c6505f8ba240b23d9c3c70f665292813d14f294940961e0968a9133109c7e4889908c63fb24e0d1870c091e1e49586290c7610942158d1f0f0e0c9c4e089f9204a02c44a8950113fe1c2437d8ffca04b347c08589c103da10a421587851f071d4c2f549c19e3e1e1c193810b125618a431d8a271382559450e87090df63f7caf8980e938324ac742478792563c7c742892b1a3e3c7c4fc89c12aca05b43c38a1c8a5f3f8c7dd852f1db11e1e31b8629084a1ab47d987871fb5347e8138d1f1256409268fcf1f021624ac212842b144e02c47c189571a3e417c50e909390da421689494a4a04f409c058892b1e3e255a813c0170856577c0b69027210a1bc4a8a945107560774a708201024a087491d5027864e042c4958a27204e356a842cf83125647c445c88451e3e417a832c5910c01417e511980f2bad40c61fb916c9f073e0c085902d92563c7c5135027814e5fda812cf1f13813e0e1e08f830ebd3e1628086029f073d4449588af1f063c7c5164f83a24e109c21585f7295e1c2c2c24891a95e1c2c4484d918bee52ba696c78d0bf907b60858a0f125627e4212842b03da364450385910b3227fc48f95011a5936460858a0f03da18dc31486ad084e10942158f510b0a14ac3c28a170e16276c86085f707ce1da446091290eb251ec29689510be227fa0f6cf830216283c31b8629084a1ab485b8d9121f21e147a88a070bea17f4435886d22521d64a3d89510be227fc28b853310223bf426681ed1ce13e0e08584ff141d3dc636797689e1f139430b4eb78192394269ecd9f1b4a1b4c69e4e858162255a6cecc911e2532b665690509ae706742c34d2d8162254268fc16f2e5d24ae4958d2d08da347c2128d4f91323ec2696c4251a3e109c7d54d1f9256118423c842711323f0265fc5ef0c25317e049835923c20e1a580c42f13fd24ae49588991fb128c63c28fe2925724ac212892f88c63eba495c4271f7d23de01993be91af5f8c237848508f6427a465c46108da383a448c4270856161237bc4791c3115967d78fbf08ca37922a4c427084a35ca295c4270856607a1b5d3471f4d0a963a086370c520a941b584c98d5a3fc2152c7450b1e042c2958a270a9221b489494a50eb21d7c8ed838f078227e415281ed0991152630286010a02363c478452b8c6e18a421284b3885e12ca264c6370c5210943bf86ad1f66394421784cf12fa28b43c4838b133d0dae3a286fb06d60a9631b8629084e13242998ec91d9e3b4435a83d903de0a949cf8ebe899318dc314842509650dae31b8629084a0dac259c6ad1f650dae2948029002e17440c181ed0b72117437b87410e8a1cec08586370c6218a431d852b096628fc26488af23b62624356836a8993042c2dc8a3f0e7618dc31484270d5a3f0c6788ff31ca21594ac144b38b721d142648d2d09651326295858f0c0221ac43691290ebe0e5440884c909650dae2138029003e3f0c7f98fe51f42317c2b38f791e2e06b41b593d4896718dc31486ad084e10947d98fc31f9e3f9425697dd1bd1053e31b862900761ab4085814f0a9217c4314863b0e121ccc1938d5b1fb610ac2138585084a12cc2cf8591125e05b47d987878a5e3b42259c42709663f0a2a4c6370c5200ec3568fdb0be2042c21384251f663f0c7f8852d146a12cc38585490bea17dc5184549abde37cc435838f0782449c3b489ff0efe28ea259c42708561614aac8ff2829f109c212850f015212ca01dc14f0a1e1524058810b12ca13fc05888d72abe1a4422e86370c52109c00b8425004a1ab406e8fb31f863f6c7288de9007604547c686df04a222447bc9129243a4b2c3ac45498216117431b8629084e005c21284af0a1e1524bc286ad0be6489c2948fb31f863f947288fef0c8e00ec36984351f1a209c12791ed243a3de22a4c45d021618dc3148427002e109401286ad0be603742948fb31f863a2c7f28e5100c6191c336803b0f0d)) (q (ReplayFast.packedGroup 6 0x281c4ff8a172ea628d42fb89bb0de20f1c3ae88b9108a45d43014017816217ec0a78025003e005c212863f123e2544476803b142e17dc214886b10da449c89491751132178c2f881ed13fe5294a8489bb12f222f42dc80ad13f22c0404385151c1522f60128a17140e51044ed88132936266a44cc03b004a17ec3c28d3e8c7f18fc0a780250076241c49c8d6f07820bf4214886b10ee21444118cc5204a102420389af13e60e141ee89d5139e0c6411d8a3b249a5bec8e98189148a1c2cae4463f878210ae8c295e0885310ac21384290c0a13e427746379272167c51d46298a1618122a4c3bb070a10120a7c10b061e00ec0a78025054b1e1444c414fa21600940a78db113f1053e01d842b286e36c4516899f07c63a143608cf50f8645642f8822a8053039c2a440258fe600a4085830f004a00ec483402580523a2446f810b061e45d41f7802507a217dc36083e9117a0ba4208402982160c3c01d917507de042c31f86370c5200a400b89431ade465c3568cf31f9e1454b3685f1029e0a9451d51978c6e18a44d0c6ad1fe9250e085842b084e10a474491970d8213bc28a894307de18fc31b86290052005c3568ff519e659b42f8814f054a26828cbc10b061e17dc7c2c6030fb221b41c796129d1300942158e889b1f0bd469ec3e928c1250e085830f0a1635bc3588942927b0c2c44749258bee526a358c3e9071518ee7be8ff705823a3a2a4d78f1cfd0cf606b82a684fb17dc7c2402581620094085830f04fa00ec4b5427d82160c3c012893d0d6213e46d5422b8b1e24ac49240258c6e18a4357897d06220c1400b8549005208ac01280df1a2a060c1e986b11b1e117469e8637003e18ec212827d07de58540ff83b7035a0cf40a185b91fb63d947d98fa123023fc26c7c10b0856109c28a812d0262465a4bec3d3111d15262f88d3d22b108ae11586b10216152428a46318bee17d4522422b862210ac11583ed29e60e9ca62422ba8661ac427c810b061e08ac01d85490e8a24ac516897d1b1e53644cf422b814a0c443188629003e005c132826304564f848d25197a91a460a8cac3d329591ac631b86290d6245d47e7517b850641728bac10b09fe0c3a69ec42b084e5fbc2158427085234f427b4dab8bee086a69ec10b0c6e18a435791751b5610ac21384251a7a35d46b18d9f025a1454aaf824f248601a469251758d3a13e46d5892b07520ebc3a9897d145a042c18785f729b245d44cf4dab8c6e18a435a8005084e10946ba8d0d1ac636ac3a287411b3e35446d38331273d43661da90d8a2db45a48ed514f8a2e055ca59511587ea07fa885c10b061d28762c885fc924b28742cf892496032c044fc50fd899e394287dc3e1080d43bebb98604a1b3001415446f987921be26b7c0b112d5347e00283b507520c041544a3f87a653ca215c6370c6210ac8c986ce946b17c4bca48f187a61042215c10b061e00ee014801f146a0ff401d877f147d00ee51a803b1ade07b41fe8029003e07fcbcc80b112a217c415289fe80770ff40ff8a35231a00ec6b785f1085600a400f81ad0e4658c435c88f12ada0bf4b6a403b9a3e24ac6b7803b1d093d46383983a9b6b03d49704d1f8856163c478cda30a0b5aa4436442b9ea216e4282842b084e1c842c68d730b1e17ec30288771046005ca85918d23d6145468f88f12c5a267a282c4f91b6a1412841d083124942461e08df2a10716645114da39b46181251aca350f0d226621288991f7542061e0905e946b463451a505f8bea37ca7d2c7972d4d356e1f88d5a9e3f1dfca1949438162250a51ac5d125c238e42728d730a0a0ff4aa28d1f11e204144cf82f5146a288c2fa85c9143a163c0ff9141031227841f28f1f2b8e1c2cae4879910de17fa78fc77f23b227e271cc0e50e7658c2282c50b0a0a23c268fc427084a347ca8f846308e2382a6b9c7450e7a571a6adc77f2985347e2138425213636848634a3faf3207fa51ac5bd1ea1289e4218870941f5e6495149eda32a10124e7c17b1f4926361fe82e493130fd40cd93bc92cb1c1c2e4910a9267109c21585bd1ae5240651f90831c0512ce37d8ed4861f18dc31886290c7602c44b284b307820f1c1e58a0f1ab6262406b830f0d5a4e42259c9010fe612ca264c6cf0d823fba259ca0f096613244e78933070a52244c649cf8b92347a4c6c9010162259431b86310c5218ec20482f92c422622264c3270c6e18a431d8a350e121bec26444b392021d7c45d8823139e283c2598933204a4dbc4f644b38162259425986370c5205b4aee86af1da124064808d5b064e02c44b284b30c6e18a401480170d5a140c7688cf31f9e14542a481830be245622acc42f1f5915262e88f1e896b323c76644b3a0be12cc4c689330a9217c451a81571ab638e43488427084a143c25a44b38a9217c451a86370c5210942598a268a932634499814d21b205349a58a0f1c721a444c68933084a10ac87785590b8a3e943a08a27139e0e142a44e39931a24cc84081571c7228d2840d0811ab538e6840911512ca005c4c6801f1c7202b40a685c521dd420671c898d126605340548a27125642044e7815302ae259451a85f12696283c1c2842b084a17c42ac86370c52588435a87432121420671c80a9144e0534058896507ae512451a842f03de18dc314842501ae1ad47d94fa5884a) (q (ReplayFast.packedGroup 6 0xed41d791ab192d24ae34889428fcf0574348800504ca05741ae820b18de190c94d868f057633fc3f3892b0082267c10c91b7110a479433489af0e0a24e24d7cd411b5a1b5c2708d8a933f0aec1ae820b18de1f9c495929b0d1e33fc1938cf712734e6c32c80170eae179c39986ff0b1224e46588045247d24e62f385890396327a495c99f1acd1f9e8c08ce085770d740ae82bb194a324c27087e7090a11e462d824f125634c23f3cc93194a13846af847d18c2093c4958d36857733fc0ae835d04161f9c15d887598de196c6c942bb8d2235c415d89e88fcf1214236847f0fce401c62e47e7841631bc32d807d25361a3c242800507660ea434883b5075e1d4c63288750092093c8d587e712725d3a4cfc65f0cb2358a4cdd1bb23cd24e6ab980ac86bb0574348800506ba098244cc37f2f490d760ae8691000a0d7412f47e7882214443c2435d82ba33fc1d7835d12721f9c6768733133634ac651866b2612346c0248898933733741d789390fce247c6768c9f0cde19248f381c1065e4c243ea91b7238e22141c493ff06b211fc3998d8d1ad625e6abe8ff29273247c3ab89391a9a348466392c30fba46dc8f38caf267e357cad1827f2eea364a49cccd519ba32ec1ab806526aa3384024933f11310d760ae8005075e23b41ae8d051a16340449c83330fce32f41ab806526aa569c683847f1ebe55f46864939800a34146808d0b127232f40dd835724e924e60028d111a160ecc1d483490d2217a41d785e30bce1f9c2aa8ca10a623004236874d25ce4cea1aec15d0d220ebc4bc899f0fce0ccc49c874d25ce0d746948531194524e62f185e707660ebc3f38555066600141d483490d223004bf0899a8fcf01140e5893886bb0574337897911da00141d983a906921d4c4cd93ff180e221444191b72276086410a80390796000411b8239297e09a4360835d0fcd266e1d7899b1925267e34883af12ae1d349738d71273e357c4cdc0491272072c44c497982ba33744bc88ed19aa5ecc65d49799a9613e4676847912f23a546a3497992f2346cabe8d2492f325e4661957d199525e633781bb06ae4e9c3f091c70712267c198957d1b4d21d66c9847f1b0d0576677815d04b621d24abcd4d0662365a452c99b19b921d66778cff02ba21d412888a50e7e31a2452cc57000a315462c87570eaa0ea41d783b30de20cc41a488a50e7231aa452c0170e160d641ba89b112ad21d66778cff0e8a33bc0ae8cff04a2001443a8d0b135e25e44528d10935f00146808d05076a0ebc1d9848108f611bc7af8d071a12138c27086550e721a1464282e71a1e0dd468982c106b22652452c0051a02017468285e90bc6179c9748d070caa229499d92bf0e72344a452c0051a0234141d783b30e721a141ba8d1306b2277243accef02ba33fc128803310ea25e439c89d5114a366c6ab89bb1a55229601989af0e7227541d983af06ea00141d48349114a3534690833106b22fc2452c00507660ea41a48cdd0386273c19888a493ab35546cb8d291b66555c9099222939f34a41989181137a346c32a8684935f33b466e8033135e35e468e89bba77e1f4caab49af8066017caad87a30f4246dc8f693bf254a1ce46d9497999de1cfc67f487590ea33b42378ce490eb33bc0ae8cff04a21ce434d87550d021d5c90f92830aba1cfc66e8cd519ee21d467d415d99de05744bc499f9a8e0cc46b349798eaa1d5c00b97b912ad05766778cff000a0ea41d9815d0e7e0d220aeccff19de1d149a6873f02ba179c2f1855119c233dc676852d1802270c2308ce50d361a120aec745064e1cfc19980450bc6179c39c815d039605040c1934d0aa1057639f83af075210442f187530f0a184412983af12f20ea4208800502ba266c669415d8bce16241d983af06ee35346608d191aae05741b085630256304c17e8aac93370cc467b4979800a34bc68183311a810cce00289791a0a34441998ca092f348141988335194d25ae5b78c07212e30fa4abc69725b925460028d13065e32da0aec3b5075e0b746ab8c8b1a9a34bc68c8563056e05724a1c00504c924e603680ad02520802499c05d309524ae3698d951b4a11e4abe8d64923f00146694907a3ee100a476c0050c92191468848dfab7e206a166cd170599234669c8d3508d234ca45eccf50da633ba44cc5e30bce4d0219fc2e9067e361a448c27f0c491e1e31586ac8c7f00141da83a92ae918de949887c8c6304bcadd452b808a01b40e580ac8853146c2d58550884f0bf428591d6884b0fc48e4430f87620e9c1a342a5802e034c993422b9e1637740d88ec4829f5f3c0a741eda1be39c426790b6829f30cc61b85951625042e5d9859f15d502c67d985331fe100ee2b38fbe804b0bdc86d4017802e1e1c2c7801702160c3c01d8933004a368c43591270ba20a9400b810b061e00ec4998a23145a51048a089e0803f21344204017a21602c400b858f1256007c0a78957007607b44b5414f802e163c0a78a35003e005c01d86370456163c0f6c69d084e109425884f9305d053e378801f029e00ec0f688d112720bf4be641ed8076007c00b858f23e222bc45c88bb224e2114411902503da17dc318852b13e507b600f80170b1e24ac0a78427084a180c27c81ed1b12420a0f6c03b1122142c483401f802e163c0588025123e25442cc859f0076) (ReplayFast.packedGroup 6 0x5caf5463f802e22b22f4c017290515de00b872689e3005ca9c4173802e05ca226c01723390e1e00b949886ef005c9894369802e489219fc01724290cce00b86408057005c01542cd8cde01743248033059a4bf4199808f07024e949ff43338c924a82166c66f0c92482a150c2a1092d0aee02e87f5126509ae02484910881081e088920882bb20a49fc4093812637842308dde812711ec2378faa80fb0aec67f873b01260b340ae807d05761a4467f800504be0ecc1d78375000a0ea43a98741069223b4135860d0f0a33546698cdd19f633dc27283ff040e19bc45283590dc233d41c389b317ea1aec415880884d733543a083b3075e0dd466e8cf709e233a403b848318a604a485992d719764a7c64f409382ba01f415d869119fe001412f87410e76001404983ff19aa334c66e8c8319f622940308c5e81270ba43a088ed000a0ecc1d48349075e1cec1ba875319aa334c66e8c8319f633dc103866f114a01841ac86e101262fbc4d98bf50fba52c48db882b10364efc10a826b0fd200e443f42cd80fa0aec0ae8cff059a001466a8cd319ba320c324806111660cca166c15d00fa1a4400282cd04c10cce39d8cfa859b057403e8691000a097c035807f01ce057403e82bb000a0ea43a983b305d204a496b8347059a33546698cdd193e19bc8f3832f236e301c5fb888526a65f32166c00507660ea41a382e90bc6334c66e81f3193e0cbc5a48a9d061644445c6407d80fa057434882cd117a3362166c3690eae1d4cb3c407d849e0cfc1668cff02ba0aec03e8741066611343878376889b00141d983a9068e074c65d8aff18a606c464f4377800a0ddc6a48d091af235f4655899b2b510dde476800524b6221444191b723da31d462a8c5923ce313219fccff057600141d483b3049e0cfc3a08348867f33fc0ae82bb06d20cfc3a0807d000a33946698ce1114a4e7a19fc07d075e0ecc02985470886188c19f91d1003605048d2873b06ed0cfe00281af19ca334cad88c52859b33fc0ae82bb00fa0b34127844c859b15dc1b48cff02ba0aec03e86910eae1d4c2f4860d0b822344166967923fe196c19f45e987520ebc2088cff0ea61e122bbc92b02b913c6672846919d10da667f815d057601f42f4836905a64bda1b4ccff05760da42788cff02ba0aec03e97ee89e30ea41d787531d410da60ae823b057633fc03e9333057633fc2f483a9075e1d4c75084f080fb0ea41d7875307661a3c94d981d0aee0ddc8c7807d05a616d473c435d809210fa03ec6910e820ecc94d8577075e1a3cc0e8377231e01f41058c6f06d21a4400283b5075e1d4cc0885b506ba099417180f9015a010c31f4369800a0ed41d787530cca60442da835d04ca0b8c02480f901590d76182878485770da41ae820b02ba1a4415d8c6f0cbe1d341ae82bb25364b9c39495e3231d113e45791da8577005c32c836905760d74105815d0d2200143ab85e90eaa178c2f38667267619b43f38875064e229c34686410dc6190c199925b00a6220c8f692f5089e32f403192370282597464248a78bce17a400285e326761f9c68287550e9a197c99f8709194214a40e093650b4d21d61ae86590cce179c2f480050bc64cec3f3815d06d20aec34883a9076621d438585851806605c3a64875802e0d7432c86670bce17a400285e326761f9c0ae82bb04161d5c3aa8d130d1a190432184488fcf00142ae855f0ac2344c4538cbc8ccf005c0ae835d06d20aec10580050eae1d541d487530766179c32487e70cbe4cfc32083470cce1a343498585110a46dc43a8c0718060864120803d17e21c4465b4875802e0574324835d05761d543ab820b06d21f9c32f8641267e1a3432c88752fe235241978caa90eb25446ab47e7802e05741ae836904161a443ab87550fce196c320868d0e991f9e0ae864906ba196415d86911aa235d46d3866d24b60cc44428883236e47b43a6821925ea0004665844f0aba229a32cc3690576057400285e90bc6179c6858d4d0c9219646b8925b110a46dc8f38caf267e365c9df803918f245546c9465986d20d74105887486d30aec1ae820b02ba00141b48d0b1a9a357c3f38c6f0cb21e8c442891f25ce331c64d8c61049e34dc3698d9509c21b5c6c1491f800a342c324955d1b3519660028d0b008219248db82190cb2255a3f3c0051a1619243aa8d71273e496c1938957110a462c64385290e12196632c8d9286d30aec0ae8cff0fce247c67089431a9219b4324836924b64c2462c88851106329c45491ed1901250e3249181128626bc1b48d79133e01043248755231646dc64382190a520c9c38486591ae926be324875518ba31a49cf925b064e22148c58c870a521c2432c8c649287250c672499f910a55743998d7c92874e6c8c086490eaa19b49cf925b064e2214441918b23da321c97a8529128632d438486591961250e65d88a98282072c02295ae8fcf0aec1ae815d000a1f9c68388a91a061b4c36b8d0f09c23d7a49cc11301d122a6002820b18de093c62a8035000a22a4687866918fa343432c8d108fcf0d741058c6f057605743f3824f127222a467086431286568c3eb91b70f4e22148f2955d0cd2319c6d7822525ce33324a1c27f0c4a33ca49ccd47008222a46a9866918fa354432c8d548fcf0d740ae87570ea61f9c69789390da659e46a949399a5e)))) (q (q (ReplayFast.packedGroup 6 0x56dc4f140c5818a0f048c99141196e173c65e82e919a617bc98e94bd09f228a44ca94a113dd28a6c0d83c12d5628a4201837f2942264a669c3c112922514666c3df19970dfca454cbd818a0f044f18cbd232655843488cc7127e0bc48954cc78c7218ac662c3d919871ab4bf34cbd93c6031417e8cbd2ac233061058209023a3e547c08f6d1eae1cfc39c8f912aa63e4a65eccb713c6041c65dd193062528a64e88a2913de0f7c20140dd8416083c99440c5996e26dc4f180c50b9e464c4cb80dd0bde468ca5e80bf28aa284a06ec94d078e041c31c862b002a082401186ad01ba031c72c8e60818b278c31c862b0d5e25d408385cf0c56005401180c50bde60cc22080df13ea0324a868e67085e27ea062c975020e0054011894d01b603147284cb78b9e18ac31e8783264a32f43c185cf03ba32dc30949e38b9e18e4319862b13c633040ee8cb7297a32ec48188e90f064c9491883050d5e237436786c1221132ee2e78cbb198302944f185cf0c5618f44748783264a32f612d8c5d0ea132ee0ee8351196f005401385ed0bde06124f1ccb70b9e51b43be8cb1290a50dc31c86330d9e4504c0d83c107fe18ac31e87092d56100c65d837f145226544f18caf0d821bec18686af220d32eea1b8015004e27444c980a5195e076c0ee830d033a06144b789c72e964c7265bd14111c60f7c470837f196b0f04b55840305d20bcc96988dc99630ba4657c0a52f7132ae2f694bc994f5bccbd34ca587be0f844ca4ca38416005400e8209258a558251bc959146a28da1bec20b041e0fd40d5872906f9328639b94a4993f0cc4b404c999226425c4844c9782aa055c4a24c939926325c77784771dcd325e232846b1dd1324e6e18dc108be3712640cec71d9211847664c7185fa1002514ca1306fe27ba2adc1a10ab5287e1ef8c7e91ef16142c3870b031248aa39bc8bb10461522264c73f05d2558216cc2d907020dfc48d42d992260e0c4db4239802a009c107820906920d1c383817e845f192411793fe823b041c31c862b002a007401184c90e6e1bc408e88d101b61abc728422f847222140009386823b082c10783f506e623dc16c807f099225bca9a95c5143e464c4c982ed023a1ebc3f4896f045e264a50fc01d004e039c96c48f78e6e132408380150412008c06f8e410662391a16cc7370992041c104820b04ba0ba4130820f06a61a74514831305660fcc926837525ce1c2c394873d0e460b6450f8c7111ee376c7bb846f1ee531c67ce8f9908de377247bc20911ee37847ae8fbf0386614247bc62b04124ac43ee91b718e23d8447b8de498e34b0404942d9841608247208e431c8e39346dc8e4b03860b62514c20b002a083c104802306a60fac1ba83730e721cf4973941507a6036c7208e431c8e39346dc8e4b0662070c8f1473787ea3204264810704160054106820f00460d4c1ba83731452036c63883b71c8e082472080150e6e1cd472693031c9e322c71e834303964982645c32f23ce07049dc4a298416083c1b983750992041c3158015041a007431e802306a61cdc39a9303191622941db87090be2324c06f81f0943f28a44fa94fb143d324e294820b002a00740f581cb0a9e390c7268e4f015a3924337845d235e4d52645c0230bc60ea4b254c818c7218ac6404c8792de24340a9893a899313244bdc6390c561abc7d044c9aaf2082c10795c50991225e0558896899303240838015003a243426480ad12f6021c6f44c859b9a06ec6f244c98416083cbad80c9190a321c4b686390c661c8c264898e990f0c1434e9560990b1c2c486820b12ea0e1417e896f20621ca44c794fb1305320e7b282831f1932063578ff098fb2424062890c98f30c5ca2b4c75813e087c12e4c6f8cce4b82635c0c9018e2cca634c07300f6472a633c085157d31864658e0885c70b8cbb8866698bf006400780dc92cb25948dc96de84870c641214c5da87e1c2262dc3e105d6457a522c77d0e4216d43ba94bd0c2e177c5224c5981ee07f262bc3f901ea07ea62ac3f91445314e17591f2971b0f4c2f79417171a07ca626c2012dba190261fc523034a1622010c02100362342603c5992bad300eb81801323d52e36b6289e926d52c061df80c52d7a60523cbc5f70f2e5292525c4510b0d03fe13880d101fe538a522c4e10b0915560a687c72bc915462aa95670aa128ee28d9270946b0f8c516c3bb1e59288e100801703fd285e1f195ca8d931b243618332913f4efc37087d1113e1c5a503c35b06ae40624ffcf2f06b23c8204cc0a1013200aa4fcd32b24e127ce39481a12e0d27a6059804b002d278610083a303e9276e02c959c93ab1a843438332939f1b9429f8708937701640178ca893670f8c2fc94470ae126be7ea8e8f022237b24cfc5170bea15aa445c08f111656a24cdc46b2811005e00b913292af005c64c4951802e60aa4a1c017149524ae00b9836923f005cbe048ed802e5faa468c0172f8922f600b963e9167005cb5d48ad802e5ec23ffc0170ffd229e00b9652914b005cbcd488d802e596a43ac0172cdd1bfe00b86fe9053005cbb64809802e59ca3fac01726291cae00b872a8fcf005c4464727802e5c42122c01704891b2e00b86ca8e1f005ca3946e7802e4412371c0172a9d1aee00b86e68d1f005cb74468d802e493a333c0172cb9196600b96948c83) (q (ReplayFast.packedGroup 6 0x22ec41195c707be1324203437986e625241ef86390c56082c107837906fe25149ea84430d5e40d2221c6390c560d643578ff286f30f048b0875c86e7082c10795c486ab0ba406e428192920f7c4ae893b0782082c00a82090046037417488df08065a9c45791272882259c3be80e32af239d481b90111b520a041aa40dd8d6a18ac1058015003a083c104802301ba06bc65795612f721a744b68379064e5b7c22188ab11a25fe41a681cb25ae0dcc48b89210e726124001900120e2413c8c09066922f005401180db1292238cb6989729157082c104873f0e6a406c800904320e6413c1ac864f00824eea1bcc6b501ba32bcab0896d115624341bc48ab8e723e521bcc6b501ba32bcab0896d2f72082c45581cb06f2248466088e291571ad406e8caf2ac225b434e97b9041222ac65b8ca091571ad44b681af1156245c0e7874a921b1cfc7ca40dd9946243400a80270412008c4bd817d01ba3dac7ca8ed9190e0a0c0718e5681bb24344bd80dd193132de3a29560994f1cfcab04ca19eae3e447c98f891d8619343708531066a5abc3634c998d6a0b647c0898393a2249a06ec6b5004e00540be86390c66082c10483532ac21cfc39c80dd06f2286449386cf13063b0c7c7855d1f023d5c7c88f93007a19c444f497b921a18e431586af1f1a08e41d186b504160834a53892692df320c728490d802a0074011890d2ac2234439f8911aaf23fd2486cca312de25ec48696a71176208cc1883e11221325e1ef83e113a226524bdc38512f525be4b7957905f23e32488c9d1122131f6650839722e528de18b91729433082c10783f706e9281e1df97232e3127fe7158f4b03623bfa4fdc1890ad5183e2d5860e93a3082c10683f9294d270e13486c12d4526f62cf860093271d4c1fe91649157410c10582091e62406c8008ee300ca0d5c197803d1156504c839873520e125b64b682fd05f223624b6c8e905f625d248bc6b50412612400189bd13ea3c1c8a8900085b30b644d889d7070a245a493c92712da0be44cb492785de0bcc4ba49219242249c4ff8f24924f0d845039014924341045038f2e91e70f1c94046b587de1ad2443c7cd28751ad635a83a908211ebe28986b28ec3461cadc46b5a2ca5ee41e983cf0c72082c00a820d0412008cab084170d6a1cfcaaa80db024a3e347d08f651ef23fc416e8e8b06620adc4c946b58c7255541048e511f42105c7b28c830e7e25bc1988ff08a67083410783d1076d12d628686b6818b02c42b280c48967144c35b40c58f5e02c4062862b002a0074013863d110e0f4c0be84b50b82172c38480ad1242110c29986b5010e12ca35ac0150046036c013817d122623344848c7d0ec2249a25ac027018a0054058888707a605f43d787830c7218ac31e8c5d287e184c22286b5096a244c484892702b63b4225ac4b5138625640a98ed0910f02c4106820f110e178c1f783b6910f23cca7880b08f5f02c43c187af28fa221a3d7c0b107a21ebc31c862b041a0824bcb897f8d5a0aba479c027018a02c43c19415003a16d40d696c48f5f02c42b2c783286502c606287af016223a4a55891b136e18ac00a80270c7a1c240c1856513f502c606286390c560054013863d041223cc2f780b112fe1c240c181f307b21ad47688f65066a3fc24bfc8f30f5e03144e8897f1199274647985ef295102c647985ef0f5e0314470947d295218e43158015004e18f438481831386470c35a80b11da123ce3d780c50c560054013863d02fa325c3848c99096623cc4a289c32e321f1ca1b8a191036264c4e882f3296123ce479815702a62562479ced50df6286451b44b391c2234c47981530965325e3d780c50bda1704a5e94ab11c223344698a351205260e105801d004e083cbad81ac92ff17bc00a8027018a325c2e0818303e60f641dc9149017e172c2da858f194e25bc4bf914f1305329e17c8ca7070a1d7c65ac8b711761fac41182890732100a653c9c3137a13f42178dfc992f17bc64b835111c1325e2f794bd070a17bc1a8890307c632d250cc77d141d14ce1048ddf1b7e49946f585331385248600a8027030618ac31e8709124226f450c856582ae12ca049c0930ac9247e2f798328f5f325c08380c50416005400e82090f5e172c3a297608f5f325c3be8107194e184466a87af00fa1df465386390c6618ac31e891f196e201c66947af818a041c00a801d19aa02b464b877d194e184427c86390c6618ac013863d0046247c65b8ce1035a07f40ff80e707460f743d7964b19791ebe31c862b0d5a083410497e7055e0ba405f811f0f5e1ec4894881f239e327a670c107192e1df46538cb70c66335431e86390c56247c03e80c5002a0074056802707ea04748b283d9197b05f465e855699ab325c3be9833194f18ac00a84450bda17bc6534cb7818a00540138023030632dc8a481f307b2037a669c4290e664c5a65ec73f2605329e01380c5002a05f4315863d0e12326425a8ca6992f041c64b88878bde51140628015004e18f4a1a81832292149c0f983a907b2221c2f54c97a86a03145078027002a05f464c8ca7192e3b6265bc027018a00540be862b0c7a1c2464c8ca7238612d2653c9fb146e270a25acc97096932660628c99124d283e00e8027141d327e8b789b694530cbc64f41e78f8e44a419b81e693c70dfc65340c5818a) (ReplayFast.packedGroup 6 0x9720f0c21719c219ec034882d1f72010422f84611faa3f847d381e10fba33968db88a9a77e1d0c7fd41e1a52207847fb84e51d1d20b69a68ce086d713947fb4217842e37b44548fd506d625e47dc436b99c2085c6f6844706d620b47d34217806633947ea82171caa045495b4ce58066046c95b4217806633849e48fb90c9e4d643e88217112322447f94ce185d20844116825e915322a436b8fea91534bbc74788a91caa010c9ac81250fa24f2c7dc84a918ef45547f948a98dae3fac7ff873f26b23fec3e893c4905b22a476b882d27363fec3a18fe0915319ec03488a90fba20c497e8c7724350dae7e3836b1e350b8627182e099ab15e47f04cd39dae22a44424cc58a8e58ea451c013001e06b232bc2c10cae228ca034cc387960be4b604cc19052578a65ec7292f5932de8bd8e5c933f16444cf4cb1879e5c3a465c46f1195328623a8da090bf0e0442f42cb87e60b2a3c3c2ef0f0d183e2f6860e993f16ac98b402180260082214c5ed085131ee2348c7a93db193cc204119866a04624f3c77d2a2d0e761d490d8872f0e5c1ce4151878605424d2d63928c509161f9824491db4704b06472b87ae23b2165c30705950fde1fb872a932b0f2cb01478787965a72347c039241d0dd6107868e85cb0fc43bf82e485b327b430042b5996e0b6415a4355841a083c3a983f1076d0b661748ca0856b0b6465b820d04120ba43c397e7055644841dc83d9056a0d544f388e886ab0ba464f42b5926a02fc221835507c260340ef80bf04160824adc87c50f9e22ec98c832b0662203415a8f5486ab02c422189a513c60dd44ca42d9996e0ba416c835519621e1c64fc209041a0cf44a682ab224202fcadc87cf1176327a658c20b002a083410482e90f0e5f9c15583a307b2489c16e435586aa32da650c3d119410d5650787871a3d0b6665b82d9197a078c65883ff041a0824174947b1172445cadc80bf054e0f5449a93f506a932f631c862b05d233142214cb185d2274216cccb7196232f4140c0b10502242416c89e305fa23f41ba88e293c70efc4f14cbd85d2331a3c3c6390f0d0cf61ec833c996f0ba435a8cb693430f041799628928b18e431589a08ee311b47f643fb8da65a6a16ac5f71be508be16a8ff9074608bc2068ca10d6908be16a820b1ef60e8c11783fb07ee1dc47fb894506b23e8a4a2c3dd13ae26543b9c2f32d3508be3c280c5045e02c44a2422f818a17bc0f9832704123d9c1058f7b041e3e8c1a4873f0e821ccc7f38fdd1fee0d64117845d08f24cfc7da42d58c7218cc16a877307f21b3a4a2c945129932de06e897485ab0e8c31c862b05aa321c650c6390c56330a16ac6390c660b541fe86ce993313847e44c878d5e3fd2520c5130b9a184251dc633003a03dc4a995c30a22173422d84f4805300a473f8e8d057239f248dc94d136e00540139513123528662e686168a6714cc35a455989fa1562501c50b07f20ff4501433b86fe0c5c19d4a0f87da14ca501ca13132e17dc6c749f9877e5a5a4f7c3bb084d279e17e82f5132d27761f19804939711444fc49c78b6660ca4d5c3e307c226aa4d8c5032d9a5b224c7c53d242125ee4cb86c1142525ce4eb83e5132d259e285838a927f24fc360896692b3110c4a6493585b226da1bec9752de621b41be8a03180e25cc48d89f501565ee21bed6f310da206c1e681e3080a2424ab082d906fe0df44b9837513cd0df61ba869d13b90dd616c844306e60fd41be891306ea1c2c4ac893507c6398c6c84959946a4fd452087c710da301a1bac20b041e0dd2489c72314310b660588443139635b416c83731226301c1be89c685b30ffc4d883df143e0b644ac969a92e7165caeb4961a9125e924aed7012c61256617482fd195e23820f3c1e7103508e61df840704725242493c3e1305124261ea894486ab0bf446640b181621df40728a0f25c2173c78740b186aa02c22aac20b041a0ba449394a712d908e6378881b0aaa0d32058c3ff0162242411c83d508865f5c4c7490988860d548a083ff016227bc1ef9829121225121aac3550885254e07b89498a224b8a1aac3ff016208244a283d512921bc41a6814d2bca1f1c40d8355296125261ff80b1128a0f541aa97cc928b083c104893b869235dc1a3490987aa263a469c70b24e1132607b92d88887110c26482e905e6274449f44c9850224241e084c9128a22ae1c296c089930a041e096c11212082c1078383047225241d1837520621c2c394896729f62572221c2811212082c46982fd0992258422188771046409420494b112920e144b390311289132614088d305fa0ffc058823907aa586449d44438a16180c30295cf0bee163c2d1859f12ba259c4a989590e4228ea140c2810886234c4558003099122ae052930288870bf41b9894907be5a6a140c37312920f7c1e0820905025b7c4a2837f29160ba465782fd11a50de61bf83c12c461d72140c37912ce0a043788443194e0ba4be6444386e6110c4a444c98d3a254a221c20b2e123ffa140c37912ce25641b98949041e08241408443128a0d243a583d50b1e173c1aa97c912c1110e1bf86fb21310a061bc83ff050202c43c2428186e6083c10483492ff20f5422189612a5a0a02221d35f06f325641b9894907be083c10483790de21bec4a2834907aa60a449d437986f20dcc4a483c10eba))) (q (ReplayFast.packedGroup 6 0x2247f58ed7006e37b402492871ff60a0c78d929f0577093c7be4283a3d6607409986871faa08de3688ff6806f09ac7d380891fd600dc7be8237059900de7d38ed700fe02247f591e70fae1e9c109848d19f64f6494d8f1b193651e401b8107135e136c2b9851484d73e9c10980311f2602247f58ed70cda19bc3348fc71efa3fdc246824927b24a6c12782d31ed23c6c2ae8ded231e479c02d81b1027a0d4cacf423781123fac116805d08e2120c7e38fd509c20a0c3e8913b04d608da141c2131dae1b1c7fd956b1fe509ae271863a84273e9c1358fc701123fac7f082131bda12140188f931dae0a0c7b482cd2712322c7be866906a63fdc169918e850702247f5826b1f8e00c47c98ff30536564c7ea86d1248e3fda135ced71fc2084c6f680891fd6121402f8fa7042f488463142139fc2084c7b4821700623e4c0448feb1dae093c7be938b1f4d085e0448feb08fe25e47ea4213806209547c941e1a43a3df20c6c54527ad00c60188e8f01123fac089c6d71faa1b4c1b540378906138c7ea403181123fac01b80311bda128c67a4031806e11740188f6901123fac76b803d13b61e8c7f991b70cb61dec13f9177064500de0188f6901123fac01b8ded00b23fcc8aa8e5528061b5c36984711faa3fdc2708fc6806f012410b403181123fac76b8663022600dc0188e551bda092c7be92f30fc620d40c68fc718f63f5425192c08227044c6f6824b022637b40448feb1efa4bcc3f18835031a3f1c63d8fd5094646e20c6c66304d5044e0448feb1dae1e94045d1b901163f1c2458cf4811746e422e94110f4247b402c92f881133b5c0f08e8f01123e4c04581131f8d04a602a8f68822712746f68031275e01540278f691caa0a0c7d3812927321f4ca08408b81123e4c76b808b1faa4f242508e5502263df48dc82db1ed1044e25080df022346e47b4408b81123e4c04582531efa037c12c8f6881173b5c0448f9303c23a3c0898ded006211ac95b8f7d1f4e318c10387a30c3246dc1268fa727523da2044c2bb1dae078404582131faa3a3c088803100b2095c1288fa71ed23df4094832f01121e8c0c691b71e36086424c86191f8e081e235820684274f2472a8fa7006e096c6f6812904ae09447b4832f0425022e04582bb84b637b2045cfe103c23a3c76b807f006206fc12b82511f4e07747b4832f04263f544d7848101163f1c2478a5918ee04da109cf7d1d1e01649e48e5519521e8c3d091b72276084c10c827f0c323fcc11b92470c75022e02c808b0f4247b490e82511ef9078676b81e100e601ac03b80751e3637b47e38f7d0062481c15d41e183c20aee7f087451ffd07860f08f6900aa0aec7e344a584ae3e4a02ac055275d0aee0f08f6904b237b41268f7d1dae06fc018805d08de49e20f0ced703c23df41288f9305763f549e484e31caa3f1c16dc283007a094c6f6811500be3e9c094954c85773b5c0f08f7d04a23e4c32a82bb05b63f8425282531bda046c7d381292ad23b5c7d3832f1bda08447fd834d27e6294c02f81d309323f1a16dced703c23df415d82511f260b6c3dd858f00fe046c24081bf03ba296216dc58f1dae0aec1288f93007a1174254848f1bda3f1c08d81bf133655bc3d18ff7236e0b6c8868fa714a20bbc9cc42bb807a195408382bb08ba12a42478ded1f8e55bc7fb92ed1fe50aee12882bb0f77094c6f642bb89f201fc63b813a83c3037c7c9825b1bda0aec7e3848f250613b4271855d1fee3f5433a8fa703c249cc2408cd51e350aee06f8f9304b637b401e8cfb05763f543d292a908de3f8425093cf01051e960de8fa6857719ec06f8f9304b637b415d846b28010e3609e87ba8577037c7c981271fd6096c6f68fa70576117423584811f8e3f8494184ed255e15e42ae8ff71dae5cdc78d42bb824e3fac06f8f9304b637b47d381290066017404787a30f4246dc9df8ffb071a3b5c99f848f05750e360938feb01be3e4c7d3825b1bda00cc02e8129011e1e948e387a3236e0cbc9cc821904fe18648a282b307190aee9ac8fc683c3037c7c9825b1bda00cc02e8129011e1e8c8db93bf1ff61e848f6865519f6157490d8fc7091e13a429f843c8253070c0de8fe1255e3b5a093c0df1f2604a472a80b3024e4a5c7f9412981ce037c67c81291bda120c08b86d1057504a6337864901be3e4c035812919da3f1c23481e1094e3f840558fa7112a4e2478d8ed702821f6a0f0c049015a3e9c0f08fe1250e47ac96b8ffb1e364a7c76b41e18cde22549c481e099db01242488217a65e3fca0f0ced703963c6a06fc1e11f8e085c6f680df1f7212746768fea99eb1b5c7ea4cef9fd6338627083238da63fda06fc0df06463f5206fc0df1d1e07847e386d509da3fda191c0df1d1e07842718fc681bf07847e3806101be044c7ea84e11fee4a443ee91b705f6568a06fc2171bda338472a804300c20adc0f08fc700e2037c7ea86d71fd633d467795a30fa21eac49c80af1fe63ffc15a86510e7e2754191802a99eb3f5436a8ff681bf085c6f68ce11caa010c03081e11f8e13840978ff70cea4a443ee91b72b4609fc06f80af2601338603081e11f8e4eb43e8913b099e4a446704cef84fe4b6c7f94ced83c23f1c674c6d30dae33866708ff6842f01fc1748211042d33862708fd4905b13847fb41e1842207841748217845a) (q (ReplayFast.packedGroup 6 0x3da412a8f9300ea3f1c04492ef1d1d02260188feb00ba3da412a81131f2501d602e8f6904aa3e4c0188ce91fd501760188feb00ea221402e4075805e3ee402080311fd646dc448877a80bb00bc9c28fb8806f073c601403180ba37b401880371ef901767d380311efa01740178fb9006a022403a87e30f4e20d4aab808f1fc206dc78d8499022102260448f69005e3ee401a80311efa119423d84771f8e3f847ea849909c6095c78d8f932b1e3a3a03ac0891ed200c47be802f1f7200d40458e8f00ea3c6cac784a480eb00c47be805d005e3ee401a808b00fe01d47e380bb09c226bc04687a10f563f5474780891ed2126403d8fe101223b5c0ae861910d23fcc7c9829b25b5024610480311efa01440a0802b04ae02bc7c982b71271022e03a8fc701123da40188f7d09da3fdcaa484a480eb02247b4820900623df402e802f1f7200d44338f1b011620dc3d48075011a3b5c02881410d1a02247b48e8f021e1292045c03103c102260188f7d00ba00bc7dc803501121c3476b808b0f461e848db91ed2b464efc13f80911faa037c2718111a43a3f1a06fcffb0ca609fc89d8031017645dc7f940bb9efa3fdc31d93b4812300bc7dc80311efa037c7c98035099e39547f9804b25b60a847fb93b31d1d022e0188f7d005e3ee404480352aae326c7f08f1b09323f1c0188f7d272e22a2044c0311efa01740178fb9006a119423d84771f8e3f847ea849909c63c6c3a183571ff64efc3e8913b0466138431d4031805e3ee4129824d04a237b47b48f931f4e00d4018846508f611dc7e38fe11faa12642718f1b1d1e06dca088ce50f4500c60188ed7005e3ee41268f690c9e094c6f68fa704a23e4c10580891f8e017c3478e5501221e8c8db808a812300bc7dc803513b6326c135408b805e3ee41268f691122568a044c02f1f72094c6f680351f4e09347b480890f4646dc9df8ffb0e7e3ffa044c0311dae00bc7dc82531bda00d47d382511f2609347b4820b13b6326c7478f1b09c627a47ea84cf1ca900c60178fb904a637b401a8fa704a23e4c1268f69037a4eac3eb87a728223a3c03a8fc709c63f540188477281d01d62328c6280ab17440ee40319faa37b408d82511f2500be0178ded00623fac02a82531ef901560188feb005e37b401bc25b04b23e4c06f8f68806300c47b4802f1bda00dc2518fd500aa3f1c03a888323da31ec74781271efa093c0c6407580623da4324803708ba015492d8fc6806300c4044803708ba01547e3866d005e37b42538fe100ea3c6c31b92f480eb00bc6f6807504963df203ac02f1bda00dc0188141039601d47fd864500da117402a87db1f8d01d62a791b080ab00bc6768dec805f00bc7f580751ed2022c02a8fc6811700c403a8f6900a6022c78d820919f602447478017017615049f1409180ea3da40178feb006209347be92af1fc211bc7d381c3094a566408794050fc5022e018802f1fd64abc7f080751ed23e9c0458fc72afe09347be408b805e3fac0948075806200bc7f592af1fc2014c9d78fc726ea3fec7d3864d0066556c19893f0805f00dc0178f7d02223f1c03a849f1fc2022c7b495b103863e9a045c03700ea127c7f0802f1efa04447e3866d08ba04549f180791f4e14a442e8f1a80eb00bc7be8111006e1a4403f80311faa12e403a854727c63da203ac02f1efa04447e3866d0066081c747807504260632017c66f006e11740188fa701160b347c98f690412085c0178e550532495ca9b8ffb0c8a4d4cbd988831e3647b44f4809102624f8ca2480e08123117403f89af243a02447e381c3091a3f8210bc66f006e117410b8030805f00bc02e845d199e555c124408b9f4e1a4403f82e9046e3954131802f006e11740888fc700be500c7b4811500ea01e47478f1b036e022a11bc283022208da141c2e90d225652135cf1b13d23a3a11bcfa70506045403a8e8f021e08dc1358fe085070ba4348959a84933f5424f8fe0822b084c7c981111f8e19b4105803708ba3e9c1248e55005e045490442499f8e19b401b845d04923c6c1358fe110ba14a49f1426b806233147f94249806227a4747810f046e3f842a393e2846f3f1c336803708ba00c40e18091042f1e9c9ba888926a63fea109c1111f8e19b4105803708ba00c410b8ff70d1209247d38f69042600cc7f0849f1faa081c7478237022e39544f495b2846f00ccaa3421782223f1c10b8fe104263e9a10bc037093e0a0a109c1c32b6209247b44111806e122c7ea823702223e9a0c6c6d71f25044601b848b1faa12347f0803103861b5c7c9824905a63da48c7803306a6504c044d3751ff500de01893d10d2200c499f874c806300dc7e3821702223c6c0c68fa700623e4c0448feb1dae084c7fd93e7253e0aec6f64213842e00dc7e38fa7042602247f58ed7250e15146f693d708e2318cac68f68842f00dc7e38fa7042602247f58ed708ba129c6f6805f042d0446088818d842602247f586490c8a3da40c68ffa822300dc7e38fa7042602247f58ed702223da48f387d70f4e09ac7fd92871bda11c4631426b9f4e02247f58ed702223da48f391b7110a00dc7e3826b042600c47c993e726a637b4234804923d604cc7ea4111806e3f1c7d380311f2602247f58ed727ce09546f640378426123401b811085071b447ea4037842612347d380311f26) (ReplayFast.packedGroup 6 0x91214dc0150d950a6600a870e850700543734281802a1b8a135c0150d75095e00a966c849b00543464249802a199a11cc0150cb108de00a8640845f005431f4225802a15da109c01509e105ce00a8172841f0054226420d802a0e1a104c0150bd1049e00a837681bb0054199402b802a00aa062c065256502c60f783a303fd02460da81c11e49009e298803d0719008e3e986c6802b009c00a8023016202441068209067a260a011c091041a009c1048015067a031401180910c7218ac357906e804717ec058918d0f0900763909630802b005406e8026802b009c0628091198e02c44ba9193132e09a41e58127012218e43158015041a0074011820f0ea60ff448988a5044a275c4db86af062e476c69d91f4841f02c44749193132e09a40938a130bee280c50989970402039c4bd820b87d244da093c0b1056a09fc4b640c5804e084c2f780b10122082c1078209018a0f5ca7f834904be09746518ca70e86049c30842138162282c06ec091198e0372093c12f0c5618e40488cc70d5e505c1d1855520dd036e2f794668163024466386b4804f024401386b504260f4413f80bf06aa0ad466c8533141e08bc664893e804f25640588027077e036c8b8840681b7024415a827f01b902c64a680b1012218e4315820901b62534048827f056a242448d40db92ea1abc6418cc88163036c058894d01b6024465780c51212049a08ec50b1ada180a06dc0270122082c1048caf06e6097c4ac869d01b6282c47489d713ea583c001837d056a067449040db8122082c104825f195e083c06e82811eae3e044868f9127aa0cc449a4027804e024408e80db07be325c48b82fd11c5036e04886b5044a00540118975129a275c1f38a131b6a08dc4b680db2da508966528972823b024435a811d1226089211bc0910d6a18e431580150412008c6da88d912da036c3578c831c890896048822507c626ac4e88902844b02444748a1307d227444cb40278122089411b802714260fa49698996804f08dc11280271226275a013c09104fe0f7400a820d004e0f941f3899714260b8c048820b056a3e547b6876f06be00ba11bc09107ba459a112c3dd012209fc15a8cd90122110c1ff827f0c6618ac31e820f04120ad4b798f57103622f42048a291269085e27f838a842702441068209259a1ad2058c0c529fe02c20f3c2692e71063607b89e0812325140488311012218e431980f7232646343c286cf031907861ef9828831b14440c641d19f9e43f47d9418d98b2007401384f51476254c2bc92d882bb237c20141598796514c8ed41338bee044a094c3c124a5049e058894d12ea583c474411b87d2259a08ac50113b9044e285821a8223516ca5240bb87aa4d9a057c5cb3065024605d8091015e56dc22140af817602bc0888090817702ec05786390c560f64356811319e64594117899305fe25ea089c0bb07b20ba41e08113022a26acb0b411587821d4c8b283dd2c2d044e17f80ba822356dc4a6410f8bea086a05dccbb015f02bc1e8840f122102be05780ba81bf1734c1940bb8c7218ac3568cf322c902be3158639081a0c2c643409185d2024447480af2d360f8c4c98902815f08341d480230746007400a82e9012202bc05d88a511c20c4c31586390d5e23a41078fa106fe0e1447196b3119902ee31586390d5e23a4104844301620f6c11c8ff50f0a0f7c48988e2815f024447483c105d2082417f83d907aa237422188e103ce4772048c091081e103431c86330c560c1418588dd0d5e0d548b28f711205024665886390c56082447083c7060a0c2c46e86af11b209a406288fd23b642546d49011115e0ca4893880d124a0f94481974311c5022e37f808a811b146c2d784571a45022e2f8844d2e8102262d9861080eb040407d802b1052056202ec263008e097a018d35323764efa017c0311fd600bc7dc805d08fa37b423a8fd508c63f1c2708ff700ea3da412a808880eb3e9c02e802f1f7200c47f584751faa118c7e3807508f23f8423e8ded011a073c0e88f1b1dae479c3e8913b274e3df4127808b1f2502367d3805d08ba00bc7dc80311fd611d47ea84631f8e01d423e8ded00e211e47f0808b1f26093c0998f7d25ae02b476b801323ce1f4489d93a71e3615e427192d8811700c47f5802f1f72017423a8fd508c633847e340898da63e4a02ec02f1f7202447c9805d1faa133c7f993631ca9017602e8ded005e3ee40188feb0c8e022c3d087a723da22246368088811701746f6808b00623fac0178fb9011a124c271845108a63f8474780592512313c76b81af03724cb478d408d805e3ee402e8ded006202347f5409180623fac3698ff70dae3f5427280311fd602447f0808b0dae3f542498fc70cda00bc7dc805d1bda00d49f48e8e812300c47f586d31fee00c4017805d0116163c25d84e1096d0236bee8fc68117022c7ea802f1f7200c47f584cf1caa3fcc36b93631f25022e7d3802f1f7201746f680311fd6022c441888918e644ec7e387a7044a3c6c27084e31d1e016462780bb0386335494d408b805e3ee40188feb0c8e496c044c6931f8e01d60188feb0cd220b202ec0311fd601d47e3866d00ba3df40178fb904963da47d380891b964e2466940899e36019c0188feb005e490c7dc407580ea3e4c0188feb19ea01d47c9803119dd01d615d805d80ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19b448e868f142a17e48a089d90ad30f9c38885690f3253f2347c659031a19b448e8685140a12cc4fb8593083e4b84414918d11d614243be85cf01ca1394862466d831a1a14502866d129e196425989f70b261a3a44ac423084217e4408466d8cb21a140c68a05096627dc2c9841d084619b444a8853109614da44ac685031a281444a8a150bf2196425989f70b26108c20f856b0312062c44648958cda1964342818d140a12cc4fb8593083a108c95192e10e1e25dc1e58537109a22d43af466d8bde19640c6814d02ae57f44dc4659831a19b44fe85c10cda063432c8a15195627f2336d43f0cd91eee211841f0f7519b632c8a391d0e19b443ad83509ca4daa336c9290d0a12cc50d8659147219b44ad87811d0e279c9b596c5196220a48d384e5114627140c0843f02a6324a336c65907a619b451c87db8f025812336c7830cd9196632c818d0fb627f44a7818d289226e42e0931d09f2225443a891c912b4c7427c8685031a281442f89d907ea07fc100870f10ce25da3edc6590f060f6ca1a895a8cdb17bc2e086128cb319649b587db0d0a60d4992943f09f204b451788f50bf219b23edc65903be1a14259943f145e286c3ed88918bf25b140c486b68cb3078c0ef8685031a108c2108a050bf2203c45c8658911b44544ec4659831a1962441c5f90d6d21a6269801f0a6d1bf620e8421018e134a342c5b510d2063425989f709fa1a141a885112b8617b47e5891d0b4227f2342c18d10d223ac3428869031a23ac37e894e90eb1b14433894f233e25da434c8690f0632fa434c41d096621a43c18fe31f7650bc041843f1fda01242428dee90d321a425986c512a921a627c92488cdb1074211842103be031c3364867883a1084a4391da8dfb06348c989990bde1bf4a7a885d077225dc4dc941703e6589c068816504260a8242ec3c70df920de0ef882d91aa1fcc4a746b78846107c35b4829a5c213b4bde47ad92be1c443d6480b8b8249ba404c56b036610123ffc7290c651fd610981fc8fcf01f42f547df87fa09aa3edc7db0b42166c51747db9252164c49647d787b2468c06881f301b211323e9c41d0846529437d92028f7718ac9f647ada6de252a3d5c43f087a003cc0047a3883a108c210859309a2007c29a46e7883a1084373472b89fa140c477466f82be0b4a0c6c66f0966107421083c10ebe1bfc45b884309a2135c27e80bf12aa23bc2f7818c8cdf19bc1df84b30e561b1427e8a2b11de0f8ca1b899d05e6585a395c66f0d8a12cc27e918d11dd1b1620e842111f512ce39586c5286e1e8c25995cd07ba172c4a986b90f561dcc4d647ab8bf21dac3d4d6a911811cae36294370f4612cc3d485b30a2603dc39547a99486268c3d2c3e30ee51e8e362876f8a261902395c45124f91b1628686c48e4f1c3c0ff46e787821b9a387c5ef07b2468c386c49d03e519be281866e8d8b172c36246e386325bea362c6c50d0a1b8c36246ff87821bf620e84210a061b9ea43875e8dc7247c32089692d6a12ca365c31929cd1b262ef85868d8b1b1435988f48d8b172c98e88d503be12cc320890507c6108c21086c5119e0554b8c8a072d021f141c186f110222394b2887290bf223e2362c5cb263a23540ef8641120a12cc30885df0c7617e447c84512f551aee2ef8a4a896712d425946b78c56214c2b546b5a3b61abe45b884309ad1a26ae688d489671a2447585130966253c2e5931c89671a2447586af123a17342898617228227640f1877d0966196445791272882570c50246af83c61a2447585130d6627f4a1b89990d5e28541f486b50b1e16543088a050bbe196445786c1224e234c3b346b58d1223ac28986b313fa05540f1841d084614dc42688b50cb11abe344918d11d51a3e20e842302aa36dcaf3468d8f8e091a344c50d0d6e14342e5931d129e1a1620e84210a0623ea337c41d08423cacb64466da78e134a2b8c423083e1c442b8466788a24b1c40546638e4249c232cd47b129d19062e593208c7f029c09b44b3942a12cc482463d88a2257a31dc4230842540a31cc3192ebe08949de463787c609a41de89068c6302342f884510c6118ce04685f10b5e146c2c292710c63116403e939d0986131400a462b8842108c3dc45d58b3e5294a5988b90baa21144de43579f2e3e7c2318f9884673e741ad8f12832301dc94140e9aff25bba034ce6d196d01960348461254a4a74ad6400986ae06ec03282b704661f743ef87e1236e1eb43df91c72b4606449be800905ee03a20bfc04b251a05fa30cc2ff283517a616d81fe8aef0ef4b434555abce167c4e0454f877a2772299cc67180905f6015817d0306034436244f19d8a12a625484f115ae056c58b44f182a6055c5b444a996922bfc0aa8c00894f04bc021806b244e08243184233856e018411944a5866a5abc10c408b8c8a1bf200ac015011501d600a807489470054660449d802a27a204cc0150131123e00a89d488a70054364444d802a3152221c0151445103600a8c6e87ef005462643db802a2e32152c0150549005e00a8016871b00544ab4387802a25421bec01512850dde00a892a86e70054342436b802a1caa1afc01511590d5600a87fe866700544464323802a21d2171c0150dfd0b6e00a882885a7005440442cd802a1fd215dc01507ed0ad600a87e6854300543934245802a) (ReplayFast.packedGroup 6 0x285c9bd84b3091a242c4048383128e1b8c4a5448d833a450465c835b129510964b4814712c613fc212894f07fa007c4af814712c6181443588770fe2208c97080e7020a25042be86b90e424722212d36b25460ffc00f895f028e258c20f882d0a164664212857b0b063efa00fc41f091a135c4a7801f12d24a8c97081890a6a1dfc6bf84ed01c9007e246801f0ad245044a5454790d6180229ac48d028e258c2fa86b689af051c24689630a6a25a426b8821108a578229ac48d07fa1a2424681470f46258a26bc48d028e258c00f896907c6151c2b4870b1296066c1fa93bd128e0eec26b88d5080e0bc4a82894089af252c0cd8658891b007c26b848d0a6a1bfc2fa885309fe107421085fd2a1221b442488da90a717d420e84210f4614042fe950910da25dc424c83f07b253dc26947a38bea108c21083c126f60e6c21346ff8a6a051c47f86ff14191a3e20e84210d5e5a9a2b4c5f90846107c2b44535891a051c20e84211a2a02fc34788ff0a6a140c2694535828e5594519841d084620f44209127109a14d437886fb1ab6273452490cb288227aa347c48d1a2a02fc20e84210bea13fc3d1448d82da05bc0a3868f02de05ac20e8423083e10842fa937b19d6337c2468ce28d1f1a3c519456b87b207ba26bc01f09ae058e205950d074a0e8c06980cd02c61eec16681fa89af007c26b815f02d6053420e84230ad614dc424885102da051c347815f02d6107c4cf8189100b1eec0fe456b828e28cc3dd880525c2279451c87110a8d135e0a38423083e135c51985f5110607bc05883d9031226042b5885723b5135e0a38853111a034c06684d710d22832446c147083a108ca7081ef139a0f6437d898b0a6a4804af944d7828e107421080bf01a6033406b82cd1316315c4d384d72c02541a429c5f50846107c44194e103de0f6444688530ad60624058488d883a108c42591290a6a1bec8ed89709107034c06682cd18b11ad620e84210d6921a616696c4891b123421f47bb81e21eea402d5310c561eee075802a8e570fbc135401f803e242c0a389310bea108c20f872b0e165cc43cc886f028e1804498472b828e24c43dd872b0a8e24da395c1471262107c21187bb2e62214c2fa841d08421ee46bd8d690e5636623ddc7bb126e20140c492a3126d20160a389310bea108c20f856b0f3221bc2fe918d0a16233a3ddc14712621074211841f0e2224643dd89290fa624541eb937f0312267c429884b0a6e14d40a686f129251eee0a38931247a24541e3842a8c5703c4a9545478bea108c20f97310f761e641cd94fc89670f04402401f8aba007c2fa862b0316220c434841d084610841e0937b100a12cc66f8ceb0366151c64e486983122232404c3bb070a2016211842105b20e6c9bd47a38c02289c269472b891a20a2315c01f083e108c2fa856b0f3221bc300401f803e051c4b18a330c5629240a383fd07ee0f644c59449139a063450686fd870a330a342c20f259119b63c280c08ae317e41f38711031615c41c08317100918ae0a3866d0c5623fa336c147289227341e385f92c42262c3368a0d07c60e148b091da8cdb17c420e8423083e10848c1934b07de02fc06684d7041e20f4078885113f607ea315c147289227340c68a0d2c8e217c4c589eb09370f641fa83f6831b0f4c1f783f6803f051c0c6862b12c6126c00f866d11fd007e0a3801f0bc61a14347c7d313991a1629493e3083a108c1eb97c724521a144248537029a0d3c0f783ab07620334b6e88a48d0b15742598894803f051c20e8423084254744e683d72bfa07d40a680bf0a6e007c26b466d8a5215740a3841d084612cc0428895139a21240ab8536893719b42ae8529028e107420f8faf1f56377c24d85d28cdb0634294855d096617e420e8423112a1adc424866c8c57063431585290aba12ca336c1b10a6d19664a580f7269112ce0a3841d083e33ac67184b319bd18ae44a886b2bad06360c68147149217d4211841f0fa618acaeb89d30e1621ac428856b0312062c9bf89f0896712342e9418d831a571c38587d3096618ae211841f2e624624aeb418d8efe1f4c20e8423031a14dc425886d2bae12ce0a384b3139906363e981470846107c210818d137227341e085f50c024dec4358877073621444118808831b12cc2fa818d0c0112ce0a38085231a23fa0c6c423083e1084435887710a22044411856b07360e540c4818b036610146a789d8828f0634342868f0c561bf42598a43028e257a259c72b0dfa18ac336818d0cb212cc4b485ef28324d2c05f814d083a108c210886889671a3c0c683f12986063433686fd0cb212cc4aa87a30df653e44a3472b8dfa1a3c32c84b30b1e1cac2c98cbf12a91cae37e868f0d0a32fc4af46fd8c561a3c336818d0cb20fbc39587f329ae24144e980c70dfa50b4a1c472b831a4dac2598e8710521394336841f1f7918ae0c686590e5622a40ef862b0b262242441c1892d8918ae2fc862b10a6063432c84b32d8a062444185710b2a277c8a0892291531cac2fc818d115220f442883db031a19642598423083e25542c989fb2d8922a6336841d08421342395c6850e56257c1ed818c8e571a141e686590d1e19b40c687f3196223e44e480c702b650c437e468f8f060632336c4b3031a1fcc395418d8cb21a140c684b30846107c4fb8a050b26)) (q (ReplayFast.packedGroup 6 0x15c44f5433b828e001c4b1817902ce0cec1f183e1149210344d3438b8426080a19dc147000e258c0bd89cd02de24c439b96a682431fdc19d4007800e0e2c4af85f5073e142c1cd860310d621c443b91270f621e6c411812112d22494a2089412bf2252a090c0070242250420fc10525c10486003801f0b2e25542c8895b0a160e6c17a812101ca1dfcb16894e82431ae436e869125c2039c27284ed024201fc2e3438b800e0e7c285839b003e163cb5c95f1033a25044a783e1071625a4390895d2b690e7e00388d5073e46344b4439f800e2354211841f073e257c41691930f5a250462c86c1031226ca1cfd5c30737001c00f858f1216168c2cf859912aa256c4af851b0736198c4b4439b800e242c1cd800711aa17dc00f859f12b616644af851b0b4625542c784230842114428792710e52252c1f3866711821ee41cf8837070623da1cdc007121617dc00f859f12b616644af851b0b4625542c7953f12960f9c938870b0ed2231c422827c86f311642c34007803e001c1bc839b09ae17742cf859914720b9451745dd926e24a417285911259135e1cd85dd09ae24722eec59f0bb90e6e0c6858f084610843198937123a0ff432f83f7125a0f642fa890f30520e6ca814633a892163c2d185990c660ff41fb83d90cbe28144e486fd1309197e32d87210a3618ee41485848c6728ac32d8a4286f3001c1bc863b0de218cc20e8421233e5594a8680bf0d5e47c4af989768c7718ccab2840b24d60ee426b905f140918ce51c8d5b0bbb135c4fe4379803e001c29484d706f240b4af88a1489a7107421186fb294a480429d448b8cbe470cbe3870886f30de46ad8a430b2228e2003c01f000e17dc24585dd09a6102c1dc8df289a717dc24585dd0b2e164450d84d309f2140431980a718b257440cc8193054917762cc85911252512448a83c705a9134e20e84230842134442188b70bba1d7a245c63b140a1fcc47c85f7083a108c20f84210a0209f4435886d102220fc6718cdf0d12339c269892d091602fcab28e7b1a2918ee1ff85f70ec618ec0a3878519f91a2620e8cdf083e338c2d18a2109161404673463391f2164447a4379940a16444fe424187820f8c2fb8426800f0904003840b074654b2003c241003e163c003859d2be20674a96953507ba1ed43198451137e27dc4ef86fb06f118ce2fb8423083e10842c5870b0ed2230467187b8801702cc0ea96c7008600aa003c241000e002caf889fc80170f041f185f72a6a1ed44f289c506fe101441088450c06570c28388f4800f09040d7855d003e169c42c87bd035e15742fb800b000e57c44fe818f033a32e431d4241803e163c12085a30c66167ca9a89e507ce168c50d85f70b1e1074211841f08421a2443588110d6e338c66f81c309223142344c5f70846108430184f90d121ee446086678ed21dac38586b90ccd1a2620f86888d6f108c2108cdb10211a262288ce28c6718cc1f395350cb6277a319c18d0bee1a2440c91270c661da2344d4490cb626fc2a489f68cb7512428d85f10cb65d040f9855303e21c0c1d183a9086e273c0ff80b70425196e28d816702f21964a9d821300561154a3a46598a3617c40fe820113c2084c1d792f0896709a4105424189fe0904433890e8483007c27f8241119e17dc2c7841d0842509cb1085df1252167449184b30846108489388110736234c3b444b3907a1342120c1070bee051c20e8423083e1084280827d10d6204466f8ce319ce122c28a401f8966090400f45b187b251ba212c3c71be509062fb842308424dec1ca8df2803f12cc212801f048115f605f868e8483051c51e8763083a107c12089310afa28cc3e989cd010a4e8c47f95dd29c218941528fb31f861154bea457d828e55942d88a308483051c2be8241139a0e043e989eb0ffe28ca120c57d028e0214b8588ff0fe628341f18383305227ac4c5872906320c3406b915d20125a9435292950482037231ec147070a0dfc498914113d518ce38586328afb051c2be814d0cb22834af883ef031a24c40ff8a33031218f43e081c88cb30f8c2be814d028e0f04202881b103a212c1b7863d146605bc49881c9031218c62d7863128e918f620e84230a6d15f60a3857d141a54d44f583c112c115f620e841f26d60fbc68a80b303fe0df40278faf0af23eaa2b4c49d03fd14d6b13824c89df0ff439796f88967109400f8147096613bc29a8a3d05ca283229ac5351ab6281229ac7212c621ae4172918d25d623ac4cc850b05ea43ba277c147083a107c26b8a3d0dce13e427e8a250b72198c22885e50a4213bc84e90cf0cb6114a26bc4ff0dcd12ce00f84251486051c52484b3120a140420e842109ae02fc269883f1a85135e259890509ae05340f78d1507b22854b23899089af051c52484b3120a140420e8423084213444208843109a22dc29b8a39031a5a9c50a44b389661fcc50a44b3a86e54d4c0d89f1096628e43e989d30f6a24dc1c19540896754d44f89437135a0f04ba9962113a626441bf848da3b60bacb8e44878a4606940b29344884b1234416848d129e051c4b184250bee007c4af841d0846107c210937b0c020e6c43588710f86572c893883b0d721c2caf8890b090e2554259949b128112ce4af841d083e18f408297350b0a356424f84f4891b051c4b184250bee007c4af84230842) (q (ReplayFast.packedGroup 6 0x141a7411f82660a445eb868f0a160bd41608bfb078e047c5d2831323b622dc89687eb0f361ae43c386df2c620844348871f0e465d3a08fc13305822fec148868f17ae1ad41ec83c705ea142c6f9875f225a175c45788b70d7212f43fe87b12c62047c38587232b6a304c0c483e518f10b060998bd705220bd428586b5058209a48ed88b711721fac422887f0dfe1812160c29102662f5c17a850b0d6a0b042eb9449097b001c5008c312f9e1814877886d10e21af435f883f22521e6c26887590dbe192c21786f31056221434942c1800e04cc14886b50a161a3c1fe8ba5064e2f5c17a8a010c0621b4438883f22521ec43cd87590dbe1b6c37886450d721af435f80e52c621cec3918021110212f4b178c312f9e1bcc3108795058247e410e8f608583400c1608e5a897b02fc06880d909aa00ac1268281097a01ec27b46ffaf9e02fcb17411f8be2039c08180fd023e083c39646fd898a452a373c7332c61153e17b854e8d6b464c35a46ddad06204c0d646b5852204cc35a86c5ab6e0a4235acb63053a2cfa08ec5f702391a3e61c811b17ad04561e082f102291a268c98b3e82670a4409986890266312c8c9813307de0a445f483e90d820bd48094133a32604cc6ad82910efe0394b9e95b70d1d1abe10886648d1f1ae459f8b4d05ea3112099c29102662bdc08d8b1e82670fbc148868f02660f44357850b0d8a302c1e3875f11720fdc35a46c58bee1ac42128bc08d5f142c35795b716f11abe2fb860310da1f1c3588b3f27ea2f02099c2910d5e04cca7a8bea8d5f142c35746b787d2407a347c50b07de1a3ca2488f10d6e0c2c35746b78226476c2fb88b90d6b311c422859f0c091a3eadb868e8d5f2edc3588b848d1f2cfc3588b788d131dfc060465f8bee537a32cc5ef0b9e52f2124c3f9083607fc0c982488bd317bca0b81f3009617a231ec2f32e3a1d7a2f4c3f50bd202cc10045ddac4e538405982cc8afb589c8a694e102da177c06882cd03fe0eac0a582d2852f004c29342838eee1c641414291852e2adc14889a115250a461488297156e595cb128a8303c22ab2148c297156e0a4453891930c791136360839e88470f5410e831912750a4614b8ab707820a4456485f7158e17bc2118a8307b2468c0f980d901a2110c33783f514ba2ab4a44902488470a5c3198ab6852f0a5c1ed8a7108460a5c1f783d129dd0a5e1488ac70bee2b2414b8d5b14e10a5e2118ac7052217dc9ef8ac8852b0f8c179911f29350a461488ac7052a29c414b84d707b62adc95192e10e1e2a0c17c83130efa3e5214bc291158e0a5453883db156e17bc56483e3052e2a0c1ec91a303e60364068844d0ee62a4a14bc291158e0a5453883db156e2b241f198310bba206214ac295156e0a5c541857d1592595c31ed6f31526206c659457d87c60a5c54196f31182206ca4d876b29622a4c35c82e90ae30fe48cd429785222b1c3198ac930520f7c4f38aac852b108c1488ac723262a4cb7988c12936171c56442918afa18f456483fd0ea615c497083d3020603f46f995ef078e0f2c4368aa1150644a4b138323114e1d6468a82950de20a4414b944e8c7b464c549821787d2085a319c3e330511776893949b23262a4a2e3c3d10fb515f68488ab68ae329c42b4c3cd1be5135e3be919089a70bac8ee4423afae2a0a210c30127411076693915c873f0f04179912c87370a94bcf433b867658c21bec353110224821b1c3bf2d150cee27695b4803f0e6c06e4007803e001c27f86c4828f1c9438d80dc803f051c00f8931067629241cf8a0d07c6001c51689cd0d1e5a6c05f837c83d31c1c9ea401f828e1074003833b1492077c2118421101e231c00f8147083a1084211833b1492001c0ef881110321f141cf8a0d077e0f8c0f48405080e02fc1b1837d13990d8e0a3839f141a107419d8a49000e077c2108423101e231ca57870b06fe0d8c4f5441d828e0cec52485f9147a570cb5c88ff134e051c1cf8a0d1c76001a1cfc7f3028e23fc0a38085073d1036bc582da87371484b2c437d828e0ba417c82f3131645f44d3433b800e051c19d89a72cae5f5c4c5433b828e0cec4d08a0c8677051c3bf83f129ae10320f8c15f0541007ea4d89a6800f051c00381f11466258c19d837d141a007c0f783d907ae262c4e686b50c7a032447f9437134e0f8417587b2803f051c0038963067607c4519801f029a0e6c1d183ad03ea178426989cd02da05940bb8931054216540fc8a3d017a084a1cdc14d028e001c1be8a0d03e228cc4b184d3139a05b40b28177126208041cd87bb11fd0df6003814712c60cec0f88a3307de345410096dd029a051c003896309a6273407e83228677051c003833b0afa28341f7856926d50cee003814712c602fc0f88a33003e163c19d85df0d6a262c06b80d901a223fc1be8a0d073624c416681ff03fa0eac0a5800a8737051c00381f1146602144e6863d18f90df60a3800712c6034406c801f06fa21a451e859512610cee003814712c6107421081f32bfa0f644e6898b0df61abcaf941f1828e001c4b185f106764d2c506857d03e107ae0f581790cb2127411b807728e90cee0a3800712c60cec0f5817b139a05bc498817902ce09341fb92e10cb20fd4524839b147910363bf82bc8677051c00389630be20cec8c18a0c873f051c42e89cc8737) (ReplayFast.packedGroup 6 0x208cbd2953f1561175639785d488571f4c448820309160f0444c9141157a10aa44cc48b0dfa2244101872f07820f8c2fb8abd2bc20b6444c88771046225244ccaab0f2e2a6244ad02506fe294a448c48b0dfa17dc1018ab309f6180c43691290fa6115237ec20309165d4c37e8abb158a2b041e0859d09f6351237ec6fd0bee424237ec2032ea621d42458ab5156610bc2fd87851f75196e3d48d9084071cbc10185b90cb5080e24586fd040614d6530859f1589080e10185b91122122c37e97db07c617dc2dc85fb0e161da4460912923e21bc43c296068407122c37e97db0a6a080c1f185f70e161ea43b446fd8b7217ec5184455956a529454d42038b72080c42383d90dfa5c9c0fb4203987e0f64101858b051a22341d684550dce07dc05e8322912320dc938488f8dce446a445c88b0f2522362ef8588911751fc93548858bbe446a2eaca61158a2a940ab8a61158a17545524883872a1ee243ad5f711d921a63a0834a90cf1ccc1a54863acd21ab2430c0051ea521760d4821306d202f237ec1770df9211e06888468dfb06a40d286fc90b3474402284b68d2b1a5434c80dc90af115c392858a90a70e0c1c28bf49093055c2ea484781b2084a420c5e101790bfe13882ff108104561f185f713de0452421c1b7111521061ec96fc907b16f42288eb290770eec44c47ff833e1ffa373c0d10dcd20de1ec85df0a46446c0f980d903051bbe03886ee905b0eec455482b8f0a191e7eb95ff1fc5122e2fd855d0fa6142c3c28fd70a2a11742dc84512cee3f2434e8fed0892191c3228fbb09163ff240fc5fb0f0a3f5c28a85b91fc6608c2fd87850d623f5c28a91930b722bc45ea859f1fc5207613882ff054d045640e881f022a2efa40fc5f70a0a26f240ec11515d920561e089dc902702b48f5806b03f9203e1d696dd06d120262ef81f28fff065c01547f7832e057c0eb47ef88a212da3edc59d2dd51f662de81d68faf0a9c155865128451f4e1ec85f10b5e446c0f581f28f870e0451b4795890e589c150878d849a06a437ec21306d21bf21c9c6b9072514d624385348e5f1ef40f8c19d03e25b82310c7950c411ba63c689248037006c007818284af4edc12b46e781b200aa26ac3bd0a16032437495ef0bae135442388230fde1b9a374c3bd10da21dc3f488230dcf580c1cc98308393055c0e446c58dd21af60a48526847b087418c9615061e08f4051827302ca00aa35ac6bd0db503fe14880ff0d6a464c17a82fb17091ad635a80ff07a20ba444746b5852203fc8c982f505fa2f5a347c4530dcd099e313931e81ff1b1413380ff0d1e0c14992468f84ce03fc14883db07de2cfc3c194ef287e535c1e88b71169a1cbc59745e990ea3a1a1a7c4e5306903fe8c980fe8413170c937411f8bde1ef41ec820903e6006433740ff823e03fc1a78290823f099c07f877d0d6a0a4207fc5e90d1e099c08f87c30b9e53fc14887d301fe207c3d885ef223602fc1048611033213e4b8d81fc8fa72f5c5fd8c390d823112347c2670cb2047a133c68f2326099a173c3e305cd099e13387c386265d72133c26705220d3c133811f0f821b14b568b3e8f830ff413587bd87b25e8a3d9c74103b91eb6360820a8bbb0fbc2ee83d32e1e0fbc8a0826b040205ac04f96491a2a07742f0804d0e8a5b9413047a3a2d2529238fc0d10bbe0b4c166814a8dff1bfc38f4267a326099a31cc3d50632066c1fa95312cd20d7c31c478f87de1dde8a0877f11020a0cb94826a8e6f1ce434d84532c611cbe37d974c84cf047c14882670d1f047c148850307de21e43128fcf0bbb145413585d10156443434e820100a6138c25b4267986e2f5ca7a95b70d1e2e945b1875307fa0f648cf9141040207fc6188c1301ce17741f2839317f61ae41e394a5062e58c46f988bb06da176413388148e5b1e0ca21471b91361c6a08fd193023d00362f787d6800f001c006471f800e218a310c0070c411c6e00388608dff001c3c7411f823e0a4406183c105fa1bfca4480fe8dff1df435ac2fd0d130f04334d45d2d361ae41ee87788c53606c4d4411f823e18a436280c305224dac073866916f21a24349c6c1072519a69b580e71d0e1e0435c839323222cfa1c9c50305ea44b436d8393071e44d2325c2ed04d22652314c11f0bd30a44adb8b62897b444cadc444383723c721fdc30b23290ece86f91c1214d0a769f58e7b260d0a267dd81338c1a3eba08fd193023d04a61eb85e8823f030c1ed8bd705220f6c08f94f51749047e1ed85ef07b2446c0f980bf01a20364221945507fa30e2061c2910266030c58e8c37010a30241c296c2818704cc14880c316220bf4b4f8b1f053a2bdcb2b964715cd03feb1694b117d5030e148850b01fe047c14882f73052330c09491db07320e1445b88b90fd61e6c42282892f221b7c31480c30c92086433485a31139047e07f8291023e04141fc83b307820bf4b4f912d176e1ae48d043b38782595cb128b9b05fa44ac1ef83fb2259047e148811f069f0bf4b4f969b05cf0f845f5411f85220f0417e912d2d361ae41f083df2c621c8c5e640ff85221ad4099811f0a1603fc5d282c18226476c2eb88b71086533a07fd6572a6603fc2128bfa81ff595c61c953301fe142caf1810507f2180c436912904e20f646f98759071e1bc43ec86b905ce01e436e83230766)))) (q (q (ReplayFast.packedGroup 6 0xd4033805b086e142c40f807300b60282039c0730a0a14b221bc05b007e10dc261452d8b1a30ba02dd35d2a16016a282c59d0b465ff2275c9bd230e579a032cc11085e303a02dc067006a17ec02d8a6b151a13fc3588abb079a1d7c45c88452a6a13ac032405b8bf6016c3c244b18962012425c44fbab6e2ce202dc05b007e10deb8585f280b7142c2fd8515086e40b402d44378e4200bc3b1803f064e09fc2ae85af0e821d1443a8fd31f9a3eb4370866b0e2a22848db89ed043a3d7a02dc0670bf6016c275982480cf464c033433f867e4a52033c0670b1e13fc282860484070674a97835f0fb104661ef83e11515019e21b80670986028641e960926ea4432033c5fb040600fc21b8067023225940504119823210da050c5fb0a2a13fc81680a0886f00fc21b84fb1fc61c84385953500ce1574261845d08a23f240318835111214b4383869d0ab33ff47f1887d1fd914b632d853489f717ec1018437806a019c21b84fb1fc654d4938851b131a14d42fb981b0f52199c27c84390c06167c43696f3149913ae275878489f710dc01f970b0bf617cc3c2443780ce130c2fd856b157a016a167c4fb1551028621c97d50fb60282033d193006a00fc37180670bf613ac3c282cf077e606c2d787070a360bf4b4b84070986053440d8a4b0aae1f1c0d281a9086e5fa41b4802b049a5d9a167c50b05fa205416744eb8b5e146c390858508a213aa114d125103505f61ef8aee80cf464c01f86e30452606c0be83bf05fa101c0be881b0f8e443c8948229007e1b8c13f855d0bf61e14261845d08a23f24031883100ce47c2114c17d007e08a42ac886c845300fc371806591021c84b1892e1007e5c2c22985f309da1394114870509fe23b47de8f5f1fa618147d6802f1eea14b403245598f8e443c0a687212c625c2cb6c845282fb00d401f86db0cee05f401a803f2e1617cc8c985b910ee208c43591270bf61e142ac85f71b221c2c7c5819d1fc6167ca4d8ace8be711442dc84598e424b8461f845882fb1b6c4359127007e00d40be86768ab358b45a1417dafaa17ec28a84ff02fa17cc2fb949b2326156459d45f38ab22dba0bec5150e42542c2f996310d7205f41cf8b3a8cef1b8c33b46db807e00d413e85010dc60b3e1e082fd135244b41ef83e10d722d741678b368cef2d5c332c3df135118ee17890fa8c37146c2d7953e8bab118c7e445a3823a2d822c6c11d16bd112e024932e807f00fc01a858d0b46130a031c44b243a47bc0318f7f0ce63a449998ff88b47146c2d792710e52292c228845d011a14a42ae97ab034a06a47f191931f9246947bf921d106646b42d38fa90382070c76c97451bdd130e2fd84c28b1b00fc2d7851b0bf6163433187848b1b17ec01f85af0ad7146c3c284eb8e4218ea039c5fb00e5130e27f972088732b143588a9081432a3c3588ac0807f00fc2de80a0832f065c21c84631fd110e67e0847d1bc1065e7d58fb108e2377a0c7c47121e5045602386648143045401f8035031e292c29181db03ae02840c2418f822a063c01f80350bf633fc27585812ce2065c2289677098613140a3869501321ffc21c84b689d700fc08c811484071c843c2418f8bf61e1401f81150e420466055883d0d3a07749ba874c822b17ec28a84ff1fae17ec01f902d0f0900fe01a85fb0302080c2b584eb0b7200fa033d18b236e4d4408c8fbb27c63daa01fc0350bf613ac22882030f0a3f240c08ed91fc611742ae803f1e3a04f40da8067089620cc3df818e807f17ec275845104061e147f19677006a17ec2f984eb08a2080c3c28fc919fe060476c845d0aba464c08a858d1ffe48dc2c08f7f0bd6487426184c51062051c109918b0c8610e401f8fba8b1b19dc8f788311066462c432858d0e2904561019193022a142c40f458d8c361b8401f8ffd2efa3eea275c203006a06042fd84eb0ad70cec3c28ed889d7080c275858f0bf613fc41544eb840600d40c085fb0f0a142c7f18ed9304a12a42ce85a315b22c6c17e83cd13b9122e861804906ad080e10184510e4216e47c592712cee05249708459ac62093427286c308a610e434a84b0867756845378a5b02a62a7a101c0350bf61c840c084ff0a2a3b2c25485f302fb1d4c970963110524a8c27591990aea32247e5808308c23eb2039c51509fe439202dc5fb0a2a13fc7e5403584060f6401a85f12bd2531c02d816f0ffe03440fb405ba98e16bc390851b0b0a01ec2f897532bd20f6402d816702f9016e1ec81f2806b080c81682030e4217ec01a805b0676116428a84ff00e601ec24580d927d602b47658fcb1bc646d47d6448b840600d419d805b08b215aa039c3d90b0a07bc291932b00e61b9a22cc5fb10521c842c28885093a1454995433b806a0f6419d884703dd0cee01a820300b614ac0a0950b07fa35cc24581ab00a22204130405b8e420f642dc92710bbe446c41b870d0b721144b3b8721258e17ecb0e86c308a61a54b3f403584061c841ec805b006a0cec404858c80b7162c446858908b2175201ac2030e423e2c2fd851509fe39ec2c786db005e3c443238de31f5a1d043a2803500b63f4c7e68f9b08fa210a36dd2d708b201ac995858c8bab148c447448b8f1a0a02215c2f50db5080e24582030dfa10ac55d8ac1154a0f0427d85d50a3657a42d7888b14c2168c1c2860510ee) (q (ReplayFast.packedGroup 6 0x1ac459b44218d622a2a1cec3d1211a0e721c7d1290bee1d7c1c7876b0d7215c21cec78b0842220c1e883ef06325a94b3482250d5a4dfc0d381a306160e74b0a85d52c660da2441c5f70b3217f44369129023622aa210c5f70b3217f4436888308425bcc2128a66910717dc2cc85fd10da5bcc3588a648f17042c07f40818102490a02bc10b11d223bc3f995331872166427f80572a122ea202bd533187231640c495cd07464dbc60b80f709fe17f44369129109621ac4288a1101ae588444181ef186a176c25f84c10ebe1d640a6932d2b9214dc1c886f300ae1c4c3c58430910744a4b108c350ebe145c44148e991d223bc3f98b6711e735b460346ddaed61b72477c8e90fe616642fa860110d6449ca20936f124a464c5e348e9821623a408587f309fe1ac4a1b8bd691db07f4ad5813491d7086c59348e98fe630e2472d7d7176d238e13b834088130be420448e18a16549a0e4c381039122a64548a5491bf0bdc26a42c185f20b0246ed47b168d042e8c9810a85c7298c9fa8a7885830ef48af83990581023604682e291b7092c09a48d994c2591c57548d587c660c2350c3f3242d0cf6138833c8ab30f6413880d70606458c2ac86ad0d4236ea469c21b084a2e2a454c3df3061221613882ca902f10945a847ed89fe54223e6c42d096d1d9627f87650fda52fa3b2c845102e5322392c5f70e49197e36082ef0cbd18c627f86c1110914d62fb8d2d0ec90b06afa80cb2e8d09060ef87cd2a41042e27f85350582042c454803504820b944244535821622a401a824114ee56dc59182e5171217dc13e842510da2df489487590de20fbc9b597590d4d042e45482410d6214d4a7a82e5006a18942fd95b7166606340858fcf2bfe3f6a29ac6b1006a0b944568631117221140c68534919f047459148cda47e07ba45ed50914f522b68ed8a86915751ec2128b3491531fcc12042b99f0e3f4415c8f74913b039c9b546f998d629d40658a868c6329d437c8a86802b17c431896750f7e06a426280148a0b0da4282423d87b208f21cdc0130735129e253927e8cdf05ac3374861870a31f2415c2fd1055123e94c848e86830d0443041e785de079a331c5b90cc5226e2f780de913300d407f461984e2186243ec3bd196914e62cc8538907b0efc14a483381ee15aa37fc3e107c62a5a120c4ff048111668b78bbc88672ccc5ae8b5123e2087418c83d52e1910c621984310dfd0b568ed8b94848320cc16a8035107a116442482412c8e2e22424ca771b562a5a22cc2d508b2263216ac83301ee575441e918d05aa606c42480f72baa121cb55889c90930f046f988490bee2d0a424c3c1303637cc63f85f707062f4216ac3c105aa2bea421c383091920f64d0883390662bc441e8035151a20a65c088290436476c2eb9428907b46345ed85f70c06086c4368b81225251ec59c9621090e2f544248bbc906720f401a8843101217dc10d883d006a20cc53e483da31a20f42fd9780907b21f48c680f72baa2264b1084870d6220f244cc89b113216bc1e686b128f637cc45c85d7222e23ec9fa95e5085a3d445ff489991320282404c809157514d629a8604908309a442048a18d62305a44ec549204a2eea44dc6b116cd22662cf86b1186922460aa8bf8911f17dc445c3c12501222610981fe910f0ef4629448d87821232442c3cb05de44b241ec83d182d21f64218b150bee2bc443e848711e62bf243ecaf110862c542fb8ad50e4b0f34940456b8ad61c944e54843931a463422c4487890e210c06980cd0f761fd2421c487106e201410987bb103d21061e481df062e221a41ecc350f862ffa41bc3d702ee07ba41ac86d2a4621c2419c03508b220cc4159636906700d422c9664906353d4578482b85ea0bec5c0482981922e0240fc201075a21044f04815ae161c1406e427b898e09ea404cbdb29ea2ea23edc4ed003a1e12247d24b091d11663ed88090b7259dc2fd84590f0920262fd851509fe00d43128fce8fb711442fd88290f090b661e082d884c7097c13180470159005604680148fb314b47c140d1843a57ecb21825f00de234406885a68f7f1d5c92e456b88a25afc367932b0ad51e363ff80628e5f0fbc353433186623b9238ac1b71e851c3610e830f22b91b6e28d85530db602b237ec2730179154e02480450aa51b6e036807128e90ab615685590d591b3e22891ca8d4f07fc341c1a5049919de2ef8d228b1b1d3c2c687508cd706dc6df46618de21d6232ed2671b7e37740e08de48c8f188c9b945f39f7e24bc7ec45e78386378a2ddc5bb20b917561d882732f7d16ee87386d321d116b6a1282aa8b531a8c27945a7843a168eb2f915c89bb13742f5459dae2a07ba2c6c661028d15ae35386ce8ab30ab432e82a68a5b179c73783b68a0b00ac37380bc80e700141e8828f27ed019e8c787450e721a0c2d4858a806b21e401a40638b76292a02dc48508f2382a01fcb672fa256e201ac05b00ce00d401f8a6b079a13fc6f98cc90bee5b5cbe8403f8a16016c01f80730a361574a9a84c31fae11742d684510b0a3f240318833106a46b44448fe308ba14a438385a70ab212bcc2481c31bdd10de2ea8fec80e7464c03940a18c0a21b43e380a10d622ce45ea95e715e1028661a8b672bce2c52039c067086e01cc5468217157501ce02d85fb0a1601cc2c7864680e7) (ReplayFast.packedGroup 6 0x72408582d9007e042c951830d01e90a3e147830e81eb0ff43a9842104e203d436e442187aa22041b4c21d06d1103635c8e3886d359ec12e41c9ae7a00fa050c225007e042c20480a107b210342fa85990c0221bc1b78369154e2a6c0c581c9156a0fde1fe83f6881b0284148836981ae0f64951962111462332050c369014110269ef803e85b303fc4798a6a844b0b6401f8753047a089416c810b081216642fa860110da44a4206440996c613fca3d83cd0aaa22e46f98c31222e21142eb95e50c0a23ec0a6858f085a4e521b4c5990bea1804436912903d10b6601f810b047e17d4112827d084a2a6a13ed18d007d08fe8c68290844b5d0c01f41e9a2de2372050cbfb01422d8c9fa8bfa80af09dc350403f807e015c0858107010309f407f40578102015c01f810b03d2089411f91930bea166430088771046606c16c82ff973e134c5e8423f976e464c11f4287877a0eec5c94225844a0a1c17f80ff15620b662fa859907060b6217fc3d901ae589c0f781650f760c344764225850e214c112428787ba0f7cc0d8ab104e20c0c07a80d705ba236c19e4225844a17d42cc82d8844b0a44605962110c2311a0f4c08100ae00fc085822503d20a1c17f85f50b3218044369129286e22b217fd43705210a1e11282870bea1664300886d10ee44a441182ff150e134c54b42ff8c560c648f896d10de2234407592d0850f08fc5db41e9821600fc02b8081044a07a42fa85990c0221dc411936f154a2a1c1c28408847f249c5f5422587b207a42fa85990c0221b44258225012a51245628319043a0d1cbb293d4844b07a42fa85990c0221b489482250ab245bc552422583d217d42cc860110ee208c9b78aa50dfe15220f4d36f0521025606b830d043a457418782730646025411f94968103015c01f810b03d2041c28080ff2b9e21b443b87c710465b241128081204a2d72112c8df1665020608380ff0a02573c43687c72d9216642fa91931686089404041e980ae00fc08581e9050e09f401f428791ca2de20f4c1e904fa2de4612821b8706287a0f4c21b03d209f62fa85991f49089618c83530c0221b4894832704fe10cc300886d0f8e0f54887814d293907a65bc84ff063215540f48c468437086c2fa85990c0221b43e3827d010217d42cc860110da1f1c442822484fb2a949fa8a74844b2f149fa8b428437302ca5c8b7881431f3c45d916e81030f8404085f50b32180443688772252208c2a48b51077e1d7a040cc0b145a2de203ac21d1039015e2fb9091007f042c02b808101fe54cc03a8599157614042ff886f06de21b489487c710d621442fd8785007e54248b78ba917fe1d64378960b182e062c10e834d029a05ec0e38c3522ae021c3858c2f0d3a1d2203ac28700ea042c02b808101fe1664a9982250a0209f4435886d224e44a4a2082d506320fd405083d70236086c087428780ea042c02b808101fe54cc17f412381920bec36f82870f96048a17fc599044a140446942258fda29f210dd20d2ef20914bc5834b0692238c468410f8a0220a2051d509171501d60858057010203fc2cc9533021e086c280827d10d6449ca208075014622845e383f9020a468435c8f8481470f6418c80a32d4a0fd4b34822523a64ef403c81a30dce0da4b0a800512fd01d60858057010203fca998599021e086c13e886b224e5104436912900ea45bc5f74075821e042c02b80812a6603fc2cc821b0236108417f80750c31108613e886d2252116210dc4ff0bfa21ac4369127225251044928aa7151a08e424d8454821f042c02b808101fe1664a99860110d621b489387c72882043c28080a18bf61e147f184c30b8a464c050410f94d62a9c9fa84ff0d622a6c11c8a8c8103015c08585fb043603fc2cc810f084214043128fcf1fea3f6c28a87450926127c2568fe51f863ecc0408de88843043c08580ff0b3217d43f68a8680e70dd437880730691043e08783b987a624f21c7c5f50849043e085838f0a020ee437c842116f2043c599442181fe1d8460343b9871e140408588990bea16642ff886d225210841dc83ef061608743ac86f10b4e0d3462f92ab009606b414043b990da1f1c1dc4421871e22642cc85010bea17fc43691290f8e0ee4206c3190cc24f521dcc247102d0e3e0858a7511e60a4210dc05704360e3a1cec7112945086e085839d077218948c980ff07de14042fb85990c0221b42fd821b081a512447882e902362e0c28b8fdb1f9e33c487785d30926127c3dc86b9106a13347d9440d8a0217dc10d811b084a2df21dcd193073a140408580ff0bee1664300886b224e5104436912907f61ac4212875917764dac3789627004209321cec4ff073a1ac48c98848873b042c07f85f70b321804435912728820e748c98420873b042c07f83d3295a50543c4839d28920c642ce843900e60534b868538873b17dc1ce842515110e762fb85990dd218021c7c057071e1e2c2cc85f70c0221b4894839d0a025bcc8ed8a62873b015c3c585f70b3218044359127288221b4894838f01c20e742b888eb0236175410d875f084a1d641dc8b250de2578c2928319081917562fb9509119d15c62fb85990c021a34436439d8c0221b43e388bd2a120b8c8068a62871f13fc3c585f70b3217f4435912728820e742b883010bee17f44359127071e21b22b8c421023a))) (q (ReplayFast.packedGroup 6 0x10c4b22843330522e1a219c4312c8a1dca218d141001910961798b8681e75aac2bb40ed81e603b4210cc75005510764b285c9081b029c8a14055814e0152204c16102e200aa1fbc50f0c7d0e7613980ee81131434044439589ca53521c8c6c1085e42b2044c451246602221b7c75f0996213a1b4cc5901ee31a4988933123950c3e18791da86cf57048ed430fac2222da171d4e5115d0b661e685f925010b5616a919315e10b5652b94f515c90aee3be80e4856b1c8c15a42a7832213ca13ecaef0e222bda0fac21d22ba169c6bb830e82cb0f5cafe8165054a07d213ac2eb06fe0c5c31b427181925152123c6150c26137c2ba423f89b64af211ed0a921ba11ec7104237afca235c630423195aa2c3c0ad8afc83d307a457882fd14a107a61798c94801b00340f482310c4a2ba4beb8adb047a3e341888a5f29ea08da11ec2ef147e2be211bc30515f108c611883b9001908c600681e915b656dc3f98a5e83d300340f482258c4a1e0c7fa420f818e039c25e41e987b6159439685c703d2083c36087831fea2ec47fc420f94a256dc56741e994c256dc56e400d841e089400681e91176208c6598af92c4a32cc57c8b0907be20ec4d498292d362c0c52f8ae905d208741ea8271067a0a9c6938ada801b083c4f3820f044a00341e0875f1176208c659943715de0f7c11883fd1102101cc1881ff05d22b7c52283d506d100364f383c10ebe22ec4118cb3046e08f40068a510cca2bba11eca4f0cca2b8a11bd647115100361e0875f1176208c45c911704e2003411b969b07be2954b648ad2846f0f0417482fd14aa2934bd2841d112908961078b13044a2b54adb918d14ad0896a5a8237044a2b9211bca5709ae20c2112c3fd0e4e0802107c20f044a2c8458a83c10ebe22ec4118cb315f650dc00688d8844b083c11282371626295c11e8ae5232620c211ec5ef001a446cb7a8af0846f089410783e3135260a4b4d8a5f149e0bcc0068a50844b083c1128b130bde51f457291db115e449c9b78b072882546c5884225841e0f8cc14969b05e650dc57c947d15bd083e112820f162a2b74a3d97d72b6e22ec5758a61104632cc4428afa841f08949b7820f07c626a4c14969b149e0bcc9178a50844b089458a8b0b07be26a4530969b286e0bcc57d4225844a083c1f189a92d4e60a4b4d8a4d14aa22ec52782e905e6332463f882314a202fc8be8894844b08f4a3d8225115e22ec8938823046e599c6598b10846f08fca208236847f50dc57b423d95aa50dc1f1969b05e62b3a112d47b1176208c1128b07196608dea1b8aee844b51ec45d88232fae08dc11e8b13044a2b9211ed47b1176208c11b8cc9017e5f5c659823d15d22be403ac3d500e908f6a1b822515bd08de1188b1315fa425c288931b161d08c641d8cb3286e2bb2112c5b518b206a40d2820d0a224c6c07b943712a615ac5d8887503a1083e52b95b715a907a6b538b1281a30f5c3a983fd01a24a8cb6e92e12c72228c45988a5064608c407288672c61072632684a481774a8c31592e103460a9441b87ba81470c6405180bb04ea5a9438082ba838f51040c5839c82f70e141dd8400824f062c3889156811718ac96880eb046e1a1410783a501a60a9416d851e81031becb35403f807e022c085918d0101048e3a9823c821f20acab840d187b2049a051c0bb043a597a050c7072cc5022e01f810b0bf6028408385010116034407f85f50b3217fc435886d10e21ff442887e922521ec43cd817b021e0acc08291910d9a578c9759625031258e4451870b0e66269416a856f2b92111c27a851508ba1f941b3838101462344b17807902462e8a087c6250a02041c0878313105610ac206906282f7042c050810701a203fc04581c681a3022c01f80a102161dfc07286b9020e356c070850101fe17d42cc85ff10da21c43e3879b2996189475b824708562c8a045c03f014210242fd8107113217d42cc85010bfe21ac428887102f6042c0f4808b0f3621b4894883f03921ae428086d90eb243bc34886f105d203420e4c3fd2c62039471c870b0e721ccc0108177049a0a040c497032eae15b427a85db0a2a1f34268417782ee38da045d657020e2264045870b2c621ae40e4408b8b3214042fa85ff10e21e6c436912908b210ac2cc85010bea17fc438879b10da44a44358851071e26d45f7818b0d7e0bd435a856d22ae1d6436f85190c8a1c6c04541e982f6041c44c85f50b3214042ff886d22520ff43a981e925c24a8cb6e83d501fa228c4538017043a0c3a0bdd657020e22643a987232c621ae40bd823d0393166428085f50bfe21c43cd886d225210ac22c417b8e4658c4a8b8107113217d42cc85010bfe21b489481e925c20c6427293d50e823f2a07ac3d907ed0286050803f021603d40bd41c78bea1664300886d2252476c2fa8569165104fe53795f5150103d60e480a1007e042c07a813f02f708fc2fa85990c0221b4894918d301504fe6ad803e81eb0284085827d052217d42cc860110da1f1c89491db05c5028608582250142072407a82d901fe2a9c2fa85990c0221ac436886f10ee212c894836f0ebe1d641c883950de2598c428818b0b3217d4473814d02f6071c55a8517133e57243798537102204fc02f8713097e130421842d987aa00fc085812781ae4a8c97088a3024e07ba07ac2250142) (q (ReplayFast.packedGroup 6 0x149cb38411987d2046449288c7108a17f42c8865f174504661f4865f17490256039820300e602ec08c8abb0a160254b078ba9006a54cc30196b110d90466116803501fe18e404a811b154e249438888c30f322304894803501fe0f542fd8785063a4c6455a86f12b9259f40c48375023108b604a811b14fa4c8c4924095812a080e1f794d70e5605c4b67809f0f6507161f794d702da53842be832d26d5058613482ed2e66030e37884d4812b02545b38a6b018600d41ea863916c62d4ca2088c7108a2d8c5b385f70bf61e1418e850b143a2d82061c5f716525f6413480c316a6080c5b194410e22230446191290f3257cc37881612d9e09aa0b0c20316c60eac1d195bd16c257240c4978b02330d2c0b082a081870fa418c953113125714073870b045a1da446282c2812b15f426b40738176046403987f3007e2b542438b11162a02540618ae4812b51242fd8487029e2c4404a8b070d8213fc38885348187476c457936f224e0e6a039c0bb023201cc01f8a5702362c52039c03f00e6030c08580d187de23c41e7936b03fe5b7407e83231a2a187c9bc96f68187046c52640738bf62b7453094490a1601cc06185f501a217f2039c1c507de23c41e7886d2252476c575962700e61d62061c10b0185046608c80bb007e1c94171439ba8822c1a171c7f316290a963f98ba8823302ec10b803f162a00fc530810b163e17d4280860310e21ec4063889d200503462cc8591163502ee08c918d02320a9406880bb178a570ca928bc117761c4432d42a581a202ec0a5c03f15d9034608c918d0232034405d814b111e2d4413ec0f72b9a31641d1819303320a941cd881f05a5052e1f095c302960b8c60540ef8b62509c3de815f0bc210ca075d5cd075a3164ae880ef09490346068918d0231034605d803f111e2c1205dc0d1023202ec8c683ff0bf61e14113977e8177146428e80eb017600fc56740eb807e2b3c57b8afb289217d407584ff0bfa21ac8938d9126de09f228ec519077e00fc82f8af68a3303c408540eb81d616642cf8be281d72bd42c88af681a754c40cd862b01d5034608c918d01a502ee05d80d085c713fc2fa83bf05e6475a069c0d302320b8c113c3d52b9a08341d5822685c71e94085803f21022c7a0a5c5f7107903c62de814a81a704641718519019b4534a7080d3019a03c228cc1190a320b8a0a5c14b02e2052c0ce809b03a91466ae695c307560e8c49387a516662edcade85f528e22ecc43690648a1f17dc14a42e387c200fc3d282e286532dd41948b2c8a0b1c44a2088552b91116697083fd08b209ac1af967d2d1a1c0434744d5a8a25d641ba438b87c62c020becb3328822c9a08cc38b02fa046426a8a79124e2a2226ac3ff021e05f408c850509aa2df2282c50b07fe49a41f0863b1032449c49291d9305203fc8168b92823304641c5c3c120be22621bec3bf084d0466282850f2bb60df453b811930510df628295db07fe0c4c087838b0a1e142c1be80ff0bea476408983df16fd0df6365819d0e4200741be86b916fe224c59b450f87fe043cb564307a05a0c1a282c3ff09af043c18985fb2e7512fe8a08bba897b1c7428e431d8b921c1cade94650ea21d2c18e97a088b30ff4141968d02e21f7a1cbcac528822aaa1c5c16d29c23e54970832d865649fc3d9432baeaa5382194c5010a9d0c1e2fa80fe82fb0ffc01f81e902fa5ab4528417d87fe00fc0f4850b060e2bb4b4f8afb06522b7c44c80a302fa4762194c3ff03d25a7c57d982902260f7c2fa8aef09de03fa183c3e10a1617ec08591d901850b8ec148aea85170f0c065828b23b622bc45c880d222e0cb2145c0cb0516476a0cac195063d0a16134828506521d6c22c42bf81ce0e5a142d4d306565d2414240ed8622463417480ed17fa5a7c60640ed860e46343c280ed05d20c3425e8da9057e0e145d38bd9187612fc1e191db04d20fa417142bf878e0afc3af88af1176208c1c58ba717b230ec4e18c14857f0f1c3af88af1176449c411838b17b230ecb3382be897f12fc5d344c180b61302268c0e50e7258c202dc4d100b608f2268c47308fe120470744cd9fb637a40df8ed089973b3475c81b91b7d130e71097b708da3852260d8191c3d12fe5ec815984d2056225ec30d0c49049e09388550ed912b6ad58c58866706fc6ed417b862e05ea0a5d52f27461eea078c2cd0bbe07fc0fe83ab01e21eec199814a894b026c16641278bf2049a24fc6b71181124e1e494ec88b30bbc9fd44558d2e03721c5c40323e60f8c5f64339898a0e2a0bdc38522b605ea0e9c20d01360ce2075c0eb014a10240e944398782332a076c00d01da0cf6052833c88671eec40281990a0903b607687632f010836ae68c59075a064c0cc82cd041a03ba218c3e3227110860d08f22867b0c3419ccc5901ee064c0cc8303841a04d2076c0ed231a30ea076c00d08621084219830307821d7c45d88231172445c45a87f901da309c19c8b7b2fd220ec05f81f518190ce618183c12c42577419e8c49181a084437d837f067103b6181823b2e4a03b430c443387821d7c45d882319662fb2210d49f061a4b849519141110203c40758193084110c6006862508621e145dc8da905f241bc219830717d910ce1e0875f116e1fac45783e104d21234a5f8787101a02fc065832916f6538460644319b6a) (ReplayFast.packedGroup 6 0x2f545d1953307d209a4a9082410f8a0c5418b912718221da40cd83f5283905de8c98021004a077c08d809b15220a441528a808133009408d809b077e03fc2fa817700420a0414783e307160b5c5c18b990c760bc40cd83f5103227e4c0191c503f6449c0a685070b1e03f46c881d917561c2c0ca8098851f2ecc88c8be6850305dc0108025077e077c08d809b15221bfc54084d305d609a414d8819101a066c1fa95310fe20afa0bbc025023604740bb828107162e3c16b95f917310a065d98b0107be57e461141778236026c08e8ac5153e0b5cafc8aaa804b046c04d8a6f004a57c41948b60804b046c5ba85f7013629bc596802516c20fbc8c98b3d04d20bb40bb402582362dc45ba85f7013629bc596811d16960f8c16b802516ae206489395f929362cf208dc11b2326425c010411b8502464c04d828f2be22ce4535811b16cd0a3e8c9802101360bfc147879685ff2de4171d093307d0a068c98021048a0eec1ff809b05025f64164d027080d0a061dd8a750a1e2992122c3e107c62d0a04dd18d26de0b248c9809b0fe6570c0ef8021048a311c60f8baf17c609d4618424583be0a041228c3485030a0416b8b9918b62f2a16bd441223a20ea164d1930042026c5ba936f16ae0b24ae18b7085935104464882310760b22140cbb318460f7c0adc37f2bd9026e8c9802105025ea43e287c7224e206c436815b307e008404d914105ad026e0ce952f2a6a008441d82ff0bee52bcaf0870b0b1e30fc0ed809b0f750b5e41d8bcd09a62e6a140c7f32326570c9b7828116c62cfc4938b2e822317dc08842d584d20f941454245a3264dbc5ea8c11048a4e32164c7f316c10b0e1bf843082b71fcc08e815b0586464cae695c326de0f745d28bd71082304a161c0212d722fea0adc1df0bea164428b82c30232056c9b78c59031214145ca943b0f8a1f243e38811109a21b4a8885fc858704745d493c117fd0a0608c85f50b220b0c1408546858716442fa8b3316ba2d9c5a1837f110e208442294c085630c5c8a08aab25c2039c3bf841701ca0ba416b86b923d22a42152d14105372b14555849f072d0a3e2c880fe8503449c4929441166d09165d186b718210136179804c846f1a543a6414b8bee0f8c1be41018e02052a07dc1cf254501ce07d810100e508b61a182b0844f5f9411b88d711961bda0a5c70502960a6c072420b88d64332101d20d048907a61d883a72f15052e38287010e66052a0d6c1b30cd505a61108a46829f418c87a86d321e1052e14d9630824705a4015411d864e04668c9802081e3189c311873081a70bb492c40d1893a076a05dc69b0e9902862e48175221a2592039c40903b9013617c8b22804302ec0108073009a048c3f980f101a62f1c5eb918d17b602842fa84ff1a5a5102050c0f117ae163c2cb859117a610345ea404d80e6008405d80a1177a2a24af88bc10bea01341e881e9178a142c301886b224e510425f404d8176008403980a115122df4026960f1669013601080bb00e602840268bbc8143080c54680a117b603442be811881a302845ed8a8d1702034408cc11d167103460508bdb0bee2a3428083d708161ed45ea811901fd028654684fb0afa0282039c0bb004201cc06841238fe62ef2039c7f300e50346010814b02460084085803f14a256dc0688ace8247008405d8073807e2bc2010c021231a01ca010c0730fe601cc01080bb17fe24942fb88c7108a048c3188b8b09fe570c07b820d0bfa2fec06a859707ee2fda091c021017600fc57e4073804201cc09180bb10f22a6a039c12300e6008405d814f0f824f7c0d641e98efe5c3a0d6d5b7168d053e09180bb004200d443c8bff2a66142cbbd8924824701cc01080bb02462a6c53c8269029e06b48a092e11532039c1f291db115e1fc416486b90efe10620d6c0210246053c03980bb153657c414885f507de29e41348aa502ef1b04b48820a8247048c03980bb004205dc3c78b8b168e142cb4988be82ef048c01080bb1ab653d45c5412380e6048caf8802101fe17d402681ad0a1605da0d6c11b16a105dea9386b11725013631283ef298617ec8a0872b02d6027c68a87fb03ba0134027851509fe1d143a0873b04c242ac8458ef921ce43ac7f9918f194219f2091c02101762ffc3188b8a80e7008405d8073024600fc9ef8afc8247008405d807302ee00fc09141779ab62a6c5c5926905da142c08985f5225a2fec35c801c80e70084039414f85ea0bbc53c412394a62b84b078ad080e700fc529811b1609008603983fd2b9a048c03984590041048e039973d004201cc18995db11020ff4a66826a82331644a8440a187fa05b4a7087df00864b8426a81dd2c821c1404ac4531c710086039918d00e65cf403980bb012a0084951803507fa5b7405181ad02820f543a992e101fa228c453828f063622642fa80a10bf6053c08c81e905ea29ac2758ab482333e544348f88812b02ec01f82d480430ff404a8035024622642fa803f14ae142c301886b10da21c442891290f361d6421586f10d7258c471c870b004205dc126828103125d5cae497352bbe2c3a04ac03f2e5501ce05d8073012a1fcc06680f102322d9c61c8227054a10741e480cb186a16443b2411981e254cc06685fb083a03dcae68c59044e0eac1d183af0326046427c80eb2f26038c26284f32532))))) (q (q (q (ReplayFast.packedGroup 6 0x44aca1588b70d2210b43f592eb04f25d4439986af045d025604a945f012a53fc04c809b177a19645e2914117761ea4a20409b812a517c04a85cf013617e408f931d021e13e469e409b812a1964a7f8099154a047ca7a8b92812b008404c809502ee2a54042c021010902560108099228202546ad81c517e63034135944122da2e4204ad141013653842be80bf012a02dc0b080c307820bc414d82932b821d720b0c02102c22e9a05bc02115720c3c54240958afa53840b692e107fa5904195927f0e0a02540ee409b81320084551826b29ea2e4204cc09907b6047c0878659016e05bc8a081f10136102ca8692512f1202cc93f835481372f9c04d8bca83e30b145e3944117b502de04c85ef07b609ac08783130df614a444d81f100fa05ac14580b71f2105be04c865904d609c42e7931d09f205bc1e382a10bf2363c14742a1958a53d45d942718a2e09c413580990cb20f6c8a0889b03e2043c0a694a52e3e52cc4578593224e599c60e427184d6026432c82a107b605bc61a8ab504e22e8a150c099294a22d442688af224e1bec28b85290cb20f6c8a0889b03e20534a59853b0b260194a208c2e83e317bc44d85cf263a4c1c0f99251094e07720aec3a32c91026601081f101322f648a09645064e5bc454a83c704d62e1c17b815c813300840f8956517ca356c5f6914101322f3a14dc0212e9a2ee2149c02129ea2e720f8c02103e20ffc14d866d05262b2a14dd14125464b840c480e7046e0bc414d811b10321ff4412870b072658c211bc02107c20f1c55782f3199507c601083c705420a943369565228208dc15885f92882230489494a503e10ac6010826b29ea2ee211bc021184e08dc61042a580422ae456596672aca23048428ac2854300846ad8ab929ea09ac5d3429b804253d41358b9c85270084179809b22822aba147d281158908deb9694a483e300849408c4882bf008415e410b8042030455c4021a3260082080c5c5046d00961bf94ba80430094010403f877618ea01ac1012cf9009601f8025071e03fa012c10b006a009205bc15f054219bc0f880b724ed09ae135815f0cde0a2c00c86e684d71ef413583ab07b207bc38f81f2851705ac0af866f049a207a0b7c40b0b9205bca8683a303ba49fc100400baa5e07c40ce800a850f1c2c63c423185265dda10bc231112207260a9815716c100fe8c9918d039200fc010810b071e2c7c085803f042e2bda140d73f03c909d63e788bb2d4d083610680d501d50906291878c83930cf401241c7814a10820e2c0cd0389067e2fc81c682370eec08d405b8b1e016a0cac5113041060e17e89b082ef00845e14163819e0e7201fc1af007d056e42c81828243069442e403d807a0722034c0691ebd034606881dc823b048408dc3df2b1104460cf837881f715340c24025804a464c3c78110804b13fc01280fb0222464c189810f0bf63e1c1fe826b06ee145208cd19314c9044601280fb2326135c1f7872b2dba004404f835481f7463408880fb004a570c0b1936f17365f5c5ac4111a3260e3c01040fb804a570c08891930042058c08c811b0bee0f1c07d9281170903ee1f381df004203ec14582690fe62f5a08dc1df176e0b545f54119965e2cfc3f9811b16c504468c9802102220b14a20411384d2077c1454111a3260084089802502c604443f981df17520b545ed4113804a058c8c9802105ae0dfc1ef8c7f166612345a141118fe62d9a07dc3e702b5026e1dd82c2804b0094088902d228203ec04d80ff0232464c2fa8d5b0226043c08e8aab29ea2e6208ec3e5023a1404a7a91d917450476540811b1569044e0898a9082370dfc24640fb804a0444816809b01fe16446ad92a322820ff48c9963d03264b84126810f062618940b59063202e41bc77080fb0e761d046fc903f1fe621cc8364111a326026c01285fb0bba046c04d8025022202c605880fe822304448c9811d0bee044c010914129ea2e8c5cc83c105e20b0a089c113170504765d994f517cd046e8c980210222026c5628a81152217dc1e192808223026c08d9193022203fc01280b1aa5e06742de81f10017004c0b5800b0161044608e850b0222008208ed1410a2e16440108111294a52cc457814d224e51043fd82ce82231644088411b8136046c08e95f12d72202208ec09b01fe464c17180208237026c08e8287023603fca9696b92a6a0f7401081772ffe0b220bbc3ff02ed046e04d91930b2217d41ff80212282606c08d8177952e5f2c0a5d71f1561046e08e82872ffe471204dc27d004902663d19440804b009404d8307004a02648c9811b07fa052c3bb8ba28297026c01280992326008408d8113150229bc55a83c303be45041588aaa82370094816919300420eec04c809b01fe17d408d8a8102962e0a08dc5f50236238401083bb167a052e1f084268237249c5484099813240b40124099a326008404d82e301fd009608d8025013257c48c98177032a17dc0a58ba317aa5484a93952907d21f1427c85070b1e449c3338c28832b0a3c61a4177804a464c01083c5013257c40ef811b01362a445408ac5156a0fa4269826904ea206c3db8aab062a0fd4ab94099804a046c04d8099232600840bb8195048203fc1f781ff031245041408b99062e5104916833711810a062fb88e08483311c5d985f511c1065601083c5186a) (q (ReplayFast.packedGroup 6 0xb3c59b85ef28fa02bc21f82c9085e0a2a167c52903c605548ef8ecd10d23b620abd36f18b246340ab9437178e03ac5788bdb059e0c04bb18bd6860350dc0758af1090e2ce41e6815528f622e488b81e5017e032c28895cd01ee0d444a48b8107460eb409b85e11762561409042cf8b1e16d45eb8517033d055e075943715e22ef40ab8bc7070252ea075d18d0a22570c0758369296d0b265ee8bc917a617e428b8711294652ba075c51101d603dca1b8a410b9a029c988924b292a45fc025844482fb173c3a84081862a0c041678b29009a2b34164943f0f062cb4309951d0f86177c597953f164d01360be95f11652450459382c906fe0eecb5c8b2301022ccc1f382f308064474026417d965e0c548a082c9010205f44609129294a2cb4a1f96a716510c0618a8301062a16d41648305165a547459743058b820c52180c5cf15990b261648b29059f0f043d4804d81022ccc18a9193164601343609667165e16d41cf945d03a613e4531883316550b265928315044b1e0c6584081862a08949b58e870f020ff40408413079e2c944f38b2707020d3c5664081862a089404085e91599020618a8225148a5cf4a1f89e7165e2c945968b27078e1bec18b808102ae1e7a112cb29231a298c17e83150efa1a22111c3df070631c20f7c55b049e10820f3c30506160c440c6841d084a005cb0782ea831b0c2c112415f845637340de8eb8822f1dfc0af403187020c5ca2c401787de57341dc83db002e0c749b580e71ab628fc16a842503ce22c48ed4017802e0b941ed811707de005c01895f1001a0634a9a83af07161f0c8a98336822f005c01883db022e0b94a7a82c8822f00c400b936b07b6041417282ce8063005c9b5803103de1cba018c031002e57c400683ef2dba4daca9a83db04460c04312811701fa0c8c08284070f8605da180c18d07b6464c1c7422392fa00c400b95f1001a0634a9a83db0602101c1c787c30f2a05da0f7c04500863452018d36b01ce1a4a00bc7f301fe025401896c52c720ee411183d3134a005c0f7422380621fcc07f809507de228c0ff415b85da109c1aa885f05a900c61f781ff0fe603fc04a81a3034e4b643f980ff012a068c0d3800d00623454373927f0c4a045e7d08de9037a3b42018c3fb1ab600c424e81a7071a1fcc07f81a307b618947288cf11f9e056c08b8de9008a09320adc2d5063a0e6c2fc83cb0a2e0dba018c1a7071a1fcc07f809503460f6c1fd86250a2a03f412684e309ca1174191802d008a01440af869d04c2056c1b887411fe63fc47f78f651fca3e843388030802f0fbc9b5801703fd007e111801e893f1dcc17544978b761b5436b90fe841b083415f444390b6102a000c3590dc2227c38b800125c90e566df8de92842377a076c5ed0729008601080ec801b00840064435804214ca219c0212c89109e0108aae884b008454a441d80422e1a20cc02115f110360108ab8881700842d2440780422f3a1fbc02116b50fa60108bf28793008460d43c5804230521d7c021184d0e760108c3c873700845614393804230ca1c7c02117c90e2e0108c4886fb0084620437980422dda1bbc021186d0dd60108b1286cb0084616435580422a8a1a5c02116050d0e0108bfc866f0084606432d80422c22195c02115b50ca60108b18863b0084542431b80422e9a18ac02116610c3e0108b64860f00845bd42ff80422db217dc021169d0bde0108a7285db008452f42eb80422d02171c02117b10b5e0108c3a85ab008456542cf80422fb2164c02117710b160108c428587008455f42bf8042301215ec02117bd0ac60108bac811b0234ba042a58a224c6a150c3cd078e299a14dd0f32172118c86842939bde110c7f140b3816604945da428f898a1502145c4fd0c4a42aa10cc7550eae0372103c02115722abc1bf8aa282130e8c9c7408f80e2116a02fcddd1eb200cc66e8f6f04ba098433d805f1f2e04247408207011e3e6c90484a1279211bc7d08e471f3a470432b853d0a8613747d1410980423d646ee8cdd02123e6c250812d1f42137c8e0948f0a2a17b42f5853d0cba077400641098cf600cc2359209020e045c72380b3252e3e82047c20702123e6c9e48e4680bf0a3c740867b09561194327805f00661e843e888271266023cad18219086a032413f81571c8e0a2c762428f88ca193c02f8033051e10d414987a10fa224cc04792fb2b46086408381af1c8e09fc0ab97f51d8a012c985429388ca4d62147c67b0f210a2e025849684e311949cb95a283a713f48964151a32600840f8936f182a2d945fe81df01da46340108bd9186e30ec0a881d3174d08f617996fe83e346340f88785004203b40e991930c4a41bc17c8424841b00845b690971879082685c91c121f107c62e78c592b9a1444075835106d2064c1d782090bbe1784a0687fa838b22e488b88b70fd60be41de80cb06ca0794197887c8077324401d802e82df1444106416d84d6008404a80ff02da40b4336416d8bde057604a80ff2a5e0574a9640b1812a02c20b0c0210cd902363df808c823f0084b42405b8982016c08f823d08ee42d208fc4832fd9047608e80212c9904760108ab9150a0bac54a40c3804230b455f82f117bd03060108aa3155e52ec56140b78776047204dc021018102568c98094813300845d382fb0cda1894064875f0a06) (ReplayFast.packedGroup 6 0x542d7817902ce09342f881eb13c1005606480d5002a030407982e5060d03ce8b788b70f3603cc085d19305d503ce28186c10855035606682fb019356dc06040158182033400591932a6a005417d834b02ee0fa41a180c9079a0f841c1822908010056005800d2a6a464c06a8015086628b206ad53523260c3c219849e819305dc1788342818f031c064808081830084060840d019a0d548c99535046e1092060c01705ee002c17680cd06aa054c0ef83ef078e54d421383170702520406086f10a3616bc17282d507ce4dac8c981ff084a06942a885e302260c741e886c10ebe035440188ae81ab0c9437586270c6a59dc93884e309da0b0c35684fd21d1033606682e501a9035e8c9842481ab035406684ef00160264a858085231a0bb4213831d1086109206ac79501aa0334b2b800b010a0bb417b82e5055e026206ad18d019b008404280cd232654d42128427002e0bdc16a83ef079a448c174830b01ae0c72066c161081a1b8c213800b05da5aac812409d8f3a40f42399038804b39ec21f804903b1002e2de902d2b865ae40ce95f12a6a54bca96800b03b6075c07380fd02060f740a6817306be0114169950f0a46090438585871cee13b473d809d019a03545488a8b004a2a2206ac2f301aa1b043d4876681ab2b140a58aa4819b2acc55d8a8d156a13f41c8409d813a0f340638280813b027459c8b37167a009459a409d819a02743498b5c819b2d1c5b38b5f078e1b0417a81d2813b0bc404e82f116922d4428483c1294102761dd8ccc813354d400ac3c5002a0c3c01095b708190056010840d01320c6c3ca826b06860dd40b08753002a1f0c1c9409984fe0084085840d0796026408f40218fe60274066831b00420354187848726de46341bb83c506ce0b5a06ac0cd0fe6027418d83cb23260b8c079916b115e46349b782d713860f12066c0d50199035e4e1844e819b008404e9193083a035c17580cd0832055c9b7840681af464c04e841d3052464c04e841d22d622dc3f583c10fe603cc1cc94ea81ab249c04e9193083a0f843f980f32d35033e15682eb05f60e1424640218fe6464c04e80f30c4a00847c6409da3261fcc8c680d7019e027409a81f10592003204ec0cf01ae1fcc1869193067a00341648343061e51ec1e381531172445c0f28c59017e03dc0b1809c819f033c0b180f7061a573462c83ad034a06a410996a10605033e3f99193231a035c09a8129017e033c06a8c5905b610cc664849e826b0b8c16b837705b20c3a094cc59061a1c341ea81410252003c0b884c882530c343dd8129026a01b401540d7859e035c18680f702c6316404ec135013a084a167c0d70b620c349b780f711d90b2615783c105d60bec17983e1070a522a157c3c10ebe360415688bb029a208c65983632ba6101a156c3c10ebe360445d8153104632cc0bb42a5ade6230214fcf351bfe06e4843428b850611a4713428384e6082c23f84671c31082e2418481041509f63be828284e7130cbdb848508de431a124c5df0c2108f6370862084370e8cb6541cf9e2e37a40d88ed0839b3c540d88ece836b37046e284751b8d067e0e18f1282eb132c0ba81b1037e3c4a0bacde5036a37320b7c29f10c505962f0861082a32234a33412984e6033c05e84c70559049e8c9810e80e7092420d809f00e503ce079831b05e61072090c2db063e00aa079c2ef05f20b8a077c0eb033e1fcc9b795cd231a0cf462c827d2b860eac1d187850c4a054407790f9292a05c4ad58175087e38d423d90c081df07340e783471c6a46e4860847d08ca440c24c90d681d746340b2800d01e603bc07583e105e60f04a45812101e603bc075936f07c20e0cc148b96824303cc9b780ef01d60f84179947d02420e0ca9e8b54824303bc07980eb07c208f2079d36f01de1fcc2888c59185e03ac360816f161a049c98d8c2902522d7c0aa95cd075a0e8c07b94370b6a546407989490bc20f3445b88b917621fac88b849303ca2e8405f82af026e011c09041278a22303c6158127101630a20b7c0ef0fe6303c0758c2f0d8231640ce8c2b0eda23043f4827d02de2d7c2498ba082cb570c07785cf0a2205920cfc5cf0a22570c0b2c36906a103be07791930579055e1e583df05f25e0a077d36f07920f940b282ff002e0d9417980ef056210e415f80cd10860ca2077c16505fe005c1b283c105e64dbc1e483e501de055a0b2c7f326de0f241f2836502ca60a41584165a6de0f241b282f3079a0f9419e8157af060ca2079d47b16bd03ae3f980eb286e03cc0ab918d29562f9c57a8bd517c605949b78bca82cb0f8c1c194411192208c1b1857702ca2cf20c4c77d2869055e079943702ae0a945ea4165a8fa2e0a0abd53501e603aca1b851102524c6c59e8bcb04362bd2079c0eb001a055c0b2918d01e650dc0c4851101ee16d42b5819f04eb09d4b8c419f8a522cec2d0842f09fa0eca0c4c15702ca463407981298bde546a079c0eb286e2bdc1738189167e51f45c280f307060e145e6812917810626a1b80eb15ee281c1c1936f179905968c680eb001a055cae683a3286e4dbcc0d855d18b203ac45185292a3a06245e88bc50706281c5a185ef29ba51ac0f98165015e1d1421f95ab00f624045f04189aa3a165462c81892b9a0e8c1d5855d01d64dbc45185110a2e14a4a1b819f1776))) (q (ReplayFast.packedGroup 6 0x5f5c17b4135a8820452094cc7f0819047e2f7930703e656ec0359250822b002c07f4113820e03840638e4681e717e406a40e580c244ec02f40d581320a42066c09901fd007e40a801f0691032642f83c4817709cc141820b0516385a048d435087d02261f6830908220e9c165405f8cea4bfa001c099000613d4286851109f2523427b8091001e004402f83f507fa0fbc1fc83a30756002c00681fd011216d4a2292c70e661ce40a1978b026a060432e95bb0092047c2f94089a82e211cb254003813216d4001805f03f2002c931800c8007026402f808903f203dc04883f507fa0fbc1fc83a3008a014c0259417013a593c2c580bb0006089a05dc4f9026902762da80988123024427b84c50fe9024602f809903f2093429185b50b0d017e02f86a700be0ce427b406781223aec0dd8eda80bf026406a95352326026402f81ff0402039404495cd02c2002c033809d01761c3c3128168817702640ff820109f2039404495cd2a6a464c09a409d802e0f3c1e881810952038404987831c7d019e089809900be0ea40ff820109be03340b083a70016003404e8017079e0f440c086252caa019c024865c80cf18940c0800d00ce59dc06e869b022a089a033d67700ce317204ec1130132017c1d481ff0402137c06680892b9a0584005800d017614ac0249677013a032438480678ca6019c24581c10be503261d3881507aa598204ec00b013254d404480e509be0334295800f2b764c1c024800d0192182c2f58581025201fc073874d04b60034640833b013a03cc0c18216813b072417e83850139032604c84df019a01240618003019102ee04c805f075207fc10084df019a02240b081670132017c1d481ff0402137c066800b001a02ec39f865d00a6089a0b3c61d0106059c6f740bbaa6a003c8c98113234a026402f83a903fe080426f80cd074e0e9430585eb2cee160405d80dd0d5618940b782a304b9044e04c805f075207fc10084df019a044c33b85eb0b021a5c3a6416989f204d4387810f06263e32089c09900be0ea40ff820109be033433b816101320224311843d00be0ea40ff820109be033427c80e52b9a54d48c9800f00220e9c005800d0226261c1b58225045a04a409a416180be0ea404c81630402137c98d41438852014c898405f80be0802079cb47168a2d441f389a880cf019c7738ef308f23bc2049c0c72af5019e0338efb08c23bb2033c46d01e5017e04c81690b6a0584286851109f207fc0d281ab00be0ed400580fd020a093426f809302c6019c0619239028605c40bbc65d001905c60c0912f0e6a07a20a1c413026a000c02480c985361dc47e4406781320ed426f81630a2203f404981a5049a04142da850d09f206a40d5800b0c161e0c2f585810192469403386230c5a191c21e9635026a089c1278142826b04d45478ac1089a2aca09ac6292b6e2d7a064c50d0762032428685110a5656ec0238171008e01243c1800d0252047c09a85f2823f011c024800d026a122c08f81c107020e140328ec6826b096c3eb8625021e04d40638e4482e300bc1a384f109523b3476492bf1d8103261d88171001a05dc0c084a912d603247648ed30d821f920bbc1e90e7e44ba0b8c00d0cba014c0c082270e7e5e2a0b4c1ff01ca08020b3c16721a2121486a416788de063a0b1c5ed2739058606a809882970bd417e8bd4828756ec9c9413586763b8202fc05f2fde0264286807c80bf026402f81352466182c2094135813208040ff805f0f06044e1238098812717bc387964a80bf026406a8099040207fc35380892dba5734a9a9193076e002c00684df019a044c64f8585018614b4bea805f02524b5404940018cf20002094c3270cba011c0b4873f023e17ca02fcc9f2faa0c9c006805f0cba011c0b4873f0251017e64f97d50682050c3a6806700bd044e04c81ff0402137c06686a701125b74ae6953523260edc005836d0b025f0c2f585ed0c165f54193800d0442044c02f834d0e6a04a608f8f9d1ec23b347ec97b52711047e08f8ec903823e6208fc11f03823afc763939f1d9d047e7628fa31f2e3e7c339930880bf00340a6814325aa0974189827f023e04a402f8f988253070c1ca8dd9230237aa08fcfbf1bca3d847d782711eed044ebea800d02264b5430e4113869a1cd41ab85f303823b242368ece81e7118c77540e5813258c4072857b0b0248d426f860b1f0503569199518819b181c2ba40c99eee0ccc76040c3905e184a060c383070a0fa204cc015002e030400ec00b02c2026400e86b901860bf4006882d020e10d41e096988187005400b80c102c20074361950b01320bf439080c3020e03342ae845d08a216e47c586632cee4b1c2ef84530d2a190c06483d90c4a0c4c834844920a903260d583fd0fb207dc42393708187005400b80c101860ff40b040c3802a005c06080d5008a014c06180c908a21fbcb3b809b0d321e1422984d0819303cc00580cd0192005400b8329057e0d94430839c81e7030c06a8053008a044c02d80f3044d044e06181130182026c00a80170fb60802089c0c10136005400b96770e6e0582079c4e30401030e10085b901aa014c02280c9029a005400b80c1019a002c082800d2a6a07fc2bc80c3032e35cc0b040c3820e0afc1b2839d01860f248a383bb0df605ea06ac00b019a0324b0d88888193) (q (ReplayFast.packedGroup 6 0x6548304207a09206d482242038c4a1be472f41f9807603fa00ac489002907de23d801483eb11f400a41f188f200520f5c509002907a623b801483cb11d400a41d9890200520eac59b0029074e2c98014839311c400a41c388de00520dac46d002906b62358014835311a400a41a588ce00520cec4650029065e2318014832b118400a418f88be00520c6c4850029060e241801482f711fc00a41518b6e0542090c3f50241018608380b080bf018402f416d820e05b20bcc5810d8905de1e5828482eb17bc9838045229105c6239801482cf291404c40c18aae4d340ee40938182024a066c0cd053d057e7b28f7900023fc20adc5a10029029ebfd83468113026c00240558a26174405381db00aa1dbc044978727c6014c9ba91c30e9a160c0788371112d0566042800482af32b42b0855f1e5d00ee01d8d9c82a7170430393da82873ca4656856320ad021e0438014823b03f416640f5892e41a42dd86d120d503ce24e865c81db07740bb40eb83aa050a066c0cd03861c52068c0d10275016e02d84bb0029036627e801481af00540af9283192503569b784ad0329033670f81bb1ba103260078013099102ee2f285230dfa00aa05cc07109b6058c22d40a3802a10dc7dd4093865a0dfc1a54089897202ec00a407986860ddc06482d680af089c00a404d885e0052002c04d006a024c1eb800526ce353c818807900ae0c8c05c80b5103d015e0498035009a001439183d726ce0c64a49975f0e0203b4b18400585aa024c01a804d0112103418c83d701460c7400286f123e222ec4118057084a0fcc10140578112134c206400585aa0224051831d0126013418c803507ae5d641a48211000a109408e8158800b024c026803507ae0c641a4800500ae23440d382428147024c0268239084a03cc044888b0819013604c8291084e00d404a82ed009a005c20683c10706055c18e96570c7a1092026c035002e0b54213804d1032449ca2080cc809b10341e08427009a028c176838307ce035c20140a384d600d2026c427063a028c176803501261ed402640a3881a0e0c1de82f908620332049c355011200d420680b105da024c430839a8127028c0498035016203540ad87d301fd0356049849b0069028e01a80f50127464c18e8089081a249c2124089802e00d2026c035012a0a4200ac16701b200540758ab32b6e013200ac0150126022406c804d044a50fc06a409381b25cfc0264015802a03ac161401581120ca406c804d020e021404d843502a60834af2960f0f8a0ac43bf9127058a0054c1681e70c36599c1be401581b2028ca20801506f90226044841706220c2c06c809281131e0c06c804d2be20224051817106fa45ac457912728821dfc162417190f20ac2044c78301120fac06c9573197a0c6410640898f0621e415880d9009a0df43bf82c522d622bc8939667057a0224b07803481b3059c06c801706c903660ba878300fa17bc0b3919317a605c4a7a8ba107b2468c0f980bf01b2515412b83fd185d05c60b3919317a62acca3e8ba10c4a0f2c8ed88b70a2253743f58171297d05d6a35816702ea05e41d19417017e05ec6178ab328aa464c5e9417b831a105a0bcc17907a6063420a4179a8d605d40b38c2f1566080407381050d262f4a0bac5ef07fa18543bc84e525c105c605f930727a207420b3c0eb02ea464c0b38be107c245e4b4d41679342464c54783ff02ce2bcc0b6804d22f245048a382c682cf464c54783c12d5605c4111816682eb05d402680eb07c60f043af969b117645e48a8882304d648bc202800d0706028a0bac0eb07c660a40ba80a32d6a29fcb4d922f22f105d61f189a907c660a40758a7f2d36332463f80bf06fe2a7417481f482e305c41f183e1058a107c15e417181d626a416141698b82155a0afc1b502be3ba42418eec82bf11f423b8ef6828705d40064129845606b40af40ed8d520cfa026c12916be0bfc0a1812916be0bfc0b48b6b009a2dbc0b88ad72282028ca2088c122525294076417182522d7c17f816916d65474076d43f16d101360948b5f05fe4dac0b48b6b1d0e013456b951d01da2da20b7c5611f89024e0708625012639420b4c12916be0bfca9a80a32be22b5c9b5807d02d22da42f6851b279a4c6a0b4c12916be0bfc3e18143844a2d22094c12916de0f8c0758142825303ac53683c102520bfa026c2ff0b9e01320b3c9e7014501364f3877d014601345af83df135251b4536404d83122da40b388b70fd60fc4a77932507a201340f38f1f0c9629b20b3d6a716be5294a7c8b48828726a453640a381d6028c6078143002e2d520a1c0a3181e0f24112943f17e2425c60c40a387822aa41e480a302531df417e86688147028c4d44117888237dc21f40d583c612a4af240a387be0f8c60e4035828621e406a80a3084e050c17b8035022d035e17980d6822f0b541528134806b109c20683df077e4b8408b8425070e04a4a458035040d04a61748b7318ea4ccc2684117881a109c08b8459040d045e17983df077e522a06ac0a3084e0bdc17680d5081a0f7c1c1812881ab050c1f780d522a60d5206ac327022e028c21382ed05aa217c06a40a3a282059c206814305ee0bb40b482d525c2028c0828355084a0f845164169946a0d54b0586f10e0e5a040aa839a82cf1bd40a1416184d20bbc1d04143863a) (ReplayFast.packedGroup 6 0x1e0c018808b001900c6002822501121e0c01840b1852216d430b809189ca138c001403183c614a40d7818102aa0a840188aa51e06191c8c9925515121b04782408b845a022c00287830a520134afb92310c4a3eca045c005264a173c3c1817d0e96096c0ee81db096a502c97392310c4a068a044c35303c65cf40448529000a0fc4743878326d65b14b6e85e92b4206040b388a309ca19048d3809101ad0226b9e80051d0e1ae41f881df01122a7c9b580e729de532c1e88a9102c22a02044c1890009013e027813a80cf1e4c140405d8c92085201fd4dd00ce4d347c4803f001a017413b81c1037602242958f27032a3ca2044cedf032a3b7201fc03f008605ac983403fa9ba09ac31280670502036c03e934d007e022427082ae807f537404a828104ae00ac3ff8071007d022614085ef098a09ec2f5869b0a421152033d4dd016253742f7800d1f12075407f86db06ba081c03892d52b7660e41d48089237a019a044c08902e207c482d4089a08e05ec825405d80e24b5408f403fa9ba17bc140858b0e7251a2010c02102ae00fc045808900ba040c07e84bd0e465a2415a873702421b0c27284ed0e0610ec08080d280bb4b840ab4021a3260084002805d04ba055c0ac9141001a059c07f96890d725b541c9951d0685055e010805d0f0a022202ec021002e0a8c02e40c9800a1894064860d0549050e0ab8142825f096c12982de825704ac097825904724cf415682c50e7e094c0af42c5825608e4876817121810ab6845817120f9057e2ae873902be3fca11cc12b025e096499e855d2016094c817908f21f21ce47f9873f000243da097c12f047205c40d290a0825f437c85b818f219d04ae1638055025e12bc12c84e1058a094c09582ac858b0b1c3a28ff4855b0b14157896f05590b1e27080a91f663f940cb8fc2854b0a9416390d3031e439a163c1e5032e4322152d0bb214206a485540c9858e0a9406481b521410b1e85b90f1032e433a162cfb3032a3f0a161d1bd300d0afe83b908703ee37fa15ece9b1d2e3aa40008eaa85630e8ca2642afa09a41540ca9062855b42dc80590cf1d5a38948174289850a3794144819d1f7d0a1614281f703863eaa14fcf9d1bba07dc7cb429b8536070c0fb90a4853738740ca8e12852b06748684277a07240ec0ca903c818b19e4062427384e6429c70581c3213509ce13981f7033a4312139ce15032a387a0f9c60b0fcd03de069860d042d03562f7805501ee494406a81f284df060c09b808321e109a6137826903d20794701426fa0ee37fc0fa908884d337ec0c1907a839b3f340e681ad0af23f02133cf4503d23cea11dce29035a433a118c5b7257507ee0fd8231036a072471442319c36063486741fb9c5a43c40e190d283cf0d4401040ef81de422a0f0cdef1f7606747e441a38346386c71481951c21068e0d190b7038642820d1c1f7033a433a09bc1e903b242da077ce0503d241f2071d4dd0041032615290ba80ab008428880ef034600849b780f718b202a4108813701921a7402a40c9861a0324b1c80e281df03bc010931d0b96068e1868625034506ae2888020834f09cc6f141a381b23f3a0cdd0df219260747a341779bca06d46f0412d8bbe16d498741139f763f5c0c78fc8821b3fb40f28fd682174fac1ae813a81e7049407941058442182c113812c81a70a6c0698fb1031e3f02069c1e503523eaa067d5b7006900fe14f80358042033c1fb803f010200d4187922f05d60f8424f40cf806a0c3c002808505f620ec40d9129006a5a9c187403f807e0bec0108158807f0c9c0108005007e034c1838035061e04341fb819b25c20cac08280ce81a704341fb8035061e0ef40d583790bf20a54085403f821a0fdc1fa8035061e02640fd95e306f2039c175803f07c2206489387f12cce034c18386b92d11043601a81e1061d00d601a820a81371b943a44035a326017404d803506160fdc04282fb06560e040894035820e00d404d840f05d60bd41f7808505f6017443c80810e564dac00980e7021a33747d0826704610436134805d07ee0f940bb85d90efe1eb4183409b85d60bd402e83f707ca021417d88790102335c0bb8f8080bb1fcc002810d05d6079c08295e3047609bca0d81a7034609dc015809b0e720172086d743060e02641bc85f9293623043f486c10fe6001417a86f5010209a4259887f021a5362152c1f1032a434a151d5b700090a7eadb820a85373ef47d681971f99082e0108004806b005c04d8034840f082c103819703e24142049c093078a0e041a142118b660842145ce2f03e2384a142cde1032a377a025c04b244d0a0e7328e6b03e239a2140c09501fd09ce7e681f51f5909c617a8b3884bb0bf417a82e284af1fdc07f424d83820032111c04908820d7431180b8826316f43d540c5818a0d8443d412d9f62088c7ec40ef804217bc098812d13c1015601080ef0f5e01520b0c31707860582123cddd1f3a06e478542438bde0254a3480fe848305c47004239a192065485542378d0e601a116c50d143108ae446946882df3f7c0b78f18842f085c7e08fd9032a3ec2113c22703ca08a60f88fca844f3ebc0bd8fac844705c47e642219fc63eec0f88fec842f085c0da81f11f55085e7df81971f5d084e35d9832842360cc28686ce841b17b464640f58c8e03d2105d04b20a6)))) (q (q (ReplayFast.packedGroup 6 0x67c11040658156077c10b40298156077c28d82d9039601f4945868b0171005639f82a28013005412d823f04a6096401880a500123e647c08f6f1eb2138427180cf021e3e8c12b8e808013094c12d803103be002415980cf00ca3dcc014802e80cb1ce47e440298aba1c2c1ac8679046a1f8443287170dc2030c39f8fc48013005412d823f04a60964018855d00121ce439f802f054600a405282530156001403f80bb06b2019417e80ca817746a47b9407f81ce54ba014cf571eda00047c840098052005412d823f00623f2427180091d2100a664c80308013077c165825304b2096c2ae948d0052160c7b58f7f1fc63e540048f1c805300a412781df014a08ac0e5852f1f2a052c5484015802a1cfc7dd40159f6e03147dd80310156077c04b8739024207cc04f807f0d2213e400a8839107e189426c80bf0176138c7d540c58d361a5c10c825304b200c40558097013e077c2ae814702c21ce406e907f20ea407437080c505863cca0a3c25b047e1a6c01881df014a1d2c0a3827902e62824087904e82e713847d540dd843215740b0873902425b9c01581f30a42037413d84e1200a408400090a2806302ac0ef855d033a00c40b9825904a61ce439f80d9216241dc7af9023000242ba0b9c1df02d602ac08240318156036411c803081b7067c3a740cb809a2aaa05ac0b502f605ca05ac0b5034a05c484f40b5851a42a2034c1ed20ed00c60f580ab06ba029403180db03be15740d7804d0062096c12a8f5f00d209fcad187d5235a102c86f406994de038454080cb050500c605281eb01b602ac0268a6f06ba018c0ef803101c22a0403480cb04b20a0a018c0a50156001455580db14de018c0ef8031055602d45da403184b2087454f81ed06fe00c455a41eda11207c484340b5816a036c5378063041a0aa454f83d113c62ad20f5c0ab06ba029404f806301b6077c0d781eb0452096c12c82531ebe3eb402681ed04fe0ac415595a325562ed405980b5041a1f5416e8185235a3e6c1478ea520523bd41978bbf056e4162147c55d081507b605580db00c602941ae81eb0452096c12c8fad009a3d7c0ef855d035e03840f680690886568a114c0ab03be0d74147822900c602ac0f590aa845302ac0f58228851f02ac0f58fcc851b0654863425780be09fc7034173832e06d40f8909a82230a34151851b03be0444525817300fa0a3a120c2bf04ae07a412042579bf6076483c406384725b840ef825705b60b7c02d81cb0492018c08242df83be0674124873924d90b6e02991be841b038405a9120832f065c853909d035242d20cbc20d218a065c86e420d831e07948664103a8ea146c0e5820c802f040c00b42898512005a01fc03f002d07ce0f9801682fb05f400b40d581aa005a07bc0f7002d041608280168487090c00b42118422005a109c213002d08ae11580168447088c00b416982d2005a106c20d002d0b669b0801685af12d400b417582ea005a05cc0b9002d054e0a9801685ab534400b40c38186005a167d235002d045e08b801681b7036c00b416382c6005a08fc11f002d0b3699080168313062400b4225844a005a15dc2bb002d09f613e80168493092400b416582ca005a165d469002d0b264a48016858f271c00b429d853a005a06fc0df002d0b164a98016856b183c00b42af93ce005a156cc9f002d0a9665f8016854710a400b42a1a4de005a146d131002d0a2ec198016850f50fc00b42858ae6005a13bd835002d0976a7f801684af519c00b424fa85e005a125d435002d091ea5e8016847f4c9400b423da4fa005a11cd31b002d08c63598016845b16ac00b42158b86005a105c5c1002d07be2df801683bf16dc00b41c78bda005a0dcc50d002d06863be8016833f1e0c00b419d8c2e005a0c5c613002d05ae308801682cf183400b41618c16005a0afc609002d0566303801682af17bc00b41558b9e005a0a8c1511f7a06547d64151834a05c47d5413b83b243c2099c5cb002d04b600b85cb00f9048626d92c6820f005c2f7823e820327fc08096e31bad04060df81b91d79033e27082e0818f185400b40af9f3a3c2c2b08f98813346f49964057896e015a049c0af002d0216102864d047a4efa03cc2851bca3efc0ce8fae809f015409c40358e3a0c82010d283001e4d0a00bc0170415007602a8049009d0046008800f00861a1200bc021003a005c01a4021803a21e4312810703c6031c0708e50803b00740838021001a0a040674021820e026407f8101012600841e2818b010a01e48c982e307ca09741a183c722de517445786b90ffa0a1cb184093810a0404b6181af0042024a080c017019d03f603f8247036e067a06bce531fa6133c7db40258a46161a002c0050b6e068401297ad28ea4c6c2f684db00fa4af2012c0050b6e5644118809f034200940e381af06a627cc2ad87292a1e04b4a2280d710ae54141258253051a05443c1874d09c203f40c2854b064e20541d686ab0c4a09fc08181211f3e3ec40808f62824307c402ecf971eb60e248e6805c820704cc7ce8f6102034ee4ad140fd84d6043c01f400581fa071c00240fd83de0fac20883a52ae5001600e800481af093c2ad40b1831a07dc85e408b851638aa044c1d9034a05c4704403180620224002878303c64daca1f8225158a0a843af88af224e51040584031800a) (q (ReplayFast.packedGroup 6 0x6c47a64023804604ec87340238106502c046400f803e38447168c650caa10f422081c7001e4a0c9ce822d09b605aa00fc01f1c2231940118e2902f6388c0128e33004f57dc26d853e804b008c714817b1c46000463280251fe64b9c6ea91b91be2136c01e87ab0a8203fc6e481d5004d00f626d92e702c639ec07540258dc2008c714817b1c4631948dc8df1004a14a401e8dc90067136c2a04025a37237c40118e291cf63724298803c8047008c2bc93d1039e005a011d29b1bea31948dc93d10f5637c46e481c70a8a14f49e18e330bd636f436384e70fa20394718401f83063ecc00f8023004a4a6c8dc93d10f56071c2a2853d007e3be40d88032807f136c0424033830606342238d8720563d7c875819b27861b1c3438ea70fa243a489d92ac804b007c2bc93d1039d008e7d9801f030606346c990df0046136c0b18e7b0999008e6c984db0f561504266401f8306063400b800121be007c94d902f09c61384756800d237243d4140900b255a1f743f191b700661e9c3bd89bb04fe0384738401f831a060c00b90df1b26007c0e38806803f46e480593eb1ce2138c73d8ead2bee3bf44dd802321ed005e0068215026100560ac927b09b6021400682152421000600081ab00aa0a8408540018356015401f819d0492000400b81392ba2007c39c8589093a03b2000c05d03560674012803f002a026400f82590e7e157474982530e723abc74c8eb100023a72012c1ab033a01bc00681d500d200fc00a873f0e72013c12c8f5f00ba009415e404f835601bc0068069009e574407980cc80df06ac02a80a501a2013a034c17103b2377c0b880151d0601760d5819d024a000c0e8403f820a079a00ac1ab007e015400a97ba807f00fc07382c926ee04aa01fc0e7009d005607381ab00aa04e401f8015014a003402e81c103563e6a02ec1ab1d9500560d580e7007e005402e8227215101760d580e7007e00540f88fcc802b00540d58150807f039c0d5805d00d2054400ac0a503564cf400a80e30d360604b858299007e04aa034c17b02e23ec202ec0a5001a01740b881c11d8d01760b88f96804b06ac02a813900d205ec0b880a5001a00941298eed038241ea012c0a5001a01bc0d5804504a641ec0128d6103764a6c79d80e300b901a60d5804f014a01bc0068253004a4a6c07180b5016201a40dd8045004a02dc0f88d8500ba3d1205bc0451aba3ce402ec57f23be49840e3805c816b070403440b19dd207c477b404f8356013a04cce9f1d46063c7524015802a0ad204bc1c70a7a0212048d0d72182065487c408ba4220212044c08b016243cc0fa90b8810b07cc2f5812d031501fe14d90b9052a38aa033cf9b1f3e07947cb40659ba2373c0f28dd2806305240184063821e0c4c103403189c646f496c402d80f6138c04c40058c4a096412d87d68007000c002802d00ce507c32381a10061011e2c58739042d00c60b381ff03fa0fd4048873103f1000e03f806d00ce14ac002802d02ce112ca0f8003006202b4009933509be07cc29385570e7e085a018c00300ce01fc295802d02ce507c01886510e7e030435686a30d7a07ca018c07f005a059c002844b042d000e033807f000614acb70400380fe001401681670896000c1298216800700b403f806d00ce112c0b380050062098c9bb80028063096c10b4005805a0584033807f0896191c03e8447011e0014161807125aa00340b39262805b01fc2258647010a05ac0168739020900b603f8647010a05ac225810500ce036403f806500e2191c0478063015a011c7af802d25aa56ec31280850542112c328873f26ee094c12d86ad2db616b434f86a5074604bc06b83310062323c15c8bbe806300c484340658c8e01fc042844b00c90216225809d0e8a023c07b407f81b201fc0b3820b0e8a47040d3407f80ce036431280ed284201fc02d86510e721cfc9bb86ad0d3e03b4a108017054209040b2805b02d60a9c0ab8063111a05fc8ef800d030200b410f85a31ebe09442f3803080ff03b4a10864700fa058414f82890586076c00680fd190901de0bb818d03923efa033c1ab00aa191c03f808500ce027422d807100ee04e2033c06703ce041412487390b12007a042c1a100fe191cc0e9193091e0b1203fc06700fe1d1407b407f80ce0196032802480cf00749974065a6ee0b3a02ec5eb0aa60b642628122807f1ab497685a88063438c87090290cf20212014c1c70db5009605a8196802f09cc0448273002e38340c78e16803f015499e81910271005e13981ad03d24272004c0050156027c08b843f26ea072c08840058062007c00480ab013e077c0d7800504fe09ac012818b00fa00a426d91bd257a075c07d8327043a00fc017801703e23c547b189ed0faa471c7cf835b0711005e1198016807f3e5c7d88f0d005e0d6c02e402980120192012c1df0062002405581610441007e055809f03be00a4081400583be0294055807f000a189400f8157048609740b6806700fa032408384e1237a1d340eb86f1029a00941748fb3009a032c55a80b7153d009601f814f1fca07c436990be803f18940ef80a5015601fc00280e1004a13142928313021e081c27084e308ae463c13d94e32e9e0ec41d383b50b1a058495e874d003e09b2012c1df0156025c04f87ff0056148c01284db03e6088203fc0ab03be) (ReplayFast.packedGroup 6 0x222004c1c7237a0ab2000c0010356003c004917f01520002004c1ab001e0b340008231003a470c0048491047a0b3c07c924a801306ac00e80010462470c32a93e300aa0992002c009006e00cc0108005001900de010802f001a00247d481bb001e3f8a019cfa903663b62010c00f0041008e012800c80430a4c011800c801300dc7a481b90012003c7a5400980123d3c01b8f4919a207c40da818d1e7e3d041118dd6801300dc7a48021095e4d3479f800f1e9606547a0803300124cf2010c00f006e3d240dc8dd719a23d2c0fb81c31e7e3d040418021038e5e7201bc00f09f20672019c1ab1e9600cc37780451d7a093479b40339e96375c0fb818d1e7e3d3ca0581010019004e009804302e90006007800080635e3496a402f83960012015c005004500a60078212800b31640fe81ff074600140ab826b2c9100160fe80b30156001401295e303fe000c00580ff00520c4c12a821a80530014001800f03ae07f403595e303fe45040128109021e00a48c797c3028500a6012810f001e15740148739267a050a014c00f004a097c8dc953700c60dec3a64005800a06ac16a4005800a077c00482cb088e1b22002c00f03ae03fc055802b06f600a407f8005001e02ac015837b015e075c1a9809f048606bc34d873504b2094c0b78f0901d2497ca09824b008200e40c292ab1c91001600780ff000a00ae3a7933d007500a610b933f02f9001607f800f01560dec12181d7000a03c492f82170cfe1cc4a0f8090800b091c01481890e320dec1ae82170d3609f411784530746061ca46804b000900a60ce877509c200ea012c00f04ee06e4014823f04b60092014c0252be200a410b837b01b500a6012828706b9009601280290372016c0ee80530e5500a6012819f01b605f40ee81db26ea4b9c02b4025805200940cf82d700fd009613b84a1004900a6014849504ed00a634095f1300e076a013c0771bce3f640e18fc0803f047c022852b309a07f200dc35d003308b4014401783de0a2a00aca750e2229a2007c017026602740aa820b001a00bc94d80150032003c0ac815f0036009c9868071011e1d2431786230e12007c03381b3021a3b1a00fd2d7068a0162007c015005e003c27181fc801f003c00f8133002a005c0aa800d0032009e13481b701b2378a00fc133013a00bc00a812d02aa082c047862f03fa31649e1829730990056099801500fa007a00ac13301b204cc01780150932005c0d38133013a00bc11b80150932057cc0e862324f6082c97387490e124c4485983f5004d007e099802f041649ec90893c30bd6131400f813302aa00bc00a8499013a08dcc0e802b266e47aa015c05501e9007e0998155005e005424c809d00f64a6c0068261003e0504028802a803300c400d812d0031006e099809d005e4a0c99e81550416055c0ac978d007900660188745018e00bc099809d2506006499e874302aa003410581ab0252136c01f978d0036054c37683d728ee592a018c02f02aa003400b8133006600c4094812d02b2059c099809d0416136c01f8153028a536c04d4033805e04cc04e8155041601c401981ab02b21bbc00997af007d00ce0198133006e3d240f28f4e806f04cc0018f4703ca3c52019c0171e1900be0198133002e00bc024403581aa03fa019c02f002e04cc069402f82ce005c09980a3013a06ac07f8155001a00cc39e802f0ace3e640d98ec9006a3f0a019c1671e3a005c099804f0066059c0f04035825a0274328941f0d5a1a8c0a94033835604cc04e815523d6004c99a803509be04b40ac8167026602741058033010900d604e8155026606ac8f58013266a00dc1fa81590416094c01a84df0115013e00b813301a601263a28112802f0174099804907ea07fc100812d09be005a024c1330416020c0aa813300ba06ac02780491025013e02e81670266082c9eb809d02aa0984132805f00ca07f44519237009d01960b392392b161d2202fc2d1083501760aa813300ba0124029803c80bb04cc105843e80b3015412f4015825a0052027d13f0e9100f6006801f81b2007c6f14033a4ee05e43a4403180ca099c0fa81831e71009e18c929b29d25bba00fcecb037a3e6a003c007003e009c0d68fce800f001c7e14027800e007c0138e1b1c46069411d87451c69009e00f8007004e386c71181a91c59009e0138183035a434a013d0e70392432200fc01f02ce3fd200fcfdb000e007c0e18fc2803f001c00f81fb03460096a0580ec803f059c71a401782b217ac04b898f0c4e10f200ac15900f6005401f81af0061001e6f48ff5000e07dc00b81671fb5005e6f4800703d23f3a007c745018d001e00f80071b3e358c32a8372800f003c00f801709b63ecc013802508ae058c1428007010600f416181610e8d009601391b909c6138494d87ab004200cc0124007804e46e427184db02c60a149f58e7b010643c47398f01201e3ad48808f4d027a06fc1028059066a001a011c15503b5005e00b800f215604dc00f90bb09323cf40aa800d036e03ba00bc00f003e008c02781631cf6020c87381d904de073400b404f8f5600840e390e70bd6076429e90f0804746e4007801f09d2139c011929b0f56008487381d921e215149e88025a01e3ad487f903322023c0402f913d0d8d008e2f0800f003e115c011981d045a4f4400b80831e02))) (q (ReplayFast.packedGroup 5 0x1c00d90b68053000400a80ff001e024c0dc821108a200a42ef819d0b0a1ce42588682805f000400a80ff0056071c127822d058e000c36d8006802b0004005801514d600bc0ab8092805f003c000802b001a0754005802f002a29aa017c1570066062a00ac001002a17e4005802e8057000400a800b005617e404a8a6b005f0f349409193151900ae0008114802b0004005801d00462aea005c039001a002c00096a7115e449c01c800d22820a448c98023002a2ac4b338a8a802b000401c800d23260a4400a85e12d4e22e488b88af224e0f0401d944114ea2a5c1798c5b007e2a1c1ea802b033208740178201014e0eb40a68409289602f2017c02b001e04741af809f01d9005600096a7115e449c01c800d2282003c0c58015014200bc012800b05220e5c049800310ea074c02690b6805f003c0c581a10002005401c800d2d4e22bc893800b052200bca208a8705f20004b5388af224e00bca208039001a00ec07083ff040600c4189402f800200e40069141156218cc53d4015800200e400696a70076450400a8025005e00f401f8a69038a2a6201fc0012d4e22ec41188af224e00e4006811b026a2a9201ec0012d4e22ec4118a79023629ea017c00107fe049a00ac00f031606840008039001a003c0b584f903165a9c45c9117115e449c1e0803b2282002c06f8291000600ac0038193005e027c169811d101e538c05f8dfd085a01341cb85570e663fccbf480148077055c000826b02b900e6000803f035e00ec007803914de055c01e403980025a9c45d88231172445c01f81e306c64fd40248039084604fa01dd6a71176208c021804105820d8c6648d81196602fc0a680010e0e05a401d8a7b14ee5f4c29284a28077582c01d40418086512402040438002010c0d78049008a299a024c0012d4e22ec41182c106c632cc53c8a99245e2a22021c0012d4e22e488b81af00864fd4022818914e900f601e82a480870e14b5388bb10460f040d783e3146a100c1798043008b071c01e824a8087000408c403f84ea00fc020c0012d4e22ec41183c12d1632cc5348a65055e48bc53a88d5010100fe0ab8529001e024c026815b053a3eba01ec0930002000c00f80068077000403a8a8a806f087410d400980122002009c011002500c60078072804b003c1234023801e0ff415d820109ca0b3200ec19f04960b5c007819f054a009400e822503010076007819f003a008c32e825b082d0076007819f006e085c000800f01b6067c1528025003a00c4973800f24c6008a00ec19f006e007201cc001155656dc5ab4037801e020cafb87508067000c7ed4021838e01f49ce401d801e) (q (ReplayFast.packedGroup 3 0xe06c818b00060014004c00716ce2ce413894f528aa52843498081017e0f1c0738201006e2d1a002d5b7000d00060058017000e0004030800d0016002401a81d500260044056806d000a000c0078fda8027002c004800700c2003401a81d5010e003c6f240098002001c030807d049e08b411c80210032002426d8739004d002e000800700c2002c163829d001e062c0b5801500261bbc056806d008d0056003800b058e003c0b58061001a021c14e807d0cba01e46ee802d1909002e0498007000201840068035001e021c0ea801f1bc9001e00e8001001600ac006801501fe00bc55a800f0052056c02682090006) (ReplayFast.packedGroup 2 0x1d0002055c001800705fa140c8c980230019000e00180010046055c0028b668007464c003850300161d8c0008157000a002459c8bb10d823fe40b08fd08003024c06c8025003a003c00091930006003417e8006801b001c00683dd048a083c100400d9352001a005d6b5000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38569 : (runProg 6 (evenMask 217) (s38569,get4 s38569 0) p38569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h38 h56 h62 h64 h79 h80 h84 h92 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s38569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R Z7511 u64 64),(R u1 Z3 1)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4529,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R Z1627 u16 16),Z5610,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6832 u92 92),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z146,Z3774,(R (R Z7696 u64 64) u92 92),Z146⟩,⟨Z1101,Z4806,Z1101,Z1101⟩,⟨Z1836,Z6108,Z1836,Z1836⟩,⟨(R u113 Z2604 113),(R (R (R Z7071 u16 16) u80 80) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4032,(R Z7834 u54 54),(R u79 Z343 79)⟩,⟨Z1229,Z4984,Z1229,Z1229⟩,⟨(R u38 Z2045 38),Z6352,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u124 Z2976 124),(R Z7278 u54 54),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z508,Z4343,Z508,Z508⟩,⟨Z1416,Z5420,Z1416,Z1416⟩,⟨Z2231,(R Z6600 u64 64),Z2231,Z2231⟩,⟨Z3300,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,Z7588,(R u65 Z28 65)⟩,⟨(R u84 Z923 84),Z4567,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5688,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),Z6857,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z182,Z3852,(R Z7736 u54 54),Z182⟩,⟨Z1137,Z4832,Z1137,Z1137⟩,⟨Z1856,Z6180,Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z7136 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4082,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1293 93),Z5050,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6424,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),Z7320,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z548,Z4396,Z548,Z548⟩,⟨(R (R u29 Z1483 29) u61 61),Z5454,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2257,Z6660,Z2257,Z2257⟩,⟨Z3351,(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3674,(R Z7641 u92 92),(R u1 Z45 1)⟩,⟨(R u84 Z971 84),Z4690,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1761 u102 102),Z5774,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2521 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z258,Z3882,(R (R Z7762 u54 54) u64 64),Z258⟩,⟨Z1167,Z4867,Z1167,Z1167⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z6252 u92 92),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u56 Z2796 56),(R (R Z7189 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,Z5110,Z1350,Z1350⟩,⟨Z2171,Z6484,Z2171,Z2171⟩,⟨(R u124 Z3090 124),(R Z7369 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z581,Z4432,Z581,Z581⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5515,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u124 Z2280 124),Z6754,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3433,(R (R Z7455 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7667,(R u1 Z100 1)⟩,⟨(R (R u84 Z1039 84) u92 92),Z4750,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1820,Z6004,Z1820,Z1820⟩,⟨(R u113 Z2557 113),(R (R Z6987 u54 54) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3998,Z7800,(R Z297 u102 102)⟩,⟨Z1197,Z4953,Z1197,Z1197⟩,⟨(R u103 Z2009 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u49 Z2895 49),(R Z7233 u54 54),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,Z4170,Z488,Z488⟩,⟨Z1380,Z5141,Z1380,Z1380⟩,⟨Z2198,Z6548,Z2198,Z2198⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R (R Z7404 u16 16) u80 80),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4476,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),Z5550,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3503,(R (R Z7472 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R Z7538 u64 64),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4533,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5638,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2473,Z6839,Z2473,Z2473⟩⟩,⟨⟨(R Z162 u20 20),Z3799,(R Z7706 u92 92),(R Z162 u20 20)⟩,⟨(R Z1119 u54 54),Z4813,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1841,Z6124,Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4050,(R (R Z7845 u54 54) u64 64),Z354⟩,⟨Z1235,Z4997,Z1235,Z1235⟩,⟨(R u56 Z2049 56),Z6368,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2997 u126 126),(R (R Z7293 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),Z5430,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2238 u111 111),Z6616,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3320,(R (R Z7427 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,Z7605,(R u65 Z32 65)⟩,⟨Z927,Z4586,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5710,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6864 u54 54),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3861,Z7742,(R u84 Z186 84)⟩,⟨Z1143,Z4839,Z1143,Z1143⟩,⟨Z1860,Z6196,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z7149,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z385,Z4095,Z385,Z385⟩,⟨Z1309,Z5091,Z1309,Z1309⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨(R u124 Z3035 124),Z7334,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4404,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1488 93),Z5463,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2268 u60 60),(R (R Z6685 u54 54) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3359,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7645,(R u65 Z65 65)⟩,⟨(R u84 Z1016 84),Z4707,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1786 u39 39),Z5846,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2526 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3886,(R Z7771 u54 54),(R u38 Z263 38)⟩,⟨Z1172,Z4893,Z1172,Z1172⟩,⟨(R u38 Z1925 38),Z6272,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u103 Z2830 103),(R (R Z7193 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4142,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1355 u92 92),Z5117,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2178,(R Z6500 u92 92),Z2178,Z2178⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7376 u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4447,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1508 29),Z5522,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u124 Z2284 124),(R Z6759 u54 54),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3454,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7673 u54 54),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z4756,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6020,Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z7009,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4006,(R Z7808 u54 54),(R Z323 u39 39)⟩,⟨Z1201,Z4961,Z1201,Z1201⟩,⟨(R u103 Z2016 103),(R (R Z6320 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2933 113),Z7249,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z495,Z4187,Z495,Z495⟩,⟨Z1385,Z5150,Z1385,Z1385⟩,⟨Z2210,Z6561,Z2210,Z2210⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7409 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4492,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),Z5572,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z6788 u16 16) u54 54) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3528,(R (R Z7476 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R (R Z7560 u54 54) u64 64),(R u65 Z20 65)⟩,⟨Z883,Z4549,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u92 92),Z5656,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6843 u54 54),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z166 u20 20),Z3827,(R (R Z7718 u54 54) u92 92),(R Z166 u20 20)⟩,⟨Z1124,Z4819,Z1124,Z1124⟩,⟨Z1848,Z6144,Z1848,Z1848⟩,⟨Z2628,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z360,Z4066,Z360,Z360⟩,⟨(R u84 Z1244 84),Z5006,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2065 103),Z6392,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3018,(R (R Z7299 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z536,Z4367,Z536,Z536⟩,⟨(R u29 Z1469 29),Z5438,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2243,(R Z6633 u54 54),Z2243,Z2243⟩,⟨Z3326,(R (R Z7431 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7617 u64 64),(R u1 Z37 1)⟩,⟨Z954,Z4652,Z954,Z954⟩,⟨(R u38 Z1729 38),Z5732,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2513 113),(R Z6874 u54 54),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,Z7746,(R u1 Z195 1)⟩,⟨Z1147,Z4848,Z1147,Z1147⟩,⟨Z1865,(R Z6216 u54 54),Z1865,Z1865⟩,⟨(R (R Z2783 u102 102) u120 120),Z7156,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z395,Z4103,Z395,Z395⟩,⟨Z1322,Z5097,Z1322,Z1322⟩,⟨Z2152,Z6456,Z2152,Z2152⟩,⟨Z3051,(R Z7342 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨(R u93 Z1493 93),Z5489,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2272,(R Z6700 u64 64),Z2272,Z2272⟩,⟨Z3395,(R (R Z7447 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,Z7653,(R u65 Z69 65)⟩,⟨(R u84 Z1022 84),Z4737,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u103 Z1796 103),(R (R Z5969 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3976,(R Z7781 u64 64),Z281⟩,⟨Z1180,Z4908,Z1180,Z1180⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6292 u64 64),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u56 Z2846 56),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z465,Z4148,Z465,Z465⟩,⟨(R Z1359 u92 92),Z5126,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2183,(R (R Z6516 u54 54) u92 92),Z2183,Z2183⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7396 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z606,Z4466,Z606,Z606⟩,⟨(R u93 Z1528 93),Z5531,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u124 Z2288 124),Z6771,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3488,(R (R Z7464 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7686 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),Z4762,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z6044 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R Z7017 u54 54),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4012,(R Z7818 u54 54),(R u79 Z331 79)⟩,⟨Z1209,Z4968,Z1209,Z1209⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R (R Z6329 u16 16) u54 54) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2946,Z7258,Z2946,Z2946⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨Z1406,Z5172,Z1406,Z1406⟩,⟨Z2215,Z6576,Z2215,Z2215⟩,⟨Z3244,(R (R Z7413 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z4511,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),Z5588,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2362 109),(R Z6801 u54 54),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7576,(R u65 Z24 65)⟩,⟨(R Z907 u20 20),Z4562,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u92 92),Z5665,(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3843,(R (R Z7731 u64 64) u92 92),Z176⟩,⟨Z1133,Z4826,Z1133,Z1133⟩,⟨Z1852,Z6160,Z1852,Z1852⟩,⟨(R u124 Z2668 124),Z7100,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z369,Z4075,Z369,Z369⟩,⟨(R u93 Z1281 93),Z5016,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2095 45),(R Z6408 u92 92),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3026 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4379,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u29 Z1474 29),Z5447,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,Z6645,Z2249,Z2249⟩,⟨Z3333,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,(R Z7633 u92 92),(R u1 Z41 1)⟩,⟨(R Z960 u20 20),Z4671,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1754,Z5742,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z6882 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R Z7753 u64 64),(R u65 Z232 65)⟩,⟨Z1155,Z4854,Z1155,Z1155⟩,⟨Z1869,(R (R Z6233 u16 16) u80 80),Z1869,Z1869⟩,⟨Z2787,(R (R Z7173 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z404 u80 80),Z4120,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1329,Z5104,Z1329,Z1329⟩,⟨(R Z2159 u46 46),Z6472,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3083 124),Z7354,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z574,Z4427,Z574,Z574⟩,⟨Z1500,Z5502,Z1500,Z1500⟩,⟨(R u124 Z2276 124),(R (R Z6716 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3410,(R (R Z7451 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7660,(R u1 Z89 1)⟩,⟨(R u84 Z1031 84),Z4741,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z1809 103),(R Z5988 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2553 113),(R Z6954 u54 54),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3990,(R Z7795 u64 64),Z290⟩,⟨Z1190,Z4914,Z1190,Z1190⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R Z6304 u16 16) u80 80),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z476,Z4162,Z476,Z476⟩,⟨Z1369,Z5132,Z1369,Z1369⟩,⟨Z2187,Z6533,Z2187,Z2187⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z7400 u16 16) u80 80) u92 92),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z615 u92 92),Z4471,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u93 Z1534 93),Z5537,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2305 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3496,(R (R Z7468 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7690 u92 92),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4800,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z6076,Z1832,Z1832⟩,⟨(R u49 Z2590 49),(R Z7067 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4027,(R (R Z7826 u54 54) u64 64),(R u103 Z336 103)⟩,⟨(R u56 Z1216 56),Z4974,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2030,(R (R Z6341 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u62 Z2964 62),(R Z7267 u54 54),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z503,Z4328,Z503,Z503⟩,⟨(R Z1410 u92 92),Z5182,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2224,Z6592,Z2224,Z2224⟩,⟨(R Z3261 u111 111),(R (R (R Z7418 u16 16) u54 54) u80 80),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z767 79),Z4516,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5601,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2394 45),(R Z6824 u54 54),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3566,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R (R Z7521 u64 64) u92 92),(R u1 Z5 1)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4530,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R Z1628 u64 64),Z5611,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6833 u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z148,Z3793,(R Z7699 u92 92),Z148⟩,⟨Z1107,Z4807,Z1107,Z1107⟩,⟨Z1837,(R (R Z6112 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4046,(R (R Z7836 u54 54) u64 64),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1230,Z4986,Z1230,Z1230⟩,⟨(R u56 (R u38 Z2046 38) 56),Z6356,(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u124 Z2986 124),(R (R Z7286 u54 54) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z509,Z4346,Z509,Z509⟩,⟨Z1419,Z5424,Z1419,Z1419⟩,⟨Z2235,Z6604,Z2235,Z2235⟩,⟨(R u124 Z3309 124),(R (R Z7424 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z7589,(R u65 Z29 65)⟩,⟨(R u84 Z924 84),Z4568,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5692,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6858 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3854,Z7739,(R u84 Z183 84)⟩,⟨Z1139,Z4833,Z1139,Z1139⟩,⟨Z1857,Z6184,Z1857,Z1857⟩,⟨(R u113 Z2713 113),Z7138,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4083,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1299 93),Z5088,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6428,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z7331 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u79 Z550 79),Z4399,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 Z1484 93),Z5457,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2260,Z6668,Z2260,Z2260⟩,⟨Z3352,(R (R (R Z7440 u16 16) u80 80) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R (R Z7642 u64 64) u92 92),(R u65 Z62 65)⟩,⟨Z979,Z4691,Z979,Z979⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨Z2522,(R (R Z6933 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z259,Z3883,(R Z7767 u64 64),Z259⟩,⟨Z1169,Z4884,Z1169,Z1169⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6256,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2827 103),(R (R Z7190 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,Z5114,Z1352,Z1352⟩,⟨Z2173,Z6488,Z2173,Z2173⟩,⟨(R u124 Z3092 124),Z7370,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z585,Z4442,Z585,Z585⟩,⟨(R u29 Z1505 29),Z5516,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2281,Z6755,Z2281,Z2281⟩,⟨Z3434,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7668 u54 54),(R u1 Z101 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z4753,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u113 Z2558 113),(R (R Z6991 u64 64) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4002,Z7801,(R Z298 u102 102)⟩,⟨Z1198,Z4954,Z1198,Z1198⟩,⟨(R u103 Z2010 103),(R (R Z6313 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2921 113),(R Z7237 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,Z4171,Z489,Z489⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨Z2199,(R Z6552 u54 54),Z2199,Z2199⟩,⟨Z3211,(R (R Z7405 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z671,Z4486,Z671,Z671⟩,⟨(R u29 Z1557 29),Z5566,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2316 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3505,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3585,(R Z7547 u54 54),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5642,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨Z2475,Z6840,Z2475,Z2475⟩⟩,⟨⟨Z163,Z3800,(R (R Z7707 u54 54) u92 92),Z163⟩,⟨(R Z1120 u54 54),Z4814,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1845,(R Z6128 u92 92),Z1845,Z1845⟩,⟨(R u113 Z2615 113),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z356,Z4051,Z356,Z356⟩,⟨(R u84 Z1238 84),Z5001,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u56 Z2050 56),Z6376,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2999,(R (R (R Z7296 u16 16) u80 80) u92 92),Z2999,Z2999⟩⟩,⟨⟨Z522,Z4351,Z522,Z522⟩,⟨(R (R Z1438 u20 20) u60 60),Z5432,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2240 u111 111),Z6620,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3323,(R (R Z7428 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R Z7607 u54 54),(R u65 Z34 65)⟩,⟨Z934,Z4587,Z934,Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5711,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6868 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R Z7743 u54 54),(R u84 Z187 84)⟩,⟨Z1144,Z4842,Z1144,Z1144⟩,⟨Z1861,Z6200,Z1861,Z1861⟩,⟨Z2731,Z7150,Z2731,Z2731⟩⟩,⟨⟨Z386,Z4096,Z386,Z386⟩,⟨Z1311,Z5092,Z1311,Z1311⟩,⟨Z2144,Z6444,Z2144,Z2144⟩,⟨Z3038,Z7336,Z3038,Z3038⟩⟩,⟨⟨(R u79 Z557 79),Z4418,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1489 93),Z5466,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,(R (R Z6688 u54 54) u64 64),Z2269,Z2269⟩,⟨Z3382,(R (R Z7444 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7646,(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),Z4708,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1787 u39 39),Z5856,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3954,(R Z7775 u64 64),(R u38 Z267 38)⟩,⟨Z1173,Z4897,Z1173,Z1173⟩,⟨(R u38 Z1928 38),(R Z6276 u54 54),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2831,(R (R Z7194 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z455 u77 77),Z4143,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1356 u92 92),Z5120,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2179,(R Z6504 u92 92),Z2179,Z2179⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7382 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z593,Z4450,Z593,Z593⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5525,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u124 Z2285 124),(R Z6763 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3455,(R (R Z7461 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7678 u54 54),(R u65 Z115 65)⟩,⟨(R u29 Z1051 29),Z4757,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1825,Z6024,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z7010,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4007,(R Z7809 u54 54),(R u79 Z328 79)⟩,⟨Z1203,Z4965,Z1203,Z1203⟩,⟨(R u103 Z2019 103),(R (R Z6321 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2934 113),Z7250,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z496,Z4188,Z496,Z496⟩,⟨Z1400,Z5151,Z1400,Z1400⟩,⟨Z2211,Z6564,Z2211,Z2211⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z714,Z4495,Z714,Z714⟩,⟨(R u93 Z1580 93),Z5576,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R Z6790 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3531,(R (R Z7477 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7566 u64 64),(R u65 Z21 65)⟩,⟨(R Z904 u20 20),Z4550,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R Z1655 u80 80) u92 92),Z5657,(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6847 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨(R Z167 u20 20),Z3829,(R (R Z7722 u64 64) u92 92),(R Z167 u20 20)⟩,⟨Z1125,Z4820,Z1125,Z1125⟩,⟨Z1849,Z6148,Z1849,Z1849⟩,⟨(R (R Z2652 u20 20) u60 60),Z7088,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z363,Z4070,Z363,Z363⟩,⟨(R Z1251 u120 120),Z5007,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2074,Z6396,Z2074,Z2074⟩,⟨Z3019,(R (R Z7300 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R u79 Z539 79),Z4370,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u29 Z1470 29),Z5442,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2244,(R Z6636 u54 54),Z2244,Z2244⟩,⟨Z3327,(R (R Z7432 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7618 u54 54),(R u1 Z38 1)⟩,⟨(R Z957 u20 20),Z4655,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u38 Z1730 38),Z5733,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2514 113),(R Z6875 u54 54),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R Z7747 u64 64),(R u65 Z221 65)⟩,⟨Z1148,Z4849,Z1148,Z1148⟩,⟨Z1866,Z6220,Z1866,Z1866⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7157 u64 64),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z398,Z4104,Z398,Z398⟩,⟨Z1323,Z5101,Z1323,Z1323⟩,⟨Z2156,Z6460,Z2156,Z2156⟩,⟨(R u124 Z3079 124),(R Z7343 u92 92),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z568,Z4423,Z568,Z568⟩,⟨(R u93 Z1495 93),Z5493,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2273,Z6704,Z2273,Z2273⟩,⟨Z3397,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,Z7654,(R u65 Z70 65)⟩,⟨(R u84 Z1025 84),Z4738,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z1798 103),(R (R Z5972 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2550 113),(R (R Z6943 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z284,Z3978,(R Z7782 u54 54),Z284⟩,⟨Z1181,Z4909,Z1181,Z1181⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z6296 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u56 Z2847 56),(R (R Z7198 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z471,Z4150,Z471,Z471⟩,⟨Z1360,Z5127,Z1360,Z1360⟩,⟨Z2184,(R Z6520 u92 92),Z2184,Z2184⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7397 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4467,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),Z5532,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2290,Z6773,Z2290,Z2290⟩,⟨Z3489,(R (R Z7465 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R Z7687 u64 64),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4763,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,Z6052,Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R Z7022 u54 54),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z4022,(R Z7822 u64 64),Z332⟩,⟨(R u56 Z1210 56),Z4969,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R (R Z6332 u16 16) u54 54) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R u62 Z2952 62),Z7259,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z500,Z4322,Z500,Z500⟩,⟨(R Z1407 u92 92),Z5173,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2217,Z6580,Z2217,Z2217⟩,⟨Z3246,(R (R Z7414 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z4512,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6805 u64 64),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3538,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7577 u64 64),(R u65 Z25 65)⟩,⟨Z908,Z4563,Z908,Z908⟩,⟨Z1659,Z5667,Z1659,Z1659⟩,⟨(R u49 Z2492 49),(R Z6851 u54 54),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z178,Z3847,Z7733,Z178⟩,⟨Z1134,Z4827,Z1134,Z1134⟩,⟨Z1853,Z6164,Z1853,Z1853⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7120 u92 92),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z372,Z4078,Z372,Z372⟩,⟨(R u93 Z1286 93),Z5041,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6412,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3028 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4380,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u29 Z1475 29),Z5448,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2251,Z6648,Z2251,Z2251⟩,⟨Z3335,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R Z7634 u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z967 84),Z4672,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1758,Z5746,Z1758,Z1758⟩,⟨(R u113 Z2518 113),(R Z6883 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R Z7754 u54 54),(R u65 Z233 65)⟩,⟨Z1158,Z4858,Z1158,Z1158⟩,⟨Z1870,(R (R Z6236 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u56 Z2789 56),Z7176,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z405 u80 80),Z4130,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨(R Z2161 u46 46),(R Z6473 u54 54),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3084 124),Z7356,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z575,Z4428,Z575,Z575⟩,⟨(R u29 Z1501 29),Z5509,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2277,(R Z6730 u64 64),Z2277,Z2277⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7661,(R u1 Z90 1)⟩,⟨(R u84 Z1034 84),Z4744,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1815,Z5992,Z1815,Z1815⟩,⟨(R u113 Z2554 113),Z6964,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z294,Z3991,(R Z7796 u64 64),Z294⟩,⟨Z1193,Z4916,Z1193,Z1193⟩,⟨(R u103 Z2004 103),(R (R (R Z6305 u16 16) u80 80) u92 92),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R Z7227 u92 92),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z478,Z4163,Z478,Z478⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨Z2188,Z6536,Z2188,Z2188⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R Z7401 u16 16) u80 80),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4472,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1552 u126 126),Z5541,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2306 45),(R (R Z6780 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,(R (R (R Z7469 u16 16) u54 54) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7691 u92 92),(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z4801,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1833,(R Z6084 u54 54),Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4028,(R Z7829 u64 64),(R u79 Z340 79)⟩,⟨(R u56 Z1217 56),Z4978,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z2041 38),(R (R Z6344 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z2965 62),Z7272,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z504,Z4330,Z504,Z504⟩,⟨(R Z1411 u92 92),Z5186,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2225,Z6593,Z2225,Z2225⟩,⟨(R Z3263 u111 111),(R (R Z7419 u16 16) u80 80),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4526,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1594 93),Z5602,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,(R Z6829 u92 92),Z2435,Z2435⟩,⟨Z3570,(R (R Z7486 u16 16) u80 80),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3578,Z7522,(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4531,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5612,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z6834 u54 54) u92 92),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z154,Z3794,(R (R Z7704 u64 64) u92 92),Z154⟩,⟨(R Z1117 u54 54),Z4808,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1838,Z6116,Z1838,Z1838⟩,⟨(R u113 Z2612 113),(R (R Z7073 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4047,(R Z7842 u64 64),(R u103 (R u79 Z346 79) 103)⟩,⟨(R u84 Z1232 84),Z4990,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u56 Z2047 56),(R Z6360 u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2987 124),(R Z7289 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z510,Z4347,Z510,Z510⟩,⟨Z1425,Z5425,Z1425,Z1425⟩,⟨(R Z2236 u111 111),Z6608,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7425 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7596 u64 64),(R u65 Z30 65)⟩,⟨(R u84 Z925 84),Z4571,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5697,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6862 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3855,(R Z7740 u64 64),(R u84 Z184 84)⟩,⟨Z1140,Z4837,Z1140,Z1140⟩,⟨Z1858,Z6188,Z1858,Z1858⟩,⟨(R u113 Z2714 113),Z7145,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z4084,Z380,Z380⟩,⟨Z1304,Z5089,Z1304,Z1304⟩,⟨(R u109 Z2128 109),(R Z6432 u54 54),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3033 124),(R Z7332 u92 92),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u79 Z551 79),Z4402,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1485 93),Z5458,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2265 u60 60),(R Z6676 u54 54),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3355,(R (R (R Z7441 u16 16) u80 80) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,Z7643,(R u65 Z63 65)⟩,⟨Z980,Z4692,Z980,Z980⟩,⟨(R Z1763 u102 102),Z5838,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2524 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z3884,Z7769,Z261⟩,⟨Z1170,Z4888,Z1170,Z1170⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6260,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2828,(R (R (R Z7191 u16 16) u80 80) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1353,Z5115,Z1353,Z1353⟩,⟨Z2176,(R Z6492 u64 64),Z2176,Z2176⟩,⟨(R u124 Z3095 124),Z7371,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4443,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1506 29),Z5520,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u124 Z2282 124),Z6756,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3451,(R (R Z7458 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3738,Z7671,(R u1 Z102 1)⟩,⟨(R (R u84 Z1041 84) u92 92),Z4754,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1822,(R Z6012 u54 54),Z1822,Z1822⟩,⟨Z2574,Z6993,Z2574,Z2574⟩⟩,⟨⟨(R Z299 u102 102),Z4003,(R Z7802 u64 64),(R Z299 u102 102)⟩,⟨Z1199,Z4955,Z1199,Z1199⟩,⟨(R u103 Z2013 103),(R (R Z6316 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2927 113),(R Z7240 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z491,Z4172,Z491,Z491⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2206,Z6556,Z2206,Z2206⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7406 u16 16) u54 54) u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4487,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5567,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R Z7551 u64 64),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4535,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1641,Z5646,Z1641,Z1641⟩,⟨Z2478,Z6841,Z2478,Z2478⟩⟩,⟨⟨(R Z164 u20 20),Z3823,(R (R Z7711 u64 64) u92 92),(R Z164 u20 20)⟩,⟨(R Z1121 u54 54),Z4815,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1846,Z6132,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z357,Z4062,Z357,Z357⟩,⟨(R u84 Z1239 84),Z5002,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2061 103),(R Z6384 u54 54),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3012,(R (R Z7297 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨(R Z533 u15 15),Z4352,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5433,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2241 u111 111),Z6624,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3324,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R Z7611 u64 64),Z35⟩,⟨Z936,Z4588,Z936,Z936⟩,⟨Z1712,Z5712,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R Z6869 u54 54),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z189,Z3868,Z7744,Z189⟩,⟨Z1145,Z4843,Z1145,Z1145⟩,⟨Z1862,Z6204,Z1862,Z1862⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7153 u54 54),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z389,Z4099,Z389,Z389⟩,⟨Z1315,Z5095,Z1315,Z1315⟩,⟨Z2150,(R Z6448 u64 64),Z2150,Z2150⟩,⟨Z3043,(R Z7338 u54 54),Z3043,Z3043⟩⟩,⟨⟨Z562,Z4419,Z562,Z562⟩,⟨(R u93 Z1490 93),Z5468,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2270,Z6692,Z2270,Z2270⟩,⟨Z3385,(R (R Z7445 u16 16) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R Z7647 u54 54),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),Z4733,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1788 u39 39),Z5964,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z275,Z3974,Z7776,Z275⟩,⟨Z1177,Z4906,Z1177,Z1177⟩,⟨(R u38 Z1931 38),Z6280,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u103 Z2833 103),(R (R Z7195 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨(R Z1357 u92 92),Z5121,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2180,(R Z6508 u92 92),Z2180,Z2180⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7383 u54 54),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z595,Z4451,Z595,Z595⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5526,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2286,(R (R Z6764 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3456,(R (R Z7462 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7679 u54 54),(R u65 Z116 65)⟩,⟨(R u29 Z1056 29),Z4758,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1826,(R Z6028 u64 64),Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R Z7011 u54 54),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4008,(R (R Z7811 u54 54) u64 64),Z329⟩,⟨Z1204,Z4966,Z1204,Z1204⟩,⟨(R u103 Z2022 103),(R (R Z6324 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),Z7251,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z497,Z4314,Z497,Z497⟩,⟨Z1402,Z5152,Z1402,Z1402⟩,⟨Z2212,(R Z6568 u64 64),Z2212,Z2212⟩,⟨(R Z3237 u61 61),(R (R Z7411 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z715,Z4496,Z715,Z715⟩,⟨(R u93 Z1581 93),Z5580,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3533,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7567 u92 92),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4551,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1656 u80 80),Z5658,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2485 u80 80) u111 111),Z6848,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z173 84),Z3830,(R (R (R Z7726 u54 54) u64 64) u92 92),(R u84 Z173 84)⟩,⟨Z1127,Z4821,Z1127,Z1127⟩,⟨Z1850,(R Z6152 u54 54),Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z7094 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z365,Z4071,Z365,Z365⟩,⟨Z1254,Z5011,Z1254,Z1254⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6400 u64 64),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R Z3020 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z541,Z4374,Z541,Z541⟩,⟨(R u29 Z1471 29),Z5443,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2246,Z6640,Z2246,Z2246⟩,⟨Z3328,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7624 u54 54),(R u1 Z39 1)⟩,⟨(R Z958 u20 20),Z4656,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1736,Z5737,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,Z7748,(R u65 Z226 65)⟩,⟨Z1149,Z4852,Z1149,Z1149⟩,⟨Z1867,Z6224,Z1867,Z1867⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7158 u54 54),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),Z4118,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨(R Z2157 u46 46),Z6464,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3080 124),(R Z7345 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z569,Z4425,Z569,Z569⟩,⟨(R u93 Z1497 93),Z5494,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2274 124),(R Z6708 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3399,(R (R Z7449 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3719,(R Z7655 u54 54),(R u65 Z71 65)⟩,⟨(R u84 Z1027 84),Z4739,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1800,Z5976,Z1800,Z1800⟩,⟨(R u113 Z2551 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3979,(R Z7786 u64 64),Z285⟩,⟨Z1183,Z4910,Z1183,Z1183⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z6300 u16 16) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u56 Z2850 56),(R (R Z7199 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z472,Z4151,Z472,Z472⟩,⟨Z1362,Z5128,Z1362,Z1362⟩,⟨Z2185,(R Z6524 u92 92),Z2185,Z2185⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7398 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z613 u80 80),Z4468,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z5535,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2302 45),(R Z6774 u54 54),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3493,(R (R Z7466 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7688 u92 92),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),Z4767,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R Z6060 u92 92),Z1830,Z1830⟩,⟨(R u49 Z2588 49),(R (R Z7030 u54 54) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4023,(R Z7823 u54 54),(R u79 Z334 79)⟩,⟨(R u56 Z1211 56),Z4972,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6336 u16 16) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u62 Z2953 62),Z7265,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z501,Z4326,Z501,Z501⟩,⟨(R Z1408 u92 92),Z5177,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2219,(R Z6584 u54 54),Z2219,Z2219⟩,⟨(R Z3258 u111 111),(R (R Z7415 u16 16) u80 80),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4514,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5597,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2383 45),(R Z6813 u54 54),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3540,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R Z7578 u92 92),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4564,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5671,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2494 49),(R Z6855 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3848,Z7734,(R u84 Z179 84)⟩,⟨Z1135,Z4828,Z1135,Z1135⟩,⟨Z1854,(R (R Z6173 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7121 u92 92),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4079,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),Z5042,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6416,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3029 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4383,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2253,(R Z6652 u64 64),Z2253,Z2253⟩,⟨Z3337,(R (R (R Z7437 u16 16) u80 80) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7636 u92 92),(R u1 Z43 1)⟩,⟨(R u84 Z968 84),Z4675,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1759 u102 102),Z5769,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2519 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3880,(R Z7758 u64 64),(R Z244 u77 77)⟩,⟨Z1160,Z4861,Z1160,Z1160⟩,⟨Z1871,Z6240,Z1871,Z1871⟩,⟨(R u56 Z2791 56),(R Z7187 u64 64),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,Z5108,Z1341,Z1341⟩,⟨Z2164,(R Z6476 u54 54),Z2164,Z2164⟩,⟨(R u124 Z3086 124),(R Z7357 u54 54),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z579,Z4430,Z579,Z579⟩,⟨(R u29 Z1502 29),Z5510,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u124 Z2278 124),(R Z6743 u54 54),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3422,(R (R Z7453 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7662 u54 54),(R u1 Z91 1)⟩,⟨(R (R u84 Z1036 84) u92 92),Z4745,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1818,Z5996,Z1818,Z1818⟩,⟨(R u113 Z2555 113),Z6974,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3994,Z7797,(R Z295 u102 102)⟩,⟨Z1195,Z4920,Z1195,Z1195⟩,⟨(R u103 Z2006 103),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R u56 Z2865 56) u64 64),Z7228,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z483,Z4166,Z483,Z483⟩,⟨Z1375,Z5137,Z1375,Z1375⟩,⟨Z2189,Z6540,Z2189,Z2189⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7402 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4474,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1553,Z5545,Z1553,Z1553⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3500,(R (R Z7470 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R (R Z7692 u54 54) u92 92),(R u65 Z130 65)⟩,⟨Z1091,Z4802,Z1091,Z1091⟩,⟨Z1834,Z6092,Z1834,Z1834⟩,⟨(R u113 Z2602 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4030,(R Z7831 u64 64),(R u103 (R u79 Z341 79) 103)⟩,⟨(R u56 Z1221 56),Z4980,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R Z2970 u60 60),(R Z7273 u54 54),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z506,Z4332,Z506,Z506⟩,⟨Z1412,Z5418,Z1412,Z1412⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,⟨(R u124 Z3296 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4527,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5603,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6830 u92 92),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3572,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3581,(R Z7530 u64 64),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4532,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5616,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2472,(R (R Z6838 u64 64) u92 92),Z2472,Z2472⟩⟩,⟨⟨Z159,Z3797,(R Z7705 u92 92),Z159⟩,⟨(R Z1118 u54 54),Z4812,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1840,Z6120,Z1840,Z1840⟩,⟨(R u113 Z2613 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,Z4048,(R Z7843 u54 54),Z353⟩,⟨(R u84 Z1233 84),Z4991,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2048,Z6364,Z2048,Z2048⟩,⟨(R u124 Z2988 124),(R Z7291 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z511,Z4349,Z511,Z511⟩,⟨(R (R Z1435 u20 20) u60 60),Z5426,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2237 u111 111),(R Z6612 u54 54),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3318,(R (R Z7426 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7604 u64 64),(R u65 Z31 65)⟩,⟨Z926,Z4572,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3857,Z7741,Z185⟩,⟨Z1142,Z4838,Z1142,Z1142⟩,⟨Z1859,(R Z6192 u92 92),Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z7147 u54 54),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z4094,Z382,Z382⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨(R u124 Z3034 124),Z7333,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u79 Z555 79),Z4403,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u93 Z1486 93),Z5459,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2266 u60 60),(R Z6680 u54 54),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3357,(R (R (R Z7442 u16 16) u80 80) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3679,Z7644,(R u65 Z64 65)⟩,⟨Z988,Z4706,Z988,Z988⟩,⟨Z1765,Z5842,Z1765,Z1765⟩,⟨(R u49 Z2525 49),(R (R (R Z6935 u16 16) u80 80) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3885,Z7770,(R u38 Z262 38)⟩,⟨Z1171,Z4889,Z1171,Z1171⟩,⟨(R u109 Z1917 109),Z6268,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2829 103),(R (R Z7192 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1354 u92 92),Z5116,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2177,(R Z6496 u92 92),Z2177,Z2177⟩,⟨(R u124 Z3099 124),(R Z7372 u54 54),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4446,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5521,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2283,Z6758,Z2283,Z2283⟩,⟨Z3452,(R (R Z7459 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R Z7672 u64 64),(R u1 Z103 1)⟩,⟨Z1042,Z4755,Z1042,Z1042⟩,⟨Z1823,Z6016,Z1823,Z1823⟩,⟨Z2575,(R Z6996 u54 54),Z2575,Z2575⟩⟩,⟨⟨Z300,Z4005,(R Z7803 u54 54),Z300⟩,⟨Z1200,Z4960,Z1200,Z1200⟩,⟨(R u103 Z2015 103),(R (R Z6317 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2928 113),Z7248,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z492,Z4186,Z492,Z492⟩,⟨Z1384,Z5147,Z1384,Z1384⟩,⟨Z2209,Z6560,Z2209,Z2209⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7407 u16 16) u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4490,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1566 29),Z5571,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2323 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,(R (R Z7475 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R Z7552 u54 54),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1647,Z5653,Z1647,Z1647⟩,⟨(R Z2482 u111 111),Z6842,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R Z165 u20 20),Z3826,(R (R Z7713 u54 54) u92 92),(R Z165 u20 20)⟩,⟨Z1122,Z4816,Z1122,Z1122⟩,⟨Z1847,Z6140,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4063,Z359,Z359⟩,⟨Z1241,Z5005,Z1241,Z1241⟩,⟨(R u103 Z2063 103),Z6388,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3017,(R (R Z7298 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨(R Z534 u15 15),Z4366,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1468 29),Z5436,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,Z6632,Z2242,Z2242⟩,⟨Z3325,(R (R Z7430 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7613 u54 54),(R u1 Z36 1)⟩,⟨Z953,Z4651,Z953,Z953⟩,⟨(R u38 Z1723 38),Z5716,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2512 113),(R Z6873 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3873,Z7745,Z194⟩,⟨Z1146,Z4844,Z1146,Z1146⟩,⟨Z1863,Z6208,Z1863,Z1863⟩,⟨(R (R Z2782 u120 120) u126 126),Z7155,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z392,Z4100,Z392,Z392⟩,⟨Z1321,Z5096,Z1321,Z1321⟩,⟨Z2151,(R Z6452 u92 92),Z2151,Z2151⟩,⟨Z3044,Z7341,Z3044,Z3044⟩⟩,⟨⟨Z565,Z4420,Z565,Z565⟩,⟨(R u93 Z1492 93),Z5488,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2271 124),Z6696,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3393,(R (R Z7446 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R Z7651 u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1021 84),Z4736,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1789,Z5968,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3975,(R Z7777 u54 54),Z276⟩,⟨Z1179,Z4907,Z1179,Z1179⟩,⟨(R u38 Z1937 38),Z6288,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2835 u120 120),(R (R Z7196 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z460,Z4147,Z460,Z460⟩,⟨Z1358,Z5122,Z1358,Z1358⟩,⟨Z2182,(R Z6512 u92 92),Z2182,Z2182⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7387 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z600,Z4452,Z600,Z600⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u124 Z2287 124),Z6769,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3458,(R (R (R Z7463 u16 16) u54 54) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7681 u54 54) u64 64),(R u65 Z117 65)⟩,⟨(R u29 Z1057 29),Z4761,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,Z6036,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R Z7015 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z4011,(R Z7816 u64 64),(R u103 Z330 103)⟩,⟨(R u56 Z1205 56),Z4967,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z6328 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2942,Z7257,Z2942,Z2942⟩⟩,⟨⟨Z498,Z4318,Z498,Z498⟩,⟨Z1403,Z5156,Z1403,Z1403⟩,⟨Z2214,Z6572,Z2214,Z2214⟩,⟨Z3242,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3242,Z3242⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4510,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5587,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3534,(R (R (R Z7479 u16 16) u54 54) u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z7573 u54 54),(R u65 Z23 65)⟩,⟨(R Z906 u20 20),Z4552,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u92 92),Z5662,(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6849,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u84 Z175 84),Z3832,(R (R Z7729 u64 64) u92 92),(R u84 Z175 84)⟩,⟨Z1131,Z4825,Z1131,Z1131⟩,⟨Z1851,Z6156,Z1851,Z1851⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7099,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z366,Z4074,Z366,Z366⟩,⟨(R u29 Z1255 29),Z5014,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2084 45),Z6404,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3023 u60 60),(R (R (R Z7302 u16 16) u54 54) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z542,Z4378,Z542,Z542⟩,⟨(R u29 Z1473 29),Z5444,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,Z6644,Z2247,Z2247⟩,⟨Z3331,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R (R Z7626 u54 54) u64 64),(R u1 Z40 1)⟩,⟨(R Z959 u20 20),Z4670,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1753,Z5738,Z1753,Z1753⟩,⟨(R u113 Z2516 113),(R Z6880 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R Z7749 u54 54),(R u65 Z227 65)⟩,⟨Z1154,Z4853,Z1154,Z1154⟩,⟨Z1868,Z6228,Z1868,Z1868⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7171 u64 64),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4119,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1328,Z5103,Z1328,Z1328⟩,⟨(R Z2158 u46 46),Z6468,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3081 124),(R (R Z7352 u64 64) u92 92),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z573,Z4426,Z573,Z573⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5498,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2275,(R Z6712 u64 64),Z2275,Z2275⟩,⟨Z3403,(R (R Z7450 u16 16) u80 80),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z88,Z3722,Z7658,Z88⟩,⟨(R u84 Z1028 84),Z4740,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u103 Z1808 103),Z5980,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2552 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z287,Z3980,(R (R Z7790 u54 54) u64 64),Z287⟩,⟨Z1184,Z4911,Z1184,Z1184⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R Z6301 u16 16) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u56 Z2859 56),(R (R Z7200 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z475,Z4152,Z475,Z475⟩,⟨Z1368,Z5131,Z1368,Z1368⟩,⟨Z2186,(R Z6528 u92 92),Z2186,Z2186⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7399 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4470,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u93 Z1532 93),Z5536,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2303 45),(R Z6778 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3495,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7689 u92 92),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4799,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6064,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R (R Z7053 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4024,(R Z7824 u54 54),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1215,Z4973,Z1215,Z1215⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6340 u16 16) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u62 Z2963 62),Z7266,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z502,Z4327,Z502,Z502⟩,⟨(R Z1409 u92 92),Z5178,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2223,Z6588,Z2223,Z2223⟩,⟨(R Z3260 u111 111),(R (R Z7416 u16 16) u80 80),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R Z722 u77 77),Z4515,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1592 93),Z5598,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2385 45),(R Z6817 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3564,(R (R Z7484 u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z7587 u64 64) u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4566,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5687,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),Z6856,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3850,Z7735,(R u84 Z181 84)⟩,⟨Z1136,Z4831,Z1136,Z1136⟩,⟨Z1855,(R (R Z6176 u16 16) u80 80),Z1855,Z1855⟩,⟨Z2681,Z7130,Z2681,Z2681⟩⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1292 93),Z5046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6420,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3030 124),(R Z7319 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z547,Z4384,Z547,Z547⟩,⟨(R u29 Z1478 29),Z5453,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2255,(R Z6656 u54 54),Z2255,Z2255⟩,⟨Z3339,(R (R (R Z7438 u16 16) u80 80) u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R Z7638 u54 54) u92 92),(R u1 Z44 1)⟩,⟨(R u84 Z970 84),Z4676,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1760 u102 102),Z5773,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2520 113),(R Z6916 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3881,(R Z7759 u54 54),Z247⟩,⟨Z1161,Z4863,Z1161,Z1161⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6248,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u56 Z2794 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z429,Z4134,Z429,Z429⟩,⟨Z1343,Z5109,Z1343,Z1343⟩,⟨Z2170,Z6480,Z2170,Z2170⟩,⟨(R u124 Z3089 124),(R Z7361 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z580,Z4431,Z580,Z580⟩,⟨(R u29 Z1503 29),Z5514,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2279,(R (R Z6749 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3427,(R (R Z7454 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,(R Z7666 u64 64),(R u1 Z92 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z4746,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨(R u113 Z2556 113),(R Z6977 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3996,(R Z7798 u54 54),(R Z296 u102 102)⟩,⟨Z1196,Z4952,Z1196,Z1196⟩,⟨(R u103 Z2007 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z7229,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z486,Z4167,Z486,Z486⟩,⟨Z1378,Z5138,Z1378,Z1378⟩,⟨Z2197,Z6544,Z2197,Z2197⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7403 u16 16) u80 80),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4475,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z5546,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3501,(R (R Z7471 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7695 u92 92),Z141⟩,⟨Z1095,Z4803,Z1095,Z1095⟩,⟨Z1835,Z6104,Z1835,Z1835⟩,⟨(R u113 Z2603 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4031,(R Z7833 u54 54),(R u103 Z342 103)⟩,⟨(R u84 Z1228 84),Z4981,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z2975 124),(R Z7277 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z507,Z4342,Z507,Z507⟩,⟨Z1414,Z5419,Z1414,Z1414⟩,⟨Z2230,(R Z6597 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3297 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4528,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6831 u92 92),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3574,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38569 ok38569)
