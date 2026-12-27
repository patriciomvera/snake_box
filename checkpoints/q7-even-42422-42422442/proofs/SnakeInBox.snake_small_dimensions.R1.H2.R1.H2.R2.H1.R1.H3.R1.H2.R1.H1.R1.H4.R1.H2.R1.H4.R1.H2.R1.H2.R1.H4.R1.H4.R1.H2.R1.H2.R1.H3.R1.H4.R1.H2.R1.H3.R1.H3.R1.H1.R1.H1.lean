import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s40491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 1071957876786708536) (lf 57349)) (node (lf 127005338443943) (lf 963877535526600768) (lf 972867686445547556) (lf 127005338443943)) (node (lf 680003) (lf 95668786544686) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 8265105220901695832128) (lf 7047274567) (lf 7047274567))) (node (node (lf 1122313) (lf 3309943) (lf 5534689829625983565832) (lf 1122313)) (node (lf 34637770711055) (lf 139654083887171) (lf 1108015258624950376) (lf 34637770711055)) (node (lf 1062970472097415308) (lf 9297969755648862617644) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 129752774959212) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 918821190502998046) (lf 972854491232206860) (lf 1220629)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 7896071250339426730030) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310192311) (lf 698140415144149006) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020038606868) (lf 864786796906020910) (lf 828743702276407316) (lf 10478164998020038606868)) (node (lf 2056383) (lf 9297942726354516951070) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 1144030865665278004) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 90170355744804) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3244369) (lf 1130538759554515012) (lf 1335435)) (node (lf 828755251310133384) (lf 1008918473160097859) (lf 91266445082662) (lf 828755251310133384)) (node (lf 117111747289221) (lf 116560447733814) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140266084) (lf 1135023668021133388) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1155085) (lf 3178881) (lf 6051171644292049518604) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1080950782456741916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 918828887218683948) (lf 5839151123) (lf 5839151123)) (node (lf 7986913395) (lf 882790748243132424) (lf 7986913395) (lf 7986913395))) (node (node (lf 954862087519248516) (lf 1144003926154002462) (lf 7231799294908138962958) (lf 954862087519248516)) (node (lf 135802102669479) (lf 1080976071224557596) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272277) (lf 1135002771931119662) (lf 15101272277) (lf 15101272277)) (node (lf 2089211) (lf 85221681463310) (lf 2089211) (lf 2089211))) (node (node (lf 10671546511) (lf 819754099167117364) (lf 1107967979624464406) (lf 10671546511)) (node (lf 4094009373) (lf 8264961087021922041886) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1080969475899523126) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 882796796832153638) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 129752774836304) (lf 9463472261)) (node (lf 59926672416811) (lf 139646433083459) (lf 135247849717808) (lf 59926672416811)) (node (lf 14497136836) (lf 131955086917708) (lf 14497136836) (lf 14497136836)) (node (lf 13429788191944845590572) (lf 1008923970718318670) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 6125057699778824273932) (lf 95118293049477)) (node (lf 1482805) (lf 6641602571436743295004) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 8265105209906579554348) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662517) (lf 1130538755527983112) (lf 16443662517) (lf 16443662517))) (node (node (lf 819742003734659206) (lf 13087604814) (lf 828740400520232974) (lf 819742003734659206)) (node (lf 3825655861) (lf 9298122869240100470812) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 7084369478396991160372) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 1130511268542185492) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123158188507292) (lf 1135014320561684532) (lf 747687703466000420) (lf 123158188507292)) (node (lf 4362592311) (lf 9298077834343338311710) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1008922876978135094) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 1107976778201088038) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3342697) (lf 138004682096744) (lf 2617368583)) (node (lf 130303739076749) (lf 131955758227542) (lf 7969885260326791331908) (lf 130303739076749)) (node (lf 100344237589254090412032012) (lf 131956429095008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 1144037464882528352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 1144003926019784732) (lf 891789696731316236) (lf 11745222791)) (node (lf 134702322573461) (lf 8264925057125391384604) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254295) (lf 8264952088618760306734) (lf 65426915254295) (lf 65426915254295)) (node (lf 65428660084791) (lf 1130511268005314572) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1261038683465875464) (lf 864785690951942188) (lf 7305586274501646270484) (lf 1261038683465875464)) (node (lf 516147) (lf 131952670916638) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 954875283268796468) (lf 15101305045) (lf 15101305045)) (node (lf 3293443) (lf 85222217875478) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130181) (lf 131953609695286) (lf 7305793448880598712356) (lf 125905424130181)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 7896125303430559924288) (lf 7047258181) (lf 7047258181)) (node (lf 3359035) (lf 138004547862576) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 107762542051396) (lf 548871)) (node (lf 100617059360903) (lf 1135012670153392192) (lf 882796790993518630) (lf 100617059360903)) (node (lf 1728707) (lf 1135002774884286510) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1080987068756918336) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520453) (lf 3219847) (lf 6789077433839769534472) (lf 11342520453)) (node (lf 91277957943850287122169870) (lf 1144052856904466556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 8264961094718503436332) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788374758) (lf 1130481580922486792) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516339626131) (lf 116558836293662) (lf 1062926485121990668) (lf 99516339626131)) (node (lf 30239992635415) (lf 9371765730346996776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 9371810776238875213870) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577667257) (lf 1130493675953225742) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684861589) (lf 95668451000366) (lf 6125057705276382412822) (lf 12684861589)) (node (lf 1400987) (lf 7527082316872943042590) (lf 1400987) (lf 1400987)) (node (lf 6375989279) (lf 9371909858729212428340) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 1130512369127571492) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 108862053875782) (lf 7158066364012550996100)) (node (lf 101166412497032) (lf 1135019264605519939) (lf 101160438923312) (lf 101166412497032)) (node (lf 12027736550504854511682) (lf 1135007172930797622) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 24160051300) (lf 9371909871923351961676) (lf 24160051300) (lf 24160051300))) (node (node (lf 9887797121270128132100) (lf 3342721) (lf 7231763265011608305676) (lf 9887797121270128132100)) (node (lf 167130062790702) (lf 783718704608559132) (lf 167130062790702) (lf 167130062790702)) (node (lf 14295916691) (lf 9298077842039919706156) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 85221278613512) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838725143) (lf 107213927809068) (lf 738668407435853838) (lf 5838725143)) (node (lf 135801968418967) (lf 963856087936253980) (lf 135801968418967) (lf 135801968418967)) (node (lf 761931) (lf 131955623837742) (lf 761931) (lf 761931)) (node (lf 8389566573) (lf 1130534357884059662) (lf 8389566573) (lf 8389566573))) (node (node (lf 14966841503) (lf 918841538447507508) (lf 828744801788035094) (lf 14966841503)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 7896125297933001785398) (lf 843877) (lf 843877)) (node (lf 3195173) (lf 91269867634726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 138005084799056) (lf 10000375941)) (node (lf 33538393350157) (lf 123159530176579) (lf 882806687403638840) (lf 33538393350157)) (node (lf 14497120392) (lf 123156577386574) (lf 14497120392) (lf 14497120392)) (node (lf 132507057873069) (lf 131956428505166) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1171471) (lf 116559172567068) (lf 738667310071709708) (lf 1171471)) (node (lf 31339638464533) (lf 954857689471877148) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1080987067414741036) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549845) (lf 666609718919331852) (lf 16980549845) (lf 16980549845))) (node (node (lf 963870386419851398) (lf 123156577386563) (lf 7231952417295469838350) (lf 963870386419851398)) (node (lf 106115288719541) (lf 9371954881531346681884) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056403) (lf 8264961099116549947444) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 137998642053140) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1368227) (lf 864791188510081078) (lf 828752495148138532) (lf 1368227)) (node (lf 4228309039) (lf 1008893184392675358) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 8265105215404137693238) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 138001057775664) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 138005219033192) (lf 4765048839)) (node (lf 1062944631225090188) (lf 1144031964036055126) (lf 1071964470836527172) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 139654084231294) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8855504637150434525356) (lf 1080987070233313366) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 107213659291678) (lf 1098955282677366796) (lf 783713206178758790)) (node (lf 134702591025317) (lf 7084360458003596869660) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 7084369475098456277038) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17114783987) (lf 137998105182220) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933621256) (lf 116559776604204) (lf 738671705970737172) (lf 1261056277933621256)) (node (lf 417835) (lf 7084324430306089467934) (lf 417835) (lf 417835)) (node (lf 14832804045) (lf 9298077846437966217268) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 891797948437413910) (lf 3449251) (lf 3449251))) (node (node (lf 6641602578041397330052) (lf 1135014320695902262) (lf 891802891542118436) (lf 6641602578041397330052)) (node (lf 9371810785588483047582) (lf 1135039058096914462) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564549) (lf 9371864829330008408128) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 138005219033136) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3375437) (lf 138001863475268) (lf 1204357)) (node (lf 8486322024707362447522) (lf 1144019866924638272) (lf 7305793449980110340134) (lf 8486322024707362447522)) (node (lf 11953940561512599404548) (lf 98967321428020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577847527) (lf 1144046259633373248) (lf 16577847527) (lf 16577847527))) (node (node (lf 1138699) (lf 3506557) (lf 828737101985349640) (lf 1138699)) (node (lf 105015105872015) (lf 6641539521041959993372) (lf 105015105872015) (lf 105015105872015)) (node (lf 100948774286038799349235726) (lf 7527136367765052981292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1144045712696983726) (lf 1130485978969063432) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670533) (lf 963877533244899358) (lf 6051198666989325418510) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 7896071240443822080028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 189122443157590) (lf 8265060175009817395246) (lf 189122443157590) (lf 189122443157590)) (node (lf 135256306548920) (lf 137998239137806) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 14832607389) (lf 963865988708352046) (lf 738672809240461334) (lf 14832607389)) (node (lf 1548349) (lf 8264952079822667284510) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 1135039059573309492) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 90170356203556) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 1130533262130511942) (lf 2483101701)) (node (lf 11611234443) (lf 14228676686) (lf 1062957271447273520) (lf 11611234443)) (node (lf 15503909063) (lf 116561118822464) (lf 15503909063) (lf 15503909063)) (node (lf 15906726091) (lf 1135039061183922252) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293049483) (lf 783715955829489692) (lf 639588119879991308) (lf 95118293049483)) (node (lf 7717969971) (lf 918826693429919772) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 131952938696748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 137997836943368) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84023517546408279781031942) (lf 107214464679988) (lf 738668409583337486) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 1144000075715428380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 9298122879135705120814) (lf 680011) (lf 680011)) (node (lf 1139548161054703836) (lf 747682760227078164) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15100797085) (lf 963869287243235380) (lf 891795194960723990) (lf 15100797085)) (node (lf 12685058221) (lf 8265006123018195828766) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 9371864823832450269238) (lf 827427) (lf 827427)) (node (lf 3162407) (lf 91269867831334) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 1062968269717995608) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 138552693514364) (lf 972878680488017976) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 117661972627542) (lf 15772246155) (lf 15772246155)) (node (lf 139104396091621) (lf 139654083887182) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 43433863667727) (lf 1008895937198424092) (lf 7231871351402665394188) (lf 43433863667727)) (node (lf 64324987297813) (lf 9297933718055750565916) (lf 64324987297813) (lf 64324987297813)) (node (lf 9002984002601856041108) (lf 1144046258291195948) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443416757) (lf 738675560435449868) (lf 16443416757) (lf 16443416757))) (node (node (lf 5972877333) (lf 16107724968) (lf 7969876223440722624526) (lf 5972877333)) (node (lf 12953526455) (lf 810740302507048990) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956932425629850) (lf 7527136372163099492404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389402689) (lf 1062934734143586324) (lf 8389402689) (lf 8389402689))) (node (node (lf 29140078338053) (lf 116560447692854) (lf 972867685371478052) (lf 29140078338053)) (node (lf 8523341871) (lf 963886879093735454) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 1080987068085829686) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 138001997414448) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3244399) (lf 1108015258624950299) (lf 13355786375)) (node (lf 26941189349415) (lf 131956428505155) (lf 1107994367903793222) (lf 26941189349415)) (node (lf 130306960629957) (lf 9297942734051098345516) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 1144046261109768278) (lf 1957999) (lf 1957999))) (node (node (lf 1155209) (lf 783713201077731358) (lf 828739302619283468) (lf 1155209)) (node (lf 134702859460757) (lf 8264952078723155656732) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 7896026214343152943150) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 1062934733606715404) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286299) (lf 1008900885470511148) (lf 6789149498030877360148) (lf 1286299)) (node (lf 1564861) (lf 1080958479172468766) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1008905279020580916) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 85222218334230) (lf 3178761) (lf 3178761))) (node (node (lf 8412526040113556504708) (lf 918841539252813888) (lf 9002902910864219226148) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 810742502201393196) (lf 4362543153) (lf 4362543153)) (node (lf 15906676933) (lf 131954280874048) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 1130512370469748792) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 1130534361507938372) (lf 1204359)) (node (lf 101716168335525) (lf 116561924087884) (lf 8781532975879558823974) (lf 101716168335525)) (node (lf 13758931077) (lf 131953476304948) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 1135019264605536332) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3408255) (lf 8707691939896383438856) (lf 13624254603)) (node (lf 1071961176664260774) (lf 711654508266242076) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 184723389923404) (lf 8265006130714777223212) (lf 184723389923404) (lf 184723389923404)) (node (lf 16175186156) (lf 85221278351368) (lf 16175186156) (lf 16175186156))) (node (node (lf 954848892909928580) (lf 131954482855966) (lf 666610817155891214) (lf 954848892909928580)) (node (lf 101717107957927) (lf 9371810766343270563868) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 116559910125614) (lf 15101272279) (lf 15101272279)) (node (lf 1024123) (lf 1130512367651176462) (lf 1024123) (lf 1024123))) (node (node (lf 10551960965571011592206) (lf 131953072824366) (lf 891795194289455126) (lf 10551960965571011592206)) (node (lf 8389140541) (lf 7084369466302363254814) (lf 8389140541) (lf 8389140541)) (node (lf 1144037465621446814) (lf 864791189248278582) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522845) (lf 1107975678689460260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1130538759688732742) (lf 4630618117)) (node (lf 15771984011) (lf 16106766403) (lf 1107994367903711280) (lf 15771984011)) (node (lf 14564253893) (lf 1135012670488936512) (lf 14564253893) (lf 14564253893)) (node (lf 9224444023324234301610) (lf 123159530176590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 819740898585133084) (lf 7305577262904345001996) (lf 13758472325)) (node (lf 12282388627) (lf 1008898685977493532) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237829) (lf 1008922876307046444) (lf 121510599237829) (lf 121510599237829)) (node (lf 1675407238955417700) (lf 1130534357481406472) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 100615985488007) (lf 107215269986368) (lf 9002749776382260445198) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 1135023664799907868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810635) (lf 9371954891426951331886) (lf 1810635) (lf 1810635)) (node (lf 9335178535360133824700) (lf 828747553519894548) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1581213) (lf 131953475477556) (lf 9076861016248450646038) (lf 1581213)) (node (lf 16980091053) (lf 918821190637289502) (lf 16980091053) (lf 16980091053)) (node (lf 942115) (lf 131953609785398) (lf 942115) (lf 942115)) (node (lf 3326247) (lf 1071947981182058534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1130538760896692312) (lf 1543577607)) (node (lf 95119232770189) (lf 139652204838979) (lf 8707836081472738623544) (lf 95119232770189)) (node (lf 44535388872717) (lf 1008923975550238806) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1135024768069632086) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961593105864873598982) (lf 1134996726765027356) (lf 8707610877302113878028) (lf 9961593105864873598982)) (node (lf 93091568025198314593222676) (lf 7084333436405832597532) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 7527082325669036064814) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 137998104920076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825377289) (lf 139651064332414) (lf 1098956382189256718) (lf 3825377289)) (node (lf 12416622761) (lf 92369580572702) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 8265006135112823734324) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 1130538756333289492) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 1107975676205858852) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 1144030864188882974) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1144046258962284598) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 138003205521456) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 1130537662861443182) (lf 11208417415)) (node (lf 61026184060967) (lf 1144037461594194016) (lf 134148204068944) (lf 61026184060967)) (node (lf 990904631520952460) (lf 810742496161595436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 9372081019704308629600) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 878301993499017246) (lf 882782499758440460) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 7084369465202851627036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 9371765740242601426990) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1130537656284774412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1144008871808360492) (lf 972858889278455828) (lf 1286173)) (node (lf 2056381) (lf 7084333437505344225310) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 963886880570130484) (lf 6510338135) (lf 6510338135)) (node (lf 3326217) (lf 1071941933532561430) (lf 3326217) (lf 3326217))) (node (node (lf 10847144907794593103878) (lf 116561117995072) (lf 1062939679261327396) (lf 10847144907794593103878)) (node (lf 106115624304824) (lf 131952939434028) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369543845) (lf 1008922877649223744) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 101165472481336) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 1130534360702631992) (lf 90117)) (node (lf 100616656707719) (lf 1008911876090257472) (lf 1071946878650482724) (lf 100616656707719)) (node (lf 1614019) (lf 963865989043896366) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1080981571198697536) (lf 7047274535) (lf 7047274535))) (node (node (lf 145136138895364) (lf 3342711) (lf 666607514862911496) (lf 145136138895364)) (node (lf 61026049777679) (lf 139654084452478) (lf 9076870070726705397868) (lf 61026049777679)) (node (lf 44535523139655) (lf 9371756731943835041836) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735727) (lf 698134917183275016) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1946329107) (lf 86866653634590) (lf 76972793921548) (lf 1946329107)) (node (lf 65424767508531) (lf 8264961085922410414108) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191327264458147414166) (lf 8265006131814288850990) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 738668406630473742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 864786790463569966) (lf 9076626827968315326484) (lf 10478164998020038606860)) (node (lf 1466539) (lf 9371729702649489375262) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 8265105214304626065460) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 828752501791981604) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3195219) (lf 108862053679174) (lf 1597579)) (node (lf 101166412513444) (lf 131955086164035) (lf 1107976775717748774) (lf 101166412513444)) (node (lf 8412670172895966150788) (lf 963870387090407478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 197919140266084) (lf 1144030867275890764) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42334217674757) (lf 3211649) (lf 6124958620587021942796) (lf 42334217674757)) (node (lf 35737416622125) (lf 9297870667660967264284) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470512451469747699730) (lf 954875282731925548) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 1130511267736879112) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 1144001175226966046) (lf 675618014800035854) (lf 1237015)) (node (lf 135802102669463) (lf 9298077833243826683932) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777877) (lf 1144009971320078382) (lf 1777877) (lf 1777877)) (node (lf 2056435) (lf 137998239596558) (lf 2056435) (lf 2056435))) (node (node (lf 12819095703) (lf 878301994975412276) (lf 7305739397988488773654) (lf 12819095703)) (node (lf 8389107757) (lf 1080963976730689566) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 9298023804341949300790) (lf 15101321433) (lf 15101321433)) (node (lf 3490079) (lf 1130511269750145062) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 138004547862608) (lf 10000343173)) (node (lf 24741897609229) (lf 139651063988302) (lf 1108004263508508720) (lf 24741897609229)) (node (lf 13289160840) (lf 1135019267558703180) (lf 13289160840) (lf 13289160840)) (node (lf 13429720636300764741676) (lf 131955757334606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 738667307924226060) (lf 112711552835717)) (node (lf 31339638579237) (lf 6715389547731715719196) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206597) (lf 1080981569856520236) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 698136016963354636) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963857191810515078) (lf 14228676776) (lf 882783596853985294) (lf 963857191810515078)) (node (lf 4362543159) (lf 9371909845535072895004) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 7527091336166825705524) (lf 2056415) (lf 2056415)) (node (lf 1148555360443678910) (lf 891797948303196180) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 303139) (lf 1144013272338382900) (lf 7969741127546529169444) (lf 303139)) (node (lf 4362592303) (lf 9371864810638310735902) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 131955623903286) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 1130538757541249062) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764852231) (lf 3391851) (lf 134150821412968) (lf 4764852231)) (node (lf 130304812884109) (lf 1135024764781297750) (lf 9076689904751377694788) (lf 130304812884109)) (node (lf 100344827885064449117683724) (lf 1135030262674980960) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 138554572963964) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745353871) (lf 1144000075715338268) (lf 76971183046668) (lf 11745353871)) (node (lf 103916265447589) (lf 1080959578549895196) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003847) (lf 1080962878292787246) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 891797947766325260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056275651919880) (lf 918828892922937388) (lf 675621313334919188) (lf 1261056275651919880)) (node (lf 516139) (lf 1134999475678314526) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 7896125296833490157620) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 137998776008726) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 131954483052598) (lf 882795692287361060) (lf 125906229502117)) (node (lf 12819226783) (lf 1080987066475216926) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 8265060184905422045248) (lf 7047258149) (lf 7047258149)) (node (lf 3391803) (lf 138004682096688) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 138001863278660) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1135012667535679552) (lf 91264834207782) (lf 127005875364007)) (node (lf 1613893) (lf 1144009974139043886) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 9298167925027583557696) (lf 7986798663) (lf 7986798663))) (node (node (lf 1122437) (lf 3375485) (lf 7969669054559328321544) (lf 1122437)) (node (lf 91277957943849737030778894) (lf 756691609286066204) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028331806735) (lf 1080963977670213676) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 698139315229851656) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108525670547) (lf 116561320067102) (lf 1071933684510949388) (lf 117108525670547)) (node (lf 65424633258023) (lf 7527136358968959959068) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 918829986730311726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 747682759824424974) (lf 16443449529) (lf 16443449529))) (node (node (lf 14832345237) (lf 107214061289518) (lf 738672805482364950) (lf 14832345237)) (node (lf 2056363) (lf 810734799580200990) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1080987067951611956) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 90170356006948) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3473751) (lf 108859906392134) (lf 1089541)) (node (lf 1400875) (lf 1135019269370642508) (lf 972878680487821360) (lf 1400875)) (node (lf 12027664488512300269574) (lf 1144014372185554998) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 1080987069562224716) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246859) (lf 711654507528044572) (lf 7305550241306580729868) (lf 10537246859)) (node (lf 167130062790700) (lf 810740302372831260) (lf 167130062790700) (lf 167130062790700)) (node (lf 16309215443) (lf 9371864818334892130348) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 137997836746760) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 95668787241006) (lf 6789140487533087719438) (lf 5838921751)) (node (lf 105015642742935) (lf 1008892084881047580) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 1135023666007867438) (lf 1007709) (lf 1007709)) (node (lf 8389566557) (lf 1107970730014720014) (lf 8389566557) (lf 8389566557))) (node (node (lf 8191210140077751713934) (lf 107214463942708) (lf 8707691947592964833302) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 864777995108745246) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 8265060179407863906358) (lf 876645) (lf 876645)) (node (lf 3227941) (lf 137999850012710) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 138005219033168) (lf 11074117765)) (node (lf 59926672416781) (lf 16107864227) (lf 882806689014251576) (lf 59926672416781)) (node (lf 5302231115) (lf 16107503694) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 1135030259721961550) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603750411) (lf 116558702075932) (lf 738667311682322444) (lf 25840603750411)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 9298167914032467279916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549813) (lf 1130484879725854732) (lf 16980549813) (lf 16980549813))) (node (node (lf 7896026205551422750854) (lf 123158389915744) (lf 828740402130911246) (lf 7896026205551422750854)) (node (lf 101717107974313) (lf 1135039057962696732) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728667) (lf 1080963978207084596) (lf 1728667) (lf 1728667)) (node (lf 8523849825) (lf 972862741596012564) (lf 8523849825) (lf 8523849825))) (node (node (lf 1400995) (lf 918834384642531382) (lf 882795691481890852) (lf 1400995)) (node (lf 4228309023) (lf 131951999172638) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1080981570527608886) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 107762541953072) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 1071986464089030764) (lf 9597689991)) (node (lf 1062952877763674252) (lf 1144031961552699459) (lf 9076861041537218084932) (lf 1062952877763674252)) (node (lf 130305886871749) (lf 1144052855092527228) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368015970476) (lf 9298167937122211463254) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 9597722761) (lf 774708756708950046) (lf 1107962482066325516) (lf 9597722761)) (node (lf 134702591025301) (lf 7527082315773431414812) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 7527091332868290822190) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 972862741059141644) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 116559775817772) (lf 6789140490831622602772) (lf 1269787)) (node (lf 417819) (lf 7527046288075924013086) (lf 417819) (lf 417819)) (node (lf 16980353237) (lf 9371864822732938641460) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1130512368188047382) (lf 3482023) (lf 3482023))) (node (node (lf 8412526040113757855906) (lf 1144014371850010678) (lf 7969885242734605287460) (lf 8412526040113757855906)) (node (lf 1581121) (lf 1144046257351671838) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 116561118085184) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 882806692436803640) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3391821) (lf 1062957274601717828) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 882796791798988838) (lf 8486285992611741450374)) (node (lf 1459221259480481796) (lf 116560313516084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 9372081002112122585152) (lf 16040911047) (lf 16040911047))) (node (node (lf 1006739467) (lf 3539325) (lf 972852292208689160) (lf 1006739467)) (node (lf 131404458746023) (lf 6715326497336932417564) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465358) (lf 864785691690139692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175186156) (lf 738675560167014408) (lf 16175186156) (lf 16175186156))) (node (node (lf 117110136348821) (lf 1008895937332641822) (lf 6789068429939049660430) (lf 117110136348821)) (node (lf 93696104730989123407855638) (lf 8265006121918684200988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1080976072432517166) (lf 123709622509781) (lf 123709622509781)) (node (lf 135256306548920) (lf 882790748645785614) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 8117414155484147122316) (lf 963865983540813870) (lf 8707601875600417259542) (lf 8117414155484147122316)) (node (lf 4362575925) (lf 1080962877219045406) (lf 4362575925) (lf 4362575925)) (node (lf 17114587351) (lf 1144046258828066868) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 1062939682415673380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3227993) (lf 1071965573368102982) (lf 4630585349)) (node (lf 15772000427) (lf 117658683621454) (lf 1071964470836232240) (lf 15772000427)) (node (lf 14430036103) (lf 963875884648546368) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 1144046260438679628) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 783712101566103580) (lf 9076437672385918910476) (lf 112711552835723)) (node (lf 12282405043) (lf 92369446354972) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1135001672419491884) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007157) (lf 1062934733338279944) (lf 2007157) (lf 2007157))) (node (node (lf 100615985488019) (lf 100066833752118) (lf 7969732108252646506510) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 963886878959517724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608356753915930) (lf 9371909855430677545006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054703804) (lf 1130494775867523092) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1581215) (lf 963869282075697204) (lf 972859988790345750) (lf 1581215)) (node (lf 12685058205) (lf 1080969474288910366) (lf 12685058205) (lf 12685058205)) (node (lf 843843) (lf 116560446996534) (lf 843843) (lf 843843)) (node (lf 3211559) (lf 137999850209318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 1130533263338471512) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 138552693194819) (lf 101162049732664) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 123159530766432) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507057823949) (lf 1144052852273938510) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9961448981879698046982) (lf 1008892084880957468) (lf 7305658327697637818380) (lf 9961448981879698046982)) (node (lf 93089501971846011145191444) (lf 9371720694350722990108) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 9372080991117006307372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 747682759690207244) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825393673) (lf 138549740724348) (lf 882783599270068238) (lf 3825393673)) (node (lf 12416639145) (lf 819747501761806366) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 864790089736650804) (lf 1810525) (lf 1810525)) (node (lf 211114689265760) (lf 1130533258775068692) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 10773132750418740527108) (lf 116560446906422) (lf 90166933192740) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 1008922875367522334) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 9298167919530025418806) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 10402529328) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134610055) (lf 3285391) (lf 1108015261108060268) (lf 10134610055)) (node (lf 26941189349391) (lf 131956429316192) (lf 9076861042636729712710) (lf 26941189349391)) (node (lf 121509793800333) (lf 6715425585324827770924) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 9372081014206750490710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9530605704) (lf 810737553727979550) (lf 7969822179145682452492) (lf 9530605704)) (node (lf 134702322458773) (lf 1080962877084827676) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 8264961095818015064110) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783927) (lf 1130533258238197772) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302683) (lf 1008900880973979692) (lf 747678907372978196) (lf 1302683)) (node (lf 1548467) (lf 9297933719155262193694) (lf 1548467) (lf 1548467)) (node (lf 16980353181) (lf 131953475567668) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 137998776467478) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 105558351306816) (lf 9076689887159191650340) (lf 1368103)) (node (lf 11806208975238779568176) (lf 918828893258481708) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906676901) (lf 1135012667535769664) (lf 15906676901) (lf 15906676901)) (node (lf 3408193) (lf 101165472284728) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3457359) (lf 1098986071620747332) (lf 1335431)) (node (lf 92919941079177) (lf 116561923375171) (lf 9002893904764476096550) (lf 92919941079177)) (node (lf 15369674949) (lf 1135006073419169844) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 963886882180743244) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3441023) (lf 9076861008551869251592) (lf 11476787339)) (node (lf 1071952929991475342) (lf 954849992890368028) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 184724396580942) (lf 1080969475228434476) (lf 184724396580942) (lf 184724396580942)) (node (lf 1974510) (lf 137997836484616) (lf 1974510) (lf 1974510))) (node (node (lf 954862087519248530) (lf 1134996726899245086) (lf 6051207674188580175886) (lf 954862087519248530)) (node (lf 105015777091751) (lf 954875281658183708) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 963865983540903982) (lf 15101272279) (lf 15101272279)) (node (lf 1040507) (lf 85221681266702) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 1135002774548742190) (lf 82468741185558) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 7527091324072197799966) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 954868686333149238) (lf 1843297) (lf 1843297)) (node (lf 3359007) (lf 91269867372582) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 138003205521488) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 16107724878) (lf 118753162035248) (lf 8633859947400709554314)) (node (lf 13356277897) (lf 1144019869743693888) (lf 13356277897) (lf 13356277897)) (node (lf 1941613) (lf 16107864142) (lf 1941613) (lf 1941613))) (node (node (lf 11611119757) (lf 864780749122306076) (lf 675616913140924428) (lf 11611119757)) (node (lf 16308953267) (lf 131952670900252) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 131955623821356) (lf 121510599237781) (lf 121510599237781)) (node (lf 1675403390463279156) (lf 1098963530357309448) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532423) (lf 112163273637964) (lf 9076536752677232869390) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 1144030864054665244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 1135039059170656302) (lf 2056413) (lf 2056413)) (node (lf 2089087) (lf 828743703551475732) (lf 2089087) (lf 2089087))) (node (node (lf 1843357) (lf 131954483036212) (lf 747687701318516772) (lf 1843357)) (node (lf 16980091037) (lf 954875281792401438) (lf 16980091037) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 1135007169977630774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375405) (lf 1130534359494672422) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617319431) (lf 3228009) (lf 129752774836328) (lf 2617319431)) (node (lf 130303739125925) (lf 139652205404286) (lf 1062950674377801784) (lf 130303739125925)) (node (lf 59928820162573) (lf 131955758006358) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1144031967324389462) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671480971) (lf 1134992876326379548) (lf 8781397853597086302220) (lf 10671480971)) (node (lf 101716973740197) (lf 783712102304301084) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254355) (lf 810743595673223214) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298262528114529304756) (lf 828747552983023628) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5972860937) (lf 783720904101576748) (lf 1107963581578215438) (lf 5972860937)) (node (lf 12953526441) (lf 116559508127774) (lf 12953526441) (lf 12953526441)) (node (lf 8389369933) (lf 1080969475765305396) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 738675561106538518) (lf 3187075) (lf 3187075))) (node (node (lf 99517413531813) (lf 1008906383028650038) (lf 7305739405685070168100) (lf 99517413531813)) (node (lf 17114341567) (lf 8265105202209998159902) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9372080996614564446262) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 10402725936) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3162487) (lf 1108016360619688046) (lf 13355901063)) (node (lf 61026184060943) (lf 1144037459110920259) (lf 135247849914448) (lf 61026184060943)) (node (lf 1062962225558880396) (lf 954862088592195628) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735787) (lf 1144052859924365436) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 864780749256523806) (lf 891789697402585100) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 7527091322972686172188) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 7527136368864564609070) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310421687) (lf 1107970729880502284) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 33537050976269) (lf 810743601377476654) (lf 7305739396888977145876) (lf 33537050976269)) (node (lf 1564851) (lf 954858789117739038) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1008922876843917364) (lf 6510338127) (lf 6510338127)) (node (lf 3195149) (lf 1130534358420930582) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912192639614982) (lf 116561320345664) (lf 1071946878650286116) (lf 10847144912192639614982)) (node (lf 565315) (lf 1135001675372658732) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 131955623985216) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 138001058168888) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 891820488761327684) (lf 286725)) (node (lf 127005875314855) (lf 131954280783936) (lf 1107975676206317604) (lf 127005875314855)) (node (lf 1630403) (lf 1008901985317683246) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 9298122889031309770816) (lf 7986864231) (lf 7986864231))) (node (node (lf 11342520455) (lf 3449251) (lf 6789068426640514777096) (lf 11342520455)) (node (lf 91276186993368266130636814) (lf 1144052854756982908) (lf 9076897092324469669996) (lf 91276186993368266130636814)) (node (lf 52232238784583) (lf 7084369473998944649260) (lf 52232238784583) (lf 52232238784583)) (node (lf 140203773485231) (lf 1130480481410842632) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3556941843) (lf 107212987547678) (lf 1107962482066587660) (lf 3556941843)) (node (lf 31339772698647) (lf 1080963976596471836) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1080969475362652206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577896665) (lf 738675560569667598) (lf 16577896665) (lf 16577896665))) (node (node (lf 85837127663780156267462668) (lf 918829992434565166) (lf 81370840432660) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 6715425577628246376478) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 1080981570393391156) (lf 6376054815) (lf 6376054815)) (node (lf 3260687) (lf 882795697320525860) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3359063) (lf 138001997496390) (lf 1335443)) (node (lf 92919873962120) (lf 131955087138892) (lf 9076861025044543668262) (lf 92919873962120)) (node (lf 1630279) (lf 1008906383364194358) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 1080981572004003916) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 42334217805837) (lf 3244417) (lf 639588116121894924) (lf 42334217805837)) (node (lf 167129056133164) (lf 9371657643955939688476) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 7986896979) (lf 891797947497889800) (lf 7986896979) (lf 7986896979))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 7969669057857863204878) (lf 2080563219)) (node (lf 100617327796375) (lf 9371864809538799108124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 963886880167477294) (lf 1843417) (lf 1843417)) (node (lf 2056427) (lf 1062934733740933134) (lf 2056427) (lf 2056427))) (node (node (lf 14966579351) (lf 864790095440904244) (lf 828744800177422358) (lf 14966579351)) (node (lf 8389107741) (lf 9297978755151535980574) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 9371810780636921724982) (lf 15101305049) (lf 15101305049)) (node (lf 3522847) (lf 891803996086911014) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 130852286480464) (lf 11074084997)) (node (lf 26941055082509) (lf 117661972586582) (lf 1108015258624950320) (lf 26941055082509)) (node (lf 118760544960648) (lf 1144026466813460556) (lf 118760544960648) (lf 118760544960648)) (node (lf 139104396091627) (lf 1135024762163740750) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552966797) (lf 85767142006812) (lf 6789140486433576091660) (lf 112711552966797)) (node (lf 31339638579221) (lf 7084324429206577840156) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 9298122878036193493036) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1130481581190922252) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870386419851410) (lf 117660831776854) (lf 78070694674446) (lf 963870386419851410)) (node (lf 4362543157) (lf 1080987066340999196) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 819754093462863924) (lf 1826971) (lf 1826971)) (node (lf 1148555360443547838) (lf 1130512368053829652) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 319523) (lf 1144013269854871604) (lf 747687705076613156) (lf 319523)) (node (lf 4362592287) (lf 116558836383774) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1135023666544738358) (lf 1876131) (lf 1876131)) (node (lf 3506479) (lf 101165472088112) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617434119) (lf 3506539) (lf 138005084799080) (lf 2617434119)) (node (lf 846771849111306380) (lf 1135024762163740739) (lf 107759119499332) (lf 846771849111306380)) (node (lf 100344827939109294114947084) (lf 1144037461929738336) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 139654084591742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 1144021518205829148) (lf 972854491231944716) (lf 96217938911371)) (node (lf 103916265447573) (lf 9297942725255005323292) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 9297969756748374245422) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390102) (lf 1130512367516958732) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1261056277933637652) (lf 918841537910636588) (lf 7969669061156398088212) (lf 1261056277933637652)) (node (lf 516123) (lf 1144006674933071902) (lf 516123) (lf 516123)) (node (lf 16980386013) (lf 8265060178308352278580) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 882790749182656534) (lf 3326211) (lf 3326211))) (node (node (lf 125905692565637) (lf 1135007172595253302) (lf 7969876235535350530084) (lf 125905692565637)) (node (lf 17114325167) (lf 9298167906335885885470) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 1080976073640476736) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 138005084799024) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1130522266879852612) (lf 1106053)) (node (lf 127005338427527) (lf 1135014321366990912) (lf 7231952430489609371686) (lf 127005338427527)) (node (lf 1459221259950268482) (lf 819754099502661684) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7986798631) (lf 9371954901322555981888) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520453) (lf 3391869) (lf 738665108900970504) (lf 11342520453)) (node (lf 96218744414351) (lf 6346391615862070296604) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 9297978762848117375020) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 666607519896076296) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136283283) (lf 963859941058854942) (lf 9076861010750892507148) (lf 117110136283283)) (node (lf 65424633159703) (lf 864776895597117468) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 954875282866143278) (lf 1777753) (lf 1777753)) (node (lf 16510779608) (lf 1130494775464869902) (lf 16510779608) (lf 16510779608))) (node (node (lf 12684861581) (lf 116559910821934) (lf 7305649325995941199894) (lf 12684861581)) (node (lf 2056347) (lf 954862087652671518) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 9298167918430513791028) (lf 15101321431) (lf 15101321431)) (node (lf 3490073) (lf 137999715794980) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3490135) (lf 138001997692998) (lf 872488965)) (node (lf 3154485291) (lf 1144026463994478659) (lf 107757508788272) (lf 3154485291)) (node (lf 12027736546106338197510) (lf 918839888374759488) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261412394) (lf 9298167931624653324364) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11610988683) (lf 92369916755996) (lf 639588118269378572) (lf 11610988683)) (node (lf 1466419) (lf 819747501627588636) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 116559775907884) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 972862740790706184) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327059) (lf 107214062026798) (lf 7231862345302922264590) (lf 30238650327059)) (node (lf 135802505322663) (lf 131951864954908) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 1144030865262624814) (lf 761883) (lf 761883)) (node (lf 8389566525) (lf 1130538755930636302) (lf 8389566525) (lf 8389566525))) (node (node (lf 1302685) (lf 116560313475124) (lf 9076626829067826954262) (lf 1302685)) (node (lf 12953559197) (lf 954868684722536478) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1080976072969388086) (lf 942181) (lf 942181)) (node (lf 3309861) (lf 972868789379727398) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 118757658525784) (lf 13221601413)) (node (lf 33538124849165) (lf 16107864131) (lf 8707746009480191049784) (lf 33538124849165)) (node (lf 15772262603) (lf 138549740404814) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 1144037459110920270) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43432789794827) (lf 116561320050716) (lf 747674507178983436) (lf 43432789794827)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 9371954890327439704108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547861) (lf 698140415009931276) (lf 16443547861) (lf 16443547861))) (node (node (lf 1543675913) (lf 16107503651) (lf 828740403741523982) (lf 1543675913)) (node (lf 12416639157) (lf 1144046257217454108) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 9297978767246163886132) (lf 2056395) (lf 2056395)) (node (lf 8523849793) (lf 85222084116500) (lf 8523849793) (lf 8523849793))) (node (node (lf 1466531) (lf 100066497511478) (lf 891802890870849572) (lf 1466531)) (node (lf 8523341879) (lf 1134993975838097438) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 9298122883533751631926) (lf 1892515) (lf 1892515)) (node (lf 3375413) (lf 138001863180336) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3309933) (lf 1130534364192292972) (lf 10134560903)) (node (lf 1062952877763625100) (lf 1144031966183538774) (lf 972886377069412422) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 7527055302971760164908) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298226494919463764140) (lf 9371954913417183887446) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171597) (lf 774706001822973982) (lf 7231952416195958210572) (lf 1171597)) (node (lf 103915996881045) (lf 810733700068573212) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 819750794927980590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 85221547245580) (lf 16577880247) (lf 16577880247))) (node (node (lf 237595) (lf 116561320181804) (lf 7305649324896429572116) (lf 237595)) (node (lf 1007667) (lf 954857689606094878) (lf 1007667) (lf 1007667)) (node (lf 14832803997) (lf 116560312778804) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 85222218137622) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 1144014369366499382) (lf 891802893152731172) (lf 8412490009117514285188)) (node (lf 4362592305) (lf 9372080983420424912926) (lf 4362592305) (lf 4362592305)) (node (lf 6778560549) (lf 963875879145553984) (lf 6778560549) (lf 6778560549)) (node (lf 3244349) (lf 1130511270958104632) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1130533261996294212) (lf 1597573)) (node (lf 8486322021408760414342) (lf 112161125417036) (lf 882796793409601574) (lf 8486322021408760414342)) (node (lf 14295867589) (lf 963869287578779700) (lf 14295867589) (lf 14295867589)) (node (lf 16040911015) (lf 963882476215320652) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3359103) (lf 828737103596027912) (lf 9597722763)) (node (lf 131403384938639) (lf 7084261378811794538524) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 954868685662060588) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175186156) (lf 747682759421771784) (lf 16175186156) (lf 16175186156))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 7231790287708884205582) (lf 117110136283269)) (node (lf 93696104703966975552176150) (lf 1080969474154692636) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564384981) (lf 9298077843139431333934) (lf 14564384981) (lf 14564384981)) (node (lf 16510550200) (lf 1130511268139532302) (lf 16510550200) (lf 16510550200))) (node (node (lf 1302559) (lf 1008901984982138926) (lf 747680006884605974) (lf 1302559)) (node (lf 4362575917) (lf 9297969747952281223198) (lf 4362575917) (lf 4362575917)) (node (lf 14967038111) (lf 9372080995515052818484) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 1071946881670430756) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 1130534361642156102) (lf 1409392645)) (node (lf 11745452171) (lf 117653516173379) (lf 108857020432432) (lf 11745452171)) (node (lf 15503777927) (lf 1008911880922333248) (lf 15503777927) (lf 15503777927)) (node (lf 16040943819) (lf 9372081008709192351820) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 810737553593761820) (lf 666609713886167052) (lf 10537246853)) (node (lf 12148170899) (lf 116559508111388) (lf 12148170899) (lf 12148170899)) (node (lf 134704470319301) (lf 1144008871808450604) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727329415221) (lf 1130533257969762312) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118208171532435) (lf 107214598897718) (lf 738668411193950222) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 1008922875233304604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827037) (lf 1080987067548958766) (lf 1827037) (lf 1827037)) (node (lf 1139548161054572732) (lf 85222083657748) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1843359) (lf 1008905283517022260) (lf 82470352060438) (lf 1843359)) (node (lf 16980091061) (lf 9298023791147809767454) (lf 16980091061) (lf 16980091061)) (node (lf 876611) (lf 963870381587415094) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 1062940781927301158) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1071975468972752984) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 138552693776508) (lf 1062950674377605176) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 16107864232) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1008923978503028822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593097067773902854) (lf 131951864864796) (lf 747674509326467084) (lf 9961593097067773902854)) (node (lf 93091568025198314593337380) (lf 6641611578635998052380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834291348) (lf 6715425586424339398702) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664461493) (lf 1130494775330652172) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972877321) (lf 138551552704636) (lf 891790796914212878) (lf 5972877321)) (node (lf 106115288703145) (lf 864783498035593246) (lf 106115288703145) (lf 106115288703145)) (node (lf 6510321741) (lf 954868686198931508) (lf 6510321741) (lf 6510321741)) (node (lf 211114689265728) (lf 1071941933398343700) (lf 211114689265728) (lf 211114689265728))) (node (node (lf 10773348923200854310916) (lf 963870386754863158) (lf 1071946878650023972) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 131955623706654) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 9371954895824997842998) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 16844980272) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 1108015258960576620) (lf 11208351879)) (node (lf 34637904994343) (lf 1135030262339436640) (lf 118754235842640) (lf 34637904994343)) (node (lf 130305886822541) (lf 7084360466799689891884) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538450182222) (lf 1135039062526099552) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 878300893987373086) (lf 828739304229896204) (lf 1204243)) (node (lf 6936804533563976614036) (lf 9297969746852769595420) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 1080963977804431406) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1071941932861472780) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269907) (lf 1135001675037114412) (lf 828743699055116308) (lf 1269907)) (node (lf 1548459) (lf 9371720695450234617886) (lf 1548459) (lf 1548459)) (node (lf 9298167940976408625308) (lf 1135006070466002996) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227913) (lf 1062934734277804054) (lf 3227913) (lf 3227913))) (node (node (lf 10846928735012479320070) (lf 107215269249088) (lf 972867685371740196) (lf 10846928735012479320070)) (node (lf 12953575609) (lf 116559776645164) (lf 12953575609) (lf 12953575609)) (node (lf 16443547845) (lf 1144019866924728384) (lf 16443547845) (lf 16443547845)) (node (lf 3440961) (lf 138001057972280) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1130537660042870852) (lf 1597575)) (node (lf 101716168335497) (lf 116561924350028) (lf 891803991053746214) (lf 101716168335497)) (node (lf 14295801989) (lf 1144013272673927220) (lf 14295801989) (lf 14295801989)) (node (lf 1108016365720617126) (lf 1008922878454530124) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13624270987) (lf 3506559) (lf 5460875833932270125068) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7895918118056491204636) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 184724396580940) (lf 9298023798844391161900) (lf 184724396580940) (lf 184724396580940)) (node (lf 1974508) (lf 828747552714588168) (lf 1974508) (lf 1974508))) (node (node (lf 954862087049461892) (lf 1134993975838007326) (lf 675618012652552206) (lf 954862087049461892)) (node (lf 105015777091735) (lf 7896125283639350624284) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777879) (lf 1008901980485697582) (lf 1777879) (lf 1777879)) (node (lf 1007723) (lf 137998239399950) (lf 1007723) (lf 1007723))) (node (node (lf 10551960982613777399822) (lf 1135002771931029550) (lf 972859988790083606) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 819741998834958366) (lf 4094074909) (lf 4094074909)) (node (lf 6510321753) (lf 7896071254737473241142) (lf 6510321753) (lf 6510321753)) (node (lf 3408159) (lf 137999849750566) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 10402725968) (lf 4630683653)) (node (lf 1417261) (lf 138546787237955) (lf 6979977264) (lf 1417261)) (node (lf 14564253833) (lf 116561924128844) (lf 14564253833) (lf 14564253833)) (node (lf 68726792478797) (lf 138552693194830) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758603405) (lf 864776894858919964) (lf 6789077436038792790028) (lf 13758603405)) (node (lf 16308920467) (lf 1134999475544096796) (lf 16308920467) (lf 16308920467)) (node (lf 134704738771141) (lf 1135023665873649708) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549875) (lf 1130537656016338952) (lf 16980549875) (lf 16980549875))) (node (node (lf 118209782210711) (lf 11274928163) (lf 7231871352502177021966) (lf 118209782210711)) (node (lf 1515577) (lf 8265105201110486532124) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 1144046258425413678) (lf 1810587) (lf 1810587)) (node (lf 8523800687) (lf 1130504671472320532) (lf 8523800687) (lf 8523800687))) (node (node (lf 15101075613) (lf 1135006073083625524) (lf 7231871364596804927524) (lf 15101075613)) (node (lf 9298023808193998979228) (lf 7896125284738862252062) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892581) (lf 1144014369366589494) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1098969578946330662) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 138004547862632) (lf 4764803079)) (node (lf 103915460010125) (lf 1008923970718318659) (lf 9076861034940148318264) (lf 103915460010125)) (node (lf 59928551661581) (lf 1135024765116842070) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 131956429455456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 828739301008605196) (lf 11745222795)) (node (lf 101716973740181) (lf 954858788983521308) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254343) (lf 954862088726413358) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1130504670935449612) (lf 2023543) (lf 2023543))) (node (node (lf 5973155861) (lf 878297596391964716) (lf 9076861011850404134926) (lf 5973155861)) (node (lf 864792845495992488) (lf 963862689837924382) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6241755165) (lf 9298023803242437673012) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 747682760361295894) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063557) (lf 1008906378532118582) (lf 828752496758816804) (lf 99517145063557)) (node (lf 12819292335) (lf 1080981568916996126) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 918839882334961728) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 16845176880) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1130538762373087342) (lf 13356032135)) (node (lf 25841409253391) (lf 138554572243011) (lf 1108015258624950352) (lf 25841409253391)) (node (lf 1062970472097464460) (lf 8264952087519248678956) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192090799) (lf 85221278965768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161207443) (lf 864777994370547742) (lf 7969885229540465754124) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 819740899323330588) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 864786791201767470) (lf 122609976533143) (lf 122609976533143)) (node (lf 135805995245751) (lf 1130538755796418572) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478020865789331144716) (lf 819750800632234030) (lf 828743700665794580) (lf 10478020865789331144716)) (node (lf 1564843) (lf 8264925058224903012382) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 131955623886900) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 1130538756467507222) (lf 3244301) (lf 3244301))) (node (node (lf 100617059377319) (lf 963875884313002048) (lf 1098968476817162276) (lf 100617059377319)) (node (lf 581699) (lf 819750800967778350) (lf 581699) (lf 581699)) (node (lf 7449944167) (lf 1135023667215827008) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 1062950677531951160) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 1130512371275055172) (lf 90119)) (node (lf 127004935774343) (lf 131954483134528) (lf 9076861023945032040484) (lf 127004935774343)) (node (lf 1663171) (lf 131953073651758) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 9371909865326282195008) (lf 7449927751) (lf 7449927751))) (node (node (lf 1122439) (lf 3187075) (lf 7969660047360073564168) (lf 1122439)) (node (lf 91277957943850287122169894) (lf 1144052852273938499) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806791) (lf 954863188103839788) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452463) (lf 698136016694919176) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007381) (lf 116559172583454) (lf 972854492306014220) (lf 3557007381)) (node (lf 65424767508519) (lf 9297978754052024352796) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 9298023799943902789678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577896633) (lf 738668412469018638) (lf 16577896633) (lf 16577896633))) (node (node (lf 10537312397) (lf 918841538044854318) (lf 9076861015148939018260) (lf 10537312397)) (node (lf 2056371) (lf 7084360459103108497438) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 9298122882434240004148) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 891802896575283236) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3408215) (lf 1130522267014070342) (lf 1597587)) (node (lf 101166412513416) (lf 1135019267223158860) (lf 882806686598234160) (lf 101166412513416)) (node (lf 56630687948871) (lf 131953610522678) (lf 56630687948871) (lf 56630687948871)) (node (lf 24160051302) (lf 9298122895628379537484) (lf 24160051302) (lf 24160051302))) (node (node (lf 9887652997285959254020) (lf 3277185) (lf 6789041407241773760524) (lf 9887652997285959254020)) (node (lf 1369129474381430828) (lf 774711505353801756) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309199059) (lf 1080976072298299436) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1130512367248523272) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691241495) (lf 94569275613228) (lf 6125057700878335901710) (lf 3691241495)) (node (lf 135801968418983) (lf 116558702166044) (lf 135801968418983) (lf 135801968418983)) (node (lf 778333) (lf 1008922876441264174) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 1071941932995690510) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 918833290969448500) (lf 7969822184643240591382) (lf 12819095695)) (node (lf 95509714830349899516968988) (lf 9371765731446508404766) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709958095064) (lf 954875283403014198) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178789) (lf 1130512369261789222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 138004682096720) (lf 13221568645)) (node (lf 59926672416805) (lf 117661971955779) (lf 7305793459875714990136) (lf 59926672416805)) (node (lf 14497136776) (lf 117659019165774) (lf 14497136776) (lf 14497136776)) (node (lf 132507057873101) (lf 1144031961552699470) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 107212853329948) (lf 7305649320498383061004) (lf 7527046286980775231620)) (node (lf 64324987412517) (lf 7527046286976412385308) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206549) (lf 9371909854331165917228) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 698139315498287116) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870385950048390) (lf 123156577935456) (lf 78072305287182) (lf 963870385950048390)) (node (lf 1405158271937331252) (lf 9298167905236374257692) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1728715) (lf 954863188640710708) (lf 1728715) (lf 1728715)) (node (lf 1148555359906676926) (lf 85222083919892) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1351843) (lf 864791194952532022) (lf 8781397866791225835556) (lf 1351843)) (node (lf 8523358271) (lf 963857187447881758) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1144030865799495734) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 101163324604464) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4764917767) (lf 3539307) (lf 135250333057128) (lf 4764917767)) (node (lf 1062952877763674276) (lf 1135024766928781398) (lf 1062957271447568452) (lf 1062952877763674276)) (node (lf 100344827939107644646129676) (lf 138554572603516) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9298240007368016167084) (lf 1144052858045317244) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 92369916772382) (lf 76972793659404) (lf 96217938911367)) (node (lf 101716973625493) (lf 9371729701549977747484) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 9371756733043346669614) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 85221547048972) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933637640) (lf 94568939372588) (lf 675621314945531924) (lf 1261056277933637640)) (node (lf 1007679) (lf 6641602572536254922782) (lf 1007679) (lf 1007679)) (node (lf 15101304989) (lf 1080976072835170356) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 1130511268676403222) (lf 3350935) (lf 3350935))) (node (node (lf 125906229436549) (lf 1135007169977540662) (lf 882795693897973796) (lf 125906229436549)) (node (lf 17114325151) (lf 9371954882630858309662) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 9298077853035035983936) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 135250333057072) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 107762542248004) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1144019869408149568) (lf 828753596270444582) (lf 6715398561535624495238)) (node (lf 1459208065340948484) (lf 864790095776448564) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 6912794663) (lf 1135039060378615872) (lf 6912794663) (lf 6912794663))) (node (node (lf 1384585) (lf 3416479) (lf 738665111048454152) (lf 1384585)) (node (lf 131403384971431) (lf 6420178592157042720796) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465414) (lf 9371765739143089799212) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341934) (lf 698140414741495816) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626117) (lf 963857187447791646) (lf 5534689832924518449166) (lf 99516339626117)) (node (lf 93694038668630720082395158) (lf 954868684588318748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288983) (lf 7896125293534955274286) (lf 6510288983) (lf 6510288983)) (node (lf 16510779576) (lf 85221681004558) (lf 16510779576) (lf 16510779576))) (node (node (lf 14832345229) (lf 116559910035502) (lf 738672807629848598) (lf 14832345229)) (node (lf 9224227824150015983770) (lf 7896017198347805163550) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 9371954894725486215220) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 972867689868099620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1062958374113345606) (lf 1409359877)) (node (lf 11745468587) (lf 14227718211) (lf 107759119401008) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 105564391194688) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 9371954907919625748556) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472331) (lf 107213659275292) (lf 7969633027961332547596) (lf 13758472331)) (node (lf 3691421747) (lf 864783497901375516) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1008900880974069804) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 85221278810120) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447049751) (lf 98967322124340) (lf 7305649321597894688782) (lf 47832447049751)) (node (lf 135801968320663) (lf 1134992876326469660) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007711) (lf 1080981569990737966) (lf 1007711) (lf 1007711)) (node (lf 114852565098911132447113276) (lf 738675560972320788) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12953313437) (lf 116560312688692) (lf 7305793441184017317910) (lf 12953313437)) (node (lf 16980123837) (lf 7896071241543333707806) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 9298077847537477845046) (lf 827459) (lf 827459)) (node (lf 3326245) (lf 1130522264866586662) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 138003205652568) (lf 11074183301)) (node (lf 59926403915789) (lf 16107864259) (lf 891813886658396216) (lf 59926403915789)) (node (lf 13758980235) (lf 139649252048974) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 138554572243022) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 43432789794823) (lf 963856087936163868) (lf 6789149493632830849036) (lf 43432789794823)) (node (lf 64325524299797) (lf 1080958479038251036) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406036) (lf 1135039059036438572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547829) (lf 1130485979237498892) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825393685) (lf 16107503779) (lf 882783597659455502) (lf 3825393685)) (node (lf 106115288719529) (lf 9372080982320913285148) (lf 106115288719529) (lf 106115288719529)) (node (lf 1663131) (lf 9371765743541136310324) (lf 1663131) (lf 1663131)) (node (lf 8523620417) (lf 137998642249748) (lf 8523620417) (lf 8523620417))) (node (node (lf 1351717) (lf 100060793167926) (lf 90165322580004) (lf 1351717)) (node (lf 4228243487) (lf 1144001175227056158) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 9371909859828724056118) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 108862053597232) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3162479) (lf 1130537662727225452) (lf 11208302727)) (node (lf 1433647) (lf 131956429054048) (lf 108858631127110) (lf 1433647)) (node (lf 130305886871693) (lf 783720898397323308) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 1135039061855010902) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1171593) (lf 783715955963707422) (lf 7305739392490930634764) (lf 1171593)) (node (lf 134702859460773) (lf 954862087518453788) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038389123694614) (lf 954863188238057518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783975) (lf 137998105378828) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 963864884029186092) (lf 738671708118220820) (lf 253979)) (node (lf 94905178124558540946620442) (lf 8264916051025648255006) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 963869282075787316) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 137998776270870) (lf 3547567) (lf 3547567))) (node (node (lf 8412526037914533249156) (lf 918839882200670272) (lf 8781541981979301953572) (lf 8412526037914533249156)) (node (lf 4362575921) (lf 783720904437121068) (lf 4362575921) (lf 4362575921)) (node (lf 16443613413) (lf 1008911876090347584) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 891813891691561016) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 1071964473856475204) (lf 1138823)) (node (lf 8486322024707295297670) (lf 112163272900684) (lf 8707745999584586399782) (lf 8486322024707295297670)) (node (lf 15369609413) (lf 1008905283852566580) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 131955086180428) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3383707) (lf 7969822176946659196936) (lf 11476770955)) (node (lf 855780147877691534) (lf 7526983236581629083676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412365) (lf 7896071249239915102252) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186156) (lf 1130494775062216712) (lf 16175186156) (lf 16175186156))) (node (node (lf 810733704834072708) (lf 131951999082526) (lf 666610815545278478) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 9371864819434403758126) (lf 14564384981) (lf 14564384981)) (node (lf 16376332472) (lf 891797947900542990) (lf 16376332472) (lf 16376332472))) (node (node (lf 10551816850382935736334) (lf 1008901980485607470) (lf 828744798566744086) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 9371756724247253647390) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 7527136373262611120182) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 1098968479434702884) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1130537660177088582) (lf 2483134469)) (node (lf 15772016811) (lf 123151745400899) (lf 972886377069330480) (lf 15772016811)) (node (lf 1035945575395639430) (lf 131954281611328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 117661971955790) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 810733699330375708) (lf 6789068428839538032652) (lf 11610988677)) (node (lf 16308936883) (lf 963862689703706652) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 963886880033259564) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329300533) (lf 1071941932593037320) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118209782145171) (lf 105564391891008) (lf 8781388847497343172622) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 131955623690268) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810643) (lf 9298167915131978907694) (lf 1810643) (lf 1810643)) (node (lf 1139548160517701820) (lf 137998641790996) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15101075615) (lf 1008905279020490804) (lf 1107967979624726550) (lf 15101075615)) (node (lf 12684992669) (lf 9371810767442782191646) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 1008906378532208694) (lf 942147) (lf 942147)) (node (lf 3309863) (lf 1130533259983028262) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3178857) (lf 1130534362850115672) (lf 1006706695)) (node (lf 90673421238057828838834188) (lf 139652205142142) (lf 1071957873766563896) (lf 90673421238057828838834188)) (node (lf 59928820162629) (lf 138552693555324) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 131955758366806) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9961593105863866925062) (lf 131954482839580) (lf 747674510937079820) (lf 9961593105863866925062)) (node (lf 93091568025198314593337364) (lf 6715398554930970476572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 7084360467899201519662) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 85221546786828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5973155863) (lf 139649252352126) (lf 78072305549326) (lf 5973155863)) (node (lf 12953526453) (lf 918826693564137502) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 7896071253637961613364) (lf 8389402717) (lf 8389402717)) (node (lf 211114689036352) (lf 1130534358286712852) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 10773348927598900822020) (lf 963870381587324982) (lf 1098968476816900132) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 1135023664934125598) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1135039059707527222) (lf 1990819) (lf 1990819)) (node (lf 3408183) (lf 118757658394672) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 1130538762238869612) (lf 13355835527)) (node (lf 26941189316623) (lf 1135030259721961539) (lf 1108004263508508752) (lf 26941189316623)) (node (lf 1062970472097464516) (lf 7527082324569524437036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503584176538450182190) (lf 1144046261780856928) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10134659219) (lf 819741998096760862) (lf 8707691942095406694412) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 9371756723147742019612) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 9297978763947629002798) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 1130534357749841932) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269899) (lf 1144008874291871788) (lf 81369229557780) (lf 1269899)) (node (lf 1548443) (lf 6641611579735509680158) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1144013269854961716) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1130533258909286422) (lf 3293449) (lf 3293449))) (node (node (lf 10847144912193109418018) (lf 116561118781504) (lf 90166933454884) (lf 10847144912193109418018)) (node (lf 12953559225) (lf 1008900885806055468) (lf 12953559225) (lf 12953559225)) (node (lf 16443547813) (lf 963886881375436864) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 1130522266074546232) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3211601) (lf 1107993270875504708) (lf 1204363)) (node (lf 101716168319113) (lf 963882476215304259) (lf 972868784883367974) (lf 101716168319113)) (node (lf 125908377247941) (lf 918834390816620598) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266084) (lf 131955624083532) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 7453250302387237781643) (lf 3539327) (lf 5534662810227242549260) (lf 7453250302387237781643)) (node (lf 1071961176664227982) (lf 8264852999531353325596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 9371810775139363586092) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 1130504670667014152) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 1135014319085289502) (lf 6789077437138304417806) (lf 7822230220957683957892)) (node (lf 101717107859607) (lf 8265060165114212745244) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272277) (lf 131953072914478) (lf 15101272277) (lf 15101272277)) (node (lf 2072827) (lf 972862741193359374) (lf 2072827) (lf 2072827))) (node (node (lf 86441664369572064459407374) (lf 1144009973803499566) (lf 82470351798294) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 954863187164315678) (lf 8389107765) (lf 8389107765)) (node (lf 6510288977) (lf 8265006136212335362102) (lf 6510288977) (lf 6510288977)) (node (lf 3440927) (lf 1130504672680280102) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 16845176912) (lf 4630814725)) (node (lf 26941055131685) (lf 138551552344142) (lf 134148203872304) (lf 26941055131685)) (node (lf 14564237449) (lf 1008918477992099916) (lf 14564237449) (lf 14564237449)) (node (lf 68726792233005) (lf 139652204838990) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758734477) (lf 878307490923020316) (lf 7305586270103599759372) (lf 13758734477)) (node (lf 8929043885775664726162) (lf 1144006674798854172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 1144030865128407084) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662549) (lf 1107970729612066824) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145159) (lf 11275624526) (lf 747675608838094862) (lf 118209782145159)) (node (lf 35737953558581) (lf 1080981568782778396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 9372080992216517935150) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 882790749048438804) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1843393) (lf 1135006070465912884) (lf 7305658340891777351716) (lf 1843393)) (node (lf 1564735) (lf 1080976071358775326) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 963886880704348214) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1130537658029604902) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 130852286480488) (lf 1543626759)) (node (lf 130304812884133) (lf 131955757334595) (lf 891820483728162884) (lf 130304812884133)) (node (lf 100344827939109294114947140) (lf 1144031964371599446) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1135030265627770976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 1144000075715076124) (lf 882782497342357516) (lf 10671480967)) (node (lf 99517816152213) (lf 7895990175650529263644) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 7896017207143898185774) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260759) (lf 882790748511567884) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5973155849) (lf 878300894926897196) (lf 6789077440436839301140) (lf 5973155849)) (node (lf 499763) (lf 1008898686111711262) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 9371810779537410097204) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 1130494776001740822) (lf 3219847) (lf 3219847))) (node (node (lf 125906229469349) (lf 131953610481718) (lf 828752498369429540) (lf 125906229469349)) (node (lf 12819292319) (lf 9298122870339612098590) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 954875284074102848) (lf 7852597349) (lf 7852597349)) (node (lf 3277113) (lf 129752774836272) (lf 3277113) (lf 3277113)))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 6789032397843495747592) (lf 7305658333200028598407)) (node (lf 61026049810471) (lf 138554572824700) (lf 9076861052532334362712) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1080962878158569516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 10402881584) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 891789699013197836) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 954863187030097948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 954868685796278318) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310323383) (lf 666610818430959630) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10478164980977407000588) (lf 819750794189783086) (lf 7969822183543728963604) (lf 10478164980977407000588)) (node (lf 1564827) (lf 1080959578684112926) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1135023666410520628) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 747687708499165220) (lf 3162383) (lf 3162383))) (node (node (lf 96218610196615) (lf 963875879145463872) (lf 1107975676206120996) (lf 96218610196615)) (node (lf 614467) (lf 918829992770109486) (lf 614467) (lf 614467)) (node (lf 7986815079) (lf 1144030866470584384) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 1130533261190987832) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p40491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc8c0a242dd85ca0b741c753cda7aa4f349b8c1c526e11046208845d23f150463158642a81f172c2e68028a81b0ff418693ad27ca4f369e6880ca81711cc236855089ef13dc2a8540983420512a03c5e923f9501637485d8a80701749ea5401864e0cb41c753ff83424e3a9fec08302be05540ad802b275e47748c7916f030e0bac33548539112214c2dd53fb90862202400c1c904291d8e3b18800a7f3221c43d53718c1a4dc29fbc62f0cd14fd61908214a7e70fec0198412a7e318bc34553ef89fa15429f6c7910f394fae11b838ea6bf4d7c3fe53e980664ee29f3c1c50c1a0c340fd53e5838a183c0fd53e3897e104c8f153e187e20aa29efc1a122614f7613b81f8a7b705548c753d982be47729ebc18700924ce29eac3fd0c16137421753d3a7621ee29e8c187001a006425f8118a79f4b2c40353cd90861eda9e5c54108ed4f262ee8624a78f184438193c58b9e1a429e1d3bd0c494f0631293bf885a4ef69a28856a77709e40fc53b987f617a42094509831219aa283c5070a7e14229dbc4a50a094ed635385f50bb14ece1868786a7631fbc4308620a75f00c401690c8a75b182c272842ea6eb012400f809726ea0e3a19cc8430eed0cde19b837b06714cf60e1933c8f0f07143c353ab84de1a329d4c1c5060e07ec9ab8626a74f071413b81f901a64e963da878390fa1e0a9d1c011001a05029d0c00d02851e1e301806503f50bfe439878685f70bfc1b982faa59301f4964539f87320e4c1ca8c80a73b4e743a8874f18d54e76631874d18c9052629d853507c21d120a2c14900320512337c6f3263919ae07b81168b7f19bc2df866a8f7f21d43df539b8c0218929ccc22d05114e5e2fc81f0a72b0cbc1918222a72712dc2a8421787be0f8c10b539187ba0cc29c7c0f702854e363f78860a71717c495941d5838600dc12781d4a71303dc08e538782260be29c2c62f0cd94e0e0e493818c32085a9bfc4030ac2158c21147eb86de1fe43f5537d8626226c3ecc8850fb14dee25386b0a6f3045c2675377900e21de4448876a6eb0b7408b5373839608c4014535380ba4d4a9b8c30703f54dbe00d85d8a6db183c216c3fd08594dae1fe8069085d4da6159838ea6cf014408c5365839218542ec53638d1e1dc29b0c21d0c2a01bc10947a981061ea49afc8890ee54d7642d87cb90fa1f2a9adc62326b307e49abc68f10ad1f1e44387c6a6ab4d1440e535387fa10b49a8c083100a221c3b8534f845e0a5a9a6c5d90e461ab42a841d983864b0c0ec534b87f610429a4c3fd08514d1e3d39345910e20129a1c53d0a9e11e29a0c1c303a91aa639186a8a67f0fec2f084108d531aa42a8533d8592178c01d81d6a677178431246d78dae1cd299cc0f702311186225855508c11d1e2cb83e70e8d4cde2b4841508f14cd639085930e021d12999c74306420a7a369c16f0796049c0cd46c382de0f3c068819c88d31b4c36185d888c7118c2948468a66313ac997c7690f3d4cb67048e770e9a39d239bc56f0e6d4cae38f87350e6e1a9c2f785d88237046c0088120a653071c02285f705d2087c0f7475f80161d7c3ae53278c6a114a991c07b26454c9639086e90e8a14fc358478b910a1e2a991c40509fe185c21b532187ca1d2298fc5e303a94c761f087428cef1cf433b44b5896a130c2a8531b8bfa189a98cc6e70b5a1892962c00900024b1298bc2bb071d4c562b4847ca6271b44389531180a20472987c05109920472986c88710ad4c2e07b81468e931c843a453098806071c0298028a60f17c4238842290f308bc132486f910e21ba3b1c76310f13c9e7948f270aa14c169808858a607210c400530191121ea297fc0f9071d4bf607b87af809e0bcc08e47678ece1eba04fc177013d4b162f08625256a104a41ac87310691e6e962879a995f15fc2c48caea5f7007c0a552f987ae0fe2971d2e30f354bde24892f58ed61e82979c5f30cd14bc63908746a5df18bc34452ed8e42085c30a86190e914bae30c8214a5d3072410b52e781f60502972c0f702814b8e44b8844a5c304440858028a5bf08bc14e52dd8ad2133296dc405086d4b6620292d78c3610da96ac1c90c36085a969c56308f14b463ff877d90fa1df240bc897102d21ae43e886a914b21f445252cf876a4b3638f8736a59722243fe52c98c360852963c00900021794321841110d621f43ff4825912e209240dc791108d1dae3b5881a8f7b223c3de52c5912e222a416c82d09dd1da63b48828905b20b442687daa587200442187aca5830eac95152bf8ffa222441852bd8fa222143c952bb86b61c523a1c7210e854ae600480010bc2104495bc625256b1ff44448858a56718bc33352b18c221a22957c22f05314ab62e485cf0d114aae2de85bf0d114aa63b68890a54f18ec951435f86be0c4a952c1cb039a0e3a951c22f04d50a8606482a08fef0f043fb52a18fe61e464478790a53f076c1d88264a53b0b5c3f987cf911e1f3a94dc4070812154294cc2b3252f08bc1d8838e90a305b42af81808fef0abc189468f910e1ec2346c68d0b8e1a3a3b7c76f0fed1d6e3ad88510b751f0e43a87c28f83225c3e0529581ee00a2949c4a5099d2236447888ca5231fc4947c8970f354a3644e87a3909a1e8a44ac89711294a2e1b983328edb1db43cb528982da15641cb8180a50f05bc2bf83c50335) (ReplayFast.packedGroup 6 0x13842ff80f1219203bc01c913101264c34092861f0b73216442b8889110e1d7443d800b0b721b9a986c003042a01c48fd821d01e243240779131012600e48fb85e107f6072430d821304de034c9d78780a5334cec21d91e2a3f7477444091f502ae463a8fcc03d25ad2206001843d042920169e7842c8fbf1804a30930d273508568fb91e90c02201410a91f7239e1f7c8c791e9038a18041fe9374900b221c42b86268fbf47dc8f487df23ea08540ab8797281a47742ef91ff0e0e47f23efd1cf0006516410a81c523ee47a4300945727351e5e0e2860107fa4e6c42b88870f622014a1281fa8b5b0f7494c43478f2e0dbc42687e8842b4704a258347042a2034421885f11021f7c001821d23ee47a4a3291ff23ea1374300800300de07248fb93fd0c3e47ec2d68615288e1b9a3efc215101a210c42f91f723d218049fa4413843a01bc0e493610c2a0a3c149945a868f45bc8f491dd068e47d40ab91f9231d0d1e8e7916f28b24774001806f23ee47a430083fd2736216442b885d1112221c43987fd100a1f7c21784d728a60fc4a2f918f02560d1ca1382c128b2000c209811b28524f8a209c187219200e4209545f81ee517aa29d1f723d218041fe916f28b247749cd8857110e201421784d710ba21cc3ef8003008601bc8ff93ad231e03dc0a383010e1e0fc4260834705820472a25c003238201bc0e491f723d21804a33821d28ca47fc10a880d1086217c440946923ea1374a29944aa8d347dc9fad4590c3d0856001946523fe087403781c923ee47a430083fd085e4eb426b918f063e0854107861527ea47eaa33d1dd02ba47d48fb91e90c020ff4001843f0c4e478c42c85e1007a4ebaa32c06f043a4e02a31c7ef0f7151860e283fd0f6220140fd842f0602135c0a351f981ee5184406884310be47dc300933b273651249e4931b23c6176c8fe91f923f6100c264862f26221b049b25461800601bc8fb860107fa10bc9ea84d723fe517e1978146a8bb113c23e545b842a0c6618c838ea8b3000c8fb85e1284d4d660e2931b04f24d62a2bc857110e1ec40fc8277282d4d6e0e2827926b5515642f8622a6eb1ec440281fb03f210bc180827709ae4dd2a29c31f02a2463aa25c2150c2a47ec9fec73d0c3e16b437253f584de05140ca80e32262508c24688090f060362990c59326414f7e01e93dba6764ad496b53d9807a0ff43d993af91121ff42095371a7a64dc2975c1c9065e4baa9d3c0ef000506360c680c6a7270724190861904210486172818902414e060e493f4a6eb4f7c0a252d787f6178420952a1a5420fca354c3fd28ad12c6354855101fa12c2847c4c52725000e00191ce90770fec209477f838a07ea3bbc07903920cbc9c04003a11e47dc3bb92d709ae4ff48f493d90efe20ec9ba91c10c0605548c7807b09fe47fc9d7815b22de4f6c18092e5032a068489893a70006020a9edc603038a07ec3dc87ef10c2220c98c53afa3ee180ca255375a89e4f6a3bfd3d9211e1ddc96b84d727fa47a420291f71f1a3e2c11281c900fa05548c784ff063e47fc96a85ff04de056c8b780f725ca06540d181a12262015c3bf808300564ebc014818726ea0b94335477fa3ee1de43b887ef110e21843bf933b01a6478c048805100514f6684793d90eed4ff68fb83fd0c020174217880d100a210c443885f0ee251249fe91fca8a3061c08b52d7a3ee423c3bb945928aa4b5c41d8155231e513c8e0860328a21ee43f7886102b645bc07b933b0c4a478c2ef91fd05d64c3aa27c1c9289d51468fb8603080a5144a298436a5af516420292d704495156a2c8405211e47740a9918f00f6515403d91f7264647fc2ff92d92752470296bc07d25ad51663bb850d088d515e26f842ea8a7186c30991c123f64eee0e293ba8eef47d428e8777080a47d4847945300aa515602d92d72381514e21c91e323ee50fe2f0943f0c5151468fb807d00ee4704a2691309077016ca2881c9238120a62998829110a20eaa28c05b00b247048c7944f863e4b22a26c60327b9511603b92daa8871784a03c5fd0c451dde8fa908f23ee47a4a26870b23fa512442f88430eee510c02e83fd0e1247fc8fb870b23fa512442b8887100a4eb48c78601085e135c42f88430eee1ec407b9407287e478c028811d069a51140a391c100e64f74898544da11e47740ac91f5211e47a48ee8153231e01748fb860122de501c9eb93af0106512e3bc87ef10c2189aa03c05d23ee12fca0391e3287e4e6aa24c5df27354fd630c93f4a88f0c0410a5445a3ee17fc1fe805d085e4eb426b918f00f2051c07b9443a2de0174a20c02f010550fe019885f287b210c3bb8082a87701f496c53b1a56a4e6a9c6d3b10ef113ee9c6877889ef13ec27b44b389661542a1cc569099d21a64448868a86f17a435d5435910e1dfa438c87d10e1504612585e508ba5042a19c7c7054950c6074826f054950be0e293e503f20c041378141285b007c074542b8342050a3f0c8970fc20dba9f0c26f27c150a601c80f12191509e21f91e2a7bb07149ee5425825610ba9f1d40727c5508e303848d085950861da82f4a83f0c149f244d583924b22268c4d10a6e13529e6c06927995076216941b81ae1e0c404541987060a5aa0bc0ef22611f1e3e387b0a82b0dd414b53fb901a4fec3735407897e1304a0391e2a827)) (q (ReplayFast.packedGroup 6 0x18c06a91bf238610fc8e28601085a202441080f1238d4bae36884caa38f4bac24c51bf8f02000c06a91c5231f018c2448601085a202441091898b3e126a860c0f1218503563c0800310720352402c0f1219503563c0800300c6122406a91d1087e03c440240d58f02000c21280d52312137c7c6880b106a167c28840d59f1a201c0e2806309120ff403680f101aa430c0ca8093271e050c8b480f5231d1e060018781237e01c421d91c7238a03c48de92eb218212649b091e2a5a31794049803904964b2605492d12695229e07890c68f03000c964843b01e201c4a1193fd04ee01849e791e72196024c01c845901ae1e04965934b0b52229aa11d1d32396430c30191d3283f4b548f15417832a50362cd81c0a59347349fe91eca3cb115c99f47e9a3ca10f43f451e5a3d610ec8f251e186020b041ae51398c264b6a89bc2eb099544c63f6878e9e0f143c6234f038ac2133241cc06122611fa621f91e089b34b248fe42b1860210bc89b83fd1e063c1c9ea84d922764f1c383873b2272177c2cf87530e521cb439587e906de20e41588852a7fb4d648fe53f5830e046a8e3c48b25b6184c8e353e58c5e212a9f1c85f0c514f3e24592db0c26480a9aad355093120168e991cb100a430a9e1c10d01fd4ef62ef8624a3c700e48f153598d1e4d629dad2b5081946268c6848923114ebe2f0887ca75b0dc419d48a784ee229a9d4c601274f10b48e7d3bd0c5146268c48061231a473c8c553a58a7e169a9cbc5a926954dee01c860123c64f3c21753758ad213349b8c54708f1201601c91e30c0220129b6c4df09c247ca9b0c8210ffd4d6e3d28532a6b3215c314c6290b52189a99ac5df03f54cce245848923dd4c9e2cb81aaa63f163c2d3530d889e027a983cf871f1215423b0c7610f6d4bb622c934a81b34d2c2d4842c81ab018c7c688090f06035406c809304ee430a975d0c108b246f296ad2b526754b269ab933a8e8b02642368744a5332164965883aa5174a3c0cd51f5a3ea1d1a8ffc601085947f6030944ca3f7180c0fc51f78c0210b48fad355093547a694583f8a3c7116499f51dd8e2e1a9c38a51cf8c1e09dc444c8890e8d47062ef8628a31f00d43af516f815600a2898cf8d0c1e09dc44450c986021c0a68fc489090e44da453c0d7274a07e244bc283111f122c68f4889901e518c0fc48878c2a084a258d29b0961221630193a890ff0f84999487d8c064d6a43ac60326b121ce301862690cf180c9b8486583924bb2431c07928bd215602b944c909b016c9ee484b88064ed2421c069281921061fe93ac8ff301a4a0f41c383864c7a36bc71f0dad118624b8460830305b40c0419782de065a0cec16f03391cbe38c872e83a7070c0e941d78386075a0c1c16d030506160b6818482fb05b40be417f82da05fa206c3fb0819103e1fd840e8fef0cfc3fb419f82de067a0cdc16f033506660b7819883eb07140fa442f87fa10ba0fcc1c503f107de0e281f68e7f1c6c39f442b87fa10aa3eec7f90fb91e963fc87a48f331fe43cc47e9909a1fa23f7c84d10951e36426878c8ecb1fbc3b247798fde1de23b0c8430ec12036421880c902b21d440a47d1910a1f4241bc88f106d1f9e44787e68eb3223c3ac4813911e204a3f6c8970fd91f5644b87d4907f21cc453483d90e621fa1d3c87d074d208643e882089472224251477b91121dea005c887001518b6433862c90732194316483790c618b22ddc8550b7514ce4208532904720f429947ed906e14ca3f4c83f0a651f9e41c85328947208c25143a78fda0e9a1b7c7e906dd1f963f2836e8fc71f9c1b747598fc60dba005c75900151d863b0800a8ecb1d940054f8d8c1e01a4244842c9f17018ca11487b80d24f9210bc1c9042d1ff60e393968f7307249b047b18e464dea0eac5e703a91d1e034936c8e8b101c99347378e3e1cda361c5890d851d06201930681ff05d407f46b18e461ac211dc1cb04751ce639087408e6b1c843a242138392084a108c1c90421114e2038452832705c40c941f1838e07c20f7c1c703dd07ae0e381ea83db071c0f6420f8392083a211c403084518e639286388e671c7c39a47318e3e1cca284c71f0e610afe0e682be83d3071c0f441ab82e606aa263c71f0e71114603c92ea886f0f8499a44298e421d1a208c07d25a909b60318069224d08561c1837d0665000e00191e9042a018c8c7418b8c020ff49e18428824b129428040038006049403687b123ee4c8c8ff85ff0c36101421b84d70876478c2f0862510b2215c44488870ffa21ec0c5826d0dcd062e09287b10c361014001806d086e13f427c932323fe22048ee843d23ea05748b780f70392010c01491f70876478c2f083fb1f163e3434f86a123fa062c2a884510132176486485ef00721042178c2f10a11062e0c584c726711ec68fb80030876478c8e08603038a4cec42c88571112221c3fe87b10f72000401c81f92192473c13b80eb2261463e9d3913091030874a27486181b600a23dcd2d723ed07ee30181c527a607ea136c301011e1352134c26906ea09b23aec6f90e250496001918f024a017ca0b412580061d7410a843b02491d768c791c123ee019410a91cf0c0607149d3913104ee07e43dc87ef10c2000c94c91f6824b47dc8f185e107f608540e4800323f608749648301110247d48c7946523fe) (q (ReplayFast.packedGroup 6 0x426c8ae8057087251a29d3d15d274e49fca37942324d551be30088a72136457402b946d806651ae041833910be4cea9d3c8a72136457402b93a6a8d34e9c93f5423914e426c02b944f240e1804a34845524fa1224a115469914e426ca2f84bf24fa461c244802f26a54e9e9f193a6a8cf13f496d53a7914e426c041803102be4e9c90354618bc644baa2fc5f900a6108aa2dc1532371516611e85db03d9515e04193e386724f8aa29c7cb0549513e3008031289b178c98c541b84760e3a31bc63704754f3e2f185fd225744ac89753bb805a4ec602b80828b574ec42d552838432513a2d5d3bb237216ac8869283250217f4453909b279e015402d805700ba48948ae927324fa507c935843924fe0684453909b02b6057c8c3925d063e4b929e7c8a7213616ac88693c1805a020a9ddc8a7213616ac886802d00b2020c9d8c33910be4a0c98d9280a75300b42fe9319a71a020a900c455269516ae98c88a7213603b48ae8057010603b48ae9283250217f43b8833910de217c92286230b5648049e751c7914e426c0a691c6a74f086492e4283850647ea98cc02b114e426c0189207006649ac0179187263249cc21c927f02aa057c8dc925d26db061c07b936385ce045a9aec4c905e6108c05f81f0a6334a0c94085fd114e426c212805d263210b49a98809005600c4019802f1042481c93591870bf249f499984990bbe115422392850982108a999c5fd090e4f0298cc48724f94bb62f5912ea59318249dd5205a37205348c3520385ce07ba8f8c2cb23e14806245927ca3ef229c041909aa3e717b49a551f18bd6075a8f7c5ed25d94646303802d232147b62268638a3d70acc19a51e79076476e40187790105471e0d091b8a37f020c9b181f8a323121c9a9518f914e426c0a9814d24ba0b9c8c3518d8c36084a453c0f124fa4434453843d087e49cc93586a92501462695b934aa25f00dc1229340a24f0acc1ee8334914f41dc8399127240e01148978071011e229c91284d52312186c10985ad03da17dc389912f011e46244539225069a13528c4c8a7244a4914940912f011e01c48939207008a07a40f7823d0b7a084c8b6c26f22770a9468fd35d0c51229e897843b2502347c45351358a6a1412899c6d10f6144be939928124fa1804077915d00c612249d3512ba6025092893c0ef24fa4574893927f225610ec93984892502178c287818aa25744ac031843b24e544ae21d9273250212248fb5127a4d600fc2f6924501de03c48ae927d221a091422c80932591446e01f85ed10760b24888c8030ece075a865c2452195347e21d926b2502347c93e50cb8bda4d04961883aa18f200410981ef0b5a07b27c4c5f903dd3c261be826a9e0f17e40f64d1f8c0603aca0f910c914f49ac8ae84d92489222601f883a89b3180c26c44818fae0c4a23dc47b0a721202430c60f00d209e42438888907b196c34b46a98bc24ec48f144bb852a12ce30a92e8882703dc430938e85ff0a5444342e587be0cd2158c703095e1abc07f426d897612ca0c4c0670d5104c635e85d881ab09b406a8003237e44bc158911b00ce023c41e913309be229ca32913b10822024405882105fe20d40988d1f231104c67848f0500de1854209880106020544888804305ca0fdc0c481170a2203d42cd8131032a0702453c26d0562446c41e913302ae44aa41ec26d087e44b489a800301e24284402d42723c50bc642c8628856309b406a808f08a244ec8df912f00060ac489984dd00de110402382f11a3e1a6c72142f1a26611447848f050c2a084c4008293051e0c9418f838f2256057438982f122210ac6228913b0c160ac2207d2cb081d10ae06b9435103a1262136c00304da10ac21f878323ce018c24480d910091fa61ea83f881b300e422c80d88f0b1efc3f140d98932207c40e92cb268a03623c1c06309124ea2215c26d00c6000c24480d500de1e1490091d3011e03c486580930f72480c30a8213100209bc06b8783101210ac9ea84df240a0cbc8c847b980c63e2c13d941a8f0b09b43c2918f00051e1603180030912471a136c785087a143413687e9000618a442c92cb23c6229a3c2c0d500de000c783821d28ca022c8df8f871f1247b48f5844123e617fc3c293330c2a104c4008301063e46349b6815122da048426491f10bbe1a8430f86e7107a21723c2c0d501e2431c04991cd00061e148f7827b224e46223c2d46523e617fc10e806f0c2a1ee4400826f06020c7c8c6805f26da035c3c29435107a215c98c4f0781aa01bc0018f072666185496d91ed23b64734314885b0f96023c9f08212a8970aec3d84f07800646fc8f691eb0c52216c410849b011e3c1aa23c2370bb150a62f78716a84f4ad43145333a5b24ccaa12c8590c3d508e9aa842ca79f09ec33c51f58992108a8e3d3a92401471630085e12781470e2e38664a37f035403792d8a24f17f440e882110de216c33c85ab0c3d1e0631b8485812e08ea136d1ed087a480206ac0d5224e000c8df912f0c1e09b489982b1887e44d43c0912c84db03548938003237e44bc1369129226a470c24184871a3e12142cf860f038a189c42c885710b61a3c9a288a50efe07e49ea830104de09c413a913b05624f1c895873b07e21d5a8e1c59f23e946fe21d9135225a180c3c0d33b10b24b2c8f180f12141035600187810912) (ReplayFast.packedGroup 6 0x51e60ed8220a8ef0acc17c54758a8211f2a39c22f01d151c62a3847ca87f0ee42b28732a87b112c22f542f8fb21e7aa16c565261d4ffe0708296a7b31624068819ea6db09949aec5f303dd4d562258492a66b040417c530f8cb24b3294ac65b017e09aa942d2f509254a060838180a4ff0f5c14e5273858e095a935c0e3053947de8fb8160a4bb20543ca522588a61542903c40b08bd47de3c88788a373013c0f4518f83fa0a5a8c3c0d1180d44362f6912ea13701140f6507380e64a52453c0f726111eee30781f88c4f1ea489745ab89ae41d2090c8a7213616ac903812100b2016c02e91b9244a49cc941907324b9048694088a7213604848c3802f27c647da090c8a72136189c9398121221a00b4a2b9280824316ac903804f024201dc20281c7114e426c04a802901ee46e43dd926b087250fa3ddc5ab240e013c0e38405024201dc04a802901ee46e4453909b0066463c19c885f0f7549f607c82be8f7718a49404627a502229c84d86010c4e00ac019802f005a49ac8c3910d24fa4a0430088a72136189c015803324d600bc8c3802d221a49fc21788570d1e1eea93fd2810c02203442f927d8b56481c2fc9281277a4d7494246378c6e0e3a922c07509751ebe26087aea0eb0684039942d0295189e8fb833910be4a043008626823f0edc08f47bb89ae16ac90387bb0242229c84d924524fa46e483a821924ba05649ff9186a0eb0484912887b060205149859074a4fb1eec453909b02a604ac92e887b04324892922c12100ea01cc91291b9025621ea8e3c5e300621dcc3b893010d1e070c0eb91fb073608b43f15075a38e461a838c0310f5251822d5c8a7213616ac939805d20e916ae09085ab20e1463e453909b00b2020a2d5d2810b56048403b88a7213600c40e787bb248a518411482250f5a12ec19c831f010601648dc5073824201dc2d5861325b6229c84d815f02a649fc27991b88fc7180c02d91fb0fc61dfa3ddc7bb24891f8e15783c905121f0c3f147bb914e426c2d581210502489402d87bb240e00c40418773260241cc88694612501457630185e30c45432e1f385970e6941d6a279280a0e703b4090507181da44323efc58f0e691eee83a85ab0f7649cc30992db0a3a1f7c8c39469250a229c84d85ab02420a0491292810bbe180c027927f0c4a216496593e924d617e40f782e702be49723efd0750f7649cc2d5861325b6229c84d815b24fe13cc83947bba50241d4453909b0b560484140922500b61f7c92e87bb02b2461ca3481a125ca4a1418093348fbf16ac0908281244a183c83a88a72136016c3ef918f05ce46e48c391c7285e229c84d802f0b560484140922500b648123efc121114e426c83891b90fbe461c8e3815b24fe432c3859284a19746e42d581210502489430788a72136016c2ef90cb03de014c9d1926b06024f643bf50cb8c1e17e49ef926a8fbf41d4453909b0b560484140922500b6013c07b81ef0bb61f7a838c8a7213616ac0908281244a016c0a69187009e41c283ac8a7213616ac0908281244a016c006807700e649cc8dc9281231e41c60f785db0f2d0bfe3b58822850301d417f4121914e426c8ae8057050249ac01980830ee64b2c09085a910750486453909b22ba015c140926b0066020c3b8868f024250f49124f8d8c064cea3ddd0cb24b90a060909225114e426c8ae805720e241d4a3892811f1a481c01880830bc600c430180570ee61dc4980868f0386075c42a91fb0efe0abc1cd827d05021f843dd82549f1b0484912930f26da49fc25f915d28be10e422a927324fa3e342449354a6db51cca38910d261e0144453909b22ba015c041815502be00c48dc925d26da481aa39c121244a229c84d915d0ee21a3c9408855248951c60909225114e426c8ae92810c064eec3b8868f109a4912a37c48926a5516e017883aa87b4f74922530fa30e4a049879244a74f13cc96d530f82424894453909b005e457402b91fd240b50f43db412182424a028f8c05723cd432e453945b21351aae35582bea0ef17e402990c682434e9c453909b0b561854090918720ee22240ac925ca0ef229c84d8121240941ce0a691b8911301e418f880082434e9c453909b22ba16ac30a805720ee41cc090807901ee084c4008293051e0c7c192838f24ba432c90380310bc6020c3b992cb260222248f881d724d64a14160930ea197013c17681e9076e19aa090d3a7114e426c8ae805723720484865946f005600c401992071f1249aaa37c8a72136457402b92452372048486580830ee64c04a38920728de51840e1910d047a51cc93581870236045c00f8415018d51ce453909b22ba015c041877328e2481c9658121250a177c4445471914e426c8ae805701061dcc96593a72372048486592850bbe013c0f785f9107649aa865d2850bbe0b04a398773260251c40eb90caa8e3229ca38909aa8e7229c84d808328e300c4865d18f240d04868dc88a721360484175815324b904868ae9245274e51a4903946f0242432aa37c8a72136012488694610f5a0ce49dd50cb914e426c018811d022e13240c3926b21964432a34c04f0bee0bcc0f74121a3724e9c453909b0b56185483b90730022006407c821310020a4c1478335071e0484260943f82aa49fa9d3c8a72136457402b93a7287e49aaa11c82709cd4e9e9d39273114e)))) (q (q (ReplayFast.packedGroup 6 0x3e1233cc54f0a7a3bd475b824b008e11fc43890168c870e241bf80cb053209bc475802b0cf253c432185e719434d044b3d4530f5519e61c4837f01960a64475804f04de00ac33c896698db0c7c9d1496782ee05d498480830ee61dd496587cb054a092c435cedf1d8e1794a2d467980b201740bb8175261205cc33c886b028605044b3831f1e8605647f7496780b221ac941896709e605640af8f4a90d718ac766886b1ec9259e3158edb1fd621ae125845d258d19e602c805d1eaa40cc7bc815925064002321d4f11da23e5415287c910d250447c280511e5e05d40b98159029a3e0c7ad8609863e0502065c8eb06ee0e24135867929e2032c4b386431d2621ac3048f7e90d719e44b386431d260ddc1c4826b11d6032ca78802b10d631b4974802b1d2608a47c8831f1eb6016404185fd0bba4e32636c5fb0c363e1c7c8805d0bba4c62435c17702e62fbc13d80e91e09190e6368377071209ac4758679019618aca7885e703aa1eac435864308b61f2c5b5817702e603a478d4c6d86ee0e2413588eb0cf2032ca788ed10bce00ac9a0930110b2501c776496786ee0e2413588eb0cf2032ca7889671da2179c023862b005631b49a049678a7a153c475804708fe0ddc1c4826b0cf2032c31594f112ce179c0ea8c6d8f5621aca7c864296d709ec1524967808e3e14438c45d01122fca065d4f11f2a3bd4015854f0a7a07543d5877d08fa411422d854f0a8a14f42a5817702e631b45b580a9019603a479347c788ba4d2a33cc8eb06ee0e24135854f02ea05c429e81772612013c23f8679202e3bd47aa845d04962b1c5f981dd020e31da33cc53d0a9e05dc0ba930908fe23ac0228377071209ac31587c710e23a0c33c8ed3042617eca778eec90e305dc0b9824b10e211746368ca101d2259a650cc6d0a8a0dfc10986190e9232ac3398ca090e3092c75088711f42084c30d9005201e01742ee93a890e309e45f747c7809e01140bb8175261200ac438824b2a163a8479f950d1f42182613c860900b60a943e381f8aa1b05dc0ba9309043205647f5550b88ba1794436d41110da53ee981934a90e33bb42fe94ee8cf305dc0b982790c12016c0fc87b510e219e40748ec309163b9aa78d4fb29e23bc2a7dc24504963e4a4b3c96704f609dc7dc49678a9e151429e854b1e1609e4793496582ee05cc07448eb86ee0e24135854f02ea14f40bb817312ca3f7c76b94fb1f02093ca85847f080600a40e488eb1f36249ca8181d51f9e1e9c30780690d1e07e413780e912ce0344787550b9f02093c4b1845b1fa553ee76b8fdf06ee0e24135817502ee071c98494e500523f2c202845d0bca00e47e7934b011e200c74c877929f553f67d082771e2553960ba817729c92596a7e8377071209ac0ba817712ca091c1258ed1038e4c2401484050b8607b4a84c08f0885541e019950582ee05cc074826f237d53960f681c70b8600a24b2c377071209aca7e94e50a7a153c23f94f912c705d40bb896312ca00a2a7cd4f908b6115c76f54f99dce117480454e586ee0e2413594f902ea05dc20194e5005153f61bb838904d653e40ba81771de253f401481c71f260914a72c9270ba617342eb817502ee023ca72550388760892a80c08f044953f61bb838904d653e4778905b1f6a10148178403202600e42f094fd260620eaa7ec60f28a953e60ba8177039200a420184050b8653e47789013205e00e4a7e8f9303da086c759905b29ff0174a35c60128d553f620190130072091482d8405205e070c49487ad011e0ce475994fb80ba020aa7cc53d0a9e100c23f94f90a7a153c201847f048e2594a7d8edf08ae3b9aa7dc40329f553e62e18405080653e4125896529f7117422d9008a9f33b7c7718ed10bca07b410d8e831dda53de01994f58c024a6431154f380d221f24aec17502ee25744ad8028a9e3091c76854ef82ee05d49848edf009e4f7c76354ed8252066236bc56b076a1b5aa75c61b00fa41daa74c1ff04024b6aa73c0a50305539611281c7005207842ec54e38c8e194c2ec525d892e1554052818324ba5212a70c5f10bde132aa6fc5950df204f428254dd877615cca5f92cd0d7a5322a6dc7d90fe9536639286350aa1535e0e581c9052d53562ac9280a9a704d409d8028a9a315f438d816d0ab21f9aa67c2f32979533611a829ca997100c2038476a90b1554a4254c98ca219142ec46c58d8a1b542ec54c78af215f4703482b8ed620aaa62c4310881530e2be857f176d53062b686c9297f0eec399548b8ae6522aa5cc395054652e29ffc37506e207fc9ff54bd8bee07c2a5dc3e5053f1bc42c9873485370a7c1be829aa97308b412a54b78cae11daa5ac1fd066d52ce34194aaa96307f4a57c215053152b62c794ab87ca4bc2a54c8150f41084630c8210a94f12b407f54a5875e4b32a51c5370a0952662c583d30dc65262a50c075041d527e2f981eca93b08fc169549b863e01e4972527d8d5e49f2a4cc12f0e7e4a340cf47c58d960bda144c7c50511525e3798734a92b1d643eb830e8f8b1e8c3e25493a91a4aa40c2549183fa0a62a47c5f70be6131aa46c63f0ab61cbaa45c3bb259952261b4823f05a9521e341866ea90b112c23254838d961ccaa40c5ef27ed51fe1049390a8fb1bec37f947b8caa19242ec542d877250b205bc4250a0102b605b80ad0051) (q (ReplayFast.packedGroup 6 0x1eae122946120e21eac02b80590f960a9413781eb12ca3c027aaceeb1df63cd4768803127c63c3e04180591e1d3cd677d840502ea05dc0e38029009e3b1c0a68f0f83d63b3277dc17502ee3b8c77d860100ba4c24a368ede9df73b447718ead80ba513a3dcc093091a1ee2304ce830c123a841268ead1d5217848f192cb10b2187c2fd85ff0c023afc7528ed789e24b6a304ce83011a05d40bb8ed6849b02340ba8177049a18247418ea11daf4c245f98e928c1302343048edf0c5200b442c885f26020ce4a3080831f0a057c0aa805d00b63fac7b2900525063e82304c08d02ea05c40bb93090c123b442f180310c52216498081d7058205540ad8ecd1d8e39fe028866a8c1318245f9d2d128c118260bb817526124f8c016817502e6020c0af815500b63e0c7ad86091efd2b1e77d8f9920e24f3c02d805720f63f043e48f2a849b09340464ab1956218543088fc0956341ec30c8fb891d70174217424d849a509c178c03325ad09361268e831d3a0bc42fd85ff0c063afc74a832127024ba410c826f1d261f8e122913a85e300e49ed424d8bc2093431288592596057c74180391075093617886030c0205d40bb92cb260247e40af8e831d4a3a54745910d03923a4c0278405005106263179364811b02341268fc50312057c74c47978c024cea0c4cfdb011a093476b838906ee1f8c0e381c904ca3e047cd8223006e178c30187970c4a249c42c8857014a4b2c0c4934b1f9e10ec7e547e3811a09347e287e30a1a05d40bb802910e3100c20284408fc7011c02280431f963e0488d8f348f2f05c4456424d811a3f6c0ba81730f2e050c0a08301063e0c8c7cd8fe70fc623ac0fd886b00b6216474c92cb04991f8e2a5850d0a8a1404202817502ee00a40e38f810bc607ec02d80611d3203bc7874797811a05d40bb8f610fc621c42018797005207247cd48718a1a21c40ba81710a7a152c08c9137022d1e5e7b080651fb602340ba817726123e042f181551d3210ec3cb8fce8fc702347b087e3008621c60a88f348fc73d840aa8e98849b011c0218fcb23f23cd20f5c17502e613cc0a1408d9fb607ac475802b1dae153c0b8853d049a011c02280431f963e0479a8fd308f2478c22c88030ece075c083808d156109367ed81eb11d600ac7eb8ed71d32093404187e310e23f12475c5e10bc63f2c0298f8090e321c43848fe690e30ce442f886b8bfe18923f1c77326024b2c3f18fcb23c63f4a3f1c05300a23e0499e8f34849b05d40b9805d00b601647e78f9b1ec210e4279814b065e3f2c7e98fe708b217fc95c41eb9fae3f6c73f8ed702ea05ac0bb8fd303d600a40e381c91f023e6c01b85e30c0621ac311885910ae217c980868f06724d040eb824d048610fc21c8e991f9e46449dd87e290d73f4c76b941f1f9507ae7e98fdb1dae100c2028fcb1f9e110c8f187ff10421164077849909123c3a0eac6c90e6506260e48f9b00d2183c0ba81730d1e4d140c4842f1ec2135c0a5830110f5032e0ba8177281d02a62e3866c800f23ac0658fdf1dae07ac7e580531f02093c0238e99005607543d587ad0efa0ce47e9845b0152001c04141eb81963b5c7ef88eb06ee0e24135854f0a7a102c2f2845d08fe21ac1278f81008a013c74c8f3503d6056c7eb41eb809e3cd4205802b02e214f42a5887126961fec3478ac703d617dc2698d61020e2c6a563c04f1e6a011474c817502e605340ac8f611f8a4e8c0a18219060213cc7cd887b1f9d21c60278f35008a3a640ba817102e605340ac8f611f8a4e8c0a183490a320702435c53d0a9e102c23f80cb1dae3f7c22e88eb06ee0e24135886b009e21c463b81dd17e521c65638f3490d7032c76b8fdf11d600ac7c0845d0bca07542f3d4fb0f59076656381d92695032e47580cb0bce022c75945e7819623ac2f390131de200ac82d886b1eaa21c48354f5592ca0a547bc8fb490e317f4a0f904090d7032c47585e720263bc482d8f2527761dcc96591e32081179e0158053008e0144a788f931d663d440ad9051029a3dd482d81c30f4e1a3c0ba817302b24e8c0a18ffd060213cc18f902f10f63ed2065c8eb0116032a153c0930151032e47580cb10d60a9c756824b06ee0e24135854f0a8a14f423e8ea908b6169c2cf8ca4854f0ddc1c4826b11d6032c435802b0a9e14f4045847d1d5203cc15388711d42179c21c8eaf1d4a1804311930503a90a9e125845b02e605c40bb85e526961ffc3e580e904de0a9c65183eb0a3e0702435c02b1d06011c0228edf29e23b4477681c30f5a4c0c8f28ee68197032c475802b1eaa21ac7718eed0bba4b1c8ed92d1a6020bc2963c613005605d40bb9309009e3b1c76f85dd1dce479496588590c46056c2ff92db1dd613c477d486b9eaa23ac015805d01061dcc965930110d63b442f391da90d705d40bb9309009e21aa8edd4f126823b427aac24b010223ac7aa845b29f240f4029800328c21eac3e59001854a09bc4b280f29eab153c29e847d06ee0e241358f549ef3016c30195049eab092c7a5c69d194d3bd69848442958f05c40838ac69943476c9a547c982ee05cc14a80e88cf31174968464381de0a72065c389019609bc475837704d6190c01586790f923a0c02380451dbe53c476885e519411f2612582a50f9221a4980941103aa21c64388053008e3a4a438cea1008a) (ReplayFast.packedGroup 6 0x5d40bb81d9011a0114014840502ea05cc4748441128614540a1894502523db2046c0cb011a0764126838906ee0994313808b0551076612680d903922fbc06590090bc23b9c046817502ee086c001912f260221640448029080a1e5c81140cb849a03640e48bef011a05d40bb86430196086c0ec8405142907660ec900f1f22116401c82450bda179c9a041d98a9e151429e854b03b2478ca0f88030c021d9ca30930683b340147c286010975032e49481d901b2032c30a821304de190c338824d03922fbc0f9893b200a3cd4300806301261224a0e493b82ee05d406c81c912c600a4321854f0a7a09345f7847908b224ea4b1c08b049924a606c824d039205d40bb84051311076606c854f0a7a09340e48bef08f2032c140808d0c860e240ba837702ee403c22c8039125210140148045008609947c88f4d048a17b40ec49299e4205d40bb90290912285c4c4464381b2032c3218281049a0724761817502ee022c01484051dc622c624489408c87093406c81c917de3b7c10d8eed1da2022401f85e102ea05dc014840529ea3b8a065c54f049a036429e81c917de11e406583770712086c1328007011222c2065c24d01b20e241bf8929008a032c3214929849a03642a7853d03922fbc23c800707120ddc132808b116305d40bb80290b86174434d86688c87190c10946279dce0914001421f8df20cd206cc92906ee0e244c38265043e0934046896301b2189c12288b128c21eb4981898523c653f24c2c047011e0aa2458cf2104ee3ec2313cf7f04ee3c1206cc08d12c60dfc1c4829701b20ddc4c38265049a05c4313895b116209140528f87130a10ec9a14627849a189c5f7c17502ee100c02380288c4f087c06c824d0a9e05d429e817708f2189c4c4c08b0051258e1bf8389052e0364126808d1dc63b4c7618277080a05d40bb808b1df600a206cc21f049a02341c4817506fe05dc06c8929052e258c7698ec3091209dc6008989142b0224014496386fe0e2449482970a9e03641bb898704ca087c126808d0a7a3d5423c8bef08b2022c0ba81770052258c78f8a149eab05d40bb80470052023c493893f1e3f09142448f049df7023c4954bef9f0a3c4c7d08245091209dc637498b87120dfc77d40d992520e242a7853d080611e410f808d06fe03624c3c21f049a02342a7838902ea0dfc29e8177038e4c2402284790052189c49480d9852e2fbc4c3898b1e163e84244806301b1262e30782771e26507c7904987930e262c22c84891e252fbe7698ec312bb122413b898a925303bc1264627880a09340468ee3200a116407784051f4a0e241bf82971e2e09dc4c3421f849a05d40bb821f2046101431381c7008a00a2313cfa91dce0934046838906ee0dfc1328003048a03bc14b8f1b04ee2fbc044895c843f3ea412686271dce093410f808c855305d40bb8927125200a210fc60f00d205dc0b980e91e3609dc9ee87b50f960a94154823d048a0fc40018ff3008a087ca72462787120dfc0778296849b02341268f1f0c4d3cd680b8f1305023e8277ac4870931189e0ba81771dda189c1228ef48c4f3bb4757903d205205d40bb86271deb3bd47c846279e6a0174016817702e64644041862720be1dcc2d4877b054e3c84a8280e9052a3ec279ac05d005a05d40bb817308b2403c9848f91048a020c31387750b521f2c9a9848928623c8278fc24d1e3e3abc7aa817702ea10140e4802900a23d3421c8f349eab02341268f1f1dda3abc81e900f02ee05d420281c9005200ac7aa8f91009e3d3422492d909e605347b84f798d7a1ac27b0c7cb07e20aaa7adc6bd0e653d5688692c323dd3c7e126808d02ea05dc7768eaf207a3ec4016805b1e3e403c9848f9101e6189c2d495049e3f016c016845901061dcc3b892cb0d1e4d2c2d4884d03f23c7c7904f47a40a4b2279ac15b20993c3e0ba8171009e4d8a77dc29912c93bae02b920510993b5e1a682f89d5b00c40168ed0958f013ca6747ab8d1e2134790460980ba4d44a0144bb8bc644aa126c08d0c12093425d8eeb1df63cd476885e300623c3c19c885f0c4617ec2ff8ed7158d12ee25d8f990a9e14f40bb817509764c2423c80070be6182475687ab0c5e19a411e84491ec21dd43e5900101193c7e13789648f5705dc0ba84bb2612112430484bb02ee05d40e384050052013c98481cf1e8e3cfc80b8f5b263512ee0468609049a3d5425d8f790f563c7a7bcc08d0c123d5425d824d1f1e000c7e28f950bfa507c7bc4fc5811a000c1268f8f0c123d5425d8f610ee64b2c8f18f7988723e127aac02d02ee05cc300805d26a641c400191911f893ab60468609049a05dc0b98f55005a3de47cc84bb0c02017475693530006121c7e2c4891f2a3c14a8280e9052a3dfa25dc54f0a8a14f42a5930720e24f3c02d805700b240cc7d28f171ed20a0425d831f04513e6e8028ead1f093e660ba81771de93de6304808d049a3d540ba81771ef23c7c7c7930908913c7e83893cf00b6015c82a8fad0f923c7a7bcc24d0c123d547bc869a9f07173c3364f5b90b24b2c0a681eb1eb53d1e2028f8310b24b2c7a391e3029a07ac7b64f83a8864cec2fd85ff1dae41ea7bcd3e31ec13d1e0ba8177038e4c24014804f1e8e478c79f4f5b82ea05dc7ad8f6d2612478c7b24f61805a4eec041805b00b207ac7ae87c91e01))) (q (ReplayFast.packedGroup 6 0x153c2a5833910be2154458805b0c8522c619c885f0ee64b2c20280071f4222c4317861327724cec7de85ff0bde3f0435385d890ab3e147c68f7e8f5b180c31141c38a9e152c20280cb000e05d40bb87670386115423a87ad12c6020c3b9877125961a3c50b933f1f0a3e840e38855005201dc4c2496382ea05dc02a805b0052071c7bf47ad8196153c0e1854b080a1d9c4b2800708ea11543b983392596217c99f915d1f41070e2a584050ece153c065817102ee031c11e896303861eb419c89658106016c02b80ed1e15258e003817702e2031c13084050ece3e047bf805b0c06020c3b883390d1e217c42a91fb2676258a2a7c54b080a032c040800702e205dc0158033006200bc4b287670a9e11d4063823d04c23dfc9fe913b12c7261413785e68a9f3e1479f85f30f5209840f882e7044d152e0658081000e152c000802b006600c401789630c02153c4c384751f363cfc13094cf203603b478993bd09124efa4c3c17102ee031c1308f851e5e17c421184bf088d153e4c480068a97152c5f7800702e205dc811805d01061dcc96593010a9e031c11e81c329fe26222a7c455267e261a2a5cbef0a961dcc041805d00ae03b478b454b800e153c0b885450a7a152c0bb92cb2602342c600933f08aa031c11e8261038653fc9834d0b8102001c2a781710a8a14f42a581770be211d421180c7088e12f411e826103864c1c7cb805d18df18042ef93189803001c7cd9005039e18049a980ed091226125f7c04b009201340b98bef0ee6020c02e805b00b23d0c7d28f6902b231b47f74bef9f364b2ca7f91f91e85285e22a8475267e3f2a4b2c17102ee259250ac1c3268e10b24c4c98702e205dc06382610005261e23a900892c7153c0b885450a7a152c0bb930712c640124c2c17102ee3c4c4b18f0492cb00ac01980311f963e044b1c47504c2031a4aec05b001a00aca8247f988ea110a096c5f10885032e046812d00e600343fc802d1d9a054c0658eda8ff3023402a87f9025a01d4039895d12c63ec47b880830c1e1dc4347934510f604ac2174963811a0154a2b495da0523b8c4a1c02d28ad24ee11e82a492534f9483147f9811a02043fc48b19f623ee4a218fa08ff301dc07947eb869a05123d4c04b0f511ede380833a8ec71d8ca1b47a98be609840f6472d810e07d224cc11905f907d6078808c80ff18443454007a08201fc00380f11de101fe75980071de21cb4026807f1f263f7c0fa8f2500ae00c420180830ee21a3c24c902f0ece3ed48fe905a8ecf05d40bb81c900fa00a224cc07f1f2600c40fa8f2500ae020c3ba882102ee001c778872d009a05c41c4837704ce031c22a848909311cb603f8f93202617b401f853d0a9e11dc0fa8f25000e3bc40b881770e5a3acc02b80830c4e1dcc11e92cb018e0124a2d8f508e5b0e241bb817102ee010413380c68c4f17b401f821b8f524d0203fc0071de205d40bb81c70096086c7da807f261200a48098405205e01a4307862701d6541c7594627800e3bc40bb804b02ea01fc7ef81c700521014817821b1f6a0e241bf8f25052e257203fc07f1eea1cb47ef407f8c4e086c09181f500fe3c92396c627205e086c7da807310723c9203fc0c9010e01fa313c21b1f6a01dc792862720263f7c26c905a8c4f01ec03b80711d6601547928f7504363ed40038ef10096416c0a98ffd1fbe09dc42a87b50f6e1f2c19c82a5010608f401787fd05ce3d4210dc21b00ea01bc03e8f25205e416c3008eb30912001c77893530886111c01793d11ea1086e0038ef10096071c0ba8177261200a420281f50c4e086c221462782ee05d40e380071de2012c0148405205e22c479241f5800e03b47784007814207d4792872d20b6189c759802d00b6020c3b992cb000e07d4792854f0a7a028423e817502ee478c809930928be01dc3a3c523088d001e3138eb3005a07d4740816b1f26416c2f180071f6a016c9d4808320e2471a003c1f51e4a028403a80068e5b3ed403a808c8c4f07d479280a10c4d07d605081f51d661cb4244902f00e2001a396c72d1f6a03242a7853d014211f41c4837702e20dfc1358fdf052e09dc56d8d0b014a31ba396c1f51d660284037800683eb0324050812d810203ca069c1c5286a1a3c0fc81f501a616cc096800a8c87180ca26462d8b160672313c06b000d179e03b896489070dfc97843ef84ea122c2449032874f01f48c643858a4a169a167c7f307e50aa69c0850484eb153c2a2853d0a963c6c79384871e2d0926385873283b309e4a1992c882f702340ec8e8700ee3a9403a8e950c1e07141fe80731d1e39f47418e99003600740b58eaf055209d413c82711d6e3aa4421941f1d7e3a8430883850c7618bc2f8884b0bb23aec34f85df0c46216442b885b2602214c347934528c21fe443d87471d263a7418484831e1e18b474587eb049205ec16783ef0e5a0e9a1c2cea91d323a0c2a7838906ee14f41358eb308fa092c22d8f4a85533a1c03a8e951d323abc03b8ea50c1e01cc02a801b03f21ecc3da868f25961f2c42b824d1d6603841548ea90c1e188c43091e30bbe3adc7508ebb0c5e184442542a99d1e3a54752854506fe0e142a58ebf0676142c272830d19e1093612582a483b3032407940d98de21402065c17502e200bc75693631d8d0236065903d049a03640e48bef0196) (q (ReplayFast.packedGroup 6 0x1b4a78dc5691e353e5e20a847a9f2b0ecc9c34f9387860f145be48658eee219403a88029f231fc494786c31c913e3e922886500f206aa20bc4171e413e361c1837507123d2a7c3c38306ea0bda7c2c0e500513e066e4812917413dfe15b86b08ec71d8c01e4a7385ee0be402781ec94df29cc53785d89eeb0adc36093249ee3156c2af8b1e9edb1bc49904f69856a00a27b2c6cf0e1d3d761d89297254a0adc2ec42898d860f3c1444309850a0c240cb4f558ae2064a37fc6830d351bee37f86fa9ea33c84006804725b6111a79fc2991e7e0a727a6c44d089e08ea7a5d2a5288e0e3a7a1c3c507822e8279ac3c31e693cfe03a88009e6b0f046794f31856e0e3a797c1e304d13cae94883f29e4f01342114f25803e051a790c449088201c496d4f1f80de083a78dc41508ed3c5e2cb83e70e913c4e09181609e1f044c0c94f0b876215c4062819305ce09a2783c6870bb11bee37d85d89db7148c76d4f05876e03141354f018fe20fca77dc6830d293bc61ef838e9ddb04bc2c2819a9dcf0ec408980c503253b8e0ef82289dbf3a4c0f6804508913b6e20a84d09daf1764769820b06653b4e37686f70bb13b460ef822285cb0acc1724ecd8762078c11782669d8f19f434085d89d87180c9e44ebf8742497275dc39b291139f63688e7c956315b45584eb78bfa4f22759c5df10d53abe24b94849d5b1614a764ea9873a4a02752c07328550a0e02d8282906f01849ee44a38802128a38ec71d106d3a861d08e8692c70ed44b1495d874a257274ec03f23e51eee03487ba807b00f49dc4e998c26519a74ac06d271d21061d1948c8f93019c42046ab8be61f22170c2e10d55190e2fa86428ecf10143b34e9380a63c1a747c573297d1ff602987fc9d170f943438201255d3a1e2ae94e69d07157495094e69d0304440c94e7d8566044c76b4d0b83fa4e42636c6ed0dee538a600c58f07c21cd25f7c5630b4d2ac60898a178da2133a50ac127250d262e341842893134cc40cd498786fa0dc413349858b0a04a40cd435f86be0fca4b2c3dd231d258e365873092bb157c0c146638cc61cda49dc3e50d061d0a496c5890e6a1ce41df8671250a0672494c6ef280922c61f3859708521cd433f940490ab02ec1db81db06b24a7c1148383010a022417a810926e5200e1f393268f93012c13081f08f6b11ac23885508f5717bc0c443178bc253da18ac31706c20c52355c0f90d551cb602d91fa8dbf178495b93e88c8701448fa45e780da4c2a182c62f0c261a22168c51d0e2907ee034933282f71b7c4294057882a112201dd3d303f100ae18281fa800f1cb401584470056015c3968eaf1d3200ec743817b000e05c40bb840505a21d9c74a827709b247f475087b508ea1f2c49d80c685a305ec02ac04d089100ee02b872d0c8500ae015803b00e207d2015c057007610e47508eaf0bc2101402a8767005605ec0248e8b00963a4c1688ebb0bce3adca21885926024cf43858e9c8bcf015c0bd803b080a01543b380b902ea01f40e480ad000e10e47508eaf0bc200ac0248e8b00963a4c1688ebb0bde18bc9b286bd0cd9015621c8ea11d5e3a6474a860309b24cec743885700ee1a3c02a86130bce4b6c13784f303f20194747405580ee262a01dc72d00ae05ec74c8ea51d5200ec02a8e9485a34ee4168911080ab20e40768e8680773abc75286010392001c0ba817102ee110c75484030be2013423a80290846031c02a8075097e08f41308e871d163a4c244803b1429190e076817a8c4f05d40bb892b125a00a22a7c48d2045152e00e936e83d703b404640cb8282141202bc0cb00ae3f6c0f5900f0066189c7d8854f2052152c307805b010625743d587708a97015c3138fb100b6032c7ed81eb201e00cc04080070a96020c7c887730be61ea413081f12596089c17493b920c5153e02b86271f62016c0658fdb03d6403c019800702e205dc2a7800d00ee152c79080831f221dcc3b8826125961a3c06393dd08aa4e5a2a7c40500ae032c0ba81770a9e3e440e3804b0051153e065862700ae3ec47ed805b03d6153c807462780ae032c7ed81730c4e10143b380491e9a05643218ff900b231b47b8464380ae032c7ed81eb201e189c202876700963e442a7c5ed0a9d189e0f5900f0066001c0b88177205201743138f9104c2012c0638455010640f43b992cb269603b42d4946f1e41189e0f5900f0bda01742a7c03323cd152e0f5900f0bda00cc0b881770106189c3b9823d2596480406341eb800e05d40b88177080617c402684750846031c11e82611f2200c40f58fb103921d9c014902900aa01d403c80831e423dc43b9877126024d149a08f8b108217ac82f9067156224a20f5c0310102016c04187730ee24c0434793410b5217ac42681f920c63c8413784bd0bce111a0e1c05b10f9015e2a580cb0a9e070c006804d0092012c0f580570f92190c2f092990c51190e0b98f851e7e178c80b85fd0c462164980933d029a3fac6368f6480af01340258049080a001c4018f851e7e3c4c2f1805701061dcc19c930110be075c31182d10bfe17f480d901f0c86405a401d2d702e6200c965877910b2020c99d805700b217fc7808f2b065e4e8a321c62f0d4e17bc9b241eb8196070c024800d0a9e152c321808300b601647988f5d03d6056c7d646438196070c025804d0026) (ReplayFast.packedGroup 6 0x555e359870caaab1bac37a947aaaa71bd4a71555184e20c3a9a6c6172699553e39f86dd292d55363cf87d9202d552e1e583d31ba95526116839b0eb13c1632d8f04a02f0abc1a09016aa8f0e7c39755458b7a17cc7d253c58b924f12685c3531a151e363c682d6aa870d0416b5541801e007c08e47bd8b321542163c51d2575094e3de8759058e094aa9fc6f90a2e1c427adc3b91eb554f619f8f2aaa770ee41c7553986a60ccaa17c33f285d54de2f98664aa0b1bc4a825535a7da3aa2a99d4d900fd54c61a08312aa5f1e44754552d81420992a95c52b1d511f96083839d02da50ac169852b0fc94af695e8ea8aa533aa41e48347855e0d1aa15c39d020e50ac754552787b653baa92c2bb0665548e15782d4aa431d345f2551f895e1ac2a8ec3cd26c61b8c095937caa371c8c15e838eaa330d0416940578a46015a9b1c58326c509fe13f873eaa2f18eca8ac6b30e5d544e19f8dd2aa231b742ca95048cc70ee4331550f8d6a214aa86c1c70392088aa85c6f90e29541e1a883f883ab15ac0ea549786d20ab4a4b55058a2e4edaa7fc6570a1153f637187f68ec30ff43b054fb87820f1c6ea54f982520592a7bc92929cf15bca7354b9844652e411354f58b0a39b2a78c3d729df0d6c1fc54ed875e1ccaa73c65d29cb1b1c284474987c21d22098c56f0e6e1ccc325865d0261463e1ea834f07f11e161b9833485931b2428442c587be463a128c2c9058a1e1412842c387360b0aa6dc2af068e3a1a3f2c7d10fc91d8603487610f753fbe1e9858b07ae07f41a794db0f4622741fc837306ea0ccc7f78298a9b70d3c1e9858b0c5a066c0648123297f52fc4b251e987aa1bcc8f446958ce21a52a67c3cb0faa4a3c187819703e6032414b54bf8706342a968d2d10f250b0e3c787950fc21efc16154b9808a52f2a4bc33303e60a1a161c36905860942a46c1fd042a52d40d089648fa7148c38b478d8f1a1f4aa44c23f06dd52161e283f2a8ff1acc387544d84ca17cca26546f84120a5aa33c325052d516e15c838ea8a70aeca27c6bf0f61513602281eea88f18ec34e5437820e4152a19d3870a8e4cdaa17d42f0fed50c636686bf1e0d50bea6d83f28087010c08b4eed87963bb27c4c0531f1150ae3c987d105a550760978585062650bc0cd54118fa21e7aa07c8910eda3aa2a02c6cd0bb14fae2af83a520c625729f2c04b00920bd29eec6dd06253c1e3428f06a7b70be402782f6a7a7162c1e9819a8c5b0f4c31652dd8842045496e53d18ad211fc2a384d2a79f011c23d5381a702011417a53358da24cd210fc123043d404e8098c34a77f14fc0d553bb8862111a9d4c3c107e54e5e2f7866ca72304ac0938bdaa71b14542529387882a4b729c1c13928fd199e2f7866683cf079c17d538185ea4b0c0f6536f84020a6a9b1c6e30e7d4d4e15986cf0d823b5a9a8c72527d54d1e2528515268715a420a84caa68304e40998028a67b4c6403c8296a6630ea497c53278ad247ca798c7231e614c86024804b05f54c6614e8297260f18544005305876a520a7c7d2a50ae605c4a458f8f0c5e10a2981c56f0e6e192c7c752d9895a154296bc79f25a31e2c0b2501b87be406a7cac6d11f294976368856d24b94b1e1f09496a5870bd42fb82f8a56f0f7c199529980f6051a778c2b31de14a06665874d1999497608991f2a4931e8c1b7520585ee17cc53952018f3e1e2c0b051fb8ce247de44e873ea3eb3fbc3874fa5844608a403792e89e9b3d341c742559f4a09528f9c517252547be2ca81aaa3cf1bcc19a45318b02205c41284930a6213aa8edc56908ed471e3c9878b02c5463e2ca813d0355418e3cc9062a31b0f6c1fc515d8cfe1d0a4c4c585131101ae035806f052d3e3e38f90cb0852165c3088f8ea26f108ca2f804d04c944ae2e585d10d11446e00a8027023144463ea830e8dab0ec436a865f0e61419e833879e90a30e94428507b82020582838c4ab0dd61b047bf506b85660cc2833c78b02cd418e449872ea0bf01b40a0505b87060992773c56d1dcd41561d291f710a10b7e16f838ea0a31f543c7504d8342027a820c2b30de60cca81ec06d028d40ce36e873ea05f0a7414b8615205301bc40050238452088c0379382896701bc2594f5d87ca3d7280fc6f321953b3632a8ecca0371be409e8334a02f049c1894f0f8ada3c3a108c58b0da5083e1088411041e01e42834ffd85663ee42d687231ff90c5609586e3062940060809000a0270d0c61248658b2e0f9c43247498e021d22807c123033540261da8fcea00b19644b15001814205f27fec2b30b5a0f743928ed69ff33a4c17d4ff38c221c0a7f7c6dd0ce21cfa7f5c1db04d13d7634386851eb93f9e37981490e653f7e3658e8e9fb71b3c0ef82fa9faf196c13448b1885219ec4584fd38cb2522a7c7d29b265521964328f8f1e2d3f3e32b87369ed307347b44f3f845e0f94341893b1e7e18649574fcb84164aba7e2c45d24913f0629a94749f7b1c94119838e9f730ec40f18f558d9e0bda184c16f251e1f0418487e0818b03147aa4fb58dba432a3cdc79b0e5d3ec60ed822284ff0da413f83109f5b05d415a92969f0b039c7c24fa9a9723e963df87949f4303244014f9b80f2084a087c109021e00a22a5c3e105663dd433786f31eca10dc33d867f21960ccc19a854b26ca009c0a14f998b12))))) (q (q (q (ReplayFast.packedGroup 6 0x71c4a1907d269a40d49f193c11dee1aac8368ec310ae4d149b5812b1ef601cc796494380b64b248fe8f292c1e1b749d9861d1ef601dc79689431ded3cb602d86ab012a41b49848ec301ee217c7ab83392881229e421862910865874301805b0efe47f4b078611114e1cb413793e31e5a4ecc9e083010e42215c9a2936b09ae1a341ac8f5920ea3d1c7624f599d9e3d1e355869c9e5b016c9e083011e5a3bf4041802f1eb20b9c35581211d86215c9a2936b09ae04ac7a38f7c914f583c308861323fa3c6481c93b31ed64f8c039805b2782020c772802f012a229c7a24f4780e64c2a775c629108758747d98eeb1ee60d640478eb100b63f743928723038e3d1c808803301061dcc3b892cb0d1e4b248308843205a101430985d90bb617cc9a5905d08ae40fa421c84302aa41a4384904e9e8f016c7ee960f0ffa587c11e902d108658848344eebac3a0d4c1ac8fb3011e3ac47ee93ab202200cc77595f3080a023c758805b0e4a1c8c0e387730ee24b2c34792c920c2184c2ec85db27e53bae758901100663ecc7ee902d0c1e3d1c8328eeb1e454196307803300b61c8403995f30ee61dc4965868f268a07e49b5826f09ae4f1c98590691e9e500c01e904f0e1641927a3cfb300b63f747a39060a7573ecc02d8fdd2c1e1ff411e93ab2c4318440ec9060a7573eccb0f902d2c1e016c7ee861d27563bbc81f93c110721dc47919409a68a4dac26b9408a757587c816960f0bf6014c20181c704c2016c7ee8721207e20e47918073012a00a407b8f4f005e020c3b8868f0d3a4eac0fc561fac1e184c830823d00b607647ee561d811e089ab0dc02d005e3b2ab0cc4f10e05584e39287212c25585e30b84ff0e0558567d580692049584e3098690ac231844348560f8e4a1c8c0e384030bf217628e0c4050e4a1c8c0e391c10bb217ec309933b263640628e0c5f30bee583430191c11f7d58369e493bd20dd582e30086031f4d58262f085df2039581e0308277007558161ab92f8ac071854112560188ae1794216800126954dc62b4937109a500ee301803aabff0f141c982af07e655e43f851f78b160f4436186730f4647daa33c38328cd3d763908f5ca9070ed42b29482abfb0f6c39a55fb824e1b4c1a092d6a52f0ec494b8fbd0d1557e605e847aabef24cc49b833f125d57d60188082abe7016c0414829905213ba9b5c60f26d521b622e803910d957c609587f6abdf1d3c6c955ed8a8e14e426552598ac24e9426551ab8e96399284cd25923564262af5c569099546ae0aa91aaabd30f6caf3c3a907f156fe1d495bf07f119de2b193cb0b4d18163028676a52715842899292abcb21449f6819aabc73aa49f68984abc3195c16454f78592432c32594f6abbf0ebc7e755dd87ca1d0aaedc523088147b632591ecab6f0344942551f873a06020cfc3d3033d41061a690408a970d342a54fb186b23ec2a6ac3972b6d197e1dc865e9ee3155c7b84e7d876639f274cc39d29a90af615e951e871301ec74c43778712001c31d837704d5034e02f80d2882701cc2094e8387423a0aaecc3cd19d15746ae8879caa3705d4a8d55d78df21402aead5891089574e1d08182aba31e44ad855cf86e20cd2adbc3a12b6d005e00b800d018d57367508c84ab9715f42bf857917c1572625f91daab8f17d421155c5878a2612ae1c61b0bb13c9e23a8f26ab83114428055bf86f60dc417b55bd80b62212ad7c1c72b5d56ee2b984c6ab73155c2aa8c42ab6f0e9464e55b58822089a787c3b31e1d56ce1e98c0aa78712a49e15133856e44ca778c1731de156c61cb8182ab5f072c13355ad8be619b2ad5c5571bf956a62878df6ab4f0f541eb8410ab4b15642aa8b1aab470f3c67c4f838b823e0aad0c3b31ed20be417b81c7021d08860e38220ab3f3bb44fe559d817200a29e1c2b52785566e2ab85591579174e2e285d30cd9426e2f9909a815316f405455998aae15642aa8b22a9c3538433655978aae156459c4fc59f8a4952743c3a31d0d08860e48220ab2b0f3c67d4f278be23c9aac9c2b505f956461cb839507322b42ac7d2e3033556361c1837505f901d6039807520d5562e2ab85551bcd562694786d2a4570f3c1e58ce8a2f30f041885093a122424c0ac9178a12348ac848815b22e9561e2bc84e69e4b005c7925579879e05bcabc54058d7e5012981c3e726050b262b582c8ab0b0f1c1e28be6ab073bb46c1558187ee465aabfc3cf130952067479481291555f62f786688fcb0abc3f244698ad611a4399557b855e0e74083821128220b4aabcd28f0faa1f840cb827d061d55de1579548aaeb17bc3875391840a089a7c0d3911f0155361e5954c842b0d4c0fe821512c955ce2f981f08c6f007c15c8636aa27544c6c64fdb86b23f6a7c7c3e702e21c841dd8f8e86530f9c80f829f028d0afe19482bea85f0f04a175571839a009400d81430675197e32f86c70e614c0e0b98721254a4c0a15fc0fb0d5e0afaa0ec2af05870f2ca0e425182da05bc54f418582da0b0c1288184818b0edc06254cf824e533a740c56d076e0304740556f80f24b9aab6c19328d209929b1c3cd26c555ae0838b34aad33a3c5a25567879a162c0939201a402066aab2c6f90285558e1d7950787aa541aab0c3af03a9557e1c982d6aabb1acc2869558aab70ae468555598dba1c32aa9c6eb2aa5) (ReplayFast.packedGroup 6 0x1d82100c05907160de40f481ef0be609aa0fcc1c70bf216ac7d980592c3e3a4a0f0ceb91d2e0e2c1c082991d3609e45fe40a78e461c8430b961880b307e405380592049029e0538219040201640e385ab0bee081c178861b00fa07840ef84bd1011210e0a98f7690133fd40a98f6e897b40fc82486db1e9218a418bd2b500790bc610380592015081e02c81f9014e071c2fc85ab2049016605381c700b217dc2d5808f0886080405381f9038e01642fb85ab04323fc40a98f6b02be05648138f45097a4bf202cc201014e086404781c705e2081c18b861b0b56583c2ed880900b2188c42c92cb0c0e3fb40a98f6680b340447b9803308ae0164650480f8c46216496586071e8205347b3480980fa186c9d384488eeb3fec7f693df1e791b6e29d854901ee4e9c265811c862f081c31d82f1040207e405382191fe240b4b0688592596054c7b5815f02b2409c7a28317200e181e01991e4862f153429d84bf28be4f5c23e4207840207e40538219071615340e383170806014c2fc960f0b5608141038ff102a63dac0af8159204e3d1425f933901ee4b949eb9311209a568218bc31705e2080430385f3202a0a0cb064607862e0bc410081f9014e1c9438f81c70b5640dc80393bd0066507c42c8ee525964cfc22a86db206116ae3928723080a570a18bc1f9014e1c9439181c7205a4174202861b0b550bc610081f9014e08643928723038e17ecb07831705e240b482e84050b5717cc2ec42f1814e08640fc82010bf6583c04781c7062e0bc439287230b5217cc2ec8405088516a64a1906e862f0c5c178cfed2022401c2ff902102a63d9c27f82f0862f17ec2d4803308ae4d2c96588590c523fec816807d02be054c82793a71ee508060fc80a7011e1c9439181c71d623a9c202861b2c1e176475185db0be63ad4314885925963aac22b840c83f3023c0fc82011d460c5c755442d89ea0bc218bc0a7011e07e475885e10c024e6ca0f885910ae3a149659345085a3ae42d59601062e17cc75a45ab8c2a1c9439084890d220a5474443178c021c9438f91ff2c02000475a8317267d10b604781f91d6217849cd8857268a21649658601283e3a14392871f090e4cccb0080011d6a229c99f431784c20c5a100c0a7011e07e475886010e4a1c8c20185f92c1e4d9410082050c323ae4760862910ae4d147c587c91d123a4475584870b564d220fcc0a703f208647fd805d0e4a1c8c21684030bf24d9483086071012203c4108779010600bc7a7877502be413a3bac4bf207e517c22a8ef48c0f07e4053842d2c1e186483487250e46100c2fc936520c2081410085fb11d63e2c3e484d71e4641d47b9442d814e07e47ee82191ff60174808803301061dc43ba93450f96210c8308607085a121c81f48438e4a1c8430a93e10d210c5e22a866c83f318a418b80a703f2583c30c8207040a080439287230bf2100c9b2860110ae4d1447584d710be0ce4421860100ba215c9a2842d11d6135c243848902a63ca483a8f7a90870174041802f1086051c07b8f4890873dbc3e4904a862f029c0fc87250e4617e420193650c02017410c90030c52215c9a2842d090e3fd20fcc60100ba029c10c81f928da3fb20fcc31703f240740af815902a640347a08f6709824bf2178c7230e421864197870283f3180402e80a7043207e49de8857268a23ac21684d71fda1c94390815902a63d047b3886300f203dc9c781471d4a52341028f150d22123480c41f980ba00cc63740a7811e210c0fc8e97014e3e8c4398fa70f2e216496581f91086023c74b80a705e23e8a439c4050e4a15341c685430a76071c4398fc3269a17dc7df8943a84e4fa2439c5e110d60a0e42c92cb05e1029e04781f91d2e587442182831f4e024604884391f5d0246b0786131f76014c98d88590ef605540ad8f5f1e6603dc03d82e7022e4c243fe8179030e024411e8ed5005a029a141c08f03f23a5cb0e8843084a111c7d5870b1f7e177c02e960f00a64ccc9cd8fbb10ae217c308934506723f0c3e480831ebe00bc79982e7097e4e220fcc283011e210c77588570d1e3a6c0fc8ea700d24b2475c87bb04de250c3088ec127663a4430191fd1d1221cc18093450b564daa4a1c7250e421a420fcc283011e210c77588570d1e180c4a186132c26583c1378ea3258a07e24a1c08f1086180c1418e9b1dd6215c347887306021c8c3908eb92592019474889432c2e3b024a1c283011e3ae474d827907160e0414c87210e7a1a6c69e487383ee21ec13782791d4e584c75c428385061a3c42b88731085229e22a85f30db70984336428390861b6c14188728db700cc36d428380b6210c14188a710be0ce442b9345259247f4301877f06021cb413790191e2a250c9d98f6700e6584c803936b09ae4c2c041802f1e81250e80c87250e42584481048a78c06016ca368fcc8db7178441d92b50f590a0e421961d2c1e229c14186db0c264c6c7f146db85063f44a248fe50bf21c8c38f82e90db6132425e8f3702b63f62141d60f0c06016c3bf830110ae4d141418fe30c2618447e88fe923fe4ecc7b194091e2212247ea428385063c4442f833900b6020c01680ed1db1229e02d88430c06587496488a712860ba417390791eae177c01784fb8c4613ecaf9494380b64b248fe8f290bf2100c301877f0e4a15341c685430a76)) (q (ReplayFast.packedGroup 6 0x1417880590e4a0e2c3918381038e417480887a90be63bbc2d585d91fba11647d9861320c20a64125c27917fd07de0fb840d049640440778f2301e23f7433c8eee84970c5c80c85dd04963e8c301861f10b61f2c7e685dd2c0e3c54b0980eb04de0934770424b80b20e9c1378fcd2276092c0788ee08553071c2d585f700b2135430d92db0eba01642a1854925060aa218bc00508ae18ec20282f100b21c94391853b0a92071c18b86130bb217dc21e84cb0d3a387a206c63b000a0bc402c8ea308ae1a7462041f7800a07dc75184570ce218ec1788059062f1a5c62041f7800a19c431d82f100b207dc18b86970f2e1774338838b07021034075829d1e2a0e9cb038fa2881b18ec1c5837904d63b8422d824b194d0c5e00282f1081a17dc338863b0a7615247e6869708ae10f418b440d808a0014338863b05e201641c08721038e16ac0f68fcd0d2e4abc22b8e331a2619cc70b41f7800a18ec80884571fba19c4178853b0a921a5c21e81f70bee0c5e2658e1e83ef0bc433880590702071c2d58edf1f664abc13c8d128077016c01d41e585ce46e20f1c26f04f20e9c74b40a7a6be57ca02fc05b237d00f696a93b8800b00ac02c872507161534391838d0a860e0429d871f0e42071c17890252016101481f8317000a410c2f9866528f616ac9a68fd50bf6184c7d582992096411c13c94431816215c218868f18061b8c0fb4005862e08f4805802b204a40fc2f083fb080a0164392854d071a150c29d81c70c7611748248005208e18ac2fe8eb710b2215c43486410d2e25343ad86a10d6a412c60c81e32699001618b81c70e461c940159025080a184c2ec81e503c640fc02f845d047a0164314885910ae3f5400286031f5645b41d34005a092402c965803d1e9240fc2f083fb0a761c7c2a48689014e132c9dc8005081a315c609863d2a1d1a267fa903f2092402c2f083fb0e3e412c350868909aa3eac0e28867060e1d6c95c863d18511a261c0838706660cd403e86da80bf00ac812903f08ba412480585e100b21a247d584d525060c041908f6f20961a842ff86a9208e0a0478e805f0c3e215c42f93f906721b9c270903b087a3aac01980828d5317fc35085e107f618ac75b88592596214c002883a8d13402c81f85e10f5a216496587c71dd23f54b0380ed1e3911760159025207e101480580590e4a1c8c0e385f728d217647a485fb27bd0c5e805802b204a40fc2f082f100b2071c18b8ee90cea410c3e392cb10b2117482485f70b563b0c7d5445da0161174394871f188519d6392871f2b590c5e02c804b03da17dc82487a920860bc438f83170e52148c62b43178a761c7c2a484cb187a2fd431f8c56814f0de438f8721014e541c53742cd8e4a0e2c1c087210d121a3430a829685571c9438f953682f7115c70b402b80b200ac805817b1e8251a480886012c120aac770862310ae4d1416680ed1e290b36031848923fd0aae0158fcd01420164015817b1e8251a4027820105ce0aac11e824b293e4052155cfed203a404430093bd03f73d8442d417b8056402c178842500b21c9438f817b202a1ea42f9866d1dc208f47e6901108860aac80c87b903f50aae391871f059a062c4aa82aa859b1c8c3908959055706247d1883903f703bc78a418b8e9a347c155417b805640442ee86010c46215c34784250e461c84220844303f616f40bd902103163e8c43d851d2191062e0809465085a1dd40a78f6682f700ac2fb901d0b7a40442ee86012016188c42b934502020bc402c83790e3e1c841c387c9031605ec7b38fa30502222478a92c30eea12241668c1083f700ac80885dd0c02188c42b863b05e2016439287230e3e1c840fd902102f6062c7d1831726c9062e9a2868f07fa071443d936b0dc21b8c3ad8c6b0c7a31120bdc5dd0c02402c311885710de21641fe9019090e18ac33a818b127a05ea0fdc02b2022177480587250e46071c35485d90c3218447d181fb20311aa631d8059062f1a744a8402b862e0bc402c86a9005640fc3cbc457188100ae30093df00551aa6a23831780560c5c81f860127bd0c5e4a182f10a460c5c354905d00b21ea477746a980b2116461e431780562a0c3548797062e07ba541c70b114f01641bc83810e3e1c84541402b80b2229ca3485490a7600ac29184ca83df016483787a91df100ae01581ef1d560174019946b207d3286212844283df00ac45381ef00b251a481f9043209217a4300960d10b24b2c3e380f11dd11f1e01c87c683df01642f9880903dd2a0e1fc8a6f8a4a21ca0f7c3790a860e0429d871f0e420fe41c288728057229c0158a6e81572184836402b88ae1164541805928d2013c212844303de02ac99c80f11dba3be47778ecf0bd2019c015933319423b541408ef699433bbc7628489238902ae22c805928d2013c05585c303da06ec05d894b01de3bbc762849700c647120f7c04f00b207bc2f98c6f81e23bca541c05910120b9c2f991b91de602ec08d4a6f92860bc43908059188a1c7c62185250e9630fa055c38b0a9a021cad080ab01de027a4a1c4250881229e7a488a71e9d23ae7a987a91d95229e30088a7283e3b2a453c5e100b21ea47a98457276a4f22439d39d1876218e61a874b1871202602792028ec34ca438a44bd94fe2a0c3a58a6e85e301642a6853b08f21ea423b4207838a) (q (ReplayFast.packedGroup 6 0x3fdc1a68c2683170004015843b087e583c308945f00be00142fd80591d261d840c5906f0cb631520c5c5df18aa187c32d885720623edc090934500d24f52041c6a127aa4ddc35d405f80560014000960f00b217e474984030a76152402f843f20ba020c9948809099e517c32d818b038603bc16641c39f663f741c583810532418413c8d288317413c81687250e46150c2a493650c3241848348501090e137471b40838056000402c8fdd087e413c02f902d2c1e3e242fc8e9308061c9439185430a923fec0418fb326ca186483090690a02121c26e8e43107a4c4ca2f40918da20be2041d3cd10c241a4308906080bf10ec000402b8002020c0c5805f0316016400085f9005620247c482e90106583c2fd8e93047a100c3928723012240dc7a285df005e3f440e186231f4e216c9b287cb206a0a945b5814d04de3c647b5831f294102460e380010bf216ac0c5802b012200040c581c70bf216ac2a184030a761c942a6838d269a001402d824a8317016400080831d2608f4b078ea70c263a6c7588eb903c644ea015c0830002583c2fc840300b21c942a6838d0a860e0429d8387038e00ac7538e9f0b564d343098e9706663b0418381e08057020c02c80011d2608f4b0785f908061c94391802b0c364d948168fd11fe240d40fd931a815705e40e0402b81060004015805f83f240b2015c083000a0004b0785fb00b202ac3d4802b1dca3f447f88fa7005a017c02d888504f240e4308903480570004b0785fb00b23a4c11e85f900a6100c392854d071a150c29d81c7269a184c015818b1f92400c0fb8f9e8317100c0c58f9d1f7644ec13d8f0d02a605640af8f5f1e663ebc27984128317016c4428fe903b241f2055c05900023a4c11e960f20623f847db861300b6076483640838e4a000420187230bf2020c9b2960f0c321c8434d80ab031641840f29068831701640008e93047a1c7c3908c690316319a055c69b0e423f8c0f28fe88107020c7ee80012c1e020c7588425000a17ec02c8e930e4202ac308905d1f661ea4015805f04de1a3432d874728bd02ae126886120c1020e10080831d363a5c4308eb88107001402c805d049a4f8c041802d05521ea40558fe085533b644308ef6849b001402c8fb71f761ea48c88ed484030014000960f00b21844100805d049a3edc3d4802b28ad0936000805d2c1e1844002824b84964f8caf9424b800217e402c802f00561ea40908f53110a20247ff402b800217e402c802d2c36202401542018002583c30880591f120b0474b8ec100d2221474f82e91d7a1a8475985df03df216443b86ba83cb121c39e8e5082f712242438f28814f1b4438b40058c761a74002402b9dde3b5477e95bd1db9001600285430a76169c00080591d2600ac6308c4b092e02fc620402b800218ec02c802b1d2500ee40484ce800b000402c8005288e3a4c31d838b06f209ac07682cc80570e2c1bc826a800b000431d80591d260e2c1bc826b0d2e01640008e93189602fca2f8c410a3e125c6304001805600ec02c84d500fa186c000808107020e1c00292db089213cc27885151ee60cd40a68f4f009e0b9c9fa8200800b05ec0008005014e509c30340a7805600ec03e861b0002029c7f6815302be3d9c9d3900c814f00140008fcd02f6071c015803b0b56176c02c83a704de13549418321204217fc89d880f047a079201dc17b0056000400280a70bba07bc7e68fa300b600ec43e826f2c2640620f7c00502f6000401580a70c0e4b2c42c91c0814f40447d980330bca115c053934a8387180c27d417b82f6071c3918725005610140e1906d0c2617642fb8001202a16a482e41c382f64054015905d0002071c2fe81c31f6e16ac2fb86df20dd070e0bd901520ba1784000805b10fa3f820bdc17b00561014000800505e2016439181c70f5217cc155867528f616ac30981ef08b23bbc77b8ed91daa17840e141ef838e00ac2f985ab000240440f78fcd1f46016c43a417b80560bc402c838b0702071c0bd901503de17cc33885ab1f9a0a641258fa282f700ac202800105e21c8c0e3803302f641742f982ab0cea51ec2d58fdd0bf6184c7d9906103ef09e402f417b800200cc040802b0892178499f92cb10b205eca03831682f717840bd87ad1f6d05ee0158001038e16ac2fb906f1d660484384842d10863ffa015c0010102110a000c02b00023a9c002802b200e40b4126903100b23f440fb8ee502f63e9c26c80eb1e3105ee0158059000a401c816824d20623f440fb8ee505e20aa481a869701d605ec206c48b1e310aa60158059205a0934140869d059907de2f0886d0cf207dc81a82811e31093601590070bc2001417880590f5219d4772823d007211648f187ff25961df442c82a71e3207dc1409407206907deb05941e8003001402c81f7049a000475a8ea30f520c5c74285fd283d000600081ef062e31bc00081ef087a0c5c2f0800523c64b2c42c80710c3e180c1548fb6862f101400280590e4a1c8c0e387a90be617642fd8613283e3bda0f7c4050e4a1c8c0e39015203217cc30985d880030bc40e38001202a17cc33a85ab1f9a08f47d18279227500062fe800500b2178430f88592596478c8fc800103de51a447540018bfa00142f0861f10b24b2c8f18059038e4ee40008c6f0f5217cc2d58ed9275e3b52126c1f7080a) (ReplayFast.packedGroup 6 0x235c18b81b909f50c5e126874b0e9e235c27d83171456558450e4317892e242c18b88c69217148c4384317849a1d2c46b874f09f60c5c0d9891f2ac2242a18bc24d07a61d2c2be840910e2147418b869c920b0d5c36595be862f0c5c0cd879d0f223a8452a865912d90c5e0ca8129062e558c53348f9823a064a475cf2b2b89093620482cd049a2562320c3a90c8123a636e955691af102416684bd049a25543a5895886430c84544875114250c863a78320881344ac204852510e121862bd85a08f9706fc3cb45cb8002099a2d4c3af07f110260138796849705648b2402784960f9c14f824b203e0b3412583e70b2e17442e58027003a051c0d5842901c61a2a125c01d004e235c0a084090f96092c16689190b5224144f189bb14c2143cafd810710c1235e16685d10b96009c00e83e10de60a7c3a181430d16142c4a848af8ab224f2430c8d707760754527450b86a652d2204c4050812164c378850a862f0c5c4ec812911f11f2e12582cd0b3616a42fecfdf038116a6503875114fd092e1ed8875059a06e446b8015004e06e408b840308121f2c12585230999092e3e5855907b617f41fc82cd053e24142b4824b0b5224f42878a608b530ebc2d489c08f970b3452745fd87b6009c00e829f028624440dc835b128a23a449a88af12620f2c2ac95e286530d4447542cd880a009c00e840308860b342cb83e7065203bc0d542cd8b360b342fe877d87d607023adc027002a100c204856b0d921f2a2fec75b059a1df42fe83bb128117f63ad82cd10c217f44a0c941035a259a4a0c2cd0afe25043a88a3e90c321842cb895f059925064a082cd1356125c16689390ea2299a49cc50f127257124afc75b12be26a44d581d5143926ae3a88a2a935315dc29a84050806155424b89a90b42143422049a9804e00544228847251e204c3a889a91fbe0754a45811d0c76064c0508eae93535714533495f92be259e3a8891e92bf075448546db87ca1b6a453c3e7053d0b3645382cd075e4634438870b0e12259c39942cd914e0f6c14f81b9059a0d441ab835b10e21c24865895e859b229c1ed829f0372009c00e918d075206cc0a18911059a257a4b3c5352bf90b362e582cd06b61a6c3418fa492bf23a4acd88af126a25141e595e3126125362ab8555141a12f44f8494b92721b0a4a1c375231925062ab8555145524162bd857f120924f62d0881b1d3124e697185a092230f841a886f311d71e14a8348c3879e578a453c24d127122161d4887d87b6219a43ac3a910cd21b6157942a90d30d24af4486786ae0fe2430c24d1281214e083816489f713ec4f848438142574a41ec6c30896034424b9284907315642aa88c2901f15b428b84ca8fff000486347e98cae522a3e5c6d7022e134a3e3c3b90cb21cc23dcc3b9261d1eb60ea811c897b15bc25e4797849a252a3bec29f07ce1014013801d081210dc2c986f10282142a3bad5c502524b5a3b0c2a30ebb08b4144c0d105111d6e20384030ae202f423c46e7817a3c3a36fc56b0cb2529236dc68305391aa630c837b07f11a861ed829e8d13049c8af409187f20dec04846798ae202f40c946758776064a320c3490fd118f62b684d28bef0ea42fb462b8ade4c1230cc6cb076a0be2303c2b307c2479a2fec71f02e215cc94d45f785660d2417c45e587aa0cc22eec35903b60bea2eac0c9033116ae94781988b530eac1d4895f135226ac2a4c63f1d7d14561f0904089f7125c4fa44bd880e100ca5b445d8a8a169a216c58d0a010e1e2b2931e83ef07dc91b43818b1a140a190c74b14190c6e1eb934e863316342d34317824e04ac48842f187564be2174c3552bd10b362e1801504f6549c1d481f0855717442e585c30baa12f2154c56329950a962ca81c084f70eaca93427987525812126c40508065422125ca3b092e289210dc5a504031c842c7929a83f74aa442841f98a8e476a02ac04100a907de92184e5233907be2ff93de83cb0c6c18c41e38c5e18cc14e41e18b7a171c33441d9820e2ad20e1c05d0062086a041cf270c86064a02cc5eb048a259c897403b8aca53b2002c05300021d9ca754001800a40fc00281c31fea00ec81d8059000251a40ae8f4880030014000960f0bf641249de80050002583c02c8f89058200ec81d90490bbe020c823885910ee1aec350904b0c2e18648128fab29e63f520e1c03b000a40ec02c80011f120b04b0785f91d2614ec2a482e910124124267945f207e177c041883d0e3e1c841ab8e651cc61d346fd40838c26185430890252c2a020c825418b8dea140201dc8a7000a01640008f8905d241240c5960f0076186482585df0d4217ec16081ef0c3d062e002903e8077001481f800500b200047c482e920923eac2fc88091e92177c3d6885f067210fc21c8eab2c2a5102015cc690e96319a002c001005610fc000803b000a01640538f888077001401580010bf2016429d8549265200ea02fc34d2625001602f802b00b20004749823d2c1e17e420187250e46150c39085490876517c21f800526ca186441e850118d2312c62d818b038619cc89d41c3a06a41f426e905683173f447f484dd1fb10016000945f00b23a4c002883d18a90016000945f005610fc21d805f000a583c02c8f891d26150c39085490c2214040c5902720a63ebc82c865b00d2316c4428c690dc6)))) (q (q (ReplayFast.packedGroup 6 0xe3c0d483bf073a05b415781d50f9a1acc39985530aca3aa43c7928f112a1f543f0821104fe23be1ec83e3034e260413e911284ff0efc0e49171003600940a088fb1226457c1eb857d061a09fc47747cd873a041c15782d70f9a27dc94783d90422241a344c01b004a28241ec81410d12246a0d4c3bf073a041c15781cb038e1d343a781a90f1e1f343f88ea902fa557c1f9855301421acc122873304ca25d20d4c74d07d60efc1ce810702da0abc94787e1042206a43c987910fa21fccaaf83f30d6609c453a87330aca07041f1899494eb246c1f1899a83530e740838ea902fa154c2ae8243035207549668a1912d2196c52541a994a2246c53a8a270a4206a45f74e918b265412744c6f123053a161a08343134939fe1a08c6f1a3f54344974c1182e231bc608950d004a004c0b88117115a24bc499810706823ce2608c37f02e6072400d8025039a3042637c013004a07340e382f705ea1b4408c47c5839a071c3e289a098db05c438f83bb2549319e2c794b298a31d344ab4c3d8afe162c2c48e4c98230cc4605d5650665300e157953097ff1bbc37486c505912fd619f941c8c7319145fa92f10a6a150496683750c712fd61b8837d259a14e431c4b6b8df64c720f5c3dd045e0a740b883b7071e0ae415d802701620304014417782ea05dc01481eb29ad2a2614e8189052d2a0e4b3844094ff0acc03a8723000209343d582f694df1be410a4547a5a22142266c561082a4b4c28f85470999293e6d08751149d29b6500878e94cf08dc8f649df878e0f0c6ec89df19e929860dc8da1037637443a88dd71d1e1b246e14a5b893e134a52ac6ef0d0e57724efc1b31b4206b458289df21961bc46e549df93be293e6e88dc31487147c50349df8ab21d446eb89df1d32352c51fc6d71b85277e2878db90b02277c3c78791251e211cae285a11746125c86584291b5a1ba4a73891e94770d145094027845e009a518c22f25be009e14b92a3004e0992515c4cf1cfe132a512c57329163a3c4d1957c943b159418c4a13878a283696b819a940f158498f4a01a51e1b0a4fdd5b70d8527d6440844093e30c7c78f49e984b6097c1c749e38ac249642d3853f1cfe133a4eccc3718d21d3463349c18e6614d429e8735254a23324ddd1cf27a926ae6308c370ea2319a4d4ce93213611ea4d1c3b91eb6197c966864d0b4916a630892cd0c5e16a24b6c6f31801259e31786130b49257e292870c92b30754164837306e24c943a1867f0d8904962c681248f9315fcac785a0898f1f2427293fa809b013479384230bea131a4aac63112a302642294015802a41ca4a6c01529ed251600a8f6888d30054234410f802a043a4a0c015280924d600a934092630054aa94929802a5552098c0150261249600a9352923f00547834919802a50c2485c0151f0923fe00a8f5c91eb00547a548e5802a3e32458c0151161237600a8ffc8df7005437d48d7802a51f2466c0151251231e00a8c6c831300540c447ab802a1eaa42ac01510a922fe00a947a90e3005476b4839802a3b1a3e5c0151da51e5e00a94d28eb70054a6e46c5802a5322354c01529c5176600a86c48ba3005497040ad802a02b2209c0150825172e00a93728b8700549b245a9802a4caa2d2c0150bb100a600a80288b47164c37887388a9f03dca2844fb80b657d2241d5490fe501d600a83dd045e0acc2d68fad02ee0ddc9f2802900ea51ba203c3a5014a524a201c38306ea0bd2166c5bf0be211e210dc015015e567205ac015016a45ba0ecc1d918250806629850f18a105eead48df8804f00542f98188804700449d040159216005200ec0e307c64b7a00ac0150f2e293c16684830e9e296a00aca4f002a17442e18407080621c42d285a30402007494d871f004e05ec0768699004611e4336417b802a05ea013c02713ea13ec521401d803a07ac10d8a3089f71d3451f4483804e27ea100c0150906080225ec3e324d510362c7873886430f54190440987b616a2202c0bb04c90fbe080818086430d248f5431787a62612155c35b04510aa61d794ee84eb0f6c3a1402784ea06fc01382752ac2293a013c797004e0aaa13ac0150d3509361c585ca82f709340bd9047091a3c72126c015080a40d420690248437005420283ef04ea153c8224015849a1e5c0dd821b081200541268797055212f419085630c76001c100831709f6295420184070ac611e4050887112ba1e3c94786a914262494ae2851b14d91aa6438874d11fe0f4c4c2851b140113ee29088708643086c2048015049a1e5c15485630c76001c10084bd117e23743a688e4802b005410dc24d0f95005600a824d0f2e21c429089fa802b09343cb8871043600542908a5b0e9a2952011c8710b4a03b40114317849a06d43cb4023803a023494d8379071600041324015849a1e5c43885a30b4a102400e801500461c7ca16929b018e023210dc409049a1e5c438821b288e001a126c24d08121d3c19081b30812235c126857d062e1d3c19084fb0e961aa448f81b911ba20e42d0893d108a270494786410da627a2354c40911ae09342be83170e9e0c8427d83af03725584a83911b10721d6c1ab86a890731434438475b8b422114423928f0f221d6c74c88cc8eb723d436989a286430b34190875b077607544fd475b8eb627ea27dc8390372253218bc24d0e9e) (q (ReplayFast.packedGroup 6 0x32a2ddc1730e3e22ea198c3970aba0602123c1070a8d04661f2886680431adc35a85ba8037046428d801b023216344648013038e00840658c6f06e20ec419885cd12ea2fbc51380c70ba602942e289e5068643dc7418247218917160e481cd0df20cca198c0cb003631bc1b881190e9a0a7c2eb401b866204642e280cb069a0d64628858d003600944538141093117361e283c70782246c54287b713c917163e680ca8933528c2d343318232032c1ac86f10d110466198858f0196004c01281c709320dc439a85c50a42046438245c58b9a163c2e2801311c11266065858f0b9a1714009849911c3169c9bf8f20893331bc0098025039a071c290870b0931236617e870b05e91c16384870505f50a2633882888f9b0d644a9433186620cf43e6950d12a51f363a68331067a175ea8689568663032c2e681c9003600942eb81cd0f9a1c0c1a68c6f06e20cc40da81428f9b032c3e683590d111f36012801b01961f340a388d914c61d3453448d991b20fd44ab48d98e9a2794371812b23591f360e4834d0f9a0cda468d28d27a5232646c88c911a10e162c783849193241c3a688e10b1e169c2b088c8920f148446448d18ea2234247dc57f0da523ce15183f283eb05cc0fa47b787be07240e6813d0f6d23be2b794fe916b0a8c74148678d060a623e2c58d0a26169a33ac1c903960f8c2f243f58392071ca8043478e12432a0fac72107ce4a920d3c5730ce905de74289a1068a271a046c17706ae07d4046837107aa069a0fac08d02ee0f541ed89eb05820dc41ab87c513ca1d2c4ed81bd18dd05de1a3808d07b6255c065834703ea05da1a3c35b2a1905de04683f5011a0f640bb950d11cd05de0bb808d07b60f544f5837107ea069e0dc81a682ef0d1c04683d702ee256c1ea83d712fa25ec38d816f07b2006c0128141024e219c3ce93d290cf0f541eb897d06820abc1cd83bf0f9e1d6475d83f5232d05de0bb871b02de02341ea83bf10ce22d44ba9577137922d6ab0871b02de02341df89692aee26b2433c9e52ac227420bbc08d07aa1e74361817713990eb633980d129310d1e04683d707aa0f6c1ec83bf075a219c4ba8a85137a246c4f283471335219e433808d07ae0f541ed83bf0e3222d40b7857f11de270c4bb89eb133e0e7c11682af0eb21e7436948ef8e96219a45ac867011a0f6c1ec874b1241219e065808d07ae0f541ed83d9077e25c453c891313b626541a389b48c4f157c75443ad8d663a3c04683710e6615bc2a9956107ae0f541ed83d9077e25a452b83ad11e626844d388b5014a05acae943ad920e0e6c38d816f119226344e88a19045a536a1a3c2af02de1c6caa481778f3a08420b5c78f251e0842046c08d02ee0d6c0b580cb0e3e1c844a9822192ae07d63a5894682ef02341bc83f882d702341bc8866811b004c0e5801b039a00840b583af18da0e3c003808d0c761cdc063416b82ee05ac0e5801b039a0fdc0fa417782d605dc0e5801b039a07d60fa838e82ef54341d6416b82d60fdc11083ac82d7004c0e5801b039a0e3c1fc808d02ee02840b5817102e6004c00d835b06a20d5c47388ad12a6249c3138933125e0e8438c895d045a0f3c1a345e581c60a5a1d6c953075a22b42af83a9125e0fdc0d981bf11ce251c754857f0f1e4a3c36985e5126522ee1ec83af25491f360e4801b004a07340a192b7028d17960e4801b004a07341ea8c0b0bc90b0e37182c28bcb07240e685e4899b4e1c0c39336859f1b8c601427f8ab65452065c0cb037606fc13f82cf020e26b44d289bd0ac2148498f87cc859f09fc16740cb837606fc13f80cb059f232445d88d90ac214843a6931f11c1032e0dd81bf036a0094009811704fe23bc0658a0913ee23ec428878f251e14844c082cf13fa25b44c283d3141d032e0da80cb120e246c2b085210e9a4c7c49040cb878a0e740658a510a42260453195c52bc61e742ae8791144e05f405084cc9303158418c40cb878a06d43a6855f2bc6032c5348a43148924362b085210b4d032e00d80250b1a146c2d385370ac2295c4b686f1019523be13f89ad134a23cc4de85610a4221443c7928f2b8a0c644d847cd8e9a270a344cc5112a509fe292827e861b04a4509427f837609fc0098025022e1f3434488ef073a041c0df89f7061a02840be878f251e5714486430d8d120f142b285a70b1a2914af18a4b0aba0c3450c490d8aca169c1c385770b1a29a436989d5146618b436180c913220f74a6b48ef804a004c08b88c90d13159434447cd804a004c08b81b50aca241c344c6c903510c362b28bef0cae51d2167d59f138d09fe2b28013004a169c29f89ad0d9253049bc41a9a74a133a0d3cc6f1a3e069ca8688ac834f072c60881cd004a004c63781171cfe041c79e838f039245c41ce816d055e006c0d4827f034e05048af812702560c344908e891219069e1df81c922e23cec1f183e7034e267c889827d04ee1d64167427f84fe0f641f38a0e84ff006c012814122be049c49083db11f506a60838025002631bc08b8e7f039630440e68f3d071e0efc0e49171038e45ac79d839d02da0abc2e685d70e7606a413f868910a21d2c3c78793251e1f843e8821105ae1acc3e689071226148494987030e211f360e488ef22e109fe73f8025002631bc08b81071e76071c8b581c922e2072c60881cd1e7a) (ReplayFast.packedGroup 6 0xffc29987a5033524c64988a650a9e294a4adc58b0e7d24c64988a870b1e14942d3856114a524c62c2852502de166c38d83d3130a1e743c889190aa6294c49885a70376236c1cb855d12e228a24abca35086e273a4a9c8c12686232a4a7c5890b1629024a6c1bf1421251e52c874d13f1250620083fd025e13a441787a51dd924fe20083fd025213a249bc1bd13dd24d61ff816f126a162420087190fce156c2af855301a20ff42d3853f0a82163c36187a10ed612543398a2d11c6133452c49358f3a1b0a498ca77037e282a497c3a926d124ae1da86cb1fcd24a628d8318924f076c811491f875653ba48dcea920a2300a48cc3ff08021f9a485c3dd069e52c2184c3990e320f141a183091e01239e32d92c091bb138426e91a291af08d404f40e581c60a6a009c01301c923360098956918f004c4ad48bf80262daa458c01312cd22b60098a828b53004c2d448718026268a425c013144920e60098bfe80eb004c03a40b5802602d210dc0130435005600980148f97004c4a64469802611a2087c013021d1e5e00989408eb7004c49a46fb802624c2362c013125104c600981308d53004c48d46758026247a2ecc0131231174e009890a8ba3004c45845cd802623722e2c0130df516ee00988d68b4b004c46644138026231a1fac013117d099e00988708443004c41c41f580261f2a0f6c0130f2d0736009875a8397004c36241c980261aa20e3c0130bb106de00985d0815b004c05641b18026104a0bbc0131095046600985a48053004c01440cb8a7a07b2032c06527cd0236339875c804b163496d401387ea004a00dc63f0241004e04689370036004c01280cb12a606d40d685c5115a07d41dc83b5203e19d4497835d02ee045c08391748197023449b801b0e4e1d440d88946811b006c04685bb0756254c0fa81b70441006e00d80cb126e02342e9894e8197071c06581c7115a251c2e2894f02320f840e441198036174c493811912560a8c1cb88e7078a0fac0e5879d251e1e443f8928907e6040419e85cc839704640e6892a838f239c1e283eb0036072c0e38c6d080a249c1ca81bb0b8a0f941f0892b1fbe0a8cafb83f30fe24a3c0e6c6c3127d006e4a981cd126e006c3a881bb128d006e0e6893712a6006c3a88946839b254c0e581c7011a0eac133863b000e07340df82208ceb249c49b82a30cea24aa2e6c5cd2bed032e065801a839310dc379901f03911a261c986888b8b17144a349a5814a3ea475049a18b1a146c5f7499f8a4a2fba0d8c1b10035266e1578758932b1294289850493230abc1a0942a931b1354ae040e78d3618bc34e40e581ce039401489352ab526061138045044525ee1958325071d25de15c94a68f4f17e440440d381a61e9a4bac6ed05760cd24b8c5410a7e4cdc800938692d31b2438649598ab6112c2994377877656ea126c25d04b2500210fc011001a051a0f5c3dd29ae08bc14b8209049a25a44ad896512ee0ddc1c783ab03d606d44bd887283d70f74a6b822f052e08244b4824d12ee0ddc1c783ab03d64b7c4ac895b12ca25d45aa8c0f155e25c461c8c3b07a6162c2af81072bc6579410f8c3292eb0f74a6b822f052e08244b4824d12ee07ac96f895912b625944c083c512ea306c55e897b18d6162c0798107068a0204900812302520cd437c8c5c92f70f74a6b822f052e08244b4824d12ee0ddc1c783ab12b625944b8c6db12e125d61e283dd29ae08bc14b820912d209344bb8377071e0eac0f592df12b2256c4b2874d12ea1b6c4bd8c1d157e157c0798081020e0d14af19201043e317a4c0c3dd29ae08bc4ad896516c61d345b086db16c925f67c4847a92ef0f744bb822f29ae0a5c1048969049a02b40ba838f04c61a724bdcc4f0b1215ec5b281b518c925de1ee94d7045e0a5c1048969049a02b40ba838f0756256c4b28975935625b44ec497192da26aa126c3dd0e461c8496f8725045e0a5c2e1824d0caa4aaa4b4c3dd06e60ae415d80ad1461256e1ee822f052e082438f83b912b602b40ba945a92b70ee438f83dd045e0ddc98b8a3092b30ec453f495797fe1b244ac414da2fe053484b495587ba0e0c15d8a8892370d3448d453d800227a2203c55d080d117629e845c8f8b0deca33454f8ac21f12092c51302490126024854e8c0f0d34303419f8b16067a45dc37d117524ce5308b0486f311bc4aa424d86f20932129c39b04a506161d0818486130f24184492586c2525a438c3dd10e118de0ba863692430edcab6491b87ba2492489c3412af5241e1c9942e91bb0d3446e48e5ac1e41da470c3cb202d23261a891e891770e2c472486785761ac22cec22f1e0914b62ab859b0b3a30e429689aa8b3b155c2ac81b9157914b62ce855718ae56e42ac8abd0a4e166c9ce852d17f63b9c0628c1b02020d144338c292bf606b45b14867886e407c62e877516c51f361d986788a5b155c2cd939d0f9a30a41e0839518ae56e42ac8abd06861b9c60d852d07e60a8c37f8c088a5b0abc1e085570a5a14ac3f887f3251e552450a8c0913162d8a3e6cc4d0de619bc80f893b0ce22d8c3b08c0883930724ab845d38772174a3dbc0bf1fad07360e581cd0e420f6c1c746b78e3e54ea202c3b708091a261e2953d1dd9175e19f82af2abd174e32c95ae823307240e581188b9b07340e394208b8b1d3c4ab40cba906))) (q (ReplayFast.packedGroup 6 0x143c369899313fd0c1e361898280130024183874b115606e40048307136222ac004830729821b963a789f8860f002445580490372280c18394c1009229221b2c587146d0c1e3a68a7685ff06e4505400991560d9402480090dca22e446a82ff14ba1a8450142ff860e155c38c840107fa0ffc2c986f10d422814a5985a3219627cc4c1867111fa15ec068816f05fe125246aca650d42282a45cc8b914ca231653e86f10b26012453b83fd07fe52cc2d190cb147a26744788671123a15ec068849525ea067245cc0490e321d4452e81ad122a22e41bb8a71118305bc2c9804907fa0ffca5985a3146e265c338858901a2246440c8494917301240d689150b2629c4a59829f0b4628dc4cb837106fa19c494a876112e5220e1fe83ff0af6123a372c365009229ec4558009150e06e42dbc7511421020e08086788013020ca458009145a195c54040098776020c0048a1f1f9e297a004ce8f29160eec0ea8573260a1c7c0b880090b26013479387b5034e12b49884307837227fa041c3bb0ae6115445c948b1d1e07540418a8114be002635e85ef0b6e0fec00485b307fa1bc42d188b10f56498c93092110dca0924441924728c60c1c3bf48b9a98207345238a59116719fc2d148ab86ca012446988cf118a22e445e87510e9e236c47188d50b2652cc378829f1166432c1b888ab1f9e23044d9c497037922e61b288cf11721a8447148b98092234c3a588db2ac2232a41cc7510e9623f48658a1086ef01242ab855b1441036e06f80db00510d961bb8365025204ac41c88cb115622e44d988bd2ac2236c80f874b11c526ce1b28129107222ac09588b906ee1d3c80f88e2907306b441c48b78ea21d3c543483986ee0d940dc812911fa1d4441c891c86d7294c3a58a5886cb0ddc1b281b906ee26f41b2836b10730eec0d681d512110dae1b5875113650dae0d6891c86cb26f44658365117a0dac3a788e286d70d9445e875111b622ac865883911a90d9645589c3139a238c2cb83d907fa10042bc84e9105e1f74ab0901f2bfa236c45c86dd0e32240c1b2836b18060c4c45b833d2bcd2736ab0874b11b5270e2ab89c2937b0ff4200857909d220bc3d2816f0a86066c1b385ad0aae26f446589c7917a270eab088da937b26f40dc89f8937b06e4a608a0a86ef0124469804906ee26d60d6891486ef01242a189a6809b0eec2b9804d034e014432184230be20dda4d9c1ad11f926c63a78a0a935b209436e9586934f06e4501482b902e12523c2c1230f09139e20083fd07fe1604247882b09cd240e20083fd1205265697a848e837b0f3c0de4993886e27224b7c44d0231254e428855f226116b620083fd0b59253e2c68994929b150c52349478d321af411048f187860f14478493787861332481c919284524065328543123923b62c587ec8a87161449f932f2b8913361cb834525423aa20dec0d10a8501260da81bd0092163c4868908837b01240de81b5120506f60da84cd0092248c0de891c899b012420083ff036a245c491942d0e36161c47681bb115605b449884cd1201241e0958906926b15942d346cd8566406a0dec74d037916b648c882709d106f60df81bc8633205423341bd809206d447e4049863206f40248525070e253218cc0490a4a0e1c18c454387fa0ffc2c492f703390c661e281bd009215942928543130a0c645354543837a06ec471839700921594292879d0f2229642d386d712e227145168107066106f629280490aca169c2c68541037a0f4c2a1878f251e16b44c289351e36195c52f45438a4a06ec0df80490aca169c2c68541037a0f4c366879f0ed2150c49a89371e36195c46a45438b1610041fe8a1f143604a42a149378a4a01242b285a7037e198c49a8971072e0e844b0493580922934498c6570d391b362d68663130a27fc467896f148e0e544b845ad930a287a0dec525009215942d3858d037616b498281bc8b5b162c1e9840107fa233c09489850f3e232c3b4854392d21b7427744cd8aba44c475041bd8b160f4c38d816f08020ffc2ae87ed12ce1e3c0948ea9136501264988525129e01240de85610b4e14fc2a0858f0a86157c2ad88e3099a28b22a1c94f0092149449881bd0ac2169c2c78a6b025215dc38c8967078a25320dec1bd148e1c642c2812914b2232c2af8967079625b44e941bd8ace169c2c78a588093253c0248129148e253c02481270252275c2c58525126205bc2b085a7146a24d44c981bd0376233a0dec5450a861c6420083ff0abe0e943f6878f1d5225c44d98a1f0b5a3a844b740498b160f4c29289310e32259c2a9855f0ab6169c29f85410092251c0de88c112a6235478d86cd0d7e22c434d41bd8b161494498871907a6259c2ad85530b4e14fc2a08947037a13343a689ee809324c438c858b07a6259c2ad855f07f60ff402491af0e9a24dc46581bd13f124de20a89371181012629289310e32162c1e989670aa6169c2a0853f0ab6157c4a389a7118210549c3933725d601224d3c525128e24c438c858b07a6259c2ad81bd0e9a27bc4d1c4150881251e49887190b160f4c4b3855f0e76232c0de8946929f14942c685a70aa614dc2a7858d12621c64292816f08020ffc4d1894f0a661e9436989d30df2141409193d314b1268e2c689310e32149414f86f1077e141409189670b1228ba4b3c16f0802) (q (ReplayFast.packedGroup 6 0x1fb43c781830142274c2878009009215641ff840102da1a844eb85790fda211448185a10dba125cafe89cb0a824cda16cc2d91392279cab089d285b30ff41ff86f3258e407c33785770ce20fec45b8a7d147a24ec4ce86c301a20b6245bc543140a2046ab08a4c8a871bcc963853f08ce0524337867f0cf6072ca72811888cf0aec7bc43fb91fa558c48e436d80921d443a7836d078a0f041fd88b7123a407c4f343fb87820f141b383fb08ce278480f891688cf0f041e183c508ce23dc4c5897e88cf407c379893b11e10fee00480490ab205b41fd840107fe2a044628a6b14b215e42b582c92bc21fb43dc863b145a2044233897886db01243a7875106d9139e38f930512c60ed436585370a6a194432289c10b4a0dec35887390cfe072a1b6c049118a139c467854306da29941a1850f13ce407c48048cf801201242ac83fb07fe2a1c540856b05921b5caf087b90c76271451689791d32029418cc3190f290db600480490ab205b420083fd0a86299428785791202432c80f86dd13ce561c481812b105e0db43ee83128a870124004840107fa233436b8a5f1372143c2a18e99122e1e3c4d690ca89cf01245298a59149a26c4523894d1212432c21485d10dba19c451794e709ce125c50d48c58092233c14f88a706e20f9446281d5149a24244c78fcf145e26cc50d48cf94b22a1c54088bd8592145c372c9690ca219141b2c6f50dd60462026c2350eb501261b28049009a280c3728a7b0e3600240b6840107fe1d3453b8a71117a28842ae87ed1022233a233c0a508cd233e02488cf12e61ee42b58a48919f00242ae804907f60ffc05284671492232e31d82c8917b01243728a7b009a280c538874d14ee5784524404d80921b9453d871b001205b420083ff146e161c45e8a210aba0134299878f0f4a06cc48a86c304223aa44cb89dd136e23061a49330917b01243728a7b146e161c38d800902da10041ff88c10202041c4db83a9117a29dc2af804d0a6606cc3c787a5122a257431686c3042202840648a71132e27744738fef06920acc9c080f2917b012445e48c180921b9453d8a370b0e1c6c4168a77117b577c538482d801205b420083ff12a50dde210811686cb0124372836514f5013602486e514f60ddc02646e580921b94524482983c24fc2372c0490dca29dc4668a70904719ec31c46e5809228dc41183e70b2e1cd497886dd0de219c43728a5c9047012448a8a370092208c50183c50012157c38c816d08020ffc2c487e712ce1e74361899707ca048c024829f14ba04bc4ee86f30a162522411c0090abe1c9c38c816d009210041ff86a114ba208c48a85850fda1f9c3c7879d146e257477686c3014227744cb92c70de60d44337814905e224ec2a089731d42288423c938b08f9208e02486a114ba10a486586710dba28dc372c0090abe1c640b6840107fa0ffc2c08823086a1dac0918fa1092910d6004855f0e3205b420083fd07fe20a2026c1b312290026024804d001229221bbc16f08020ffc38d88ec8013012402688d3136a01340248009146d01b61db80bb0325002602680490dca29dc200816f0b121c640048a2112b21e941bb88d30da627740dc8e7d140626dc1e288bc801301b4026804911a6002428680bd286501b6026804911a6061c03642d9a5ea1252036c049009a234c4d38049009a01b41e383c5078629ec48a8997131629c2036c049009a1b9453b82d9122a01b44678a5c80db012402688cb1442234c08989b7068a002428683fb07fa105499b95ed089a113c3cb81b700da10d492391af0e0e1384931406d8092013446980090a1a06dc03d806d08891cae2ca81ed03550b66026804914e2012402688d31196288408989b7068a1b9453b839f02021d344168a7b0a4e1cac460899711b61e7494787cf0fe20b641f981cf05461edc4b948dbab8a1b4c361895691830124a5986831276164c33786dd14ba2fd44ee48bd94e220b638c80490e9a29ec45e8915119e29744168a36917b01244608a5d0b0a22f2465c04d00921b9453b855b0e32232c52e88db122a1d3453888c114f5236e024804d0dca29dc467c0490e9a229c53d48cb809a01243728a770ab6234c08989b70e3228dc2c088bd122a20b43a68a7a905b1604024840107fa432c80f86dd13ba04ac4168c02917b04a44b346e580920134a6088d289df04bc776932f09dd0bfe38a86fb0d39013602680090a1a143c46588cf094a0bfc47186a11d2222f4372875111b51b962b586c9260a28aa17fc04d11961d3c3a589c6835f1d3c502404d809a0bfc0dc86e4809b0bfc52c8009035e0bfc529804d115626c62878a469327143c51a48aba91610c406cc3bb0b4604c40e6862f109501361dd85730a1a03649828f8f2916264c0268f270262069c3778715088e3a5498888ab01f2023c1ae83e10cde185419d499387f60ff42cf925e81b3264c2c9850d095a03624c9c5930a1a1bc47c792c70a0e0504036844685ff06bc00482ff29822a1c2878a65118a235217fc1af29820bfa4c1c4152bda11e217fc74f05fd22ae2878a590d42291a41cc40107fe248c4f6816f26b61b4a2dbc50f121d06be3a580091156143c0d78923121e1a843788838835f06bc3a585b7035e002428783e7053e1d444ff48b987ce0a7c51a48ab8ea215fc38c855702de24643ce81b91422) (ReplayFast.packedGroup 6 0x1a2e9f8868a8e93164c3a4468b935a1a2a37ec6fd023112ae2558a1e8a071ddc2814a21887a56d24bbc13712ed287e37e886694370894b0192e89433129434d8a110c26062a508c69d141f039c36287970e19282e50187169413393c3a58e50940711045018446940b1d2c7184a03808e571a4ffd1ab1cc527f6849909102be057484149f98b7a470a4fbc17525fd27ce0ed8f87253d01ae1eb822f263201ac219844693df2d943a58b6293db1a6c073869093d73c9c22449e997061d2c5c049e79a561d2c69649e5824606ba4f0c3650e29277613585f304c9276ea8d864e93af1b4c67649c78ede0fca230c39f073a2c5a22fc44b0aaa11844e3845e93ab0abc083954293a7379c3a58de893a3357c3a58d5c939f22cc4118118937f1e5c4df492d8896034449649cd939a1d3c3a88e7a939b38443a58e0e938f028495346198d96271c30c49cb888227260238446938f4f6c99c49c58d9e1c5a4e1c4a50a0201ec9db49bf8a2e1bc438649bd878e0f045d349b987820f0c67644918af6112c24b8490898f182c26349b7894a145ca6f49b58aae156458b49b38ab22c3a4bfc5170dea25fa061c421018611ea4d8c659059126be1cc8397169d25e60ba92d8816725e40598028935b08cc13549a7810205a24ced45f088926663a88e30932f15fc5dc46cd869a1b32330c5372269193e330864f023125e64bc8028836f113c0db499585fa1c1c17a42eb8e1a0bac38a42df80020b7a4c9c3c707a2576247cc537095a23e24c7c343068a353a4bfc4a50f2e0d9420f95ea92f3172c986497389561ac24b5c01f095a4892060c00f023a069a058c0b10181259e32c92a292c315547114957976e1d2c5da49538d063db24a6cbeb12931d2c5f44299900e10ba0f2c1e50eca088414c47bd86f21ef22e2c5c51275250600c800d023924fe2d2867f04e9249e00f80f92835248e1dc81d486430c8414b47c78cb21f1c32f89468c731a0c31c94b30a6a24ec37786e91232072ca72491d8cbe169248cc5a52bb903060608028922f0ae401449158cbe21c47ad86750dde5772487c6e90ce91eb61dd8fdf0f59242607e92989207380c3a78e7092033a2c34183e51df61d0c37483f491fb0f74a4848f78d8637b2478c41908f523b62bf857b178d239e1e383c11b9d1d96391931680131d9400440218e9a331a004c00900411d96004876480170024005475f80121d7a2dcc0090b71238e118875a91b71d3473848d581de089a1ffc69d0c76104c1ff48d3824e5792467c5250e2d23161d595069173041c6bc488387c606aa437c563070920e622086171e4120b6291844890330f2460148118ea2380a3dccd851d322cfa3aac74b168518162ac8b408b6f1d2c3a88e068b6b38143a78e728b674fb474c45af8b1239022d6d2a304ca009c15d853c8a671d2c73744ef8c762692274c6ef081911fe3ce879f0eb21f64aa84435924e1c52200c63f134902461ab809087ff51fc39743fd8c760bdc0e7825687f715f424b844b0d860344339928486d75534369432181f601e40a343078c224fc44b142d98e2a1a748ee869b0c220fd2166c419089106f630b8434835f1be419040498da24d1a004c1af037a0b34024836b05b22a1c1838719001201242ac89230afe20b441c8101020e27141b6c6d10bed0c1e0d981ae85b30b3402481af0e960b643cc804900123a644df840107fe53443ce864113ce06cc108891c859b06bc0de82cd0f320b64ab08a5885b30024024855902da10041ff871b0afa14ca166c1af2ac200240248559149a577c50d8ea112d6401475489ae835f06f41b68009009215640b6840107fe284438d857d0e9606bc3f68a0b0f1e27e4004856b2bc21ee44f78ea112c106f61b68049037a15e42bf857b117223f4350890e837b0b64166836d07fa0c1c0de871906da135c35088d5119a27e20dec36d0e760b341fe83070e321d54450886f08fe0fec0de88fd123a558448443fb93fe2994ab08a46837b01242da89411dda0fec2cf87a1037a1dac302888288ff27cc51e9561145d0c1e00480490ab205b420083ff0a661e9423f86a1053e23f44f983e5060d11fe004816d009215641ff84010a661e9423f8eed001201242ac816d0b6e04ac2d6447f8da6243a1fec73b114e432c377843507fa11fc0d989fe88ff00240b680490ab2246440c84290ce2432c36e89030b3e220c4c943fd8b6616bc1fe87190eaa229442d8621205510d696d932300ee200a16cc2cd06da012450286a114be15e416c86dd025610d44088a7c87f701242bc840107fa13ba16cc04906da28143508a5f0af20b341fe83ff219609d448b867112823bb451c859f13290b361b68009009215640b6840107fe0b6438c8727074a0fec37992c7203e10dc33781490a8215dc33887ed0a6624643c787a51032209c0c180a109d211fc502891714721b0c44184971332288c1788fc1059a4aca23fd2c70aee150437981490cde10dc1f0867f0cf611fa274c04906a227fc47e850f127d11fe00480490ab20e941ff84010e3205b43f6878f03062464413888b108a22dc38786b30e5e11fc08c84e9148d11fe31d80a1001201242ac85f50e2a11fc28685a108b6286a274c40107fa25d409184e90a1a1c5245bc7970e1d0fee004836d05b20e9438c80490ab205b420083ff13921a844eb89cf0af2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee23c2c3512a0e1be43c24bffaac256925fac1b317852ee61a8871496d706e45a64b058d3a02a44f64a8799c63a645714a8583722b9a541cb8b1d322a62540cea1154529fe32a8f2e94fb06e455246d98c2a3e6a0f3c6d9022a079a53bc3af0d96258c802887506ae0dec902450392663a8464545018a061402535cb751d422a92514cb711d422a824e4d5610d3a1a6c32893c5115a22c44e48422930706cc05b49598ad2260a283c71912b1032e2f980ca849b0004126420f8a0e083a4eac497145126fe45989be85db0e744ea42df85da0b7a49fc5c7127d29a62f181d6925f0f5449742cf879a0b3a52fc9cd2659294e192956e88c30e4c23049bd878a26f24b3c3b912cd119e376846693e308744f84a1b867e57fa167c12b059d212e0e6884a80eb0ec403a49398b0a24e24efc2a309991ce61e183c516fd124e1e089de816f02dc2498a1b0e9e1d4471887391c69286e249874f016e286c45e87391c45286e3a78e33053e0dc44e7c1d51c3d02de24980b7092e273c3a787511c9e394c39cc51d0b261bc439c870d0e2a10dc459867b009e26fc1ae8a03011e10cc224945f1435273e05b849709261d3c4e78e51117a38fa4e7c51d0de20a7c1b881d5139e38ea524c74f0ea2229c7294493892602dc2488a4913a629dc2d14a5194d2168a524c49714d629e251cc1072bc9258624b8a7891573a8464944939156291424941c7876a071c39948ab816e124c24b8a70892702dc248cde501b3125c6f840b7816e12443a7875101b234fc69d85a3116619ec4df8d2a81b312443a780b701b22942248c0b71472341c3a58d091a0a168c459867b137e33fa05bc0b709261d3c3a88491115638d45f68e53139a1b0c06887a10ed628a4496c6710d3522ae24887510b2622ac37885a312c222cc33d89bf1c4224b471e49618de2164c718892d1c9d22ae5f485a3116619ec4df8bd689231d3c4558a5312c21d3c52f88bd1c46143471f86c301a21e843b58491084a29f43a78e3f148e29224b0c8ab14a6297c45e89610afe1684422928f0d8638fa53eca031d1d297e7198e650d92248c1648e8f19a218ec4d28b4c94a72fac45e8bd89157164c21b88ab0afe1bc414f837103aa294c45984e7039a569452f8db31ada2c9ca9a86d294bf1b0c496879d163654bc6b04a53853e0dc40ea86f10b26387c4968e3a939f1c343638a529157166c52f829f06e207545ea4493816e22ac4e794c312ae29e44e986c301a2112c3d0876b092619c434d89cc94f736943a58da294f337d43a58df2939f02dc2c986f10b46273c535892d1bca29de459867b137e377a535c5a31bd637c4534c8b30cf626fa4e7c5a3176622cc33d89bf175922ae4558a451bc922ae45589cf14d629a41dd81d507f637aa53acdf114e322f46f54a6b9c2222f46ff49cf91560a7c1b881d51bbe1bc42c9892d053e0dc40ea8dea915702dc5d988bd1759036605b8593086e1bc414f8371281a3a3ca4588ab1fbe1b1c35e80d9139e078405d88f98a3a23e2534c0b72819299605d8f0e934f04044d34a63811e111a52fc8b3039a070252ec6d31b2d296607980bb0381295e54a8ea9170d294e35e89ce949715ec2bf8baa93e70d0c45a493d9d423aa463a46cdab9a2be205bc0b714961d3c3a886cd114e34fa366c0b70ea21d3c52583c3114e38d472985550af624f466982a313e63a0c26683430d9924f63a78751139a165450c893d13e706b45a7493d8b421d443a7859b127a27cc6ca4a198a1a286473349f3908e1e44ad880a11cce1b449ce835913e51b366ca86cd1bb5292e05b88a70e9e292c528cd3d117a34b2525c0b70e9e229c5258a4d9c6622f47114a4b816e229c0d68a4a938f16844e3884e949715543a78a4714960f0c5988cb505462694266863b12c635da525c8cb117a292659d8555078632fc75f82a30c7613344b18d8091972d3466888cb1cc9291e3a789230cb2399251bcea91b011b965248d06816f06b437280b71be6229c3a58df4816f1b945258a37148e15ec2ca88a71482129428b80b70e962c642a48c9e816f112c58b8e13193a3a843c78895102e02da525cd07114e29263a58d08946f1b9451b8a47914e274a51bc595146e14344538a4114322732520cdff0e9637f251bc44b0af6562c2ca85a1108a225440b88a7146e129428b80b71c262c642bd958b0b42211c4098791127a27344e886d110a20404268840b288e50f205bc3d10ce61cfc24786dd016d28deac588a70af616844238845102e225422585951bfe0f44339873f091e1d2c36e8425162e534424f8a368dcb06b43728a41148b22f46ef4a419bca1b963728a399a0a28d645e8cfe8dcb28d445e8b0f117a19646f588a70b2a28e428686e5192a28f6a238ebe9197232c75f4a39889615ec2aa85a1108a211c44a88170f223a8464f83d10ce6534439f848f093e1b742128a378a3a140251acb151be228d464d8ebf0c760b246fd4a35877228ce0ea8dfa85331d7c14c46e58dca0b2232cc6590d3928c628e870c809f41c43678118809707c4027804b034d28be28e82d88a0f0e9c9c9831f0a0d18760238422886310c430e4a2d8a3a110230ec6f50c3928a62bd93548b97172c1324a278c2627b247cc5070a024e8c25288f8944b0f2448d407380e64b9a511c5352795287e1c180ff0b9526b6614874b1855) (ReplayFast.packedGroup 6 0x1ae0dc80b703321a84035862d0f0a23a6ab08bd48f8f125c5e5478592922fb2316c62d1696558459b462d87ae21d431695612ac635f42bf8e990f1e4a3c3698dc28c5b0f5c3508e7b0afe21d46c88e990f1e4a3c36993d30f0a375a035c0b707ae0664035862d15460aa4545462d80d602dc1eb8875033218b41d795612ac60aa42aa80b70f8e10d43c987d1171a02dc3e38b9f05da1acc398863b16da3afc5ac462d87ae21d43508bed172a15f43168ba5079a2f3424b88af0a1a24b4474462d87ae1a8437c83512a0e0dcc19981fd13dd01ae05b86a1033201ac3168b4f2ac22cea316c57f07ae21d435085550c5a1f1cab0956317ea1e3c94786d31b8d18b62bf83d710ea1a846ca8e990f1e4a3c3698a2f1bb501ae05b83d7033201ac316956105522ad2316c57f07ae21d457a8a2f160e0dac36e851d0d36039c38686810f2e2ce2035c0b707ae21d403587c72ac2558c154862d1a8e08443ce87911d4231ea316c57f1d321e3c94786d31841117e4228847251e1e443698ea91d4231ca035c57f016e0f5c43a81990aaa2ee40358b670f1e4a3c3698c8d147a36ea035c555033202dc1eb88750afe2ee461983ab123e313424b85a10a1a01ac3ce879110263aa422f840b298a28446bf406b87ae247c31680c900d530ce4228847251e1e443698ea91a992ee646286f906a2541c1b9833502464f4c3ce879116cf3aa47508c8094fb1e4421a4503908a211c94787910da6140a51bc57f115e1684aea8d4a8e531a8c2d044359d523a845b344078c8236520ccc0b707ae1a840cc874b17d621d46c98b4d0afe041c74c878f251e1b4c6ec835105e233442038e650d6654fa0ccc0b70e9609e43508199154a2bdc2bf843515a628bc58486d306d61e7436e888d10821474aab44358d4215544628b091662049c1e584970f9214345dc8b3a83331d2c3508199086a2dd4232c63f1d7e2f3a21ac2790d421d2c0cc8b971d321e4c3e88795102a15541d5822f118a0bc453e8ba7067a0d845e782ed2856112c24b8729039e54b4232419984f21a842aa857f146e2fd43c78791251e211c0cc86d3191e18fc75f8dbc833315fc35083d70aaa1be41a8950706e60dd419983350416048c0cc80c9053a19f445b8e3f092e10d42d04bf59d523a846414a378afe09e43508555075623141638983092e16842868bf50da61e743c88813146e117c205869d298a283a5facdc717731a6c582c69d0d02283a4c1cdbd1aee218609383cb14710b1e4228847251e1e443698ea91a9d02de05b86a1058e02dc43089832ac234a24c1c0b7130621861638861150b34f43a58d3a90c30b1c05b8bb9150a2c1469f81b3118a27a467c857f0796049caf281070a3a21846734bb9816e0b1c3a58bb903722b925dcc0b7058e2c143a581b3118a27a467b82110f3a1e4474c851d19ca21861ab82d8858f0b1c05b81b917fd10d62868bb8858f02dc35080b7086a218416389fbaac23992430c0b70d4202dc4c18435886a0b1c05b86a11c6a06e45928bf5079e15fc4308db10da6049c3ce95e50f22041c04883a91ad521861ea86f906a2541c320837313f635aa048ce9910a235ac7118101012110d616380b70d4210d443081b317d5218605b86a1086a0b1c4308c3284ab3a840528254986739ec1e7857f02de334411681b9169a3a845b5878f1b264a3c32086d31bb12dae1d1863f0e323a84052878f0f2a4fac3f087bf24e521861e786a11cf60eaca83857f1bb21b4c093879d0f222234430835710ea0dec1be81b904d62d32430cd931d522daa21ac435016e1a841638b050d420eac0d988c517da2e9c1e48a7d06ae21d40dc837b154a2f3c24b8c0f0f22211c430850d05b1303e428933517b129f646281b307561a845cb8a7d073e2e9c15783410e3205b474c942b0f1e1e543c981cf0fc220543e8822b05da099439480a11d5e2f3a21ac0b7058e1a8421a823d160928be28e8bb8886b1a8421a869b0ce21d8c7294435879e15fc3508c0f160a28bc21a426b874a57944ae810101420be4a8b826a982324b43b144358afe1a840dc8c11086a2bdc1b5851d0dba4aec55f44358afe1b4c3ce888d10261e441e781270f4a0e94af28e991aee125c21a4c119a9e2c24754878f251e1b0c6de4c0f8d420f5446286f906a2541c32081b906e6320c56989fb866a041c09195e493930224112483d892e22ba3b1c57f10791a8e24b8e52886b05bc225850713f619c434c863b0e5e50f43518762858f10d43a580b7058e267671895611c3d0b1e39d80b7130602dc0d984350e962f0405b8e1923ee1b741638c428653048c0938daf07aa1be41944435886a1d2c05b8c0f06b62724ab095630a3a023c113822908222672607c0b7181e10d40d9956116c20fec71d4c0f886a02dc3a589c9939206cc4a449c987f6393a21ac0b7037202dc21a873b130714744e44435930602dc3a58c0f086a2f5c1fd8e3c945f0d5c5174c0f981e2a8c5e68a3d16e5303e1e8871b02de0fec6598b2f045a3a841d0878f251e1f8410893d3055a36ec09183d50df20d4419a4435918a145c1e88c0f15462f345d2867311d22e541ab843516c523a62be8e990f1e1e4c44a87d10e7e23a41764c0f918a0fec5978dbb04221e743c88ea91aea0d5c21a8c4c98170f4438d957697ff2ffcacc4c09ab3222f4ad24bb98df2)) (q (ReplayFast.packedGroup 6 0x1f5418b8ba5059e2e52203c50f0aaa2fb45a78e530252125c20343fb8a1e15541fd88450b42125c5e68dbb181f1a6c18b867113071e8c44e936287f74a3c44a831717022e945e6867326c509aeae585551c0a2d047398bdf118a3734369879d0f223aa46c382791a620fec722407580d61d2c03a826b03721e1453c81290a1e155424b87c9079e0f2c68481111b4909ae0dc8e0680eb1d2cae58075193d091e1a0824680eb143c3a5855504d6260c316878514f204a424b87c9115e0f2c6af80751b49260e28788c504f2260c5528bcf107a2e5a4c1c50f0aaa04a4163849713062cc2163c5a10f920b1c1e58b0884d7143c3a5855504d61e146848a79025230261e784970f9109ae28785550756231460485a1092e2f3c5988d23130604a465183cf10ea0d5c3ce837b06fa1e44446826a981323141d58845108e4a3c3c88ca3154a302443a835706f6303a651c6d32b46261264fd5cb1c0e2d0c5f088c51b9e0f2c09395e5020e362472d8c9d86ae323636887d2880f1f2445783d30796101c6ed4c7382562e922e2c8230b8a1944966434b869651da637c67f023131b62e88c578caa1a72580c3eb2819240634189010cde3cfa40cc12b10312a7624b8e42917322e459942ab86a22324379866f1222185449d80231f361c3ca5e808f0555117e2aa884508be4a3c54e88fb16012b6e4228847251e1e4456d49c1892e2cb2326c3b10e421b2c4b1865f0c9a270261cc12b18712e1674c8c0307922b62549ca931d522e12628cd911d322d2a56dc2310d862912201ccdb020e2b6a118cb291d5235ba101c0bb0696076c94f84030462043c042820328f1313e75f8e4698132a947548b9691c7339c74c8ae685cb238c172404d9de20d3431992f31f0d004e1a981fd1302004c4b2804d297d2e3eab08d7c960b143ca7c42c7908e1e4475482c7172d29f6ab08d2494e3558472b4a4d99be22bc56f495392a6123a522ca9d1d522e3a4cec4971bd9265e68083fb1bd9254e27187ec8b9b119c0e5445f908e117c53e45b39e6208821c6c2c9065325a4328864503e901d62e6838d00e902de2bd899680d701ac05b94bb06521d3c3a88a4d1c690ca605b94bb00d60ca46f28a4513a515f67548d5086530ca403586a11c6601ac194874b13390ca60dc81b3016e254c0358329164a302413c8d6b1d521e3c9478bc30afe1b4c5178db0865306cc2be80b704f20f5c03585b30e960ca41548b57016e09e41eb82a92ac230240358b1b11961e3c94786d3183d16ce05b827900d6558c3a5832996462f041948d690b664f4a524cca92982328a51eca971d522e22465cea91ac101ae4658a3d00d602dca5d80d9892e03643a78e5080d702dc51e88cb092e01ac52488bd12a629c43a78e3e9493254c5248a7892af229c52f48cb80d602dc1f180e323de04ec09a81ad147a255c2cd94bb14be313c5828c5111963942628c74f1bf5313e96f80ad07724ab40134a3d836601aa279c4ff09e61c32507c6710cfa283a50cca19193e1d446694a198e9e1d2c64e4a0f8e7e1e5caac495780d602dc0d681b312a6255c5078a190ea2313c4a98a3d117a2cea51ec953117a28f471f4c4f9ca628f45a74a199bea2c6475f863b0c7e37fc1648e12941f254c3a78a0f143222f45874a7584421a6a50cc953141e1d3c51e8a74941f1d2c3a7862d147a37ca4abc3e301c647bc09d81350b2a06b40d982c512a6155462789570ea2283c66988bd197d283e3a88953045e291c05693191ca62d3c94f8a190af622bc6ca495792a6327c6198da5163208bc96f80ad12ae4c64340929f13a20d0415788af285614340e78dff141e09a2627c3e301c647bc09d8135024606b40d982c512a61d3c3a58c4f193a22f464a4c4f8e961d3c11780ad12ae4c6414b862d1b464a7c0f983cd13a23a641a082af22221e3a61cc34102c907760ee8228986715ec2be8df4960b1c7c2ca8173094a145c2b586c90aa228ac26592cf0be218c43344967811e03ca4abc0ad12cd203e06494be8f8b33443a78c9a8bab18b43a88b4e898f1a049b7419d83fa52d419981230baa1f12035c0b72976255c035859b033a297c1dd81d51bf61d3c732419d833a255c03580b7098e02dc2bf8b050e9e1d445ac85550e5214344078e66960b02dc5ac857f0aaa2c14610c9610b412c162868a41101f15b4252869b160a1a7407394e0833b255c03580b7108a4a3c0ce89490afe1b4c407874f250e29840918a6f8df2142c634480f8b36297c352c3bb146506764ab806b016e0674263cb590f090676422928f016e166c2bf86d3098e0f143a78751033a03243528ddb2982371a352cb5914de21ca263c845251e15fc36980b7098e36943a58b591b45131e5ac8a79092e2d640888845251e15fc369816f102e225442385550896203c38d83d327a61f9c34d8671091e1cfc35284c6901f112c2bf816f111a204c2aa8e13193e1c6431f88410fce50f4359849f0816203c520420d841a0a6a5dcc22f08092d660e689dd8d021a6a088c3dd02e20edc11780bb254627743b283f504423f2a085c1110216284606e80e1005116b61ee8171076e08bc05d85ad25bd245e1a981fd2c391ade1ee8171045e231c35b8e8101ba038448b495780d650324a4cbb30e9e2faa3c2c9570e9e1d445f6462d962e1d2c58c4075869a01d20cccea1197d) (q (ReplayFast.packedGroup 6 0x100c1e586d32bc628343ce87911ada1b7c2cf44039a8a230c6764231aac229f471b8c1117a101d60358075028a1bfc28785790aaa08c424b8403179a2e2c54c84071739100e45c8cdb19da100cafd48b9825205bc1e7898511722bf45978aed0e320e7c1a082af164e237e23f8523233922e64c2879d0f22578c7508c790d361a74073867f07ea35b443fc7970dd220f6291870c8463143c2bc85550b422114423928f0f2208c440a8a93025610d45c08a8f048e2dda21ac5550a1e15e42d088470f222a4c09588490f1621143ea83c9086a2a441a082af02ce0c3c04081f315160d6c11344358a1e15542bc85a1108e1e441ed8435115e247c5a848158a1e15e436986c319aa22bc56b4231908e1e44422928f0af22a0cabf89d680eb1bfc2aa8231092e1554118844b11da01d4286881518222b7c66f8cf110c234c240aca450f2a1a6c34e88150cfe18ec9038f208463391459482311b6a2f1c6b78d1b0e320e943c7812706820abcabc448f801201ac2cd848f0c820702407ca4b0aaa2ebc6f68d01092e252a3f6c6f30cde24ec33884648e3b2c446ab883d1bd9167e0838ea118f1123e2aa82ab14961bcc337893b0ce21194287848f0b42125c5868bab1aa6230c67e448f908a211c947879114ae26141e78ad91d52335a232cbaf1bda1d8c68042ab918a0aaa213c6db10fe250a03ac8ed149a2b6c2d04009801206b4004806b037201d47ef8d1f0f0a04a42878555084e123c094850f0e960f4c6d186e31312127c520845f8a462ac2213cfdf1cfa290203ac009037201acae5842700ea117ca608bad1bfe143c2aa812907a60c5c3e4879f092e1f64232445f8a1e15543c289d10252117c247cda50796313222fc74b1b66368a03ac075001206e422f94c108c630c222fc06b00ea00240dc84270a1e572c2aa8a190f0a04a422f8e13148215b461d835312c216843e4848f108a211c1df83cf251e20944468d09108206740fe86b30dba4e5411384eb0ffa3a5452d448f8252143c2d087c9108a0f3c9478d09101e3ab222fc1290a1e155466944279c0e347c5d78b59132d0fee2878b0518e60592004c07500d600240d994c707f6109c22f86d7161e143c2aa848f108e1684250c4971bd5123e3c88ea11929117e213806b00ea00240d983fb298e143c2aa845f16322ba42478af9059e1f6c3f785a1092e2c32247c463155d117e2878555127a1e3c3c987910f16211c2d0849708be123c6af8da5020e30e2247c7d508cb36641678d5288bf143c2aa893d0f22211c22f85a088c70d4c34d869d01ce19440fa870f0d7a1eaca5c445f892e033c6f5442780d601d400481b307f62c4464b842712c618ec75f8dec884f01ac03a800903662c4464b8ea10f22211c3ca8815014a0feca63899d0aaa166c2d0850d02f61b2416480cf0e2e18ec1ae8463011e102c22443fba98e155450c862d1a3e02941d0850f03061e444238c20801301d4004940c86531b2c4b1834d0ca2191406640cf8592148c19440cd83ea1c3a004c06b2b96002406795612ac60b2c72d8bd90a1e155409482c7092e03343ce879117ea2cea067d56100d6558c16580cf07f62a6c2aa84350f1e1f545c682cf173d0fee18b879d0f3e1e443ec83fb1d422bbc1678afe87f72b241e985552bc631ea165d5632ac209e43658357120a29dca2f871714425422067d563028a558408d8bd12ac222e4ab1845f196e033c2cf8dbf024e458a067d5610aaa168459984972ac63a843c7928f11f636d2004c06b07f6572c2aa8a8100120ea413c835710ea19041bd83bf019e2dd45f68aa5170618fc052822d27d61acc64f40cf8a1e15540948ca30f921e7424b8791111a32d47508b4f10821a7435980e7240a5514336400980122dd45f68465154900262878555025200241638497019a1e743c88bf5166103367768dbc8013143c2aa950707aa0e441ba8009092e32d4598812917ea1e3c3ca928f0f7e26141b18d771ca6028e052863f27d6095c08382cb0a8d0026094816f0a1e15542d087c9108a211c1b18367079e4a3c40b8791102622344718ead17ea03245a78af715a6237c598829d0c7e210422580cd019e19c475787ed0e3a123c05184a1084e0022540ce73198e2d0c31f8c4e87f71d2cae58d4715020ea432083fa993f0e841d495bf05f2073c080817f0f2a1efc12b4a818aaa1d2c64f8a810d3a039c9cb4c9f993e1e3c5b38aa315ea2c1c6d9c6e306d52a0628785550e962a042d0849706a22f341e983170f4622746bcd1f50d352a064228847251e1e4418b8a8116e5351e6628bdf16823a841e9878f251e22549e988fb024637341a8950707aa0dcc19a86dd125a1cfa03ac65900ea06b46bc806b00ea06cc68f94c70c5a351c6af85551b66143c4b0862d1c26166c2d088470f22214408085dd10e536ce3688a409af301ac03a81b31a3e531c0d6862d0a1e1554610874b1a8e3574422889514821b441728da326c619c400e8d070ce629e2172c3b102e60f7c1a682b328ee4f6c17b8fbd1f720b7c0fa82e49a8f143c4b088ae9a3f16dc70244078256091a135c12b123501d632c806b0aaa01d413584070a1e06e43c28e130252334e1e98c4d92c21f22203c1b91c0909ae03a806b0b3609ac0e0806b2b960eac462840707f7143c2aa83fb04f253c464f88450b42125c6264c9fa51e) (ReplayFast.packedGroup 6 0x22bc4238d950f221b4419881010bba4e72004c009035a006a004c2bf024200242aa806b162a380c64d85790a1e0c9a15fc2bf077204840048a32857f0484004855500d6028c2bc850f162a0afc64d83279d421e444238348857f006c090800900d62c546fd859b14be407c6d080a30a1e383c09582471ab615e42aa86d10692211c3c8885102020a862ee89aa84af3afc72141218366006e004801b03722ecc0048257003604840dc948b1d1e17bc1dd817100d60afc33486330c5e380c24881290a1e15fc39085550b421f244228503077e0f3c947931d071e3414756832705410afe004801b024206e40358e030aaa1244094850f0f920f3c1e58dfb1a0a1adc6d041218012095c00d81b9176601ac05181290a1e15e42aa8e0f057e16fc64d863f0242140c1a4c4910b410486379866f1be21fb409042bf8012095c00d81b9176601ac05181290a1e155415f8da1079612443e442bf8af2155433784911be219c42d083670ec621146828531019216b200dc2570012166c00d81c100d60d24303857f00d60afc366849708be123c3ce8791138255842cf46df867a1022366c50f0afe15542d0845f0a05181e0358a7088bf0ebc9638fe70cde14d436393f729490afe15f834997ba1f1c550850f0af222bc5c986d717a90afe538840907b6155415f864d118a1c7215fc1290a1e15fc2d087c9108a211c1e783cb251e1e4475680c9057e28fc36642bf8692231c543401b8012095c00d940c81472044702401b88be16fc03582bf0a1e15e42aa801b14521e4442387c70b41006e15f83db003621d405143638cde145436c86068147125c094850f0aaa270436f8e4f196235cc1d087952bc61efc1b180a28fdb19c41b3401b8a1e15542bc85a107b6140c379866f0ce221d428785550af216844238791025231443b28b2d159e0d9c00d47658aaa16844238791115e3a8463f445f80d60afc28788c5110a117c5508be91726101c5d1445f8a1e1554094845f0e3b15e424b848f0f3a1e4436fc4970aaa27047548d728d9b24cc7548d4a891f1b4c6dc445f8f920f3c1e58cf5126609e451b42bf87b62f7422f848f153a0afa247ce6f167e3a1c66142bf8afe15543c787910f324a3c4238893057e168437983510a1a1c443598e6f1082330a22fcbdd118a21d415f93ed0f710afe2bf86d31b95095e00482bf04ae0eec0dc8a3284af01ac00482bf04ae117c24789fb1c21123e2478555062e1e743c886cd2ac21b5c49e8b148d9b2cdc3c8859f9d4232ea299c12907a61f22250c1d51cad095e0358009057e128412b82bf092e14ca2bdc1d51cc9152608392d08a670ee40ea8e3a8943143c22fca711205095eae5855508be095c247c8e91291095e2aa81290b421f2442283d307964a3c2478da504ae09e4651448f877207544628dfe88bf572c48188c50b4221149478dcb11f62f7215fc59b14be06e403580752b960afa163cb4d0e962d2a15fc94d0252143c2aa82bf1412125c2d087c9108e0f4c3c88b4d1d42334215fc94d0252143c2cd8a5f0aaa0eac50484970f920efca83887504af1f241e982c680eb14cc738400980ea002412b8f8f0366432c36e84290cf6262c2aa806b203e139c466891d2b520afc2bc845f092e168442288470faa1e4449e86cd15d204ac5c2445f99fa2c346a9859f1b310afe6f6857b0e39095e03a81ad001201d4214867b00d6407c86581bd036611a47928453024616944c588650dba165c0b987210aaa166c636845f0af2143c15f84a10b42125c67e8b0d1be6324c24780a5074218fc11687950f7e095c61781cf06b2088a250c845104a13ac24f85510aea106caed448f91562c32234d0cb085219ec23485a4857f407c214867b1316432c1f381730e4201ac1de848f1e4a0afca0d448fa19610a433d85a500d606f4234c80301de04b6096869c88bf2c446f68c970a92381221ac3a50c7e08b412a42d58756463203ac0090dfe01ac004807505aa10d42a581450372100c287845f1756125c8d985231759117e28781b90aaa11a41e587c9092e123c36e89891bd6127c22f448f8aaa143c1e587c9092e1a6c33d867f091d11a62aa8ce918123662087c10f032510d60dc843509ce381221ac1b90fda367437f81b9175e23ec3d28baf0afe05bc2cd8ded101e141c286817b093e2ac216ac06b001201d40dc843508d2051425086ff05a912860dc84030a1e1554411948b0ca223340e685a5175a19fc3a183bf09421f2216ac1b90806143c2bc85550dbe2eac5c38b9916f22ed424b8341055e0f241cf85a1108a211c42487d50f9e1e2c601830f02ce1b745aa81f3175a020411281cf05aa1acc41e46df8a1e155436f849724561f2236fc16f0a1e33f46a98d991be60f3c7768341055e1c641cf88df1bd511a60dc94870dbd030645f867f0c6e11a40e587650f02030411d46df8de619bc338867b0cfe1b7c2328bac8dbf123c3b1846519fd123e6f584658f2e20f21b3c16f0af2155422584970b421f244228367102e254a21acbaf1aae15fc3f68d9d06d61b7449d892d08c901d6004859b00ea22140e04075891e00242cd80750381100e0958129173108c62bf886080eb01ac2aa807508120cf431c82310af2143cab08403092e1684422928f102a10d454788af16ed100e5e2850f0af215542018b268b3f04ac51244038252)))) (q (q (ReplayFast.packedGroup 6 0x30b224bc12b02522e6a118ce271b522c745de82311ac5071e41181c7057f16f415f4427ab8a56544c2436d820e358215fc67f117d03663418426812300240488e330122002406c874f1bc90136365804d12c5036606c83af012200244e740d98012024450240cf82020db2048c09101b2002406794c11c45036600480cf1c6a1d446f481b90121033e04880d91fbe02440d6809101b21d3c00480cf29820afcab18dde857f2eec18b8d610f3e1f641678da6819f1d3c048800900d6033a06cc74f012200240dc89d2819f06e46f0409181220024035874f0ea238a45928e35019e35ac36b8e22819f143c1a28e99020e1e4c3c887750f161fcc5e18327025636c40678cab0a06345c0098c44819f26c47114091801203640488009019e06cc4e986d71bbd091e10f9338819f033c04880090366274c6f48d51048e1e3c3ea82cf1b2e125c1dc82be892f07546ef42bf88c630b2135c2350051091e2be8b0a819f0244004806b03663782048c00901b20024123809117522f0c165874b17810246123800901221b5c1658dde8123091c067806b2b9600244e983a904f219041358e3519461e743c88091164909ae18b874b0f4636bc44e892d26c5091e0678009048e2ea45e18a3d17121d2c3c78bc10faa558c1678b9a848f033c004824704d62c2cab08b1a84d7002406782470a1e01acae5826b1bd235acab181072bf636c2135c3d3062e578c3ce8d510f225584465424793a6091c592874b1645091e094850f04d638d46b58e99020e230c123878f0a8e345c6d8928f067a3ab497c8c45054303241ba896484d70f4c3a595e31ad103662ac8bff1615033e03580091c5237843a58e272ac2386a004c0d9035a03640358009019e1d442aa826b05420eec0ea849712722f52150c009019e01ac06c875104d615545f4856b127109ae73783bb094103660358009019e03643a882bf07ce14c413582a10dae19342bd859f166d15ee28785790aaa1e4442385a1092f125c71d42a18a1e15e43a885550b362d2c15085a10ad7125c72742a19cc61b441f588470f220cc475081010542333a135c50f0af2432c36e8555203e09ac2b58af3126604ac3fb87db0fde27042d0456b8ad6125c71d842921961844164862f0b4a17c42918f208ad7143c2bc88af0eca248c6be426b969636446eb83c104d514c60358009019e036415f90cb0dba10a433887511cde407c6e584930a621b5c72b4531967e15543dc8d850f1e246c40b8123100603244ea8e42857f2c0400440d98e9e0fac2cd890314be0364090c3bb0af503661f5859b14be1d3c5a680d91b261b5c73240d987d6143c2bc80d9115d033e09080cf057e0fee0e683498cfe1a6a194c34507260fca15fc0cf024200241f5940d03331744328869c819f06640d680ce833314c40cc849700d6002409080cf0692143c3a783fb16621e4c3c8878b0fe60afc36b8e3e857f32d42ee8d770a060c9c691812302560f8c0718dbd0b5a06aa0ccc06b001204841a4850f0af21d3c2aa85a1108e1e4415f83290dae066459d432980121d3c0358121019e0d2428785550af216844238791057e213c3b7832907f62fd457b834507c6143c2aa85790b4221243c588471026038c2b58b3a8b5b1a744ee853f0b9915ae2aa856b05921b240ea863b0ca20dd4757943d1512028420584a701e6269c26943298b5a1b5c1948199197e2c241b38ae68b5b15545fa8af711c616b456943fb96623a8465a43498e9e2d0c5238cc71c8e3afc31d82c91cb5033e09080090e9e155403580cf29820d241fd84971c7d17761a2898f08c630721fdc93917b10d26a608e5a819f01acae5812100121d3c1fd84970a620d2406745ad868a140a1a4cbcf16620d2465a45318cb204821fdc06b2b960484004874f0aaa0afc1fd850f1272168440d8a6a87f7572c067cb4317c2331c7508e5b0f1e4a3c36980cf1b9d0afe0908a470011048609081ad057d0d9e1a18502857f0d9c09080090ea201ac15f8497179a01ac004875106ce048415f849707f63914ae2928f0fe214c437f8d208a6332cc2818345068635d42a58dba891f4a4428143fb892e1d4434d869d01ce19fc32a85a508ca38f215fc555057e0fec2bc850f127216845b98845109e1f543b7848f0a062e04341893b0cde1b745d283c10256300c1898b9517ae0ab45b183591f29140e1ca83c311e5123e1a28343172a152c5d243fb998a1bfc5ef8d311c8a0a8c1ca83c50d861d7494786710fe219bc1f983431b990afe15f85550af2143c2d088490f1624e45e6848f174a0d0c1fd8101076e02ec0c9856d17ad123e2aa85790a1e16844228817127219bc33889d5019202ec4b38b62857f0afc5ef4367801201ac090874f0ea239cc1b381ad17d90d9e3a8874f0aaa1a8c49c412180121d442aa806b02422c044c583670af2143c80f85d118ae56442478ad115ca2cbc58382a30786125c1a189c6891f143c2bc8555091e168424b8d21196626e44f98dba891f211c3c883311d422d9c0808fdb17f50d9e4c58b411a62407c1e18dcd068631b445a8cc486933a849f695c4857f2404698869b1c8a19c43b141218ea21d3c1f585551ce617542bc850f0242286415f8ea0864f0d1442941218e9e0fac2ea87510242399a15fc791108e1ca2090c7510e9e1a8c28785790b361d443a785550b42) (q (ReplayFast.packedGroup 6 0x16ee2dd8dd105120134715856f199239dc2c5816f078e1c6c1ca83430da64c143ce928f1b161f3c3f882af06521d6411f8ebb12261accab445bb85120a1c2dd85dd18c116ee3be804d1c5615bc9828287009631840fe83530445090e1e0839507e6090c3f94289809a38ac1b48287850e37446648d350c660f0c1ca804d1c5615bc144866917c606b45a285030fe6090c2dd46698ade19a4144c33f0d0d0a1e6648d350c660134715856f0d6e2f8c1ef82891c9206b45a2816d1cee161c339871b045a0f0c1ca86a30fe222543e0873f050e1b740f987e1055a54e463046b7999234d431982890d6e39da351c3290d0f4c146c546699f22140a144cd350c66332411682891c91090e0b682428bbb038c0fe8965042a039411b92b08b9b0ed49814243820e0abc12145af878e34e2129c5a50e1d093e2c594f484871f3c3c8818102fa0b4c16b852b049e090c129450b8b0a16ba1b4c3e529ce0da409883730a1619d453381188a171af499243698b8e1a1c48c4313ab063522026c45519920e543518b451d4202943c787950f221f543df87f30a160c4c73b871b078e01346e883430a06318469a80e307c6124c6c586cb260a258c1ac853503c60da40d5866902464f74aba449382da0e5408385dc809b33243518b4508aa142c38f84931b160ed402644939d421e443f983450a06318448b8d3486273a843c887f30f2a1efc3c787d5014a0e5480f86cd219637442498e690dba0d0c09583131806362c63086cb06b20da2285ccc9168a3a843c887f30f1e4a3c5f183c5130a39a43668e770b9a08449e98dd102461be42858c608d9b10dca5d8dd106ce34d235bc08d1c911a8e1dd868583aa3972297c7f10a5e5622341c345253a0ca231fcaf1167a241c5814639a8320cea025c3bb0ae6523c0254633854633221fec37b07060adc5444369855a0da41da83fd0e61181e33884bc89df13bc4b1448f891e1b0a2eec55d014a574c3c987d10eda0cfc15782d329123a0a2e6c3c70e3633245a28d35045a0a8c4d281850c76258c6c54289a03e19bc1448be28b8b0f9448a853529561cd4342891c8b77397436b8d8a8b5b003c11d45a1845a2daa2cfc3dd03fa0d4c0fa95248afb1584267457b93063bb22aacc010b761a72274c7a50a0d125e292871489230abc16144838cfe13a2234cfc708bf0f0c19f82af0906140a0c2c55d014a0614741442794da3a82183c429219605cc36a88ff060d1036151868886db0a8c0464327801a03a20e3c39f1335044e378840c8183002405b823105b902de048811309ce00240488199022603047c7806b0462071c05b8fd30776075431c8da7064e2e246a88c7719b215ec1a1848e864f00240cc809102263e3c1dd81d51776002411881990122044c7c780b7018201ac0e383bb03aa369c1a086391fa61c9c2bd8a49251e377c68682478fe2140a0e3c3bb03aa386a060d48b0ca23f4c2b98823077605c439083e1038e17140604113833206b4004823108d21554123806b06da15e422f857b251e1fc424b8145084e0664048850f064e15b4787811300da03b437f857d0ea20d0c248457d9bba33ec0688523224911a6004823108be091c21383cb00d60db42bc857b251e1fc43cf87d90f3a05bc287819901222384afd82af06821b74080893b08d20c9c250c56d00d911a62348de7092334542818ca888d31c643a8839f0eb233ec1168c90884f16846cb424780d60024118836d0122407c963854b0cde1bcc22f853f0a6a1554341867f0cf6109c3cf878b048e2c14080857d064f377c3a88e20848f0cf41a288b71bbd08c60dc8199812200240358231033238942878b210ab2091c16e8dad02560c9c6b386d71c3d091e9638577203e389416e892b177e091c6b342dd93323792123c50f0ab2578c45783c50921066611880910012066458587511646233458d41998122167c0cc806b0b3e024486581bd13161564118800906da143c80f85d10b5a0c9c2aa85cd048e1d446214247801208c42ac806b06da143c048859f203e432c0de85ad064e155423482dd048e12822e6c35903be408a16ec00904621564035836d0a1e02442cf901f219606f42d683270aaa1744214867b1316165c1f381730e4231b42348f250476114c25082dd04da2712193cea90f261e2c2b583271b2d16b609184688b431d446d7459f846250322bdd5c514b915566b487511aa1117e5e0875117510db671387511bc108c6118809107b6002403581b32ac22ffc2aa845f1c3615e428782a9110a2c6c24b8c1f06da15ac5c483cb0dbe283222fc8c508bd15565ff9561075e0f6c27395630c7253bc05b85550a1e125c60f8b1b08120cf41b68b57079628322aacb1d177a343c70a8d632a6a1b0a118c1b301220f6c43a806b00120244118850f0af256642aa812b0af62bac54b8b1b2bf60dac0808b210dba09d4afe867f0cf614fc29a857d8f2e148c267457b8ad635a45c483cb2bca0db46b3869d0d36148c317867f08ca3c8420d85a48ad70d042a4455580d6002404882312b3215546a18afb1736230c6d686ff19d515560358009012208c4acc82ab1642359c3798ea90f1e2efc94788c31d5a03246898215188115262a48ea884630f6c7138b1d177a15fc71288750462358c3378911020e1a0c09195e5079e343a298c98b10ca3ec2250c5d11fb6) (ReplayFast.packedGroup 6 0x147417f43b5837a44e478b407f8d0a095403f435f890e13b203fc1ad033201fc636835e80ff407c0d983b5035a06642cb83e702e6166c3df8957162a028c21490cb1eea11a436e86ef00fe37ec2b494d9093e383c28785791b4204ac27588270f222574050836e81b7200c9e180da8fdb1edc0cc47db8ce637c23b2c9cd0ade1f6a342c2550d0a02440d9876514811f7638b835910e51d9636880490a46105441c870c8b9b07cc145454d8a9a3d32172c6d105c90f661ec887484ab09542e687510eca00246b445cd8b9a09543ee816b0f9635f23eec5cd04aa1d443db8d908efb1fa46ca45cd812209543a787511b2624c46ca42558f7209543be87dd0b9a1ca23eec7b70ef91f6e98289cc8efb18ac32747318a1e3492365d3c3021a03f4a1c464f8e9e1d4469f435f817e0ec486584290c221a2a12ac77d06be09541af83b589ce0ed4365873108524c0c41444b18aea12c21afc7b906be1efc05f83e707d6166c21490cb1eea18443278feb13550d7e3df87b90b2e0f0c1f581730b361d444ab86190852432c6eb8e6f0f8e1b742bc850f06be127c73185692a651f261518ace8f8f0a8c66740df81be036c10d88f08f7f1edc3dcc1ad03311ede2e886530d391e5609993c28efb1a141f5877d139a1964060477d87d628643a783eb0efa06b42ea477d8ea21d3c733874f0ea2166c1f580c1139a1b443be85030fe61e4494481011db51df61f583431bb61424439477986b2077c7d2476583323e3c04847298ea234ea38ec6ed28a51b7e3a787511b291b563a88d908d6f1b4499346858c560242333c6cb260a3a3c2b7819886bf0d0c09584eb105e1dbc3ee835e84e705bc093847f032e09dc13994948cb3196c34e4645817e196c4be87b68c7f55d49594215878a23aa070c1fd07ba0d4c3798215296a54e406e80e101f626040144619a03e297a240c2af0792552424046078abe13322d6c3cf27b114261a9869d08261c3a249c6f30cde1c3c33d867f0f2d11a69f885bd25650fee2918415266e113423d866712b10dbe23d9315083e25ba0a5c37327590046008800d02950c9e7a895c6862701ec0a14307801e0c9a165c08b010e00a2144c0f726cd095680283068487184408c41cb801a045a0b2c4dd09ca0592025c04b0cb2012c1dc8684809b4e4408c404b809a012c1da8fcf0396012c1da81d51971072e025804d0596012c1da81d51c3a090c026804b260a14d44b1863b076a07547ef82551bf226946938c5301c60f8c1ac84c70356186415b81ca84ab012c1da81d51fbe2cd2121c5fd0095061661e86d282d715bc32b85090d7a3f3c1b894e7104616948ae8118823b0374a66408d87420952025c04b011a558465c408d809a012caef81b3011a558408e8243030a2bc45c88d8f02d60a22170d3ed27a50616026804b0366023408e82432bbe55841d78e61030a0b84144878f251e08445be94f116bd0b861d78ae129e22ae2121d561075e549c6294185855e0e6c1e6871b04a208b4605836f0f3a1db41088289153d0236026804b2bbe02346d581b317420ebc08e8b031d421e3c0c294f11849074607889ea830b4a3c67986c31b6d04760dc804b811a0134025811d193231f46448acd0782061445e88cd2bc233046668ca50dc604ac0e8418599720476025808d009a04746ac8d4915e235ec45e88cd2bc207541648d831b1e35941ba863b1d4226943c78ce1251e225418993630c0e2e4208ec04b023a2c4c0468d9f009a061445e88cd2bc238047068de30dc604ac1e681d18aba246a0c2cdf9023b0b84025808d009a0d140e888bd119a57840ea82c90d9253ec1b9837106ea194408e82af07f605b40838243054606140718297151207cc3d886dd22f21f5c3c8952b039906160b694fb1a721c6c0c243fb967a2d24371951d0c7e19c415184bd15c10476a7d8b031b9237546d585830e363a8408e878f01c612f444a8a890ce240cc3d841d1809a023402582e1068a0e6c393811b2ad637041e082af07f605b412182a31a4e0a1c07182890f1e1e4c3e882d303a208fc12287e11d921c6c77f80f10ea63a34454877927610fee0258b3485c3012c0e041cd87361f3ca4e8758830b0474249845f1a2104766798dab045a0a8c0c2404ba98232e40268b59035a01340e6808d009635646a48ce117220d0c28181270fe24a3c18993d31166363a025c04d039a522c32294c11d1e012c1dd857302e2023438f83fb07d204740c980f10d360b84b018c3485c307341a284692c060d7208ec2e1124e0e3c2d6811c88d31adc2348b5e8d6f08a4351c543044511a60b78c350d9a30142348c248b5f0844a0885d68a8712cc34d408daac60232143c56f0cae539c4a38508811b0134351808d050e038c62983dd05920754322865112aa0dd40fa944f15110a1e0e0804d16b2023604686a3186902363518bf7011a1a8c35b86cd009a150c36a8931050e16ba36acd8f15e20f1c7418d652bc235ea2d7c3290a0616ba143c7f30f220a1a366c2a31809023635181ad01191ade1a28c16811b01342a18bf718ca30145af82a3011a3122351c463009b013470495611cb91a1e60b82af184919a61e9812f0dc64df49b14633894a28aa2ddc52312b10a267508e1c850f30fc7508ab8809b01347158287051216ec5f183e301c63974a7381d505920dd454492ad0979))) (q (ReplayFast.packedGroup 6 0x4d0a086c5690952043436582fb09a509b6384869d226607220fcc17307c61b441ac834d01c613a408a81f9267a0e2cac6930b0bce083407981a504da1084236908e884315a4af595ed084211da136c26d08de1a7225fc541144657247fc4421894e072217dce93097e0bea0fcc56905b60b9c0658e9303f2134a08ac5690842045410f93bf09a51e5607182b30f2a4e0c3fc80288fbb0dd442341e78ad2108408a81e70fba211426984a7151113a628b84e9101d211e53982531ec92116210811526424f42420c6cf0cea10a23d7d45f0f5d20be1ac808f044e53a43aa869c90531b0439848258a6e51c240bce93088603c44d4480f81c60f8c8f7813b026a1cac3fcc21b0bf9077604481dc8fbb0e0c1ba93da8f5f014417e4755811e1fe44b345b387c605cc1178ecd076216cc00e473193ba209a135c26b263108de11b829c89cb46cc272926c841b1a0410643a1874215640c044798a6a11e2190c383064111e620a8478804f038c1f18173045e0ec400e80bf1e62009a35bd43b0d2744e407244798a8211e40788442808f03cc0238478876b01ec1da45fd846a4c32274c4a525b90fbe27485ac84a717042de8702846708cc3208049046601fc00d83ef10ea0efc2fe89850f3a22341bd8667018206e4129888506ae0ea434986b70da2481434e46b7ab2e1a6c34e86710c76481435986b70e621d2c6e247319cce323c58483a10e5d1ade2bd8e670e5e0e9455f469386ae1402323d3c70e1d17f61f788850cce0d5c4f785018d3627b430a961c89db2e9c3a58ba487df221426b81450cce03044a683ef14110c0e1818dd687df04a428780d113fe1b44291912501da2562181c74b1bb1092e125908a84a70ea443a837d252908ce1198049003601fc2cd80b704a60fbc2cd81c106061d3c3a880b70a1e1f340808775068602dc8048e670a963712181c751016e40245eb425384a6205c05b42538b36070405b86590a0204a428783cf130a1e7c3c580b70f9a04040b18081160a0cf408490090ed21e740b785790bfa1c645208c950a9608b41d18d9b0eb20c0c61884ed084a111c12987af045117f68048dfc8a0302dc2cd83ef1759094e1ac869d0c8e194c12944e7811e08a2119c07f04665034060830b8dce0bce4078dfa846701fc2cd85fc809308cc185804910ea0bcc05b443197be1d2c5f040498616012411983a9003601fc21884e70c0a14042bf83cf0c8222142a686930e96373c1ab8875024e0decaf293351cb51a4e1d48cc51b9a0e8447d835710ea1e741bd879103024cd472c454d8eaa2d02280c43117be1d2c4428be089cf06e41194431abbe02da185c2330092199c1d48e6f0e9621f4738404984660c2c03586a1009246ac3158e62861701ac1ab82fe846708cc004807f00361cc4119830b0862139c3a88e2689cf139c3a78e2888632ebc6f08c111bd90c2e119806a850b104428042338e62006c41282330c560a143a8874f1ce63914361928f0fe218ac32c854b198a0d9c6e642858c5638142ab8ded1bee1b0c373879d16221e4444683a512ba21440508101102108ce4128731003601fc1198659050908ce1199009136a20a453c86590c5a1b0ca6a879d0f22060408086b714810bae185828a846708cc17582858e9e1d448389009079e208c50c8e53045a0a8c06886c30eba1e8433887c3050a07cc21883e983921a4a175d00924ba20a453c86c30f3a223450c822d2b5615c41d98171079e05bc2cd8679017a0bac38c83a30eb2147415683e9069a542a1f4c3a320120fa42a687dd2a2e11f2175ce1323ee147436e82ea905341c4459882783921a72412c73100fe40244128baf0ea22f7a412d0090f0a208e28e881285e70df41b89294846702f41d986790cb64a5453f826904663c2c28e82f306ca1c4a40dc5570ab22a8a40bc59b07dd1cc63988e030ea2199c73747318e6201aa40ac7631c9d1cc631580490e62203e3a88e628e6301246fd464f97661d445f446058aae18121f7c6e70381020e5d982a316e1006e03f808316ee15fc1f7801b0c9e33942ab874b19c6339c3508cdf025206e41558ad519aa0e9447d83cb0f3a57943c8888d0202257466e872981422042327c01b01060fbcaef8ce280370fbc1f5808300fe006c66c43ef8106335c3a7875119c6339c67281af82d602da041c08306ae0ea403f86670e5215fc0d7874b110a0fbc6998129037221d4573837b077e579408082f90da2279a1f7c729110a1d2c118857f0cce19040dc887519f22b9c1df81272bca040435b89e6835f020c03f864f0e5208c433388851a7e06bc6988641181e33da0d7cd3f075206bc9e9879d0f2206e443a8ae506fa156494a8c711a560e841f786b6835f048c09381af19ed1ca63338357075246344f4464f8cce2214542408380fe020c048862b0c9e1b92041c7290b36203c3a881c109ce2e04407854b19ee0d0c093857f016e0ecc37387310106284a407c59b0382203c3738cfe8e53341433387288e63143439888138de222cc2d1867b009e1c32408c4151f2e545c9b8480f801233ea03fc1b300fd09560048d6680ff01fc12a8d5b04aa01fc40780091aa1203e3db81b300fe09546ad81b300fe0954048893113a11fbe6c9874b1b211efe11189812ae51a1660e874b1835165e57b874b15e913ae640874b190511a628e89e085ff) (q (ReplayFast.packedGroup 6 0x3041798559048e19641a28ea90f221fcc3db8b810a062dca179c7ed154505ee05b817b036f05ac0cc417b8a1e02dc0db86ff046605ec0608559048e19641de87b7037a2e642918376848f02dc0cc417b89ae166c0bd80b7036e156411980c1037a366c80f8bac837b04ac2b540c180fe03020dbc7ed1529059e0b38da7084e33ba0b3ceed0d121e74151879108ed04be776833f251e34641238cac81b706f486540c1970e1d445ca40b7837202dc06083bb02ce15e411980db012207540d686790a1e252408084e9025228346fd83450619036e06083bb025e19e40808167046602dc0db81e305e6036c53042f38a1e0d0c3ba41e39f1e1ce41dd86790202198c1198e8f0d662e4c04180db07261a0c1578a60836f53041dd867902023e3c119857909ae166c0bd8bb3036e036e1dd86792982522c74785ef0d7a198c38f83e10cde18dc3d6931101b506de53095fb1ab504be0608f8f02ce08cc05b948b1d1e17bc35983bb0ae6135ca6086bd05e609540f1812f290216a40c480bb00da04044a081b7271e2984227833707060d4c490412f9f1e078c11982552982522c31d8e8f0d6619bc530812f036e04040d380a11c76387c2ea8d2885e7030435280b781821fa405b41b78bae504477640c182ce15e40db8233018206e428781ad0c9e0bcc0948d3b1c1e36441b383450726040410a80c50f8d0bce0db80c103720bcc0d6864f0252143c0b387511a0a0f3c4c2879f0f161c4406281010dce058a388c1b701820bcc05e83fa85e706dc0dc82f286cf383c51d8d9083c700245df41b783c60d9c0dc81b7041917162e28e131a0e302c6d145c58e321d2c68495771b490d9e04881e3816e06b40b382330cb2078c3a881b706ce19bc33885572b8a4a3c3f885c5003635d43b08c8086cf1d441198557078a261494787f10b8a353400d8367190117161a28d2b0a0632f22abc75117ad078e05b8167046606b405e81b9036e56ac0f192c70de60afc29f8fc10c76072443386b3175a37ac6fe8d552a8e222c5008cfe83c702dc0f181b7817a015c20a8523266e268c03881b726e9078e0b381b9016e06b40f186591b3637f438c816f04660f2c776879d19fe3554abb8c9483c7135c0a28233170e2e64287840306822eb402b8523011e0d748d341718dde45720b3c1670aae0da437f948b1d1e17bc1dd83e50e4205c47ef8a550b8a1af442588f529025774337927d034e03b40f1455782ce1c443a8855714aa030405e86c71cc51c460b381b90aae295400482dd017a37ec363d337082a148c22687972bd9155e37f816782ce155c04881b90b3a1fa4363874b004e357a363c0271ab916763b28d5a8aaf059c04880bd0a1e06b40dc85790d8e1e144e6859d0e96155c6d2869d13ba039c20984650419155e1cf855701221b4cafd879d020237fc44688108d8f0b040b38091017a143c0d681b90af2135c1dd87e90cc63a3ca4581a712921f1435986c90d8e192c080813107362504afd938f1b420f740fa820b066e0cec19e82ad0f1a2c122cec2c102ce02440d681b90b361e144e68e13062e1e7c3ec82cf1b46167443141678122009c0b3830d8ea21d3c3be95ee82cf024405e81ad03720d140b380910a1e15e43f481a7129204041864167868a1d443a780910a1e1e1409495c50f3e1e2c73381670dcf020402b44218cde4b1c37982bf0cf63f043cb944b03910dde2b4872107c219bc96382bf0cf618dc29f879708420ddc267459d8b3a07f41a982230f7e1ff4afc46d7932634241e48da48b8f0f74a5745338a1e14ca298d01f0a61167e2e0859e89d30f14274424f8afe093a285c57f0a150afe2e382be8d9716f449f466780363382119c2c10465012616080488013115400441e587ba079223fc3c908fd19360ba896a8c5b0ebca7387370c9611a22eaceaf295216b2274c3d3079e342225fc8f71a0111ee23a80f28107020c5bf44779d423432227c3e10675107e270919a882f107c33a43b5a33648ec26f923486bf46dc93b84df24e10c2e2de841684db1f2457140118022005c97d80c683cf0f94326402783ce009c05b420d84da2902013c1e720120b0411980270dce1bfc106826d8ea211da106c2c1046609e437386ff201229020fcc76906bd079e33380c10cce009c18581158372009e1608233004e09e4a0640dd828a4f0a04fc23501ba113c057809e821b15e447640db8172022c23d88b10885009e06d82c10466009c160823301b60f8c048864d0181036e16082330baa038c06d898b012213a441785d5058208cc06d898b012213a407186d107c604341a681f9022a4f0c135820d04da1054210410d8baa0b0411980db1316024427480e30da20f8c0f3810d0f2a09ac10683b5035618b425f869a8c5b1b442e082b714e60dd48178056897f1b447f981c9097e1c421dac3210fba4cf206dc2c1046606cc07185d50dae1b441f1859b12ae18644e680c1022a036c1da86d7139a32341a389a28bab1ee4160823301c61754316882f058208cc2cd85d5131618ac0d98872808f150429a80b9008d18b60719071101e1a6c05c868101e607249e745d5835a18ac0d980e307c6166c30c876512ae200c2148f75108219d410f93391fb6038c40181ad043e4ce41da83e3267a205cac644a98baa1d3c31644778e9e399a237ca790ea21d3c72942fb8a46) (ReplayFast.packedGroup 6 0x4560118009022a1d441a28d311c4e19646628e450a061fc43f9928f0f221b0c74c8bdf035a2d0208ac0091c0a378432c8c97022a2c4474c878f251e12fc3db8bae822b1c6468081ad017a2ebc0b783cf097e1e74aa482af1b3a10846fb40b79aae1d446c34023825e08cc1eb88750046045405b8b8f0fdd02de05b8115025e08cc0d9802305525584163894d1d3206f43c78303251e541c01582a11d590aa659b84ef2ac627fa12ac59d012108ce05b81150046066401382331d321e3c94781bd025e09543a795c51bb225242ee8c6884ab02dc08a8027004606641198e990f1e4a3c0de812f1c22368418b8bb30bba30da119d5ef1ab506665a6874f1629008e0978a5500460f9408a80b70af2135c11981b310ea2bcc12a8b9306d236441d28d7d0332352c96388c9287611e20ccc55903321b4a119c023025e0454013816306d209520b1c6d51ab5008e05b8115025e058c011823283331e743c8818301421b1a011c1b30582135c154866f258e1bcc0709507122214fc29a8373004619ac0cc8c550bb2513c20b84d2855306f40cc8c27011e015c6e14233825e02dc1198163025e04542cd81bd03f203844d5423386d206620b1c12f022a02dc2bc850f03320da40bd81b31542058c49980e11575058e0cc95fb06d6040459b86dd2bfa14fc2919386825f08cc097811502c62e3c09781632ac604bc0b19561022a02dc2778b3682c7058c11981150fde045405b8163058e1564542812f118606cc4a64163855204bc08a80b7203e23141a8866f258e1bcc29a854102c6558c00d82330af22bcc5c9863f0ab2066409483cf03361e7463f8791108611f20b1c2a9025e558c05b8115025e0aa41dd8559203e2314379866f06a218fc96385410466143c0cc8e99020e1e4c3c58a230ffa0fec09488c302c6301c040822887f73c6c5ea43bb8cde19c4462901f15c62b3c5508b2d045a0f3c36180d10f4223243e185cc855308cc08a83bb1a960eec09783db04660fecab082a918250fee1dd807f046604bc08a80b715e615640cc8b9311f61e743c88c1904f6549c1c8818301420fec6be43bb825e045405b840719ea0eecab081bd15b9101e203812f07b6045405b84cd2ac20aa42768aad0ab2230c5d144ed837a2ad2266c4d7080e05140978115016e15e426695270a5a2e8c27689328a5b06f415783c907222d2c550834102561c641399580837b15640de44cd9576156426644ed9bae13a61e78129147113364618b60880f06cc09743bb9a762b8c2878406825f08cc1dd8115016e13a43a784ed0ab204bc0488d3d2bde198c1e189df0f8904be119812f203e19bc33884cd084f095400d8b931ae6198c21344cd8e72156426695e316fd13362ac81990cc6230c041c73901061332097c12f281a1f2c0cc412f8a5a0664331812f1a5114b603f84ef8ab2370c0dec50f037913b61198ae3169a2bcc1e1839303320d14331826d065208543f88aa10faa407c86589330dba57c2274c2330776045405b8d5b162a143c0cc8559037a3684a738dfb0d920b2432581f51079109e3b08c7e881b38ec3b08cba82cf2b8c5968aa10ec62c84331826d0eba2b3a097c12f0c562f546be8dc3081a32ea097cbd5025e059c6b98cb109de385a0b3ccbb084e387a097c167025e36e20b3c167197512ce1b995ce8777045405b859b02f61564119850f096634ec6c881bd11860eec6eb44b38a1e15642cd87511a0a356c0de88c31b420eee30c864e83f3166c52f8a4f1bad05ee58a8751169504560bd8115016e05ec0fc95df033107e605b84e902f602dc26b84b3033214b42b980b7033205ec25981b3077607e4a83835106e60e4427685330e961a743988413289e35fa299c69d0e62104ca278d8089db06640fc85591d521e3c94784ed062e27ba276c5591d521e6444983ff18d507e60fc86850ab23aa41a0878f09da30ac947831683f3156428785790b5217543a58d4d172a35d447d812b0dc615ec29981f90f3d17562ac850f172e36546a78129074a151c47d8d8102021e743c8888d0e52060a2d4c5590a1e06f42a4812909d915ce05b83bb02f612cc0cc84d706ce14b61ad94f127fe1a7434d91390f7e0a543aa44b382f602dc26b84b30a5a0f541a881990ae6142434e869b297217bc3d58975004607c4273457389660eec05b89ef06ce156434295e3118656ca296c4b3077605ec05b83830a1e15cc29683670d0a06f44618bfc8ae7143c40d84ed151606f45cb874b17290e0e1ad869d0d361efc30a8382896706cc0bd43bb877602dc27443bb8dfe135c0bd84770d9612cc1dd855909ae05ec23b80b7036606642b985a917fa230c60645a98252143c2ac857911f606f41e5879d18362fc43c8888d074a5794ae981010e52304a2b9c50f0ab22d4c0de8b50877702dc37f83bb09d319640cc43bb89ae05ec23b86cb077612ce1ad8fa50d3a1a6c3df86ab0966491407943bb89ae05ec23b80b7077511de0d982aa877706cc5458aab02de2acc5538aad157a2aa436183a3045a0abc1e4871924910e0e7d287bf2a8a07c400692e886ef106c7904367957e1d2c55e417b82f602dc498819885e7360449b8d2c836f06dc6aa42478dbe27420bdc24702f602dc0cc859b00ae023c439424782f608320dbc107161d05ee0bd80b7282d05ee05b81b702f61d4405b86ff0466))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7a086c90f295903561b88f08819b002473040c1801233cc6db848f191102e6004804b18c5020e0048d8d010612446e940b78e9a2d3203fc00900fd028e00492808123002461a40838012544a03fd52117cd01d63a68bea80d70024726404982de0fba015c2050dee0cda013c3530199008e19f83932751006e07780d48013002400d8023009200ac1ad806b004e01fc004802b004601ac1ad862d001200ac0dc81b306b60124011801b129a0b1c2bf8e990f1e4a3c47d83030df20f548c7819d06e62a1419a83cf201d00ae024802300360024015806b00ea009c03fc62d0fdd01d6004802b00920d5c60c402b801200ac1d79507036606e40248abb16c21564083951f0f1e4a3c47d8c268057012400d802a80930024011806b00920d6c17f40498012008c5178009004601ac0dc95df0036009c02485970cb213ac0d9807f0f3a1e441d08101271a01d203fc07f0e96353447d8b9480ff353c47d8b9680eb36043a58d7e809300240118a2f0012008c03581b90036577c1b38e990f1e4a3c0d989ef11f626b2011c01b0012008c0248075075e009c6c28091037215bc59f87331d321acc3c987d105da372c8c78c5a8093006c00480492bbe0242024c0090036008c04881b90a9a18140138659016e3a641ce80a30f1e1e64947889300fe572c21886d301060d44024869d0f7e0ffc0fe8d308093008c00d8048816f36243a58d868147006c0118009012206e42a68e990f1e4a3c03f95cb08621b4c1e7819b0246020c1ea83512a0e0dcc19a84130d39020e6e7874b1b9901fe0d980088093317c3a58c5c8037006c00481b90d42008c59f80271b0a3a643c7928f009234bc0d9810d17ba1b4c6e580e118b5012601180090d42006c0dc8b3f1d321e3c94781b317ba1b0c721401b8012006c0dc83db0d42008c0b581b30dfe21d408684770cb20e0c60a8ab718ba2d744308c22803708c4004c01b016e012400480272bdd002604180b7003601241a2807f0172198c3e2856f0e9e00240cc8e990f1e1e4494787f30a0634f40518949250e28540918a6f1bb1028e74c87930fa21564160859507c6038c16281ab1bb2048c176856b0d6614343198e64810702dc00d804900fe1d3c0904049816e002403f801b004652ec2d188a7009219c4213807f00120a7c1b881d50b4619c445394bb016e006c05c866301461564041840d1a51028e00d807f016e002445380b90b460a7c1b881310c2619c401194bb00921bc42c984370146059a05cc06b001102de00d80b9016e095205cc0b70012006c01194bb0092356a05bc59b0182070403f8009016e006c04880c1162a3a643c7816d0cc61f1408a880f01c602e44b38c36822b1f0444a8c3307363844682871b07a21f6c116873f0fc21b7415682af1b420b1409e83df0192173419d40c180361a9403f40b78582002403f94bb0b4610dc45385930de20a7c1b881d500d615bc09887330c261acc05189b3161e06dca8f878f0f264a3c3e880b719fe1b0c6f540b785da2e62051c0bd11f1002603f801b0046240c0048d8500923f7c4b1862b03ce2cfc31d8e2504ae330a004c0230036240c03f80a3001238941b486631a5e390c66183c305460ca43f887f3251e1e443618e9903c62cfa051c0230036380a03fc01b0046166c52f807f2976028c02481628147006c2cd802300fe255c327857f14be0a7c1b8843703f21bc42c980a30ea20304369879d016e398a060c59b0036297c011807f2976028c3a88d3b12ae193c2d18671102a0b72051c01b0b36008c03f89570c9e15fc52f829f06e210dc0fc86f10b26028c369879d1bf602de3c88e910a2e270c74c92e50cf205ea051c01b0b36297c011807f297634144ab864f0b4619c416e87631be101fe05187511cdd006e00d807f016e0a1c04840b78036008c05b806b0d3a1bec518802300fe006c05b806b0d3a194c34d82210d7e083203fc01b018201ac03f874f0ea204544988d3e822b006c0118049018201ac32c807f0e9e04bc08a824719062bdc45e82a30ab20bca08ac12f00fe03040358659003624c41e18a19022a12a2097c07f0786006c0118049018201ac32c87e9061a286415183290fe24a3c0d6812f0f0901fe060807f0046012403586590b3606f40d78fcf11de118c0e083730df204f480d814b0e16083a0d7c0c100fe008c024806b0cb2006c119801b035d06f603f8023009203040358659003606f4119c3530d3a1a6c3df861513d906f62cd801b018201ac3f4887280ff030400d807f146a1b9203fc023009203040358659003606f403f8233048e2e1c5748d4118ea22f447d81b727da0e82119c1bd00361b5c060806b0cb208ca03fc1bd00361b5c060806b0cb201fc119c93114f628642548461055e08b40b68e990f1e1f8438d87191c2506f600d86d700460124060806b0cb21fa41238a7b143206b43c2816f11f617143ce41af8b3621ca097c6c308dd04562ac89de8183008c060801b126202da060c01b012102de2db85b480371bfc0d780230092045400d80c1016e15fc03584370b461964338812f0ea235346408343037904be2d1867b137e355208ac11500d6229c21b85a3053e1964338867b077e26fc09787510aae15fc1a28cbd1a5606f615185030eba1fc4ac48dba825f2eb40b78deb192a37f438c8cff0d861e74aa482af1b35) (q (ReplayFast.packedGroup 6 0xe4419a81230d3218ec3d683e9057a1acc1d784eb0afe0eec266855f0f6f1e6c9e943af80960eba3d6c7ad05c20ebe206836908420e840838c3d07a6579206cc3dd037223041fc81b3037e0dcc1d78333066a07f414a80d885c315fc1dd8533099a0b8475047ad89520e3423c854d033a32bc1e98a3881b3048c206836908661084313878f251e4f4c1d080d906cd1e562448302857b25cc15e81428c730f7431c478da1e642f40aa907e8f0b18bc05486908efb439485a815121751dd60b38107166d1dce1a183450c9d0f463b9829d07a208323b9c3c7078606ba3b8c71b0e3206f23b4c0a308ed13ee27d86d48ecb163428d89348ec7496c929845b21e91d768d2909502aa494217bc75d18950ade1d882b70d820bda3aed18716c11d5e368883c8e731ce41cb83f30fe24a3c5ea8d290d8638ea3a8d45f05fa17c43a846e7a49a495422c90f680eb01d45f445218dce0a741e78578850f0a1c29081bf1bc914863ab82870a42387a3abce170eae38cc1438e1f0ac206d45df85a7050e163471281292b8a1e7c3ec874d1c6253040ea89230d92520c1b98ca713c6059c1b694fd1a2636b46858c408eaf0a1c5038e1e8dbf012c36f426786a6099a2ddc27300450dfe368929283530d6438a4125809612a2053c0a706fe2dc2053c125198611bc2c285bb071a029c64d83c50252044c0b39483199e32ecaf285610da204040d440a788de16ec089816706ae04940538cba824b049423745bb837611ba1bfc1b508dd044e08981258a4232ea089ccbb071a041c16085bb1986044c66883d30b160494af28a1d199d04960918127129e1be46454113894a16342b086f102260a7c74881250c260dfc51594d90f2d16ee2b085bb263e33422ddc1290b0a0e34083839d07a60c5caf195e50f3a15746678791194e1b240be80a10b75101e1e995e2871b0e3454681b5080d14be2c583d320ce066a1c6c38d159d008e09380230a5e286a1c6c38d0a4a101a1c6c757158a101c564856112522b2c09495c50f3e4c7c3ec8ad30eba520c4b4838d15821b743fb8ac28ebb1d345684757837e101a125c13d0aa105763ab824b02be05748404757a112469c0ad915e8eab1624ac446db855e041ca8c44098096034437181b9058e1624313878f251e1b4c2048437055516ae2d5823087070cf40df81b3231a0ea41ba87550706032436d8409068216ae2bf80d10ccd10262cb80d10d090e0e19e918d075206fc3aa81b3081206e41c183410d0618dc2cb86a10c4e162439485ab0f1d0e0e19e918d075206fc16a84330dfe0e0a3aac2ff068208c23a9c5f10d391d2e428874a8ea30144211474f86e6416a3a5c3310dad182615486c306511706247833e89f70ffc3a683fa89db1ba4240c6c10e1d070e14e86c305e505ae2e08826806300c427d85eb0c12070c3b9877126021a3c0eb87bb090221ea0b3c4ed02ce06d45c9416789da059c2908d7c82cf35f427681670a9e36120b3c4ed0ac205ac57981671ab60e5c1e289850f3a1e443a78d930e9631fc7508d6712e2169a3a7d31f09d91d2e491874d1b2100260048f928e6f0024ab5468780121a1a366c0090d99012e004804a8e5300247c0472580125612128c00904a11c7e004954a8e230024a7d46fb8012404a373c0091e851b960048f348dc7002469b46df801239d236bc0091c591b560048b468d9700243a9449d8012127224dc00909351b1e00487568a23002428846a580123952342c00919e51a0e0048b028c9f00246a4464b801236aa31fc0091b3d18de0048dd28c6700246ea462d80123872315c00917a518660048dc08c0b00246fc45dd8012349a2eac0091cbd17360048bda8b8b002459e45b7801238022dac0091cd116a60048e6a8b3b0024736459b80122a7a2cbc009174115fe0048b908af300245d8457380122f8a2b7c0091c1515660048de28aaf0024704454d801231f2299c0091ac914b60048d7a8a1f00246c144ef80123562276c0091b1513ae0048d8c899b00246c744bf80123222254c009199511e60048b6e88ef002464c446f80123322231c009197111860048c588867002460b443180123012213c00917ed10860048b5e882f0024612440d8012318a203c00915990ffe0048b1287f700245a443ef80122c7a1ddc00915e10eb60048b3487430024632439b8012314a1b4c00915710d9e0048c60867f0024725432980123922186c00916550c0e0048e3885ff00246db42f3801237ba16ec00918910b1e0048ae08553002469a42a18012347214ec0091a050a1e0048e2a84af00245a2425580123972123c0091ba108ce0048bc8846300246b8420f80122f92106c0091c1907e60048be683cf002473b41e3801238ba0dec0091cf106be0048d38833b0024666416b801206ec6c54167801206fc6c54165954a57145a141639e4210cc220405f9c1e0024705816302ca381402f816b1c25059600481671252382a02fc00907a637cc2c48e0b0a4a06ec4c28b171bfa1e743d0879f0f461e443b5878b113a067468380d10ce647dc1d686dd1b461c5402f833d1aba3aa4083852902ca12520cec51f0d3606664ee8a0e82f7088445d829c82d700240b383851c15059e0048e0b0ac237f20b1c1b5176904f63918725023104c61cb8214825f149498f856118a90436086811482431594438411587ca) (ReplayFast.packedGroup 6 0x85c09a80e303da02b406794cd013219f42a88575083619b434e4257863e01e49738141003e031c117824684ab1a5c52f424783820fdcad3838e848308749dd801c843b007418f821d13e22224120898d0b1a27740674241863e01e407e8141003a129410e88890b7a27c444089cb13ea07b404f842283cf007418f88a70b2601e40a080fd29760a1200ed43b003a111a0bac69b019d007618f8079043a40f481489f1028a4c1c0ba80fd003a06d4220804b019e12f434b838b015206943da41a3a6da03520c5c8c50145058603b913882930e641d1847681c303842778397077503861c9839d07fd02e630193de8147012c018c637014615bc1a18031041e033c05c85a9035a1b5407081bd029213ac157892d2a39052631b83430baa1b44496936302c2226c44f83e30fb21dbc0a4831482c318dc09583432a3a4d8c156889b113e1e2c3ec876f062a07cc0a480e3052e0dd42068359044e0be4040907a829307cc371840d0a060582070c6370b520f9c21490cb1316219433f86dd0dc61034070881909d605240b0cfb10951052631b83c106860a8c74186d71eea209a070c40d06861f5c3ec87910fea140c2548fb109d6041c32c874a817300c410781ad0062083c2ca80a30ade18dc06786d5114e02e40d1813b034204d4070814903e610341378123019e058402c84ea82c3131c838835902f61b3c0b04059872e0d0c1e08107055e0c3c3eb87d90f221f3c3fa817d0bae1b6c02c83f2829315bc1a183c1052e08ac11a802910e626044e48359039e1f9427540e18ade18dc20686e30ee203840c58149094a17520c5c16d264613cc0d486b309d6117c04184a90aba196436b4149831627b205cc5950172038c44140b98b2a03842ea80b9276d038628b85d481731bd44f640a38062012c0d9820e81074af41764031819e020c0258637014613ac1a082af024e0f2c01881bd04221e7c3ec830f03e61034025835b044606e40e789130da900c602584eb06820abc09383cb02de06540dc86d5067e041c1ce85892bf64804369836b0f3a1e843cf86dd0f221f3c3b587d9127609d475482ed0db60c3c20486710a5214ac01884948147012c206804b0c6e0f2c1aa82e9037a162c10887a3113a012c2ea86d11af1020e0ca80cf0096017c31b83430106028c05c86ff0dc6042c07040a3809618dc02f8343078206f4108928f0fe205241f98397072a13ec051885508190526025805f0c6e06f41a18195029212a415186e310e60d640e081e70b520b0c2ea82ad1f29079e1ac907103ce147438b41e78d9e29d20b0c70f09ea1c5a0a4c04b032a21cc085c8550381020e025805f09d618dc06780830e76052408586ca82930d0c0258101020e1b542ea856d14a201b42d484a90d12507415186dd12761b8a085c8a10d1e228c43b804b09d60e4c157812706860f0408587890f3a1f5c3f98161032e2384187860d109a5212085c04b09d60e4c15783430f9e175c16985eb0292042c2d441498686507437086b88217012c52885d48107012c02f84eb072618dc1578343078205bc0de87710422020c3ce928f0b521f3c3ac87f1290a042c0258101020e13ec2ea856d23e601b43598ebb0951042e2c5836b0dba57ec2d7850d2aad03862e084a8819f1b7c0678247029215cc09383cb021603840f38328847f0f2c0b787e10456533a0f3c58914720b820a4c1b302170ebc0a482a90216038c36f80cf048e155c1e080e1100606b409182570abe3ed448d410b8dbe1c6407082c10096052415485570726033c12383c106820abc2b9816f024e0ebc1f283290b120dac0cd8a390dba52ec3ce879f04ae577439a85b5028a1d643ec853f0a6a1a24115830f04aa07cc2ec8297021601b4269846f27161ff411f8241232505262ab81e70ae605241d741e781c20e4c067824707820d04157802304e61c6436f4149819e091c2ab83c101c2012c36f8957219616d40d686dd0256095c2af891a81c3059c0708c8d04a903860b3835906cd033e02580cf203e06cc52f40cf819e1b7c02581670ae603842038a5e81c315cc06786df02ce10dc2da858501c203640dc82a909d2095a070c4370ae6033c2ab86f30cde05240f383290ae6033c0b3834f07d20d141b380e10552123c23780bb076e01b43458e952721079e2ab83c50b6a1b7c0b382570abe578a067c34f0566012c067855714be407c33792c70e420f8428a86f3065215cc33886150a8a4a5c7ba846f0ec20aa47b28674819f21a436f81e7036606e42b9825707f21e743c88851019e09521fcc31727a627942da43e98dbe059c1f4857307f2101e0dc80d904ae189c3c7928f0c110fe61f4857302ce012c1a78557068a297c21b86f30b6a0cdc094943b235a095446e8523234d0fa60d985570dbe1d3480f81e6875f012c52f434f86a60d9a170c1b904ad03660df80d8857b0eac7de40d981b21b7446083f9080e06e40d986ed0dee1be446282bd0afe1334287854d049e0f4c094831705c21e8c8fd83e8857b03640dc81b307f20d3c15e836908420e8437c83ae880f0d3c1b343f98de603621a7c34f03fa0f5c1fc837511aa25921d7c4610abe101a15ec04b081a07f40d9820f1fde23240de42098aca012a06cc351041206fc06c890b06cd08260df804b036603642e3820b0412242c1ee81b911820bc43a183f906e6))) (q (ReplayFast.packedGroup 6 0x1f452989fd029a03f400784cf04de0a5414681fd028e4b6c1c78025037e193417785510c6207c434b823d050e059c89d8763029f0d141a08da0829b1d9c03e80291d4a027425293ee828f1d9c30d807d14220a5496d80fd09fa19342a8863102671a5c06740fb8002014c3b38439000a086421d85610ada13140998a1105220a3400b808901f607041c783ab07521ff2099c005043210ec21c84c50ac2130c2b68537028e02260998088828f104402987670c3617e40d08a5302761ddc0e086b10bee046415e81f082770a4419584108273169c012c61b00fa009209ac697019e4b6c2c68978826704cc0ae4121815a172a044c15d029a05440aa9084801f007c00c80e8801b082402583b90cbe248ca1f8663259a06d400795c71e4e18740069136801f012c1dc8209001e092412a81b5287e520c49181bb02361d9422480f1265204841328353011202140a28a1e8243012ca1681bb1246520c08d800f037e0d740da81210bf603c407788c7026a04e417b911682730bdc88a909d283e446209ac04b2906248c0dd81d8801f012c4918663026a0482006c00f001a51cc0794135826a185c24b41358a4a282a099c14f02ae054c843412d88b63f12072c457050d038e2ae831902fd015e0a28729233d00c606c803080ab142c43040318cde232436c8910802f005c07183e323de04d409d81b5058a033c28e805701e202b402a844727761cac1359323046a0a5c00e8713045200c4a5e40838ad6020caae891a80af259c079808b04d5005e0718057100606cc0da804b002e259c43940318d9e1b040bd401781c6015c40181ad036606d40258059002e00c4009840c80b3012c27d401781ca038c0da8057100603c400b80cf04de1d342ce83a100261a7431986ab025608940f9805881cb038c0da81b3035a015c40180170096028402f85b7041a0ffc277895d0f1e1f54167863f0026024200bc0f107c6038c02b81ab0a7e200c0d681b3036a033c2d9869b0cfa005c1a6906b224e50ec09681f4802f033c34d80a30142012c34084fb0d3a18ec9f586b301ca3dfc11081c90ea6005c89c844281cb3fcc7c18475088650ec072870908910396113807985c20242023c09f008e00a202bc057036a033c09c80e307c601e408e82350cfa1a0414b831f065e22da03cc057026604e43ad82cb083a20b202bcf25027206940da80cf0096038c1f1805700f250ec0a380fd01ca4cf44009307045e576c34b8415015103960da80cf01c60f8c0b984c7011e111c22184b9082a106c0c8824a81971efc34e405787c61794117821f1e4a04e40d680e30196023c4b38057018d032e0da83e30bca0e2c1ba80e3064204e40d9804b01ca0d7406580f70bce4a643a340e5836a033c07286810cfa1e5c3e94139835a06cc0da80cf00960f8c1378139043e07a499c80f10416179411782fd0df60bb40f3835d210a45c4120918085fb089ca8083592ae61a72105d43b05fa110a09cc1390d6e082c0da8013026606b40d9804b01c60f8c22182cb011608d499c829705da07b418f81e722f6444c3ca917c841706d4067820b01c610fc07982fd9e4e1a72105c20b03d203c4223943b00f61a4a0f4c21f035a4ce40d981b50096038c1f1826f12ce1bec99e82ed045e079c1ae81e922ea45ac8c087e3216d082e17e820b1ea20bf418f832f0e26082c3ad809f034d0bf60da80cf07c603942f28681046a3d443ad405981461d3426680590c650bb61f180e3019e0bf41768375097a4cf414b867d069a1aa4197870e85fb0acc19042ed81c60f8c0b9935105da4cf41c580ca85db0d343549476819705cc1f1838f046a06940d680cf0b66038c10f82ed03220c5434e80cb05f90c5636884b085db0bb407989a910520bf2176c9dd0d3a11d43d488d91e410b863a683a085871b9c876845721e10aa615783c5068a0e4c2dd410f8766043a13ac513140d095e324867b0d31095629b93a4848f163424c4241a6b21cb201dc03b0d3508de0da804a843b42ac84f84df215d00ee01d804a83db02441a2843283cf1cdc29641a7864e3c8201dc5250d3a194432b803b0d7a1b244588a028077149401d80ef070e1594399870d0e2e0dc41ba861128ca0a5c4f6403b8d3a19442b285250b4e14fc3b2942d2906111c224943b11621ff435e91dd08ce540c01d835c8327458c8b391610f06443a039d11f234646a43c191a4803b0874224824100e604f42fa801d09e6111a039c31f043a111c11b801d09f213f422480790482200497481e700e6064c9d192e725ca05040dd81bf003e08641ac81a701e6502c06381ed130e1a740c892df12f24aac9bf41ed9e4e0de425a9292834f1d94922829101da0a3434d838f077a09a43da85f10cca4dfc3188978832706d4039c31f043a111c11b801d09f213f4224807904824ba40f380730832502c3da8193026a07b42e985fc83270c7c11b807910024ba497392e5048e15c40d3819307ee259c9228254848f091c4b3423782e64e8c3b3419188a618d411b4073803a087422384fd0892090418f807925d2079c03981ad25ce050402581b9032203cc0c789790e8a0de412a4191a48a0a44146838f032225e4326863104a901ce10e844704820c7c03c92e904ae03cc0718073048f0a3412342578096007410e844709f213f42248241063e01e4974805504ae) (q (ReplayFast.packedGroup 6 0x157c6338117171a0abca158483039e3e9208bc62b03b6120c34e82b707e904563158c6716f606ec54d803b17ae10044378bba82270e941d1838c81fb03f4048410d8b3a07e4abf81ae81fb118410a842081f703343a6860481f322543e0954f0fc103de23b8559086a0a7206fc44b0a0e138c24a40d59e0603542be40dd8d4e090a06ac61102ed031e1be944d01a903163a68b4a816b0df41b881a2816305b42d040498b120122057c3591dc502b62e7859e813b520c025409b879209ca029c8db1cdd006600c81ca803f2f740048b3f1b96007c70140098012026c4378052813709d4004405380121bc428d870d05a2229c4b680530d42091c9d1835d2b8e02660478448801352ec00440978af213bc179863f07fe162443040098b26002496380a28047157c1d640098012033c4538a510c55002604b800900461c6402980cf086e168c14f8a510cb219c41b8837d0132162406886c30f421dac04d85330896125462b8425226e28b204dc7190552186204cc23105520bfa011c023019d025694781c30af1008e350802280131a8400480cf004729443024009914e014c04b8009024a153423c8719055210dc25f4009812e014c025939f114e002404a80990136033c11682a3114e014c52880230afe16ac18440238546008c315409b914e014c21b85970c9e0d140604099845a0a8c453804b00a61bc410784eb02de008c1a294850c6e1fc43f983e10e920d4c3e086711f8e24943ac4097819e29442ee4095914e10dc02986a1086602442108417086201f401140539046014a044c07d07e61fc49478421018202247cc82a081131b0c16e407d8d9a109a029c0cf0de2146c38a8813140e0d6462a401f803e04bc067401f819e014c521801e80a7033c1a1812707960c040ca94bb295a045408681450dba014c0b380830a4e0daa029c35903be1b3c77182230e2e10f414a8072803f0d0c0ca8739072e0d0c09383cb1a52007c0068e630e320aa41398167055a0d641d881db05ea0404af285891c75007e0bc80cf003e0a8c0538bf90226146c37881a902cd007e1cb83430046521410a81670fe21fcc94787910da61b0c2938181020238ec067837f1c8500560fb84df09ba4682008d19903ee138491c400f845e0eac1eb838e800b15bc2bc895d27da070a000c0530bf2000403e861b0ece001421d8219001e004420880f3003e108c00a8259049a02ec12e80ad12f60ae419a95a7042e07044a792da802b007c00a800100a61d9c007843b01e6004420887fd011206e44978239018d022600887fd0bf2014c00f800f0002108c3b3843b01e6104403e943b094a0b140448029016a026406f81c126fe1542044c1372785007e00080530ece003c30d843b01e60044208807d017a02fc10d847508e61ff404d8781125e007c25692da803f186c03e80892815005600080530ece003c2fc861b087603cc00884110872001403e8119002a007c05e80bf015e086c23987fd047612bc2a8892f0113009415292da803f086402985f90846007c3fe9133090a1ddc196809d0111007e2fc80530846129c0008259049a0974433897b0c86022200ac00f087603cc23689508023003c02987670872001410c843b00fa07f404a80b100220a3c149801e802317e40298001001e02540588423000a07f410c843b00fa005c07986ab04c20ff4062801101ba02d2008c767087603cc00b842303fa10e403e8011018e4f0c04b801524fe037a062c0f3002e1d9c03e8379018a031c04b811d24fe0dc406f908f096a0be206fc0250381031605a818f278613f44bc40b1887611ea00fc0f3013a014c00f8088813b014c2fc800105be061c0f8811704ba27da04ac00f087603cc04e80010bf2014c3b3800504320254149828f087210ec03e808905be07c412e89f70162045a04ec0010bf2014c3b3800503fa02541c4809d018a502c27c8908818b003c21d80f2813b17e40298767000a003c0fe809505260a3c21d807d003f000400b80f325ce05041c7801f04ba063204ac4390d2e0254067409b88da04d200ac0290436050404c8423211e0222007c015052a003c34b80cf0bf2014c21c8095a6fe04e2007c61b288a003ca2f8015051a0a4400080530ece17e430d809d142202540f8825f13b5025615a82df294d0056062800f28be026c00a8095000a0004029876728be11ac27b821905a1031630d9444813717e4007945f002a025421c861b288a104430d80ed104a3f0423e8505089a1bf204ac4110872186c2b18471288a198438081330d3a1a3200ac4110c36005409b9444802b014c3b3800f082204ec00a83250eee517c0008439000a086403e8029013625ec04a87fd05de1c4a04ec4f909fa1ed204ac095018a14f41d5945d0ac6037c0e0401580a617e400080f7002a026c4bd82df023e07c2007c00100a61d9c21c8005043203ec00784c901f2027400a40f9801e014c3b384150872001410c85f9087603f414a8291051a07f416f81f114220b7c00080f913ee14f412e83ab0d2e051c0a78166828f1e343ae828708b6426207ec61b00fa0004029876701f6003c25b92db099210e400282190bf210442558119013a03a40da859529b205d204ec61b00fa4b6c04e84f70e25003e21c8005043210ec0448005043200042fc80530ece186c21d8439082a03b409d81a101f6) (ReplayFast.packedGroup 6 0x21ca05fc69d019d00ae172871d0ad2196c05f8645018651741b783530eb600aa074c0cf0366181407480890e9a0332074c2370ba90306266874d09dd022634e80c10a9603a406084ed02162214044410b8dfe1a6c073954518dd022637d808881d303041ac834d06ae0cf4044c6ff00461484074816b0292022404840c181d201540dc80230182521c302811508c614b418185dd068a123a060c055037204e4074816b00461bfc30280c10cce03042bf854d091e08c2060c7190bba045415480c080ab0024011805502f2079c08d835b0215015601181c10012008c155800902d6008c02c852d082e0b740bb80550b9905de2c088610841042e1558729028a0e0c8af40e982ee240401180e902d61c6408a86050bba18641cd82a9021614b20bcc023038105de01180e900121ca40b583db037221d41c1827b00b2079c100854682eb095c0b9cc6f0d3503a607488c50c0903a6004802307d6026c08880bb057e4b1c379854b0a6a01b44a09541271e03a434e896707ea084c15d844e82d7012c2ea4023836618140d981ad0136005c37288a700b2028c011814d0d4a177430c862d02561004041839b08c614c4296415f8f5e108a00ac1f50675004600a801082bb016c275415b87260e7c2b7405d80ba18fa0acc183197a029471041578b7a0dda0aac58d09aa26341c0412d8dce04b41614153872e0e541c6414f9672041c6bf41138df21c3203ec07d0121026e80f81c080b3053c0258059071a026c0678c6d09f5016604d8059019e044c34181530a960eea0a9c1130d06026c1ff839502a610dc2e28155058e0a8c80f8345042a166a0aac0cf02261a0ca43815381360162089c3010146044c0a7c09b0381044e04d83ff002e0b1c15180cf0e4e0c0427d84290012174433f811307761de41b441138b8a432c36e809b120e0ffa04dc113058e026c13c83ba81370c3408982c7002e166c2c481530d060abc1608113058e005c2cd83cb0136033c1a081270da61e7c3ec830f03e60da41ad80ca8227054c341811307760abc04d838d0792012c36a8719036609442cd95490f3a0552089c8750366166c128809b071a08b40a986830792012c36a81130e320f6c1fd82110f3a1e843ac87c3061a034433982eb23ed026e04d811f019d026e0a981b3029e166c128804b0daa1c6434183bb055e0e7c1a08157058e0f240ac83fb013608441b4879d0f3e0d6c3ac87d9061e07cc13e88d52281055e0ab83fb02b309ec1b4415782a61a0c00b859b0796053c1dd8341055e0eac2c5821106d61e843cf876b0fb20c3c0f9831b019e1cf4064865929e20c3407683ef01de21e42258f89194212520a9c153019d0556361830c82a70f5443a88c506a206cc06c859b058e0c341b483cf01a21b0c3d087c30d3a0e3411687bf03e60eb414584930ce60fea0a7c683024e166a0a6c3e7019e17440b8816a828f0dc4a0a41418e9a01aa09dc6290d8e20fc42e41398ee618fc1a084ee80f70d0420b405d8e9a18ca02dc74d099901462c6851b2bad01161af84e509c213748d84041808201143a740338e9a06ba017c00d13f100b602e908d00a247440168155231500b68e9803300b618a442f807b00ba423420a802f005a04e48b4407b867200cc02d807b2376105402e908d00a247440ad815f22d2472414481ad293501ee02e95f3211900ce02d845500ba42348e5807b006617848c4405b80ba423402d91cb00f60a0c99d407b80ba014422285ff2646476202dc05d211a01448e8805b0c86056c8b4405b80ba423402891d123ae177c02d815f2391016e09d91cd00f60174846805123a200748dd805b0c06189442b885d0d1e20d43bf815b060245a498584d70a2104ee02e8051084a111a09cd3d7218503ae09d842e80bb03ac21d91cd23a6180402e805123a204e409dc80b106a144209cc05d00064d2424480ef225103ae8e580f12186000c40291d280bb135c00d40518a4a03ac02891cb23a6000c02e88592596478c09c405d81d601748e691d300a2472c2f0813b23b213c40b0940723a904ee8e980512396178443540eba252474c02891cb0bc201748e6843d211a00cc8f8405d80a21094221801b00a21094221808f00a2109422184d72396000c8e9805d2252018c9bd90c080bb135c8e9860101d6430c8f1937b0ff601a49a291bb26920a0424391d480a3474c21c843f239a423402e91c902a605648c5916900a204ec28e81b080bb10fc8468439239a01748e986010a461c2c8eb85df019e187c34e885f1e4e0ce49e090c28277000c3c19128827303b486141378e9a033c2c88be900a657143ce87910a4a14d429f81bb16960e5c7318971050e0cc40808107142e059a09ac101142d014e0298e0282671d4c95540df8f421e8c3d2876b113a037c39f412f8e2e1c5406e869a823f0eac43a837d252a06fc0c581b906ae0dec1df82d507b2231413c8c9d0d3a1a6c31d8671023e0be438781010dba1b1439483ad10a21e3c9478895021a1cfc9e985830b99047e7b886b3075a04761d2872f11164a3c08a81850c31045e34d8525119e1a7431780dd0e2904565ea8117175a00ec5eb81150e9a2f6208bc1bf0c55045631581bb037e2eb45ad8a9b0c5604545b6942d17ae157c6338b7b0786155408b8359173e2e340048bd10256020a08bc62b0aaa2e7c1a1942d17ae)))) (q (q (ReplayFast.packedGroup 6 0x26c10684ef0c0a157c1e995e30b6e1be428b871480ab0d4c34e80d9118a1efc34d80e7040a1eac38786f30d21009e00b80330b9202b438e805513d9005e03c82b306a6009c0358f55002d01ae019801307520702013c1df002e0bbc0738026802f0acc01980590d3a18ec00380130096541c02f806b002e214404a878e802f040400b834a80d70f749a8826680670d4c34e863b000e00cc15983b300d60f7405681fd26a23b44133406b809600cc1a988550a960ecc34e869b13da1e1410285090cf22b1c111403386a606e434e8605092615b438e80e7006616f41028091004e52e4260806c806727b41fa803280bb0174014806b00fe06bc06783a103fa0d4c056869d04461a6c2f9822080ff004c0fc805b07321b0c067879d111a0e8403f819d0052016c34e8c570cb218ec32481e304fe009a03fc6c30f421f0c06780d102d60a8c496939880bb1d3402d4029819e1a6c3388013004615e4106863f005215ec2db4029819e012c061869b0ce2004c011857902de02ac10685870c7e00a402d8771038208443ce87a30f9e227439f86dd00fe06a4386813909de1acc0ad81c700ba548c11580f680ff145c302405d819e1a6c009857902de083402d8c0b01b5008e067869d00260704067805b012e02ac01480130096032c02e83f10e9a01fc046876902de30f4093879d0f4a0a8c1d081af01ce1a6c01181e30cda141c09985ef093e02140608fdb015e04040409200810b012c02d8771055e073407d81010c79008e025869b0d0230f40b7805b00ba00a43b881c9004613340ae82af0dba073407d8101289e0dcc33c4023813e15c405e87cd021e0d6408480850045032e065805b00961dc4009805d0e9a01fc0d782a90742215406040cb8176016c1cc80971772073c046879d0f9e01741f8874d0196133415782d301f6040425040cb80b63c3c07d4097812e02ae06582f2812f02ac1068587002615e4067869b0ce2016c02e8097005208442bd87a30b6e227439f86dd05a102ae02d805d068602aa04bc33d018600a402d804b0ee2004c1ac80cf00ba03040ad82af0d3619c4055820d0af2025c01585872a3a05bc2db80cd0e7e1b74070819f0f3a1e843e781c70f8608ac07d85170e1a0664359829d2a464e6407bc1cf080a1da2070c0cf0d3619c4157820d2a3a16dc2c380130af2016c06880db853a03ec28b8198819b004c2bc88d1041900ae009802b0c7d032e0a0805a817f004c17f8127046502ae02d839900520fcc3f8928f011b016c009804b00ba1d3403f8f9900d501e61a686ed0901016e03c805b00b2012c19f81bd0026083c02f80a3081a080c092836d122e1b8a03cc0a3009601e4067840d06a6140203cc05b00b2012c206835303fa033c08880ca80b7004c055403383fa1efa014c0130119008e11381dd0051005e3688604802706cc00980170146008c03c40178026028c01181b301f6033c34d80330da2016c28b80230026005c1ac864680b706cc011805b01860d64019405b819e004c00b805b0822150c223405b8066016c11181df0122033a02dc1b30186008e00980a30066033c01181ad00b20e941f381b3002e012c3688c6d001205c42e8814d2196036c3a987790d3a110c37d807d213603dc37283f30fe61e443a581010e0a1342019c0cf0026005c0bf81ad017e00cc02d802310ca0f9c0b885d1068e08944e4869d01ce1e5c2f880ef09a219ac401405b8066004c05181ad00b205fc0d9801700b618fc277820d0c4e1e3c30287d5059e16dc2ca8517094a0a14a80405b8026028c02d81b3002e0f4400980a3035a01642af816d01c204e438c86070e9a189c0668633035e1e3c157952901061f54138812302560c44a88859c8067033c01985d10be61a7205fc0cf0d3a05fc05f8013019e005caa285d10d4600ce0d98013014606b402c855f0272073c01940bf82fe033c0098017044e08a42088443088e17e43fe80bf04be096c32d8523226d05fe0bf81b3019e012c636887282ff10cc00980a3035a01642af83a502da1c6400b8427082e10c4116952882f71cc425382fa82f34d7434e417786ea23f20b5c72500261c420aec4cd06d618ca014c1ff005104be2f8861c81f3503c39740e986b61c5a058c58b10c10246073812e811b1c7c3928578809b165c4c8857e8067017443680c08057049c2bc40138366004c0d6809a802706cc067803b00560134009808d01221da41518032812312a415186e2811b033c01d80b1037a03a44db85a90b0600ac00986e3009a02441e883df035a00ec254822d072a1b5c0de877100b205b47508e83011a1e3c19e863b0d2a03e2058c0130122013401580cf007606b402c87690e9a06bc20081e28027033c01d801310e5024601580cf007603a438e88730d361a741a985090ca6062436894b8809b03a40d6804d09de0d34646404d8056033c01d856f0292083407489b70b6e160c23b87710e3a0f7c02c816d0c4e1e3c44a804d002e0f4414e822d0fc20ab417986730e7e1b74048869b0a121a743d59538809b033c01d856f00b200ac23b8559002e0f44058829c8057033c01d80e90e3a0b940d68059005602fc31d864907ea195402684ef0ade3dc431387991126551c3598027012101360fa8059007605741a28107273a1d2c1a9804d040a1e4c04083370f163c4a061c0cf0076) (q (ReplayFast.packedGroup 6 0x415458c40f382a6085408a40cf9bee033c47383f301e61fc47238be10eaa373a079c0cf11ce0fcc3f8874d251e2f7c3698dcc80ef0284018844701e61a6c07d8077017644e207dc031088e112401d869d0d361d4c7c188b081ef144495f883a81db289c34d40e98e9a2a52070cb750e9a2da206fc1230dba02b204fc031013d036e93a926f09be46d2032c5ff0c424d5c03240d581aa014a06cc74d17850356094801280fb01b403e406b80de01ac02b40d1a5da49e2067c399072e2d02010c02119890336069910c819712749b08e9c8003089c0008228818f17cc3ff400582aa0012061c0d5000903064cf8004817f045c00240bd9e060012028c0510009009601280048177268400240b18afa0012057c255000902b612380048157243400240a38eca001204fc9350009026e4678004812f0e14002409590de0012046d31f000902264af8004810b25b4002407f88ba001203ed259000901ee33b800480f32fbc0024075a6fe0012038d2d3000901be2c6800480db147c002406b8a32001202ec5610009016e2c7800480b3164400240578b4e0012026c5670009012e2b180048087162c2c48e46805f00bc0f040418a9e0012018c525000900ae0df8004805310b40024027836a0012011c1bb0009005e0389138802701d45d9400f8c0600fc01e4005819e0014076802700260704015800f002e0c1c011808900861ba453286bf00da1ec2002c0050056009c0098a58800b00a403586f9002e003c015804d0d36015c0218031004e004c025805d00b6048c02080a10176001402c40418296031c19d804100db05e43a7405b802e00ac0188645004e0134021805d002615e461e800f00b60304035869b18ae0f440148a3900b20edc28e808b010e1a74456811302f20484321897680d7005c01580310c8a013434d8671001e009c02183d100b6004c02e8579041a0a742db855905e605bc127812901a2037c2d6405780de221a026c69b00521c74044800f278900a6018802b004e005c014808904ae315c2d280430d7e0d74387404398ae05d2018c02b004e00c4014808904ae315c2d2913302e500c62a58023804e008a015c027004600ac00b8027001e01f4009800906c6028c37d814901f900ae00b8027009621cc00b8027009610340a4800f00fa00240138017002607b407e4027801e005c0098027006200240dc83db01461ca402c8875084210cc2858a3910c20f3c34240278d36005c3388043009a009c19e83570026108420b83a10d0e19a42304027808601340dc8059004e047c1d4887506f6005c34e88470c7600aa013c1b900b2005c026802701450136021800f002e0f54a8383510c8206e40268059001e005c009804b0d3a104c206842108c210c42198f71118501361b984b30db20cca021c00f002e010c1ea950706a21be41b984b3066604fc44340438d3a18bc021835700a9010e0dc80590146005c013c0130842105c1d080b10865003e34e863b004e028c37f802904f206e402c83a50abe010c02b800f020e547c3599062801f009c00b86ff0052010c0098729014606e402c855f04f2015c03d85490a1a013402180270dfe00a431d800700961a6c4ee817b02ae039c386813d0cda0884357800e80af004c327857f099a303c287404d804e005c37f802904f201b403d852c8087009c05186ff005206e402c863b00861a6c073868100ad010e34d806b067a01b428b84d7004e028c37f8029037201642af83a50026094413c83eb0c7619c4317870d0dba0d944bf875309a211240808081008603d442890550f1e1e4c3cc80bf251e22543c58893009a05a439785110d6a20c441984a3114a1b1c2c3873f0a0e0f34325406d804e186401386ff005209e40dc81e700b2028c428878f251e01341d283d70e32004c157823f022901ae34d862f00a9015e2af80130d661e5c08e40558a3a50a4234403383ea1d4c41c402781b2521c011c0c3002f005c1f5805d00460d4c24980888047005c1f5869d00460224004834901ce1e5c013803302320154384815680ab005c1f5802301ce0d2423280888067005c1f5802301ce02241a4887e804f042c374870e802f1a7400b802706b200cc014808902161ba48994033804e0d6400b80a30d3a18ec0dc82e9075209e443a80592a8a1a6c073837b0ce200ac38782f906ca0404428879111321e740098729021a4f4c2cb93630b9900ae051855f00261acc368811c804f005c051869d0c76009c1ad81b900b20e942af802b00661c3c359872f11162244947876d0c4e0132019c02b03720164073869b06b6028c34e861100663fcc08c85f30bde08a407480810a1a145c0f388510f1e1e4c947878b02d201341a08618809b004c266864f042215fa019c69b03720d6c34e80130dd61ab43538729028a01343df8033248a50ec0f3811b0325013600987290dba00ac05181b900b2157c34d867106b6247c17883bf2046073c026824f14720574327857b0a1d00ce1ad91dd0a1a004c3948723005606e402c869b01461a7431d800700961efc7c192450ad216643de87b526e203cc0808081238e2142015c35b0d3a0224a93810b06e61ba4a274027802e028c38c80130af213bc014863f027205bc015839f0e76002437f82af053a0bcc2d6847f0276015a00bc01300960d4c0198059002e009c02a805f0af2) (ReplayFast.packedGroup 6 0xd3434e863b003600ec00a80290066017c6af83a5008d00ce014801500421c1c34e86b3000a0d3419e863b004e0e5c0218b971b1200ccae2855f0f35010e1cb869d0c76009c01d8049008e2fb42c283c50085012673980478abe03e2014c0150d3a00843598005069a18ec013801b007600a43a68c5d000a009c19e834d0d3a008401d801b0c761acc00a80290e9a00cc1e387070b062d8c021c1070d36001401881292bc648042a9808100ae111c01280ed02c20e2431c40338076306a014c05f0abe0e94397888b11224a3c3b686271aae0c5c5c340158d3a00842f78005069a0cf434d80e70046009c00d803b006200a438e88b10b8622b411089cb088e268c7c4808101e24e1405a874f002a048c55f803300be2b645888a9516162c3402491f709b614ba019c74d157900a65878b3b0e9a2ce2010c00501ce00c404486f90065006e1a880118d3a026c2f780be800b0044035804d0aa614e405d8041000a00ec018802b0d3a009c34d80e70c7619c402a833d004216f42f885ef0be6315c224816301121e1404080ef011e022ca3280f10dba051c1ae88d7128a2654080801b00be00a402c9567022900a65db8b191b4a0f2c01488d2803726f400d8b65005248040938c2a805300a42c48b311b7a049c82a402997da1624729401b8e9a006c39f895b0b0e2f32010c69b004e1a7405d803b00524e1200dc899113a1e443d195b1154608445834011800a00c4057803b009e094c34e802700461a6c07380910c7619c43088ff301ba0cf4003813d0d5e01dc2bb93c7008e26f404182fb0186006c08080430022098411780f104c60e3c22382932272540400c80710e9a0082038c9af01522f845a180711ce502a65b295c50f3a1e440be8abe810702a47338b3b137a25743c7928f0106373c3698be08107261408a4047809e094c0188091067a1a6c07380dd0ce21a7431d8023004e00ac057803b00be020c17d8dff008e2be42af8058810700c4015803b00be013c34d861100ee3d449e388390aee3fcc3578253027a1a7431d800701220cf433880e70046009c057801b0846010c008822f0186098c1c78101077e011c5db88d31631011e023805e80ef008c013869d006201e4055801b03a2010a027c02701121acc0028083009e0fac044803b0d36039c338807701531d346e28e590af60452027c03b00561a74011805f0d3618ec33893eb009e2be2041c0890d660014041803b00561a74011805f0c764fac58c408381121acc002803b07d61a74011869b01ce18ec03b8e6727d62cea03bc0310e2a1b44232835d0c26298a002c023014200140138043806202bc01d802b18ae1a6c32c82d90ce20cf400880290086017c4de80211ce638d45f68b4f025257142ae80830f3a399c6ca879100ba01da010c0cf015200842bd855d1c4d033e5a0857b1545008601880a9024e08442bd80830f3a389c6c38791066204040108e58815300c45e08bdf26c6547408a8899055e01743c88b9500ef04d4198404398ae00a4008803105b20cf434d8671005602bc021874d008f013c2af8046809f2c442bd8a94808f00c40238baf26c6547408a8899055e01743c88b87026a2142023c3cd0062049c2c5857b010637dcaf280771aad010e62b8029002200c432c802b015e011c0218e07176e2c6409485850796020caf28d5f00ee37fa023c55f0ab62c92021c39918ae00a4008869d0c7600c416c869b015e010c5a18aa502ca16143ce888d0e5e1acc04486dd06d62bdc59d83590762011c0584043937a315c014801100620b6434d80af00862f840958115010601745cb8a1706b20ec43ab8047901221e49e3402980620b6432c80e70d361a7401580af00821b140448029015a184c9d1804f084602641ae4043824e020c01880af008e36240218071824e00c4af280771cb5011e32c812701060e6434e863b00621a6c05785852b8a57943ce8101111a1cbc359808901623fcc6c086af07621d4441c40118062196434d86710d3a18ec01580af0076011c008855b00b236945d38b09137a01c46e781290b0a578caf28d4f1b8e01de080802080e301046e34059815e1d345cc8af907a6162c02c928f112a0c5c0cd895b01be367202cc3a50f1e222c428872f0202366c35980b0802300c4057805f174a2c1c6ed89bd0aba00443c783311d5204046e28d4d0043017450b40118b164a3c44a83170336256c06f8dcc800b028401880af007601dc0408011004e00ac34e80ef011e022c00d869b01ce0014a4f806b00824e143c28055028e14e42a985ef11ae0cf41ae82cb2b260404010804700e201646144071991e0294584405980b21d3457c4059814a1d3464240479b2e36c43a68dae80430084023805901b22ea202cc1272ace415459240479782559c71a40218042017c0a980471546559c5a7404782b202943c78b730eaa32ca010c021014a415409380e08043008458c8aa5166226f4093858924010086ab380e8803700ec34e869b01523e0c9c287030bde0222008c031017601dc05080c10a8201c421d8059028a4cdc1858081007600ac077808f010e1a6c0488e93067a006c33880590022091402380211bed011e08a8c870af632fa008c0590aee033c1da8011278e184402382b1020203cc07d8403025604a43a68ba481f746648cf8783223903ce079805f0806))) (q (ReplayFast.packedGroup 6 0x21c314885b1042127424d84570916436486d803b800a011a014d0d127fa42a2012c021003a004421d80ef0046009c0478805004a454489e8603097644b4994803500a201543864025803a2014008843b27fa18a442d80251042013490b4025802210ec00e880527fa0084045808f10b2216c98088771042518424d91bd09164ca42f9935d2432486c45882c10bbe1a7c35d4021803a004421d80ef01e2001c0108029004a20148a493fd241900a601490dc804b43b485384d9219d0086008843b01de03c40478007004a13541d3807900ae082400d812d03d600142df401d802210ec043807f01de03c4045808f000e00748a5922921e2019c012861b074e01e413787e30036000c0638fc4803b004400e8049003a004421d80f10046023c010921f241643548ca815122e600d45f98002806b51a4173807d0235008600e8011087603bc078808f0c0600d4010803b245a438c01c8707007a48fa01dc60327fa42b48a78039097600f4001946922b1008607780f100424ff48a791230076456a010d22d2476008487185e1007203da01ac045233648ec0a89176803b004421d80ef01e2008c013808b009e007401a805500b207143018061008a48b491d90e322ee17848fc803901261fec07b800b09ae03d41894059a42645cc0f7922280ab13fca094045806a4ff490993df22e500d68a79117017244fa008c0ef01e2009c0458087011e02bc0038441002200d4856914522aa455c8a586010976015201ac011088203bc013808b010e023c0578007006a494c0228055800617e43d38f89265201d4267806b0fd60162022c01101e200d48818093000e494c937923d0046009c0458037048a0114027801d230a48843078277106e081c3d99301020a074a022c01101e200d488180370126001c929926f247a46d406d80450e1a519491080d104ee034a022c06324ea1c1c93d860b01d500d6008844101de022c043808f015e001c02a803524da494491d860109764ff4001921f0bf21e9c7c48e9326520b6c00e807501fe0b8c05984cf02bd00d602a8011088203bc0458087011e02bc0038035246a493c9fe921d003a519493885ff0976000c2fc87a72652016403a84ce806b110404580630c0200d426b806b085e01d440685db28a900d6031805500220114033803500d2137c1da93fd232901a630080ea806b180403180930046009c0458087009e050c0a280f506020c8c0349241241645dc26e81c5006a0a62034c60100c6024c9fe9173244600d426e842f0b72201c30f85b10ebd019e003922927fa483a022c08f008a00742288714808b1804031805500221104077808700fe023c0038045245201cc26f842f188e201c246930124ae518430a88e500050116300801128ca011407540598f4e3e2474982db28be03fc0594055802203c4003910121e243ec871806327fa4354a3289bb2209004607780f10022015487e91070f0642ba02ac08f011603c407780110882009c015805521620164035820900ea1d4c00489d880b342ac3008007214e016485180690c52215c347934510f610bc180814504390166a32801d2166427c03389ba80ab023c078801100b21104003805521fe438487793fd21a6519400e90bf02a242e4321870c80ab023c00880590046009c015848900a901662208415000a3152008c011000a110420a808f18a900460378023011e0044006800500ee0a1a008c06f00b21104002801b01e2008c013808f015e00ac003808100ee020c02e805700b603540098011162a04dc5a6401180ba1624008805f20aa50dc09a8166802301741e280112401020ea2f812f04d101de55d8071814a029a037c44101e2008c045808f00d6010403a945f025e006c3a982691576029465d4059888203c4011800500b20104a2f812f003609a459680a5196101660028023004e023c0158007010201646238df1165a2f2c2c2812907da38ec900806580ba004202cc023004e00ac003805880ab001402a80411c7501660028df1165a2f2c0988e4280ab00146238df1165a2f2c14395c50aba5742028d11502a24482027ce9500824ce2026c45b09390126a3280ad2875011e30992db00120c1200ac0bb0892005c2204007800e0054021c05b0155005619e8015000300c40004015800a00ac4ec800700da0cf43648716800f0014021833d0056001c018801513b20006047800108910056018833d012a005404d4007867a001c0068031013a139c3fe8098800f00ac04e80068087028c0028009067a00c40218099000a002401589d8808700ac018806f00f2517c27389d880030004223403b8bc20192019c40b01c500a64029226804348ec20f92408037001414340158e2a1bbc0d34011820200c40838167015e285a003cc31068a304a002c00500b602ac04b8349001200c434e8f510e823c82002c00500220d4c34e863b000e1a6c3388023004e001400d8031015e00ec19e834d00421acc2f78707002a02ec028806b008202b49c284250a76154c0768123063a0c7c11781e5052e0e4406480290066017c58c87b7152900ce55e874d0e5e2c945528b311116112c2c4882a805300a4019814f03021e3c3c9928f0fa2010c16b8361032e2d8a021cb9527a63652019c74d008e1cbc6bb8b97111616241e2928a8053017c0db81fb0e5d005601086b3000a) (q (ReplayFast.packedGroup 5 0x2c009800102ce578c738802b0046009c0084013801201040058e648003002c00382870006000473895c50f3a1e4473280650661000602d800101563152008c085003d002e00580a30e9a0104731400b800e0a1c2ae8003078a002caf18167013a003e39d802b0e9a04dc0558e62801700c439d8007050e00ac72b805d00a60b24057800d0d92390c31d80b1099601c422581010065000e01381150016000c003806d000a0b2401780a3013a008c04f853f0d9202c400c92db0e8d002e01380050056010c0094007800e00ac002800f1bf5001e008809d001a002c32e80310146000c16681f1001e195c003943b2a023152008c095009601ac0158005018204dc732800f882a01b40018448801700c4005802300f610540028b3680030d64000400b8056002c03d8415000a37ea005c07b082a0014025802b00460e5c035805700b63f04050800b1cae57143ce8e650f2204dc0be89630ee9002e0138114800f00c422380038062001c047808b01e203bc008843b001e000c87a92532496453422c8039019612748ef881f25961dec9a59459054d000e0078011087603bc0788027011e00a40019147002e002c34d829b05ed002e21d801a800703c407780110052003c21d8003220643e486b90b104ee007400a800b0d3a0394884401da162440c34d910b0536223a005c08700760042001c08701de0044014800f0876000c0059153242a024c03082770042007422d848b24ce00ec9344021801e004421d80ef22a610ac24592690037005400d400b8006116401c849d081e207a001c08f011603bc0088029001e10ec0118027015e499493a9157244200e404981c500c200848da804f017a4614001883b0ff6002c07a81050206417c1a68aee800717b42f48003265249e2010d22104ee024c9328039004605448c28035019a000a00ec4590936454c90a881d0126018413b943501ad005e91e90e708b248ba007c08701e203bc00880210052009421d801d004e003c0168805002e005400d845b007648c200bc69b002d00b686f877d216a01540f790ea801f023c07880ef002200840148025003a10ec013800f0d360a6c00b880505ee429200bc29b2412450c44b9232801f023c04580f1002200840148025004610ec01a802d0bc6009c027801d002a005c02080ad02361c1c00d82c1001e116401b92092602180ca12400fa1be433400790e8806f00dc0eb402991020122012c021002210ec07780f10046009c045808f0056009401485e1007a428c30193df0c46427442c8857009e00d4980868f213e42843c3803f23c229a201ec0f101de004421d802500521364078801d0022) (ReplayFast.packedGroup 3 0x14000802300562c540058b4d0006028c0624003804600040058b4d00562c5400481670726001c1a28003167e0854248800f166e24cc164800d03aa00bc9778abb02ee09b2005c0310002008c046805d166d0026000802300562c5404e8009001e2cdc0218b4c80130004011802b162a02745a58009016d0006001816f000e00ac000800b0252161400882871be238442ae844b0e360f4c18b95e30f3a059c3c887e71d42127c64d800d00be57940808dfb00ba01b450b401180b6000401580ab1bf5002e000802b1c0601046fd400180060f1400382870aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40491 : (runProg 6 (evenMask 217) (s40491,get4 s40491 0) p40491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [6, 9] [60] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h56 h64 h72 h80 h88 h100 h103 h104 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,Z6518,(R u1 Z3 1)⟩,⟨Z969,Z4532,(R Z7546 u116 116),Z969⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5332 u20 20) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2578 49),Z5738,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z141,Z3856,Z6748,Z141⟩,⟨Z1165,(R Z4719 u56 56),(R Z7835 u116 116),Z1165⟩,⟨(R Z1976 u104 104),Z5441,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,Z5935,Z2820,Z2820⟩⟩,⟨⟨Z459,Z4219,(R Z7009 u104 104),Z459⟩,⟨Z1360,Z5132,Z1360,Z1360⟩,⟨Z2236,Z5536,Z2236,Z2236⟩,⟨Z3044,Z6106,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u16 16),Z4378,(R Z7242 u116 116),(R Z694 u16 16)⟩,⟨(R u93 Z1492 93),Z5233,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),(R Z5637 u42 42),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3384,(R Z6354 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z6564,(R u65 Z29 65)⟩,⟨(R Z1036 u88 88),Z4603,(R (R Z7606 u104 104) u116 116),(R Z1036 u88 88)⟩,⟨Z1756,(R (R Z5356 u20 20) u42 42),Z1756,Z1756⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z5800 u42 42),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z247,Z3887,Z6887,Z247⟩,⟨Z1200,(R Z5069 u56 56),Z1200,Z1200⟩,⟨(R u45 Z2096 45),(R Z5473 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2895 49),Z5990,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z511 u76 76),Z4250,Z7058,(R Z511 u76 76)⟩,⟨Z1395,(R Z5161 u56 56),Z1395,Z1395⟩,⟨(R u124 Z2280 124),(R Z5564 u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6146 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4422,(R Z7341 u88 88),(R u80 Z755 80)⟩,⟨(R u29 Z1508 29),Z5253,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R Z5659 u56 56),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3464,Z6410,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z6610 u104 104),(R u65 Z62 65)⟩,⟨Z1099,(R Z4647 u103 103),(R (R Z7665 u88 88) u104 104),Z1099⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5386 u20 20) u56 56),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R Z2756 u56 56),(R Z5823 u103 103),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z290,Z4155,Z6946,Z290⟩,⟨Z1307,Z5089,Z1307,Z1307⟩,⟨Z2178,Z5494,Z2178,Z2178⟩,⟨(R u124 Z2976 124),Z6024,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4284 u20 20) u103 103),(R Z7107 u88 88),(R Z559 u76 76)⟩,⟨(R u12 Z1416 12),Z5181,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),Z5587,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),Z6196,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4464,(R Z7493 u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1554 29),Z5283,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z5688 u42 42),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z6442,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R Z6660 u116 116),(R u1 Z100 1)⟩,⟨Z1140,(R Z4680 u56 56),Z7734,Z1140⟩,⟨Z1946,(R (R Z5408 u20 20) u56 56),Z1946,Z1946⟩,⟨Z2779,(R Z5846 u42 42),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z332 72),Z4186,(R Z6973 u88 88),(R u72 Z332 72)⟩,⟨Z1343,Z5110,Z1343,Z1343⟩,⟨Z2199,Z5516,Z2199,Z2199⟩,⟨Z3015,Z6064,Z3015,Z3015⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4327,Z7179,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z5204 u20 20) u56 56),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),(R Z5618 u42 42),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3325,(R Z6246 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z925,(R Z4499 u56 56),Z7522,Z925⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z5719,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3589,(R Z6476 u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z6538 u104 104),(R u1 Z11 1)⟩,⟨Z979,Z4546,(R Z7568 u88 88),Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5338 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z5743 u56 56),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3868,Z6768,(R u72 Z179 72)⟩,⟨Z1172,Z4732,Z1172,Z1172⟩,⟨Z1984,Z5449,Z1984,Z1984⟩,⟨(R Z2834 u103 103),Z5960,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z491,(R Z4227 u42 42),(R Z7022 u116 116),Z491⟩,⟨Z1374,Z5137,Z1374,Z1374⟩,⟨Z2240,Z5541,Z2240,Z2240⟩,⟨(R u124 Z3088 124),Z6116,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4390 u103 103),Z7307,(R u80 Z709 80)⟩,⟨(R u93 Z1496 93),Z5238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2397 45),Z5642,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3433,Z6368,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R Z6578 u116 116),(R u65 Z34 65)⟩,⟨(R (R Z1041 u88 88) u116 116),Z4615,(R (R Z7635 u88 88) u104 104),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z1786 u36 36),(R Z5361 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z5806,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z270 u8 8),Z3892,Z6891,(R Z270 u8 8)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5074 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),Z5479,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z5998 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4256 u20 20),(R Z7083 u88 88),(R u12 Z519 12)⟩,⟨Z1402,(R Z5166 u103 103),Z1402,Z1402⟩,⟨(R u45 Z2299 45),(R (R Z5568 u42 42) u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3169 64),Z6156,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4436,(R Z7347 u116 116),(R u80 Z760 80)⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),Z5674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3489,(R Z6418 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R Z6620 u104 104),(R u65 Z66 65)⟩,⟨Z1109,(R Z4655 u42 42),(R Z7689 u104 104),Z1109⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z5392 u20 20) u103 103),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2764,(R (R Z5828 u56 56) u103 103),Z2764,Z2764⟩⟩,⟨⟨Z300,(R Z4162 u42 42),(R Z6951 u104 104),Z300⟩,⟨Z1321,(R Z5095 u42 42),Z1321,Z1321⟩,⟨Z2182,(R Z5499 u56 56),Z2182,Z2182⟩,⟨(R u124 Z2984 124),Z6035,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4295 u20 20),Z7118,(R Z563 u76 76)⟩,⟨Z1440,Z5186,Z1440,Z1440⟩,⟨(R u109 Z2323 109),Z5593,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R Z6204 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4471,(R Z7501 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5287 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z5693,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3546,(R Z6452 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,(R Z6668 u116 116),(R u1 Z104 1)⟩,⟨(R Z1144 u88 88),Z4690,(R Z7755 u116 116),(R Z1144 u88 88)⟩,⟨Z1950,(R (R Z5414 u20 20) u56 56),Z1950,Z1950⟩,⟨Z2783,(R Z5853 u56 56),Z2783,Z2783⟩⟩,⟨⟨(R Z352 u103 103),(R Z4192 u20 20),(R Z6979 u88 88),(R Z352 u103 103)⟩,⟨Z1348,Z5116,Z1348,Z1348⟩,⟨Z2211,Z5521,Z2211,Z2211⟩,⟨(R u124 Z3026 124),(R Z6072 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4342 u42 42),(R Z7203 u88 88),(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1477 29),Z5211,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2360 109),Z5623,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,Z6258,Z3333,Z3333⟩⟩,⟨⟨Z930,Z4508,(R Z7531 u104 104),Z930⟩,⟨Z1604,(R Z5308 u56 56),Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z5724,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3595,(R Z6488 u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3671,(R Z6548 u116 116),(R u65 Z21 65)⟩,⟨Z984,Z4551,Z7588,Z984⟩,⟨(R Z1735 u36 36),(R (R Z5344 u20 20) u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2612 113),(R Z5749 u56 56),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z194,Z3878,(R Z6818 u88 88),Z194⟩,⟨Z1191,Z5060,Z1191,Z1191⟩,⟨Z1999,Z5455,Z1999,Z1999⟩,⟨(R Z2839 u103 103),Z5968,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z503,Z4232,Z7039,Z503⟩,⟨Z1382,Z5142,Z1382,Z1382⟩,⟨(R (R (R Z2263 u36 36) u42 42) u60 60),Z5554,(R (R (R Z2263 u36 36) u42 42) u60 60),(R (R (R Z2263 u36 36) u42 42) u60 60)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6124 u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4398,(R Z7314 u116 116),(R u80 Z713 80)⟩,⟨Z1500,Z5242,Z1500,Z1500⟩,⟨(R u109 Z2412 109),(R Z5648 u56 56),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R Z6378 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,Z6584,(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z4624 u42 42) u103 103),(R Z7647 u88 88),(R u93 Z1076 93)⟩,⟨(R u100 Z1799 100),(R (R Z5366 u20 20) u42 42),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2713 113),(R Z5812 u56 56),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z281,Z4134,(R Z6895 u116 116),Z281⟩,⟨(R u29 Z1267 29),(R Z5079 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,(R (R Z5484 u56 56) u103 103),Z2133,Z2133⟩,⟨Z2942,(R Z6008 u116 116),Z2942,Z2942⟩⟩,⟨⟨Z538,(R Z4264 u20 20),(R Z7087 u104 104),Z538⟩,⟨Z1407,(R Z5171 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z5575,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3205 u128 128),Z6182,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z4446,(R Z7362 u104 104),(R u80 Z807 80)⟩,⟨(R u93 Z1531 93),Z5263,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z5679,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3498,(R Z6426 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,Z6634,(R u65 Z70 65)⟩,⟨Z1116,(R Z4666 u42 42),(R Z7705 u104 104),Z1116⟩,⟨(R u109 Z1917 109),(R (R Z5397 u20 20) u42 42),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2771,(R (R Z5834 u56 56) u103 103),Z2771,Z2771⟩⟩,⟨⟨Z320,Z4170,Z6961,Z320⟩,⟨Z1327,Z5100,Z1327,Z1327⟩,⟨Z2186,(R Z5505 u56 56),Z2186,Z2186⟩,⟨(R u124 Z2988 124),Z6046,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4300 u20 20) u56 56),Z7130,(R u12 Z569 12)⟩,⟨(R u124 Z1446 124),(R Z5195 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2328 109),Z5599,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3280 64),Z6214,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z900,(R Z4486 u42 42),(R Z7505 u88 88),Z900⟩,⟨(R u29 Z1568 29),(R Z5292 u42 42),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z5698 u56 56),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3566,(R Z6460 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,Z6681,(R u65 Z118 65)⟩,⟨Z1149,(R Z4695 u56 56),(R Z7774 u104 104),Z1149⟩,⟨Z1967,Z5429,Z1967,Z1967⟩,⟨Z2787,(R Z5859 u56 56),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4199,(R Z6984 u104 104),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1352,Z5122,Z1352,Z1352⟩,⟨Z2223,Z5526,Z2223,Z2223⟩,⟨(R u124 Z3031 124),Z6082,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4350,Z7216,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5218 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),(R Z5627 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,(R Z6270 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z934,Z4520,Z7536,Z934⟩,⟨(R u64 Z1624 64),(R Z5314 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2554 113),(R (R Z5728 u56 56) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3614,Z6500,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z6556,(R u65 Z25 65)⟩,⟨Z1017,(R Z4594 u42 42),Z7593,Z1017⟩,⟨(R u100 Z1751 100),(R (R Z5348 u20 20) u56 56),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2616 113),(R Z5794 u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z6834,(R u65 Z227 65)⟩,⟨(R Z1196 u88 88),(R Z5065 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5459,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z5982 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4240 u56 56),(R Z7047 u116 116),(R Z507 u76 76)⟩,⟨Z1388,Z5147,Z1388,Z1388⟩,⟨(R u100 Z2273 100),(R (R Z5559 u42 42) u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6136,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4407 u56 56),(R Z7334 u88 88),(R Z746 u16 16)⟩,⟨(R u29 Z1504 29),Z5247,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2433 u103 103),(R Z5655 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3458,Z6394,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z6596,(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z4635 u56 56) u103 103),(R Z7658 u88 88),(R u93 Z1088 93)⟩,⟨(R u100 Z1846 100),(R Z5371 u20 20),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2731,(R (R Z5818 u42 42) u103 103),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z286 72),Z4143,Z6908,(R u72 Z286 72)⟩,⟨(R u93 Z1292 93),(R Z5083 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2173,(R Z5489 u42 42),Z2173,Z2173⟩,⟨(R (R Z2967 u42 42) u60 60),Z6016,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨Z555,(R Z4272 u20 20),Z7092,Z555⟩,⟨Z1411,(R Z5176 u42 42),Z1411,Z1411⟩,⟨(R u109 Z2315 109),Z5580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3209,Z6190,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4455 u56 56),Z7390,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1535 93),(R Z5277 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2503 49),(R (R Z5683 u56 56) u103 103),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3506,Z6434,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,Z6648,(R u1 Z90 1)⟩,⟨Z1127,(R Z4671 u42 42),Z7713,Z1127⟩,⟨Z1937,(R Z5403 u20 20),Z1937,Z1937⟩,⟨Z2775,(R Z5841 u42 42),Z2775,Z2775⟩⟩,⟨⟨(R Z325 u8 8),Z4182,Z6966,(R Z325 u8 8)⟩,⟨Z1333,Z5104,Z1333,Z1333⟩,⟨Z2191,Z5512,Z2191,Z2191⟩,⟨Z2992,(R Z6056 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z579 12),(R Z4312 u20 20),(R Z7149 u104 104),(R u12 Z579 12)⟩,⟨(R u124 Z1454 124),(R (R Z5200 u20 20) u103 103),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2333 45),Z5603,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z6228,Z3317,Z3317⟩⟩,⟨⟨Z908,Z4492,(R Z7510 u88 88),Z908⟩,⟨(R u93 Z1582 93),(R Z5297 u42 42),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R Z5704 u56 56),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3575,(R Z6468 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z6692,(R u65 Z128 65)⟩,⟨Z1155,Z4706,(R (R Z7805 u104 104) u116 116),Z1155⟩,⟨(R Z1972 u104 104),(R Z5435 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2810 u56 56),Z5868,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4208,(R Z6995 u116 116),(R u65 Z440 65)⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨Z2230,Z5531,Z2230,Z2230⟩,⟨(R u124 Z3035 124),Z6092,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z671,Z4367,(R Z7231 u88 88),Z671⟩,⟨(R u93 Z1488 93),Z5224,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R Z5632 u42 42),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3359,Z6278,Z3359,Z3359⟩⟩,⟨⟨(R Z959 u20 20),(R Z4527 u42 42),(R Z7541 u104 104),(R Z959 u20 20)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5323 u20 20) u56 56),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z5733 u42 42),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z6510 u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z6520,(R u1 Z4 1)⟩,⟨Z970,Z4535,(R Z7553 u116 116),Z970⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5334 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2579 49),(R Z5739 u56 56),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3857,(R Z6752 u88 88),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1167,(R Z4720 u56 56),Z7844,Z1167⟩,⟨Z1978,Z5442,Z1978,Z1978⟩,⟨Z2822,Z5954,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z460 12),(R Z4223 u103 103),(R (R Z7010 u104 104) u116 116),(R u12 Z460 12)⟩,⟨Z1364,Z5133,Z1364,Z1364⟩,⟨Z2237,Z5537,Z2237,Z2237⟩,⟨Z3051,Z6113,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),Z4379,Z7246,(R Z695 u16 16)⟩,⟨(R u93 Z1493 93),Z5234,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z5638,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,Z6358,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,(R Z6570 u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z4607 u56 56),(R Z7610 u104 104),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1763,(R Z5357 u20 20),Z1763,Z1763⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R Z5801 u42 42),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z266,Z3888,Z6888,Z266⟩,⟨Z1203,Z5071,Z1203,Z1203⟩,⟨(R Z2107 u42 42),(R Z5474 u42 42),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2901 49),Z5992,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z512,Z4251,(R Z7060 u104 104),Z512⟩,⟨Z1396,Z5163,Z1396,Z1396⟩,⟨(R u124 (R u100 Z2282 100) 124),(R Z5565 u103 103),(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6148 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4424,Z7344,(R u80 Z756 80)⟩,⟨(R u29 Z1509 29),(R Z5254 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),Z5661,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3465,Z6412,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z6612 u104 104),(R u65 Z63 65)⟩,⟨Z1101,(R Z4648 u103 103),(R Z7671 u88 88),Z1101⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5388 u20 20),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2757 u56 56),(R (R Z5824 u56 56) u103 103),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z292,Z4156,(R Z6947 u88 88),Z292⟩,⟨Z1309,Z5090,Z1309,Z1309⟩,⟨Z2179,(R Z5495 u56 56),Z2179,Z2179⟩,⟨Z2978,Z6030,Z2978,Z2978⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4288 u20 20) u42 42),(R Z7108 u88 88),(R Z560 u76 76)⟩,⟨(R u12 Z1419 12),Z5182,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2320 109),Z5589,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3259 u128 128),Z6198,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,Z7494,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),Z5284,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R (R Z5689 u42 42) u56 56),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3540,Z6444,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3803,(R Z6662 u116 116),(R u1 Z101 1)⟩,⟨Z1141,Z4686,Z7739,Z1141⟩,⟨Z1947,(R Z5410 u20 20),Z1947,Z1947⟩,⟨Z2780,(R (R Z5848 u42 42) u56 56),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z334 72),Z4187,(R (R Z6974 u88 88) u104 104),(R u72 Z334 72)⟩,⟨Z1344,(R Z5111 u56 56),Z1344,Z1344⟩,⟨Z2203,(R Z5517 u56 56),Z2203,Z2203⟩,⟨Z3018,Z6066,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4334,(R Z7180 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1474 29),(R Z5206 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z5619,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R Z6248 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z927,(R Z4500 u56 56),(R Z7523 u104 104),Z927⟩,⟨(R u93 Z1593 93),(R Z5303 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z5720,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3591,(R Z6480 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z6540 u104 104),(R u1 Z18 1)⟩,⟨Z980,Z4547,(R (R Z7570 u88 88) u104 104),Z980⟩,⟨Z1712,(R Z5339 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z5745,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 (R u72 Z180 72) 100),Z3873,Z6772,(R u100 (R u72 Z180 72) 100)⟩,⟨Z1174,(R Z5057 u20 20),Z1174,Z1174⟩,⟨Z1987,(R Z5450 u56 56),Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z5962,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z492,(R Z4228 u42 42),(R Z7023 u116 116),Z492⟩,⟨Z1375,Z5139,Z1375,Z1375⟩,⟨Z2241,(R Z5551 u103 103),Z2241,Z2241⟩,⟨(R u124 Z3094 124),Z6118,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4392 u103 103),(R Z7308 u88 88),(R u80 Z710 80)⟩,⟨(R u93 Z1497 93),(R Z5239 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),(R Z5643 u56 56),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3434,(R Z6370 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3721,(R Z6579 u116 116),Z35⟩,⟨Z1042,Z4616,(R Z7636 u88 88),Z1042⟩,⟨(R Z1787 u36 36),(R Z5362 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2682 49),(R Z5807 u56 56),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z275 72),Z4123,Z6892,(R u72 Z275 72)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5075 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2121 109),Z5480,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z6000 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4258 u20 20),Z7084,(R u12 Z522 12)⟩,⟨Z1403,(R Z5167 u103 103),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z5570 u42 42),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3170 64),Z6162,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z776,(R Z4440 u103 103),Z7348,Z776⟩,⟨(R u93 Z1528 93),(R Z5260 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z5675,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3491,(R Z6420 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z6624 u104 104),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z4658 u42 42) u56 56),(R Z7691 u116 116),Z1111⟩,⟨(R u45 Z1873 45),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,(R Z5830 u103 103),Z2768,Z2768⟩⟩,⟨⟨Z314,(R Z4163 u42 42),(R Z6953 u116 116),Z314⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨Z2183,Z5501,Z2183,Z2183⟩,⟨(R u124 Z2985 124),Z6036,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z564,(R Z4296 u20 20),(R Z7120 u104 104),Z564⟩,⟨Z1441,(R Z5188 u56 56),Z1441,Z1441⟩,⟨(R u109 Z2324 109),(R Z5594 u56 56),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3267 64),Z6206,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4479,(R Z7502 u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5288 u56 56) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),(R Z5694 u56 56),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3547,(R Z6454 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z6674,(R u65 Z115 65)⟩,⟨(R Z1145 u88 88),Z4691,Z7761,(R Z1145 u88 88)⟩,⟨Z1956,(R Z5417 u20 20),Z1956,Z1956⟩,⟨Z2784,Z5855,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z380 72),Z4194,(R Z6980 u88 88),(R u72 Z380 72)⟩,⟨Z1349,Z5118,Z1349,Z1349⟩,⟨Z2212,Z5523,Z2212,Z2212⟩,⟨(R u124 Z3028 124),Z6074,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z618,(R Z4343 u42 42),Z7204,Z618⟩,⟨(R u29 Z1478 29),Z5213,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2361 109),Z5624,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z6260,Z3335,Z3335⟩⟩,⟨⟨Z931,Z4510,Z7532,Z931⟩,⟨Z1606,(R Z5309 u56 56),Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R (R Z5725 u42 42) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,Z6494,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3672,Z6550,(R u65 Z22 65)⟩,⟨Z985,Z4552,(R Z7589 u104 104),Z985⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5345 u20 20) u42 42),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2613 113),Z5752,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3879,(R Z6822 u88 88),(R u1 Z195 1)⟩,⟨Z1192,Z5061,Z1192,Z1192⟩,⟨Z2001,(R Z5456 u103 103),Z2001,Z2001⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z5974,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z504,Z4234,Z7042,Z504⟩,⟨Z1383,Z5143,Z1383,Z1383⟩,⟨Z2269,(R Z5555 u56 56),Z2269,Z2269⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6130,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z722,Z4399,Z7315,Z722⟩,⟨(R u29 Z1501 29),(R Z5243 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2420 109),(R Z5649 u56 56),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,Z6382,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3727,Z6586,(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z4626 u103 103),(R Z7648 u88 88),(R u93 Z1077 93)⟩,⟨(R u100 Z1800 100),(R Z5367 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2714 113),(R Z5813 u56 56),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z4135,Z6899,Z283⟩,⟨(R u93 Z1281 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2166,(R Z5486 u103 103),Z2166,Z2166⟩,⟨Z2946,Z6010,Z2946,Z2946⟩⟩,⟨⟨Z550,(R Z4266 u20 20),Z7088,Z550⟩,⟨Z1408,(R Z5172 u42 42),Z1408,Z1408⟩,⟨(R u45 Z2312 45),Z5576,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u128 128),Z6184,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4447,(R Z7370 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1532 93),(R Z5264 u56 56),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2497 49),(R (R Z5680 u42 42) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3500,(R Z6428 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,Z6636,(R u65 Z71 65)⟩,⟨Z1117,(R Z4667 u42 42),(R (R Z7706 u104 104) u116 116),Z1117⟩,⟨(R Z1920 u103 103),(R (R Z5398 u20 20) u42 42),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2772,(R Z5837 u103 103),Z2772,Z2772⟩⟩,⟨⟨(R Z321 u8 8),Z4171,Z6962,(R Z321 u8 8)⟩,⟨Z1328,Z5101,Z1328,Z1328⟩,⟨Z2187,Z5508,Z2187,Z2187⟩,⟨Z2989,Z6050,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z573 12),(R Z4306 u20 20),(R Z7131 u116 116),(R u12 Z573 12)⟩,⟨(R u124 Z1448 124),(R Z5196 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,(R Z5600 u103 103),Z2329,Z2329⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z6216,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z904 u20 20),(R Z4487 u42 42),(R (R Z7506 u88 88) u116 116),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),(R Z5293 u42 42),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z5700,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R (R Z6462 u88 88) u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,Z6682,(R u65 Z125 65)⟩,⟨Z1151,(R Z4696 u56 56),Z7789,Z1151⟩,⟨Z1968,Z5431,Z1968,Z1968⟩,⟨Z2807,Z5862,Z2807,Z2807⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4202,Z6985,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1353,(R Z5123 u56 56),Z1353,Z1353⟩,⟨Z2224,Z5527,Z2224,Z2224⟩,⟨(R u124 Z3032 124),Z6084,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4351,(R Z7219 u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1485 93),Z5220,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2365 109),(R (R Z5628 u56 56) u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3352,(R Z6272 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z936,(R Z4523 u103 103),Z7537,Z936⟩,⟨(R Z1627 u16 16),(R Z5318 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2555 113),(R Z5730 u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3615,(R Z6502 u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3684,Z6558,(R u65 Z26 65)⟩,⟨Z1018,(R Z4595 u42 42),Z7594,Z1018⟩,⟨(R u100 Z1752 100),(R Z5350 u20 20),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2617 113),(R Z5796 u42 42),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z6876,(R u65 Z232 65)⟩,⟨(R Z1197 u88 88),(R Z5066 u42 42),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z5460 u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,⟨(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R Z5984 u88 88),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2891 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z508 u76 76),Z4246,Z7054,(R Z508 u76 76)⟩,⟨Z1391,(R Z5158 u42 42),Z1391,Z1391⟩,⟨(R u124 Z2274 124),(R Z5560 u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6138 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4414,(R (R Z7335 u88 88) u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z5249,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z5656 u42 42),Z2435,Z2435⟩,⟨Z3460,(R Z6402 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R Z6604 u104 104),(R u1 Z43 1)⟩,⟨Z1091,(R (R Z4636 u56 56) u103 103),(R (R Z7660 u88 88) u104 104),Z1091⟩,⟨(R u100 Z1848 100),(R Z5372 u20 20),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2734,(R (R (R Z5819 u42 42) u56 56) u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z287 72),Z4146,(R Z6920 u88 88),(R u72 Z287 72)⟩,⟨(R u93 Z1293 93),(R (R Z5084 u20 20) u56 56),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R (R Z5490 u42 42) u56 56),Z2175,Z2175⟩,⟨(R (R Z2970 u42 42) u60 60),Z6018,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z556,(R Z4280 u20 20),Z7093,Z556⟩,⟨Z1412,(R Z5177 u42 42),Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z5582 u56 56),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3211,Z6191,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4456 u56 56),(R Z7489 u88 88),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1536 93),(R Z5278 u42 42),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2505 49),(R Z5685 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3527,Z6436,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R Z6654 u116 116),(R u1 Z91 1)⟩,⟨Z1128,(R Z4672 u42 42),(R Z7718 u116 116),Z1128⟩,⟨Z1940,(R (R Z5404 u20 20) u56 56),Z1940,Z1940⟩,⟨Z2776,(R Z5842 u42 42),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z328 72),Z4183,Z6967,(R u72 Z328 72)⟩,⟨Z1335,(R Z5107 u103 103),Z1335,Z1335⟩,⟨Z2192,(R Z5513 u103 103),Z2192,Z2192⟩,⟨Z2997,Z6058,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z580 12),Z4314,(R Z7150 u104 104),(R u12 Z580 12)⟩,⟨(R u124 Z1457 124),(R (R Z5201 u20 20) u42 42),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2337 45),(R Z5604 u56 56),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3318,Z6238,Z3318,Z3318⟩⟩,⟨⟨Z920,Z4494,Z7513,Z920⟩,⟨(R u93 Z1583 93),Z5298,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z5707,Z2522,Z2522⟩,⟨Z3578,(R (R Z6470 u88 88) u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,Z6694,(R u65 Z129 65)⟩,⟨Z1158,Z4707,(R (R Z7806 u104 104) u116 116),Z1158⟩,⟨(R Z1973 u104 104),(R Z5436 u42 42),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2815,(R Z5871 u56 56),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R Z7001 u104 104),(R u65 Z446 65)⟩,⟨Z1357,Z5129,Z1357,Z1357⟩,⟨Z2232,Z5533,Z2232,Z2232⟩,⟨Z3038,Z6094,Z3038,Z3038⟩⟩,⟨⟨Z688,Z4370,Z7239,Z688⟩,⟨(R u93 Z1489 93),(R Z5228 u42 42),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),(R Z5633 u42 42),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3373,Z6280,Z3373,Z3373⟩⟩,⟨⟨(R Z960 u20 20),(R Z4528 u42 42),(R Z7542 u104 104),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5325 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,(R (R Z5734 u42 42) u56 56),Z2575,Z2575⟩,⟨Z3632,(R Z6512 u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z6534,(R u1 Z6 1)⟩,⟨Z971,(R Z4539 u56 56),(R Z7555 u116 116),Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5335 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z5741,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3861,Z6753,(R u72 Z173 72)⟩,⟨Z1169,Z4730,Z7846,Z1169⟩,⟨Z1982,Z5443,Z1982,Z1982⟩,⟨Z2828,Z5956,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z462 12),(R Z4224 u103 103),(R Z7014 u104 104),(R u12 Z462 12)⟩,⟨Z1368,(R Z5134 u56 56),Z1368,Z1368⟩,⟨Z2238,(R Z5538 u56 56),Z2238,Z2238⟩,⟨(R u124 Z3081 124),Z6114,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z696,Z4386,(R (R Z7266 u104 104) u116 116),Z696⟩,⟨(R u93 Z1494 93),Z5235,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R Z5639 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3386,Z6362,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,(R Z6572 u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4608 u56 56),Z7625,(R (R Z1038 u88 88) u116 116)⟩,⟨Z1765,(R Z5358 u20 20),Z1765,Z1765⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R Z5803 u56 56),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨Z267,Z3889,(R Z6889 u88 88),Z267⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z5072,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2907 49),Z5994,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z513 12),Z4252,Z7061,(R u12 Z513 12)⟩,⟨Z1400,Z5164,Z1400,Z1400⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z5566 u42 42),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6150,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),Z4426,(R Z7345 u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1510 29),Z5256,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),Z5662,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3467,Z6414,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z6614 u104 104),(R u65 Z64 65)⟩,⟨Z1107,(R Z4650 u42 42),(R Z7680 u88 88),Z1107⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z5389 u20 20),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2762,(R Z5826 u103 103),Z2762,Z2762⟩⟩,⟨⟨Z293,(R Z4159 u103 103),Z6948,Z293⟩,⟨Z1310,Z5091,Z1310,Z1310⟩,⟨Z2180,Z5497,Z2180,Z2180⟩,⟨Z2979,Z6032,Z2979,Z2979⟩⟩,⟨⟨(R Z561 u76 76),(R Z4292 u20 20),(R (R Z7110 u88 88) u104 104),(R Z561 u76 76)⟩,⟨(R u12 Z1425 12),(R Z5183 u56 56),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2321 109),(R Z5590 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3260 u128 128),Z6200,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4467,(R Z7495 u116 116),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5285 u42 42) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z5691 u42 42),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3542,(R Z6450 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3808,(R Z6664 u116 116),(R u1 Z102 1)⟩,⟨(R Z1142 u88 88),Z4687,(R (R Z7742 u104 104) u116 116),(R Z1142 u88 88)⟩,⟨Z1948,(R Z5411 u20 20),Z1948,Z1948⟩,⟨Z2781,(R (R Z5849 u42 42) u56 56),Z2781,Z2781⟩⟩,⟨⟨Z340,Z4188,(R Z6975 u88 88),Z340⟩,⟨Z1345,Z5113,Z1345,Z1345⟩,⟨Z2209,Z5519,Z2209,Z2209⟩,⟨(R Z3020 u60 60),Z6068,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4336,Z7181,(R (R u12 Z588 12) u16 16)⟩,⟨(R u29 Z1475 29),(R Z5207 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2358 109),Z5620,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z6254,Z3327,Z3327⟩⟩,⟨⟨Z928,Z4506,Z7524,Z928⟩,⟨(R u93 Z1594 93),Z5305,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R Z5721 u56 56),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3593,(R Z6484 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z6544,(R u65 Z19 65)⟩,⟨Z981,Z4548,Z7578,Z981⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5340 u20 20),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2590 49),Z5746,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3874,(R Z6794 u88 88),(R u100 Z183 100)⟩,⟨Z1186,Z5058,Z1186,Z1186⟩,⟨Z1996,Z5452,Z1996,Z1996⟩,⟨(R Z2837 u103 103),Z5963,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z495,Z4230,Z7029,Z495⟩,⟨Z1380,(R Z5140 u103 103),Z1380,Z1380⟩,⟨Z2242,(R Z5552 u42 42),Z2242,Z2242⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z6120,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4394 u42 42),Z7311,(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),(R Z5240 u42 42),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),Z5645,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3437,(R Z6372 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z6580 u116 116),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z4619,(R (R Z7644 u88 88) u104 104),(R u29 Z1044 29)⟩,⟨(R Z1788 u36 36),(R Z5364 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2705,Z5809,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z276 72),(R Z4126 u20 20),(R Z6893 u104 104),(R u72 Z276 72)⟩,⟨Z1254,(R Z5076 u20 20),Z1254,Z1254⟩,⟨(R u109 Z2122 109),(R (R Z5481 u42 42) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6002,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z524,(R Z4260 u20 20),Z7085,Z524⟩,⟨Z1404,(R (R Z5168 u56 56) u103 103),Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R Z5571 u42 42),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3171 64),Z6164,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4442 u42 42),Z7351,(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1529 93),(R Z5261 u42 42),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),(R Z5676 u56 56),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3495,Z6422,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z6630 u116 116),(R u65 Z68 65)⟩,⟨Z1112,(R (R Z4659 u42 42) u56 56),Z7692,Z1112⟩,⟨(R u109 Z1905 109),(R (R Z5395 u20 20) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,(R Z5831 u103 103),Z2769,Z2769⟩⟩,⟨⟨Z315,(R Z4164 u42 42),(R Z6959 u88 88),Z315⟩,⟨Z1323,Z5097,Z1323,Z1323⟩,⟨Z2184,Z5502,Z2184,Z2184⟩,⟨(R u124 Z2986 124),Z6038,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4297 u20 20) u56 56),(R Z7122 u116 116),(R u12 Z567 12)⟩,⟨(R u124 Z1443 124),(R Z5189 u56 56),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2325 109),Z5596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3268 64),(R Z6210 u116 116),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4482 u103 103),(R Z7503 u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5290 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z5696,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3563,(R Z6456 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3816,Z6676,(R u65 Z116 65)⟩,⟨(R Z1147 u88 88),Z4692,(R Z7769 u104 104),(R Z1147 u88 88)⟩,⟨Z1957,Z5422,Z1957,Z1957⟩,⟨Z2785,Z5856,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4195,Z6982,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1350,(R Z5119 u103 103),Z1350,Z1350⟩,⟨Z2214,(R Z5524 u103 103),Z2214,Z2214⟩,⟨(R u124 Z3029 124),(R Z6078 u116 116),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4344 u42 42),Z7206,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1479 29),(R Z5215 u42 42),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2362 109),(R (R Z5625 u42 42) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,(R Z6262 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z932,Z4511,(R Z7533 u116 116),Z932⟩,⟨(R u64 Z1615 64),Z5312,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u49 Z2532 49),(R Z5726 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3601,Z6496,Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,Z6552,(R u65 Z23 65)⟩,⟨Z986,(R Z4590 u103 103),(R Z7591 u116 116),Z986⟩,⟨(R u100 Z1749 100),(R Z5346 u20 20),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2614 113),(R Z5790 u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R Z6831 u104 104),(R u65 Z221 65)⟩,⟨Z1193,Z5062,Z1193,Z1193⟩,⟨Z2003,(R Z5457 u42 42),Z2003,Z2003⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),Z5978,(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z505,Z4235,Z7043,Z505⟩,⟨Z1384,(R Z5144 u56 56),Z1384,Z1384⟩,⟨(R u100 Z2270 100),Z5557,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6132,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩,⟨⟨Z724,Z4402,(R Z7324 u104 104),Z724⟩,⟨(R u29 Z1502 29),Z5245,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2421 109),Z5652,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,Z6386,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z6588,(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),(R Z4627 u103 103),(R (R Z7652 u88 88) u104 104),(R u93 Z1082 93)⟩,⟨(R u100 Z1801 100),(R Z5368 u20 20),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2719 113),Z5816,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4138,(R Z6905 u88 88),(R u72 Z284 72)⟩,⟨(R u93 Z1286 93),(R (R Z5081 u20 20) u42 42),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2170,(R Z5487 u103 103),Z2170,Z2170⟩,⟨Z2953,Z6012,Z2953,Z2953⟩⟩,⟨⟨Z551,(R Z4268 u20 20),(R Z7089 u116 116),Z551⟩,⟨Z1409,(R Z5173 u42 42),Z1409,Z1409⟩,⟨(R u109 Z2313 109),(R Z5577 u56 56),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u128 128),(R Z6186 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4450,(R (R Z7371 u104 104) u116 116),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1533 93),Z5266,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2500 49),(R Z5681 u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,Z6430,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z6638,Z88⟩,⟨Z1119,(R Z4668 u42 42),(R Z7707 u104 104),Z1119⟩,⟨Z1924,(R (R (R Z5399 u20 20) u42 42) u56 56),Z1924,Z1924⟩,⟨Z2773,(R Z5838 u42 42),Z2773,Z2773⟩⟩,⟨⟨(R Z322 u8 8),(R Z4175 u56 56),(R Z6963 u104 104),(R Z322 u8 8)⟩,⟨Z1329,Z5102,Z1329,Z1329⟩,⟨Z2188,Z5509,Z2188,Z2188⟩,⟨Z2990,Z6052,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z574 12),(R Z4308 u20 20),(R Z7137 u104 104),(R u12 Z574 12)⟩,⟨Z1450,(R Z5197 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2331 45),(R Z5601 u42 42),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u60 60) 64),Z6218,(R u64 (R (R Z3286 u56 56) u60 60) 64),(R u64 (R (R Z3286 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4490,(R Z7508 u88 88),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z5294 u42 42) u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z5701,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3572,(R (R Z6464 u88 88) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z6683,(R u65 Z126 65)⟩,⟨Z1153,Z4702,(R (R Z7797 u104 104) u116 116),Z1153⟩,⟨Z1969,Z5432,Z1969,Z1969⟩,⟨(R Z2808 u56 56),(R Z5864 u56 56),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z406,Z4204,(R Z6986 u116 116),Z406⟩,⟨Z1354,Z5125,Z1354,Z1354⟩,⟨Z2225,(R Z5528 u56 56),Z2225,Z2225⟩,⟨(R u124 Z3033 124),Z6086,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4362,(R Z7227 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),Z5221,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2381,(R Z5630 u103 103),Z2381,Z2381⟩,⟨Z3353,Z6274,Z3353,Z3353⟩⟩,⟨⟨(R Z957 u20 20),(R Z4524 u103 103),(R Z7539 u104 104),(R Z957 u20 20)⟩,⟨(R u80 Z1638 80),(R (R Z5320 u20 20) u42 42),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2556 113),(R Z5731 u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3616,(R Z6504 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,Z6560,(R u65 Z27 65)⟩,⟨Z1023,(R Z4596 u42 42),(R Z7597 u104 104),Z1023⟩,⟨(R u100 Z1753 100),(R Z5351 u20 20),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2626 u116 116),(R Z5797 u42 42),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z6884,(R u65 Z233 65)⟩,⟨(R Z1198 u88 88),Z5067,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),Z5462,(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,⟨(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),Z5986,(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2892 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R Z509 u76 76),Z4247,(R Z7056 u88 88),(R Z509 u76 76)⟩,⟨Z1392,Z5159,Z1392,Z1392⟩,⟨(R u124 (R u100 Z2276 100) 124),(R Z5561 u103 103),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6140 u104 104),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),Z4415,(R Z7336 u88 88),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5250 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u64 Z2447 64),Z5657,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3462,(R Z6404 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R (R Z6606 u104 104) u116 116),(R u1 Z44 1)⟩,⟨Z1095,(R Z4643 u103 103),(R (R (R Z7661 u88 88) u104 104) u116 116),Z1095⟩,⟨(R u100 Z1853 100),(R (R Z5383 u20 20) u42 42),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2742,(R (R Z5821 u42 42) u103 103),Z2742,Z2742⟩⟩,⟨⟨(R u72 Z288 72),Z4147,Z6921,(R u72 Z288 72)⟩,⟨(R u93 Z1299 93),(R Z5086 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2176,(R Z5492 u42 42),Z2176,Z2176⟩,⟨(R u124 Z2973 124),Z6020,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z557,(R (R Z4281 u20 20) u103 103),Z7097,Z557⟩,⟨Z1413,Z5178,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R Z5583 u56 56),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3216 64),Z6192,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u80 Z819 80),Z4462,Z7491,(R u80 Z819 80)⟩,⟨Z1552,Z5279,Z1552,Z1552⟩,⟨(R u113 Z2506 113),(R Z5686 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z6438,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z6656 u116 116),(R u1 Z92 1)⟩,⟨Z1138,Z4675,Z7725,Z1138⟩,⟨Z1943,(R Z5406 u20 20),Z1943,Z1943⟩,⟨Z2777,(R (R Z5843 u42 42) u56 56),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z329 72),Z4184,(R Z6971 u88 88),(R u72 Z329 72)⟩,⟨Z1336,(R Z5108 u42 42),Z1336,Z1336⟩,⟨Z2197,(R Z5514 u42 42),Z2197,Z2197⟩,⟨Z2999,Z6060,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z581 12),Z4316,Z7165,(R u12 Z581 12)⟩,⟨(R Z1460 u76 76),(R Z5202 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2338 45),Z5606,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z6242,Z3319,Z3319⟩⟩,⟨⟨Z923,Z4495,(R Z7514 u104 104),Z923⟩,⟨(R u93 Z1590 93),(R Z5299 u56 56),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),(R Z5717 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3579,(R (R Z6472 u88 88) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z6696,(R u65 Z130 65)⟩,⟨Z1160,(R Z4715 u56 56),(R Z7810 u104 104),Z1160⟩,⟨(R Z1974 u104 104),Z5438,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2817,Z5875,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z447 65),Z4211,Z7002,(R u65 Z447 65)⟩,⟨Z1358,(R Z5130 u103 103),Z1358,Z1358⟩,⟨Z2233,(R Z5534 u103 103),Z2233,Z2233⟩,⟨Z3041,Z6096,Z3041,Z3041⟩⟩,⟨⟨(R Z692 u16 16),Z4374,(R Z7240 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z5230,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),(R (R Z5634 u42 42) u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3375,Z6288,Z3375,Z3375⟩⟩,⟨⟨Z967,Z4530,(R Z7543 u104 104),Z967⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5328 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5736 u42 42),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,Z6514,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,Z6536,(R u1 Z8 1)⟩,⟨Z972,(R Z4540 u56 56),Z7559,Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5336 u20 20) u56 56),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),Z5742,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u100 (R u72 Z174 72) 100),Z3866,Z6757,(R u100 (R u72 Z174 72) 100)⟩,⟨Z1170,Z4731,Z1170,Z1170⟩,⟨Z1983,(R Z5447 u42 42),Z1983,Z1983⟩,⟨Z2831,Z5958,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z471 12),(R Z4226 u42 42),(R Z7016 u116 116),(R u12 Z471 12)⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨Z2239,Z5540,Z2239,Z2239⟩,⟨(R u124 Z3082 124),Z6115,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4388,Z7285,(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z5236,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),Z5641,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3427,Z6366,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z6576,(R u65 Z32 65)⟩,⟨(R (R Z1040 u88 88) u116 116),Z4614,(R Z7633 u88 88),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1782,(R (R Z5359 u20 20) u56 56),Z1782,Z1782⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z5805,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3890,Z6890,(R Z268 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5073 u20 20),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2115 109),(R Z5477 u56 56),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z5996,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4254 u20 20),Z7082,(R u12 Z518 12)⟩,⟨Z1401,(R (R Z5165 u42 42) u103 103),Z1401,Z1401⟩,⟨(R u45 Z2297 45),(R Z5567 u42 42),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,Z6154,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z758 80),Z4434,Z7346,(R u80 Z758 80)⟩,⟨Z1526,Z5257,Z1526,Z1526⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5673 u42 42),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3488,Z6416,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R Z6616 u104 104),(R u65 Z65 65)⟩,⟨Z1108,(R Z4651 u42 42),Z7688,Z1108⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z5391 u20 20) u103 103),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2763,(R Z5827 u103 103),Z2763,Z2763⟩⟩,⟨⟨Z298,(R Z4160 u103 103),Z6950,Z298⟩,⟨Z1316,Z5093,Z1316,Z1316⟩,⟨Z2181,Z5498,Z2181,Z2181⟩,⟨(R u124 Z2983 124),Z6034,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4294 u20 20),(R (R Z7112 u88 88) u116 116),(R Z562 u76 76)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5185,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),(R Z5591 u42 42),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3261 u128 128),(R Z6202 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,Z7497,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5286 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),(R Z5692 u42 42),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3545,(R Z6451 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3809,(R Z6666 u116 116),(R u1 Z103 1)⟩,⟨(R Z1143 u88 88),Z4688,(R Z7754 u116 116),(R Z1143 u88 88)⟩,⟨Z1949,(R (R Z5413 u20 20) u56 56),Z1949,Z1949⟩,⟨Z2782,(R Z5852 u42 42),Z2782,Z2782⟩⟩,⟨⟨Z343,(R Z4190 u20 20),(R (R Z6976 u88 88) u116 116),Z343⟩,⟨Z1347,Z5114,Z1347,Z1347⟩,⟨Z2210,Z5520,Z2210,Z2210⟩,⟨(R Z3023 u60 60),(R Z6070 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4338 u103 103),(R Z7182 u116 116),(R (R u12 Z590 12) u16 16)⟩,⟨(R u29 Z1476 29),Z5209,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2359 109),(R Z5621 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6256,Z3328,Z3328⟩⟩,⟨⟨Z929,Z4507,(R Z7525 u116 116),Z929⟩,⟨(R u93 Z1595 93),Z5306,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),Z5723,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3594,(R Z6486 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z6546 u116 116),(R u65 Z20 65)⟩,⟨Z983,Z4550,(R Z7580 u104 104),Z983⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5341 u20 20),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2591 49),(R Z5748 u56 56),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 (R u72 Z186 72) 100),Z3875,(R Z6798 u104 104),(R u100 (R u72 Z186 72) 100)⟩,⟨Z1187,Z5059,Z1187,Z1187⟩,⟨Z1998,Z5453,Z1998,Z1998⟩,⟨(R Z2838 u103 103),Z5966,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z502,Z4231,Z7037,Z502⟩,⟨Z1381,(R Z5141 u42 42),Z1381,Z1381⟩,⟨(R u12 Z2249 12),Z5553,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z6122 u88 88),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4395 u42 42),(R Z7312 u104 104),(R u80 Z712 80)⟩,⟨(R u93 Z1499 93),Z5241,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z5646,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,Z6374,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,Z6582,(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R (R Z4623 u42 42) u103 103),(R (R Z7646 u88 88) u116 116),(R u93 Z1070 93)⟩,⟨(R Z1789 u36 36),(R (R Z5365 u20 20) u103 103),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2708 113),Z5810,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4128 u20 20),Z6894,(R u72 Z277 72)⟩,⟨(R u29 Z1255 29),(R Z5077 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),(R Z5483 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),(R Z6006 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z531,(R Z4262 u20 20),Z7086,Z531⟩,⟨Z1406,(R Z5170 u103 103),Z1406,Z1406⟩,⟨(R u45 Z2304 45),(R Z5573 u56 56),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3183,Z6178,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z806 80),(R Z4443 u42 42),Z7353,(R u80 Z806 80)⟩,⟨(R u93 Z1530 93),Z5262,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),Z5678,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3496,Z6424,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R Z6632 u116 116),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4660 u42 42) u56 56),(R Z7697 u104 104),Z1114⟩,⟨(R u109 Z1906 109),(R (R Z5396 u20 20) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,(R (R Z5833 u56 56) u103 103),Z2770,Z2770⟩⟩,⟨⟨Z318,Z4167,Z6960,Z318⟩,⟨Z1326,(R Z5098 u56 56),Z1326,Z1326⟩,⟨Z2185,(R Z5504 u56 56),Z2185,Z2185⟩,⟨(R u124 Z2987 124),Z6040,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4298 u20 20) u56 56),(R Z7129 u104 104),(R u12 Z568 12)⟩,⟨Z1444,Z5192,Z1444,Z1444⟩,⟨(R u109 Z2326 109),Z5597,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3274 64),(R Z6212 u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z883,(R Z4483 u103 103),(R (R Z7504 u88 88) u104 104),Z883⟩,⟨(R u29 Z1567 29),(R Z5291 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z5697,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3564,(R Z6458 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,Z6680,(R u65 Z117 65)⟩,⟨Z1148,(R Z4694 u56 56),(R (R Z7770 u104 104) u116 116),Z1148⟩,⟨Z1960,(R Z5423 u103 103),Z1960,Z1960⟩,⟨Z2786,(R Z5858 u56 56),Z2786,Z2786⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4198,Z6983,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1351,(R Z5120 u42 42),Z1351,Z1351⟩,⟨Z2215,(R Z5525 u42 42),Z2215,Z2215⟩,⟨(R u124 Z3030 124),(R Z6080 u116 116),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4347,(R Z7207 u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1483 29),Z5217,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z5626 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,(R Z6264 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z933,Z4519,Z7535,Z933⟩,⟨(R u64 Z1621 64),(R Z5313 u20 20),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u113 Z2553 113),(R Z5727 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3613,Z6498,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z6554,(R u65 Z24 65)⟩,⟨Z988,(R Z4592 u103 103),Z7592,Z988⟩,⟨(R u100 Z1750 100),(R Z5347 u20 20),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2615 113),(R (R Z5792 u56 56) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z6832,(R u65 Z226 65)⟩,⟨(R Z1195 u88 88),Z5064,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2032,Z5458,Z2032,Z2032⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),Z5980,(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4239 u56 56),(R Z7045 u104 104),(R Z506 u76 76)⟩,⟨Z1385,Z5146,Z1385,Z1385⟩,⟨(R u124 Z2271 124),Z5558,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6134,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4403,(R Z7332 u88 88),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5246,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z5654,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3456,Z6390,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z6592,(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z4631 u103 103),(R Z7653 u88 88),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5369 u20 20) u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z5817 u42 42) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4139,Z6906,(R u72 Z285 72)⟩,⟨(R u93 Z1287 93),(R Z5082 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R Z5488 u42 42),Z2171,Z2171⟩,⟨Z2964,Z6014,Z2964,Z2964⟩⟩,⟨⟨Z554,(R Z4270 u20 20),Z7091,Z554⟩,⟨Z1410,(R (R Z5174 u42 42) u56 56),Z1410,Z1410⟩,⟨(R u109 Z2314 109),Z5579,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u128 128),(R Z6188 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z813 80),Z4451,(R Z7375 u104 104),(R u80 Z813 80)⟩,⟨(R u93 Z1534 93),Z5267,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),(R Z5682 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3505,Z6432,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3793,Z6640,(R u1 Z89 1)⟩,⟨Z1120,(R Z4670 u42 42),(R Z7708 u104 104),Z1120⟩,⟨Z1936,(R (R Z5401 u20 20) u42 42),Z1936,Z1936⟩,⟨Z2774,(R (R Z5839 u42 42) u56 56),Z2774,Z2774⟩⟩,⟨⟨(R Z323 u8 8),(R Z4176 u56 56),(R Z6965 u116 116),(R Z323 u8 8)⟩,⟨Z1330,Z5103,Z1330,Z1330⟩,⟨Z2189,Z5510,Z2189,Z2189⟩,⟨Z2991,(R Z6054 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u12 Z575 12),(R Z4310 u20 20),(R (R Z7146 u104 104) u116 116),(R u12 Z575 12)⟩,⟨(R u124 Z1452 124),(R Z5199 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),Z5602,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R (R Z3289 u56 56) u60 60) 64),Z6220,(R u64 (R (R Z3289 u56 56) u60 60) 64),(R u64 (R (R Z3289 u56 56) u60 60) 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4491,(R Z7509 u88 88),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),(R Z5296 u42 42),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z5703 u56 56),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3574,(R Z6466 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,Z6684,(R u65 Z127 65)⟩,⟨Z1154,Z4703,(R Z7801 u104 104),Z1154⟩,⟨(R Z1971 u104 104),Z5434,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2809 u56 56),(R Z5865 u56 56),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4207,Z6987,(R u65 Z434 65)⟩,⟨Z1355,Z5126,Z1355,Z1355⟩,⟨Z2229,Z5530,Z2229,Z2229⟩,⟨(R u124 Z3034 124),Z6088,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4366,(R (R Z7230 u88 88) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5222,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z5631 u103 103),Z2382,Z2382⟩,⟨Z3357,Z6276,Z3357,Z3357⟩⟩,⟨⟨(R Z958 u20 20),(R Z4526 u42 42),(R (R Z7540 u104 104) u116 116),(R Z958 u20 20)⟩,⟨(R u80 Z1644 80),(R Z5322 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2557 113),(R Z5732 u42 42),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,Z6508,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3690,Z6562,(R u65 Z28 65)⟩,⟨Z1029,Z4599,(R Z7605 u104 104),Z1029⟩,⟨Z1755,(R Z5354 u20 20),Z1755,Z1755⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z5798 u42 42) u56 56),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z244,Z3886,Z6885,Z244⟩,⟨(R Z1199 u88 88),Z5068,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z5463,Z2083,Z2083⟩,⟨Z2893,Z5988,Z2893,Z2893⟩⟩,⟨⟨Z510,Z4248,Z7057,Z510⟩,⟨Z1394,Z5160,Z1394,Z1394⟩,⟨(R u100 Z2279 100),(R (R Z5562 u56 56) u103 103),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6142,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z750,Z4418,(R (R Z7337 u88 88) u116 116),Z750⟩,⟨(R u29 Z1507 29),(R Z5251 u42 42),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u64 Z2452 64),Z5658,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3463,Z6408,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R (R Z6608 u104 104) u116 116),(R u1 Z45 1)⟩,⟨Z1096,(R Z4644 u103 103),(R (R Z7664 u88 88) u104 104),Z1096⟩,⟨(R u100 Z1859 100),(R Z5385 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2754,(R (R Z5822 u42 42) u103 103),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z289 72),Z4148,Z6923,(R u72 Z289 72)⟩,⟨Z1304,(R Z5087 u20 20),Z1304,Z1304⟩,⟨Z2177,(R Z5493 u42 42),Z2177,Z2177⟩,⟨(R u124 Z2975 124),Z6022,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z558,(R (R Z4282 u20 20) u103 103),(R Z7099 u104 104),Z558⟩,⟨Z1414,(R Z5179 u56 56),Z1414,Z1414⟩,⟨(R u109 Z2318 109),Z5586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,Z6194,Z3237,Z3237⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4463,Z7492,(R u80 (R u72 Z823 72) 80)⟩,⟨Z1553,(R Z5281 u56 56),Z1553,Z1553⟩,⟨(R u113 Z2507 113),(R Z5687 u42 42),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z6440,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R Z6658 u116 116),(R u1 Z99 1)⟩,⟨Z1139,(R Z4679 u56 56),(R Z7733 u104 104),Z1139⟩,⟨Z1945,(R Z5407 u20 20),Z1945,Z1945⟩,⟨Z2778,(R Z5845 u42 42),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z331 72),Z4185,(R Z6972 u88 88),(R u72 Z331 72)⟩,⟨Z1341,Z5109,Z1341,Z1341⟩,⟨Z2198,Z5515,Z2198,Z2198⟩,⟨Z3011,Z6062,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z585 12),Z4320,Z7177,(R u12 Z585 12)⟩,⟨(R u29 Z1469 29),(R Z5203 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),Z5607,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,Z6244,Z3320,Z3320⟩⟩,⟨⟨Z924,(R Z4498 u56 56),(R Z7516 u116 116),Z924⟩,⟨(R u93 Z1591 93),Z5301,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z5718 u42 42),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3585,(R Z6474 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z139,Z3855,Z6720,Z139⟩,⟨Z1161,(R Z4716 u56 56),Z7825,Z1161⟩,⟨Z1975,(R Z5439 u56 56),Z1975,Z1975⟩,⟨Z2818,(R Z5907 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z455,Z4212,(R Z7003 u116 116),Z455⟩,⟨Z1359,(R Z5131 u42 42),Z1359,Z1359⟩,⟨Z2235,(R Z5535 u42 42),Z2235,Z2235⟩,⟨Z3043,Z6103,Z3043,Z3043⟩⟩,⟨⟨(R Z693 u16 16),Z4375,Z7241,(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5231 u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),(R Z5636 u42 42),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3382,Z6350,Z3382,Z3382⟩⟩,⟨⟨Z968,Z4531,(R Z7544 u104 104),Z968⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5737 u42 42),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3635,Z6516,Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40491 ok40491)
