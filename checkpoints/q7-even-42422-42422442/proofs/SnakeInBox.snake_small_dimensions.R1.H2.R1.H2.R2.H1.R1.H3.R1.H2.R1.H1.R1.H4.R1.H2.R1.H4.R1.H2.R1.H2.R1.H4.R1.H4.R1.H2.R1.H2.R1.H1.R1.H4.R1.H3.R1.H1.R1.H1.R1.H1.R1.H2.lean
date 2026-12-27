import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38590 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 1130534361642156102) (lf 57349)) (node (lf 101715094446217) (lf 13087801408) (lf 1044943972181000240) (lf 101715094446217)) (node (lf 2056383) (lf 1144006674933071902) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 107762542403652) (lf 6510338135) (lf 6510338135))) (node (node (lf 1122313) (lf 3391797) (lf 7674728314962298044424) (lf 1122313)) (node (lf 6641602578041397330052) (lf 864783497096069136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042086981) (lf 123156577386542) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 1107970729880502284) (lf 16443613413) (lf 16443613413))) (node (node (lf 25839664226311) (lf 3260777) (lf 140747018862606) (lf 25839664226311)) (node (lf 26941189349415) (lf 6346391613663047041048) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 11543314476) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 1130517865746268182) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 954848888547205148) (lf 101166210285606) (lf 99516339626131)) (node (lf 65424767508519) (lf 139648178307096) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653250196) (lf 9371900851529957670964) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 882796796832153638) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1597579) (lf 3375377) (lf 1108013062084804712) (lf 1597579)) (node (lf 1286173) (lf 1008923977362178134) (lf 9445804930211334963268) (lf 1286173)) (node (lf 12953559213) (lf 963857187447619614) (lf 12953559213) (lf 12953559213)) (node (lf 1144037465621446814) (lf 1130494775062216712) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 684626317392527492) (lf 3408193) (lf 7231763265011608305676) (lf 684626317392527492)) (node (lf 1035920284480454790) (lf 9371720687753653223440) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 126458200121538) (lf 918839888374759488) (lf 126458200121538) (lf 126458200121538)) (node (lf 7986798631) (lf 882790748645785614) (lf 7986798631) (lf 7986798631))) (node (node (lf 86871016292486) (lf 3252619) (lf 91269397528596) (lf 86871016292486)) (node (lf 35737416622097) (lf 1008898685709058072) (lf 35737416622097) (lf 35737416622097)) (node (lf 5033746447) (lf 12080021550) (lf 5033746447) (lf 5033746447)) (node (lf 17248919785) (lf 1007664) (lf 17248919785) (lf 17248919785))) (node (node (lf 7822230218758660702340) (lf 94569275613228) (lf 107764488110136) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 774704902646890524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 9371909859828724056118) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753999134952) (lf 138001057775664) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 10000343173) (lf 3522845) (lf 6124958618387998687240) (lf 10000343173)) (node (lf 105014031999119) (lf 7084234350616960499728) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341855) (lf 105563719991326) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1130534357481406472) (lf 942183) (lf 942183))) (node (node (lf 42332338626565) (lf 3375437) (lf 127552744914956) (lf 42332338626565)) (node (lf 8560118005452542083208) (lf 7822239221555506102288) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 14362673238) (lf 44535120437257) (lf 44535120437257)) (node (lf 1621353597059760200) (lf 698140415546802196) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605734408) (lf 702640711203520528) (lf 8560172037099036901396) (lf 10035389090457605734408)) (node (lf 1482805) (lf 963853888912736280) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1144019866924613678) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 16846323828) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 810742495423397932) (lf 135253218738246) (lf 87421443301511)) (node (lf 12953526455) (lf 98966515908636) (lf 12953526455) (lf 12953526455)) (node (lf 5704851481) (lf 117660629778496) (lf 5704851481) (lf 5704851481)) (node (lf 115457138711704186097745982) (lf 882806692436803640) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 101164197019656) (lf 2617368583)) (node (lf 29140078338053) (lf 85771570872336) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 94569274654764) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 828747552983023628) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95118293082253) (lf 3473755) (lf 9445669791436188024844) (lf 95118293082253)) (node (lf 33538393350181) (lf 9371864802941729341456) (lf 33538393350181) (lf 33538393350181)) (node (lf 42336231399437) (lf 9371756731943835041836) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1130533258775068692) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14161191059) (lf 9664225296) (lf 8560181045397803286550) (lf 14161191059)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929188018558074372242) (lf 8264961099116549947444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 891802896575283236) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 376867) (lf 9445624768634053771300) (lf 7896026205551422750854)) (node (lf 499763) (lf 8265060165114212745244) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 9371900864724097204300) (lf 2056415) (lf 2056415)) (node (lf 17249067233) (lf 1062957274601717828) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1130531063778312272) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 112163272884296) (lf 7305793459875714990136) (lf 828746454143238280)) (node (lf 1400987) (lf 7084324430306089467934) (lf 1400987) (lf 1400987)) (node (lf 778327) (lf 698134917183275016) (lf 778327) (lf 778327))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 8560181037701221892104) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 963862688898400272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 864790095776448564) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 675618017685717006) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 3195245) (lf 891790796242944014) (lf 2080497675)) (node (lf 61026184060943) (lf 7526983234382605828120) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 112161729380396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438291503) (lf 1071941933532561430) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339658901) (lf 774708756708950046) (lf 130853024677926) (lf 99516339658901)) (node (lf 34638307581975) (lf 7526983236581629083676) (lf 34638307581975) (lf 34638307581975)) (node (lf 7986667591) (lf 7822284278442500816950) (lf 7986667591) (lf 7986667591)) (node (lf 140204310192311) (lf 936839992360697894) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1089541) (lf 3522835) (lf 1099008061853302892) (lf 1089541)) (node (lf 1279055281468424204) (lf 15033720928) (lf 9003056051943247773766) (lf 1279055281468424204)) (node (lf 12684992669) (lf 810734799177547806) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 828737106481709064) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 756688309946753156) (lf 3522881) (lf 81373255860236) (lf 756688309946753156)) (node (lf 92919941079177) (lf 918813493921431568) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 12886278208) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 936833944174329870) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898509) (lf 3416479) (lf 108861583835156) (lf 44531361898509)) (node (lf 1369129474381430800) (lf 6641602569237720039448) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12322920488879407054918) (lf 918834384642424878) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 1153052362330144976) (lf 13154607172) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 17044108140563) (lf 98967322124340) (lf 130854232637496) (lf 17044108140563)) (node (lf 35737953558581) (lf 8264916049926136627228) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 954868679756546112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753999036600) (lf 138001997414448) (lf 140753999036600) (lf 140753999036600)))) (node (node (node (lf 11074117765) (lf 3473695) (lf 8781289765007005958152) (lf 11074117765)) (node (lf 999903581552459926) (lf 7895891089861657165840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 10603790366) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1130538755527983112) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3359055) (lf 8707601870102859120652) (lf 42334217805837)) (node (lf 3154485291) (lf 7527136352371890192400) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 864785690750468140) (lf 7047094345) (lf 7047094345)) (node (lf 1908967) (lf 747682760227078164) (lf 1908967) (lf 1908967))) (node (node (lf 114908697043081) (lf 89619861717008) (lf 8560226080294565445652) (lf 114908697043081)) (node (lf 64325255864357) (lf 810731500642664472) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101206733) (lf 139646433034286) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 16846340214) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 94568939323436) (lf 140751448047696) (lf 118207768879239)) (node (lf 106115288703145) (lf 9371765730346996776988) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549291054011318296) (lf 139650862661696) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 9445881521099734106302) (lf 936849887965347896) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4765048839) (lf 3375405) (lf 127552476479496) (lf 4765048839)) (node (lf 10773348923200854310916) (lf 711647909048991760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922744) (lf 94569274867756) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093893) (lf 3375457) (lf 9445408583757311688718) (lf 112710479093893)) (node (lf 59926403915789) (lf 123154966773776) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 7896026213243641315372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933164) (lf 1130538756333289492) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1220629) (lf 89620398587928) (lf 9445804904922567524374) (lf 1220629)) (node (lf 134702322458773) (lf 918817891968155672) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704818709) (lf 8265006135112823734324) (lf 5704818709) (lf 5704818709)) (node (lf 69826975162455) (lf 1062939682415673380) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1677910037) (lf 12080930868) (lf 9445804913718660546598) (lf 1677910037)) (node (lf 417835) (lf 9371900838335818137628) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 139651667968076) (lf 1728667) (lf 1728667)) (node (lf 2105537) (lf 1098986071620747332) (lf 2105537) (lf 2105537))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1130534362313244752) (lf 1335429)) (node (lf 237595) (lf 1597512) (lf 7674737355146901635140) (lf 237595)) (node (lf 1548349) (lf 7895981169550786134046) (lf 1548349) (lf 1548349)) (node (lf 778271) (lf 698139315229851656) (lf 778271) (lf 778271))) (node (node (lf 84122371432583) (lf 3277113) (lf 8560226073697495678984) (lf 84122371432583)) (node (lf 10847144912193109418018) (lf 774698303832293392) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1026937276964839618) (lf 1008905283852566580) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449944167) (lf 738675560569667598) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3342701) (lf 9445615749340171108366) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 92369177657368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 9371900847131911159852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130538756467507222) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136316053) (lf 864780749256523806) (lf 13153894448) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 810740302372831260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 12214403126) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 1062940781927301158) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 4630585349) (lf 3277079) (lf 5239505895649074839560) (lf 4630585349)) (node (lf 990895282651873428) (lf 17046683715) (lf 9445831952908610863174) (lf 990895282651873428)) (node (lf 4362592303) (lf 9371756724247253647390) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942032) (lf 891797947497889800) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9597722763) (lf 3227973) (lf 9445408582657800060940) (lf 9597722763)) (node (lf 128104447402121) (lf 9664053264) (lf 128104447402121) (lf 128104447402121)) (node (lf 5436416071) (lf 123156577386568) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 1062934733740933134) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175837705) (lf 3441023) (lf 140747421515796) (lf 26939175837705)) (node (lf 3691405331) (lf 8264916047727113371672) (lf 3691405331) (lf 3691405331)) (node (lf 12322920488879004368910) (lf 12214255662) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 140753462165712) (lf 13959913552) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 30238650327059) (lf 11275624520) (lf 114362363281476) (lf 30238650327059)) (node (lf 1405154423445291032) (lf 85766739181596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510272597) (lf 7822338327135587500096) (lf 6510272597) (lf 6510272597)) (node (lf 1007723) (lf 138004279394352) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221798021) (lf 3195173) (lf 7305577260705321746440) (lf 13221798021)) (node (lf 319523) (lf 6346382602065745772560) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 7896161313535881281566) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 10403020812) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743115) (lf 3539279) (lf 7305739392490930634764) (lf 95117487743115)) (node (lf 90068884478223274941366282) (lf 9371810759746200797200) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 630859) (lf 1008900880973807660) (lf 630859) (lf 630859)) (node (lf 15638241449) (lf 1130504671472320532) (lf 15638241449) (lf 15638241449))) (node (node (lf 114358941237388) (lf 89619861930000) (lf 108861718052886) (lf 114358941237388)) (node (lf 93091568025198314593337380) (lf 819738699897421848) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 963886874261880878) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 747687708499165220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488007) (lf 11544059948) (lf 135255768875116) (lf 100615985488007)) (node (lf 12416622761) (lf 8265006121918684200988) (lf 12416622761) (lf 12416622761)) (node (lf 12765696389844098957338) (lf 1144026463994478664) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2105473) (lf 1130537659237564472) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 7305649318299359805448) (lf 13355786375)) (node (lf 125905692598437) (lf 7526983229984559317008) (lf 125905692598437) (lf 125905692598437)) (node (lf 614467) (lf 1008900885806055468) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1130531059214909452) (lf 7315693605) (lf 7315693605))) (node (node (lf 7526974222789667537028) (lf 3514795) (lf 101164599672846) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 702645107840745496) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 7527136367765052981292) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726093) (lf 747682760361295894) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190542357) (lf 954846689523949592) (lf 108862657576996) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 7896125281440327368728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 963869282075738164) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 1130534359360454692) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759285257) (lf 12215148598) (lf 1062950674377408560) (lf 31337759285257)) (node (lf 1564861) (lf 774711505488019486) (lf 1564861) (lf 1564861)) (node (lf 15101305045) (lf 139652204838996) (lf 15101305045) (lf 15101305045)) (node (lf 3187075) (lf 936857584546742342) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3195149) (lf 1130533264412213352) (lf 1335431)) (node (lf 1286299) (lf 963886874261880899) (lf 8560226106682844512324) (lf 1286299)) (node (lf 4094074925) (lf 864777994169073694) (lf 4094074925) (lf 4094074925)) (node (lf 15101321375) (lf 16845438984) (lf 15101321375) (lf 15101321375))) (node (node (lf 92918464454789) (lf 3506491) (lf 9445804897225986129928) (lf 92918464454789)) (node (lf 127005875314855) (lf 7527046280379342618640) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 963870387090407478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 85221681004558) (lf 7986864231) (lf 7986864231))) (node (node (lf 711647915559436422) (lf 3195253) (lf 8560226076996030562318) (lf 711647915559436422)) (node (lf 91277957943850287122137102) (lf 92369177870360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449747527) (lf 9371954890327439704108) (lf 7449747527) (lf 7449747527)) (node (lf 16040960209) (lf 11141341222) (lf 16040960209) (lf 16040960209))) (node (node (lf 117110136283269) (lf 954849988058832926) (lf 15838576688) (lf 117110136283269)) (node (lf 135801968320663) (lf 11275567132) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 7896161326730020814902) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985321) (lf 1098969578946330662) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 7305541231908302716936) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 6346364587667236257808) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4228309023) (lf 100066161770526) (lf 4228309023) (lf 4228309023)) (node (lf 876645) (lf 1130531058946473992) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 101164465455116) (lf 7453250302387237781643)) (node (lf 128105521160329) (lf 98965710602256) (lf 128105521160329) (lf 128105521160329)) (node (lf 4899528713) (lf 963886879764824148) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 1098963530759962638) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035244958226898321416) (lf 3178881) (lf 7305739396888977145876) (lf 10035244958226898321416)) (node (lf 16308936883) (lf 864774695634190360) (lf 16308936883) (lf 16308936883)) (node (lf 5436448785) (lf 954868679756480558) (lf 5436448785) (lf 5436448785)) (node (lf 7986896979) (lf 15838961772) (lf 7986896979) (lf 7986896979))) (node (node (lf 84023517546404981246148614) (lf 94568939110444) (lf 140750642741316) (lf 84023517546404981246148614)) (node (lf 101717107974297) (lf 10469359644) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510272537) (lf 8265096213702441074752) (lf 6510272537) (lf 6510272537)) (node (lf 2089087) (lf 138004682096688) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3326245) (lf 82472499068936) (lf 1543577607)) (node (lf 1368227) (lf 7084252365015470014480) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 9371909846634584522782) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 747682759690207244) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3211609) (lf 9445615748240659480588) (lf 112711552835723)) (node (lf 1053936882281627786) (lf 9664266256) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 810742495758942252) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 1130512368053829652) (lf 7315742763) (lf 7315742763))) (node (node (lf 1543675923) (lf 954842291477438480) (lf 135249997512726) (lf 1543675923)) (node (lf 134702322573477) (lf 9371765728147973521432) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 15033172014) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 828752501791981604) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 10939334702) (lf 140753998184566) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 954848888547246108) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 1144031961552699464) (lf 2056413) (lf 2056413)) (node (lf 211114890362944) (lf 936856485035114564) (lf 211114890362944) (lf 211114890362944)))) (node (node (node (lf 11208417415) (lf 3522863) (lf 891787497708060680) (lf 11208417415)) (node (lf 99517413499013) (lf 774711504548495376) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 11274879022) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1071941932861472780) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980976582788) (lf 3309923) (lf 127552879132686) (lf 7527046286980976582788)) (node (lf 1062944631225090188) (lf 7526974227183351070744) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301381) (lf 105564659515436) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 1130511268676403222) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840614172431630340) (lf 711654507528044572) (lf 130852890460196) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 117657945423896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 7896125296833490157620) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783959) (lf 1130538757407031332) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330428896601853558792) (lf 954868679756505152) (lf 891820483057057840) (lf 10330428896601853558792)) (node (lf 2056381) (lf 92369580523550) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 139653010145376) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 1130531063107223622) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1130537660177088582) (lf 90117)) (node (lf 828746454143238280) (lf 1144019866924638272) (lf 1107994367903711280) (lf 828746454143238280)) (node (lf 1466539) (lf 774706000413687838) (lf 1466539) (lf 1466539)) (node (lf 794719) (lf 114359612170320) (lf 794719) (lf 794719))) (node (node (lf 40133852274697) (lf 3424565) (lf 8560172030501967134728) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 92368640999440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734412128261) (lf 1376302) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 1130538755796418572) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 3309929) (lf 9445480641351349747726) (lf 25840603766799)) (node (lf 61026184060971) (lf 711652307095502872) (lf 61026184060971) (lf 61026184060971)) (node (lf 130306960629957) (lf 1144008871808401452) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735147) (lf 1044920335768289302) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108525670547) (lf 963856087936163868) (lf 107763280150566) (lf 117108525670547)) (node (lf 65424767508503) (lf 6346391615862070296604) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 117659824472116) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 1130511269750145062) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335443) (lf 3408145) (lf 1130538761970434152) (lf 1335443)) (node (lf 10478020865789331144716) (lf 14362001443) (lf 8560226107782356140102) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 1008893184392413214) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 85221278351368) (lf 1843297) (lf 1843297))) (node (node (lf 756683911430455428) (lf 3440961) (lf 7305550241306580729868) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 819734300642885648) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117661100425350) (lf 954868685393788992) (lf 117661100425350) (lf 117661100425350)) (node (lf 6912794663) (lf 1130511268139532302) (lf 6912794663) (lf 6912794663))) (node (node (lf 1187857) (lf 3449251) (lf 9932505108) (lf 1187857)) (node (lf 35737416605713) (lf 11275534360) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862215) (lf 1144013269854748718) (lf 7449862215) (lf 7449862215)) (node (lf 15906709713) (lf 2056240) (lf 15906709713) (lf 15906709713))) (node (node (lf 7822230220957683957892) (lf 107213927809068) (lf 108863999754296) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 7527046286976412385308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 123157516910646) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760913526968) (lf 107762541953072) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 11074084997) (lf 3359007) (lf 7231763262812585050120) (lf 11074084997)) (node (lf 122606218043535) (lf 684626313029550096) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575607) (lf 9371810767442782191646) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1098963530357309448) (lf 843843) (lf 843843))) (node (node (lf 24740957921293) (lf 3391821) (lf 129751768203276) (lf 24740957921293)) (node (lf 1044936279962468488) (lf 8264961079325340647440) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047028805) (lf 15033761888) (lf 7047028805) (lf 7047028805)) (node (lf 1621353597059760200) (lf 16845537300) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 79724190736521) (lf 734173610343907344) (lf 7674737328758622568468) (lf 79724190736521)) (node (lf 31339638579237) (lf 1008889885857529880) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 112155286896686) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 16509747227) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 864785697394393132) (lf 140750776959046) (lf 100615985504407)) (node (lf 101717107875993) (lf 7084369465202851627036) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510157849) (lf 9371909865326282195008) (lf 6510157849) (lf 6510157849)) (node (lf 115457101795695841518534718) (lf 1130511270958104632) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 107761266884616) (lf 4764852231)) (node (lf 55528894341157) (lf 9371648630159615164432) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231151800) (lf 810742502201393196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876069) (lf 882790748511567884) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3490139) (lf 9445795892225754628108) (lf 112710479126669)) (node (lf 26941055082509) (lf 116557896908816) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 7084369473998944649260) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1071941933398343700) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 1143993478645571600) (lf 9445624760937472376854) (lf 12013723795)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 1744981) (lf 100067638165556) (lf 1744981) (lf 1744981)) (node (lf 69826975260759) (lf 1130512369127571492) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1253401) (lf 1335342) (lf 9445615762534310641702) (lf 1253401)) (node (lf 499755) (lf 112160655638556) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 117661435084876) (lf 1826971) (lf 1826971)) (node (lf 17249067201) (lf 1130533261996294212) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1062963871671484496) (lf 1106053)) (node (lf 101165338640520) (lf 116553870278723) (lf 7674728341350577111096) (lf 101165338640520)) (node (lf 2056363) (lf 774706002158518302) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1130480481410842632) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205143286557491204) (lf 3473719) (lf 9002902895471056437256) (lf 9740205143286557491204)) (node (lf 1368103) (lf 1008898685172187152) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 98967321378868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1130485979371716622) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 3244397) (lf 7305793436785970806798) (lf 3154239499)) (node (lf 25841409253391) (lf 86871619387416) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 9371864818334892130348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 1130534358420930582) (lf 8523735087) (lf 8523735087))) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 135251071254566) (lf 117108525703317)) (node (lf 65424633159703) (lf 86871887822876) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839052823) (lf 8265006136212335362102) (lf 5839052823) (lf 5839052823)) (node (lf 9372058511608756486326) (lf 1130517866820010022) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 872488965) (lf 3195157) (lf 1130537662727225452) (lf 872488965)) (node (lf 103914386137229) (lf 15033172035) (lf 9076843028238220197958) (lf 103914386137229)) (node (lf 864795044384964764) (lf 7822230222052832739358) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942032) (lf 1130504670667014152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1138699) (lf 3547567) (lf 7305577262904345001996) (lf 1138699)) (node (lf 128104447402149) (lf 954842291477266448) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528773) (lf 1144019869743693888) (lf 4899528773) (lf 4899528773)) (node (lf 15638257831) (lf 1130517865209397262) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854089) (lf 3359103) (lf 114359142055956) (lf 26939175854089)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 12322848423588385046542) (lf 954863182198259758) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 140753462198504) (lf 16845930564) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 30238650343447) (lf 100066833752118) (lf 135252279214136) (lf 30238650343447)) (node (lf 31339772813337) (lf 94568469331996) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 963875879145504832) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140753864818872) (lf 114359611818032) (lf 140753864818872) (lf 140753864818872)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 9445372551661757775880) (lf 13221601413)) (node (lf 999903581552459918) (lf 83572547584016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 1144001175227007006) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 698136016963354636) (lf 1925349) (lf 1925349))) (node (node (lf 80999653353768227677749252) (lf 3408207) (lf 7305658327697637818380) (lf 80999653353768227677749252)) (node (lf 3020251147) (lf 7822284257551779889168) (lf 3020251147) (lf 3020251147)) (node (lf 5436416009) (lf 94562832203820) (lf 5436416009) (lf 5436416009)) (node (lf 15638257833) (lf 1130494775867523092) (lf 15638257833) (lf 15638257833))) (node (node (lf 79724123619464) (lf 79169333870608) (lf 9445831925420820168724) (lf 79724123619464)) (node (lf 64325255864341) (lf 8264952076524132401176) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 954875276826345518) (lf 14027432081) (lf 14027432081)) (node (lf 64329148440629) (lf 17181139072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 118209782161559) (lf 107213927022636) (lf 130857453863016) (lf 118209782161559)) (node (lf 106115288703129) (lf 864776895194464284) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007711) (lf 954875276826345544) (lf 1007711) (lf 1007711)) (node (lf 9445881521099733975230) (lf 1130531062167699512) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3391789) (lf 130851011411976) (lf 9597689991)) (node (lf 10773348927598900822020) (lf 6715326490739862650896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441906360) (lf 918828893258481708) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835717) (lf 3408225) (lf 90169483231246) (lf 112711552835717)) (node (lf 90671650296583557193433100) (lf 139647641436176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124497688531386436) (lf 100067101294636) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429720636300764741676) (lf 16845553686) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 15944596496403) (lf 864780748853870616) (lf 11006246948) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 954846689523990552) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433429) (lf 105565196386356) (lf 7852433429) (lf 7852433429)) (node (lf 69826975031351) (lf 1062939680268189732) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301641) (lf 12080144436) (lf 882806686598234160) (lf 31337759301641)) (node (lf 417819) (lf 117658213859356) (lf 417819) (lf 417819)) (node (lf 2056395) (lf 117661971955796) (lf 2056395) (lf 2056395)) (node (lf 17248821441) (lf 1130537660042870852) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 1130537660848177232) (lf 1597573)) (node (lf 253979) (lf 954875276826345539) (lf 8560181070686570725444) (lf 253979)) (node (lf 4362575925) (lf 94568603549726) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 1130484879457419272) (lf 8523603999) (lf 8523603999))) (node (node (lf 92918464454791) (lf 3359035) (lf 9445669789237164769288) (lf 92918464454791)) (node (lf 10847144907794593103878) (lf 6641602564839673528336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 954875284410613892) (lf 12080971828) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7986815079) (lf 1130493675953225742) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 3162479) (lf 7674737325460087685134) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 810740302104395800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 117659287601196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139654017663206) (lf 11007123492) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 864777994370547742) (lf 13288128560) (lf 99516339626117)) (node (lf 101717107859607) (lf 864783497901375516) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 1144014369366540342) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249001705) (lf 1130533259983028262) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 5460866824533992112136) (lf 1409392645)) (node (lf 990895282651873420) (lf 5756068777307456864272) (lf 9445804936808404729936) (lf 990895282651873420)) (node (lf 4362592287) (lf 7084369466302363254814) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668560) (lf 1130512367248523272) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13624254603) (lf 3293509) (lf 90169349013516) (lf 13624254603)) (node (lf 101716168319113) (lf 1143993478645399568) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1376328) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130533258372415502) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3473791) (lf 7231862348601457147924) (lf 44531361882121)) (node (lf 7717969971) (lf 94568200896536) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 1144014369366392878) (lf 1712209) (lf 1712209)) (node (lf 140753327947984) (lf 16846028880) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 47832446984211) (lf 13087604808) (lf 127556503011396) (lf 47832446984211)) (node (lf 1405158271937331224) (lf 918820090991198236) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 5839167561) (lf 7896125303430559924288) (lf 5839167561) (lf 5839167561)) (node (lf 2089211) (lf 129752774836272) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7674512142180183867400) (lf 7231862348606289805445)) (node (lf 352291) (lf 702640709794234384) (lf 352291) (lf 352291)) (node (lf 70922862534705) (lf 116558836432926) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 16845471756) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3359063) (lf 7305793435686459179020) (lf 112709673787531)) (node (lf 11611234443) (lf 918813493921644560) (lf 11611234443) (lf 11611234443)) (node (lf 876619) (lf 11543101484) (lf 876619) (lf 876619)) (node (lf 15638241449) (lf 882790749048438804) (lf 15638241449) (lf 15638241449))) (node (node (lf 114358941237384) (lf 79169669586960) (lf 114359276273686) (lf 114358941237384)) (node (lf 93091568025198314593337364) (lf 7527091320773662916632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 14227767342) (lf 5839167571) (lf 5839167571)) (node (lf 16443662549) (lf 1130494776941264932) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532423) (lf 100066497314862) (lf 135255903092846) (lf 118208171532423)) (node (lf 12416622745) (lf 105563585773596) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 14227767368) (lf 1827037) (lf 1827037)) (node (lf 70927023611969) (lf 1130538758749208632) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134610055) (lf 3408175) (lf 9445471630853560107016) (lf 10134610055)) (node (lf 99517145063557) (lf 7822131135164449013776) (lf 99517145063557) (lf 99517145063557)) (node (lf 680003) (lf 11544100908) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1062926485121359884) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 3539297) (lf 107761669537806) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 6641530511643681980440) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 7822284272944942678060) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 85222217875478) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801155093) (lf 963853888912908312) (lf 114360215797796) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 112160387203096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 1008905279020531764) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 1098968479434702884) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893641) (lf 12214362166) (lf 1071957873766367280) (lf 1677893641)) (node (lf 1548467) (lf 92369580310558) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 123159664394326) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 1130517868967493702) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 1071984265065775208) (lf 1597575)) (node (lf 1302683) (lf 963886881576763476) (lf 9445669822222513602628) (lf 1302683)) (node (lf 4094074909) (lf 86866250809374) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 738675560167014408) (lf 17114587351) (lf 17114587351))) (node (node (lf 92919001325701) (lf 3522875) (lf 9445831918823750402056) (lf 92919001325701)) (node (lf 127004935774343) (lf 7822194185559232315408) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 1008906383364194358) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 137998239137806) (lf 7449927751) (lf 7449927751))) (node (node (lf 79174434898054) (lf 3277173) (lf 9445669792535699652622) (lf 79174434898054)) (node (lf 91277957943849737030778894) (lf 918826693161484312) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5436399631) (lf 139649520484396) (lf 5436399631) (lf 5436399631)) (node (lf 17248936169) (lf 16845684774) (lf 17248936169) (lf 17248936169))) (node (node (lf 6641530511650192507012) (lf 10940039198) (lf 15972810800) (lf 6641530511650192507012)) (node (lf 7010591510958326464662) (lf 774704900902060060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 116560447045686) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248985273) (lf 1130537658029604902) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 8559919828922833928200) (lf 4630683653)) (node (lf 10551960982613777399830) (lf 684626311284719632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341879) (lf 9371765731446508404766) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 1062934733338279944) (lf 827459) (lf 827459))) (node (node (lf 1155085) (lf 3260743) (lf 107761535320076) (lf 1155085)) (node (lf 828755251310133384) (lf 9371756716550672252944) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259986953) (lf 1008922876038611028) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1107970730014720014) (lf 1908841) (lf 1908841))) (node (node (lf 10035389073414974177288) (lf 3211649) (lf 8560117993903508357140) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 83567715926040) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 963875879145439278) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 16846258284) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 94562496659500) (lf 114362497499206) (lf 87421443301523)) (node (lf 12416639157) (lf 810733699665920028) (lf 12416639157) (lf 12416639157)) (node (lf 5839069209) (lf 116561118134336) (lf 5839069209) (lf 5839069209)) (node (lf 70927023792239) (lf 134150821412912) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 7305586267904576503816) (lf 2617319431)) (node (lf 1400995) (lf 702640711539064848) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601584) (lf 123155906297886) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1990891) (lf 1130494775330652172) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3277145) (lf 8560181039900245147660) (lf 86321394720901)) (node (lf 1417261) (lf 1143993478645612560) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 7527082324569524437036) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 936833944576983060) (lf 16040960235) (lf 16040960235))) (node (node (lf 82814444134824463330082835) (lf 963849490866397200) (lf 891795194289455126) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 864774696171208728) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1144037459110920238) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 1130504672546062372) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026205551489900690) (lf 13086818350) (lf 828752495148138532) (lf 7896026205551489900690)) (node (lf 12416524441) (lf 10469572636) (lf 12416524441) (lf 12416524441)) (node (lf 1810587) (lf 15033172040) (lf 1810587) (lf 1810587)) (node (lf 2105599) (lf 1130517868833275972) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355901063) (lf 3178801) (lf 1044909887320358920) (lf 13355901063)) (node (lf 125906229502117) (lf 92368640786448) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 112161460944942) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1130534357749841932) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3178857) (lf 129751902421006) (lf 1171471)) (node (lf 1062952877763674252) (lf 85772107743256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323589) (lf 9371810775139363586092) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 891797948437413910) (lf 15906480301) (lf 15906480301))) (node (node (lf 86321931657363) (lf 89620667023388) (lf 135250937036836) (lf 86321931657363)) (node (lf 31339772796951) (lf 9371909843336049639448) (lf 31339772796951) (lf 31339772796951)) (node (lf 990909030104334484) (lf 112162266251316) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783927) (lf 1153011674963247140) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 1008911876090257472) (lf 936856480001851440) (lf 84122774184073)) (node (lf 1564851) (lf 918826693564137502) (lf 1564851) (lf 1564851)) (node (lf 14832738461) (lf 85221681618958) (lf 14832738461) (lf 14832738461)) (node (lf 3293443) (lf 1062958374113345606) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 1130538759688732742) (lf 155653)) (node (lf 84122707067016) (lf 112161125400648) (lf 1153030364848504880) (lf 84122707067016)) (node (lf 1466523) (lf 6641602572536254922782) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 129752774959212) (lf 8523620447) (lf 8523620447))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 9445615746041636225032) (lf 9739988966106397196292)) (node (lf 8412490009117514285188) (lf 918826692624613392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943860034904130) (lf 139649252048942) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 698139315632504846) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 3342697) (lf 828740400520232974) (lf 2080514063)) (node (lf 26941189316623) (lf 7084261376612771282968) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 7822338316140471222316) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 1130531059885998102) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136283283) (lf 10940022812) (lf 108862791794726) (lf 117110136283283)) (node (lf 30239992635415) (lf 711654506118758428) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839151175) (lf 123157382692916) (lf 5839151175) (lf 5839151175)) (node (lf 140204310421687) (lf 891803996086911014) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597587) (lf 3457297) (lf 1071986464089030764) (lf 1597587)) (node (lf 1279038238836817932) (lf 14362001475) (lf 9445669823322025230406) (lf 1279038238836817932)) (node (lf 12685058221) (lf 10603577374) (lf 12685058221) (lf 12685058221)) (node (lf 8657838161) (lf 137997836484616) (lf 8657838161) (lf 8657838161))) (node (node (lf 756688309476966532) (lf 3473729) (lf 8559928838321111941132) (lf 756688309476966532)) (node (lf 1035927981061849222) (lf 864770297587679248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 126457193447558) (lf 963875884648546368) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927463) (lf 891797947900542990) (lf 16040927463) (lf 16040927463))) (node (node (lf 9346855575561) (lf 3187075) (lf 101165002326036) (lf 9346855575561)) (node (lf 1369129474381430828) (lf 1144006674530418712) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6375923727) (lf 864791188308672558) (lf 6375923727) (lf 6375923727)) (node (lf 17248919761) (lf 12349300792) (lf 17248919761) (lf 17248919761))) (node (node (lf 7822230220957885309060) (lf 11275624494) (lf 127555697705016) (lf 7822230220957885309060)) (node (lf 9076653868811560468630) (lf 7822194192156302082076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 139650191573046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134904) (lf 138001863180336) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 7305550239107557474312) (lf 13221568645)) (node (lf 855771350710796430) (lf 7526956208386795044880) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 918821190503039006) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 1130537656016338952) (lf 876611) (lf 876611))) (node (node (lf 42333143965709) (lf 3457357) (lf 135249326424076) (lf 42333143965709)) (node (lf 1044936279962452104) (lf 100065222246416) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4899512329) (lf 17047027838) (lf 4899512329) (lf 4899512329)) (node (lf 197919140266056) (lf 738675560972320788) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 114908697059469) (lf 711647910458277904) (lf 8560181044298291658772) (lf 114908697059469)) (node (lf 31339638579221) (lf 10200924184) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 117653516124206) (lf 53331750395921) (lf 53331750395921)) (node (lf 16309182643) (lf 16510050422) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171548823) (lf 878307491996762156) (lf 127557308317776) (lf 118208171548823)) (node (lf 12416639145) (lf 7527091322972686172188) (lf 12416639145) (lf 12416639145)) (node (lf 1549291054145634328) (lf 123158187999296) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141304358953199) (lf 891813891691561016) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 108860778528776) (lf 2617434119)) (node (lf 10773132750418740527108) (lf 756691608480759824) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 819749701456150572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315726437) (lf 1130511268005314572) (lf 7315726437) (lf 7315726437))) (node (node (lf 112711552868493) (lf 3539291) (lf 81373390077966) (lf 112711552868493)) (node (lf 59926672416805) (lf 9371900831738748370960) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 819749695013699628) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 1130534358286712852) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 702645109250031640) (lf 9445669796933746163734) (lf 14161207443)) (node (lf 134702591025301) (lf 105563317338136) (lf 134702591025301) (lf 134702591025301)) (node (lf 5704933445) (lf 9371765743541136310324) (lf 5704933445) (lf 5704933445)) (node (lf 69826975260727) (lf 1044925283906158628) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13745439023113) (lf 548910) (lf 9445624769733565399078) (lf 13745439023113)) (node (lf 516139) (lf 9371864809538799108124) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 123158993305676) (lf 1728715) (lf 1728715)) (node (lf 141304358772929) (lf 1071964473856475204) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 1130533262801600592) (lf 1138821)) (node (lf 101165338624136) (lf 117653516124227) (lf 7674737348549831868472) (lf 101165338624136)) (node (lf 2056347) (lf 7527046288075924013086) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 698136016694919176) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205143287027277830) (lf 3178809) (lf 9076689871766028861448) (lf 9740205143287027277830)) (node (lf 56628540203047) (lf 11275468816) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 918833291304992820) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 10403037198) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750407) (lf 3260781) (lf 7674728318260832927758) (lf 25840603750407)) (node (lf 34637770711055) (lf 9371657641756916432920) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 7896161321232462676012) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 1098963531296833558) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 99516071190661) (lf 89620801241118) (lf 140748629475366) (lf 99516071190661)) (node (lf 93694038668630720082395158) (lf 9371657643955939688476) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986667543) (lf 105565330604086) (lf 7986667543) (lf 7986667543)) (node (lf 17249001717) (lf 1044926383417786406) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 1409359877) (lf 3277077) (lf 1130537662861443182) (lf 1409359877)) (node (lf 846763051944411276) (lf 15033983072) (lf 9445795924111591833670) (lf 846763051944411276)) (node (lf 1564735) (lf 8264952079822667284510) (lf 1564735) (lf 1564735)) (node (lf 123709958095056) (lf 882790748243132424) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1006739467) (lf 3178821) (lf 9445399575458545303564) (lf 1006739467)) (node (lf 101716168335497) (lf 963849490866225168) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259987013) (lf 112161460944968) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1044920335231418382) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898505) (lf 3383707) (lf 127553281785876) (lf 44531361898505)) (node (lf 3691421747) (lf 7527046284777389129752) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054862) (lf 963870381587218478) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130857723298000) (lf 13288824902) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 47830836387863) (lf 100066832965686) (lf 140749837434936) (lf 47830836387863)) (node (lf 35737953558553) (lf 9371720694350722990108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 12885491776) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040507) (lf 138002668585008) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11074183301) (lf 3522847) (lf 81372987424776) (lf 11074183301)) (node (lf 8191210140077751713934) (lf 9371630615761105649680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 112160789856286) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 698139315498287116) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 8707610877302113878028) (lf 81000834017446539126980612)) (node (lf 7181017131) (lf 8265006115321614434320) (lf 7181017131) (lf 7181017131)) (node (lf 57729796874249) (lf 918828887084220460) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257833) (lf 137998641790996) (lf 15638257833) (lf 15638257833))) (node (node (lf 936828446616682632) (lf 810727102260609040) (lf 10066722838) (lf 936828446616682632)) (node (lf 64324987297813) (lf 98966247473176) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206673) (lf 963882476215304238) (lf 15101206673) (lf 15101206673)) (node (lf 1675403390463279188) (lf 17180917883) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100615985488019) (lf 918828892922937388) (lf 135255500439656) (lf 100615985488019)) (node (lf 12953526453) (lf 7822284264148849655836) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 963882476215304264) (lf 778267) (lf 778267)) (node (lf 9445881521099197104318) (lf 1130533261190987832) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 135249057988616) (lf 10134560903)) (node (lf 99517413531813) (lf 7084261372214724771856) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 954857690277511212) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1130517865075179532) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552966797) (lf 3473761) (lf 91268994875406) (lf 112711552966797)) (node (lf 90673421238059478307651620) (lf 5829873772398985314328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12248998395249496195084) (lf 9371765739143089799212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1639370194860736556) (lf 738675561106538518) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 29139004465171) (lf 864774695835664408) (lf 101166076067876) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 10201137176) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 918833285130944564) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798732086116386390102) (lf 1130533259848810532) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1677910025) (lf 864791194952532022) (lf 891813885987192880) (lf 1677910025)) (node (lf 352283) (lf 123155772080156) (lf 352283) (lf 352283)) (node (lf 1663131) (lf 9371909876321398472788) (lf 1663131) (lf 1663131)) (node (lf 17248821441) (lf 1107993270875504708) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1138823) (lf 3457291) (lf 1130538760359821392) (lf 1138823)) (node (lf 221203) (lf 963882476215304259) (lf 8781541999571487998020) (lf 221203)) (node (lf 4362575917) (lf 9371720695450234617886) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1130485978969063432) (lf 15101321431) (lf 15101321431))) (node (node (lf 92919001325703) (lf 3391803) (lf 9076842994153359736840) (lf 92919001325703)) (node (lf 10847144912192639614982) (lf 6715389541134645952528) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 1144013272673927220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 747682759824424974) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365063) (lf 3285391) (lf 8560181040999756775438) (lf 87420906365063)) (node (lf 91277957880799342247591950) (lf 819747501359153176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 5436432455) (lf 9371909854331165917228) (lf 5436432455) (lf 5436432455)) (node (lf 16040960233) (lf 11006861348) (lf 16040960233) (lf 16040960233))) (node (node (lf 117108525670533) (lf 86866250981406) (lf 13959299120) (lf 117108525670533)) (node (lf 135802102669479) (lf 92369446305820) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 112162400469046) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249001657) (lf 1071947981182058534) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 76974940848136) (lf 2483134469)) (node (lf 8117414155484147122316) (lf 5829855753602429288464) (lf 9445831958406169002064) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 819741998432305182) (lf 8523358271) (lf 8523358271)) (node (lf 140752589652176) (lf 936833943771676680) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 11476787339) (lf 3342661) (lf 91268860657676) (lf 11476787339)) (node (lf 128105521160357) (lf 810727102596153360) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 139649252048968) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1071941932995690510) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398541) (lf 3506559) (lf 8560027921910960783380) (lf 44533509398541)) (node (lf 12282405043) (lf 9371720692151699734552) (lf 12282405043) (lf 12282405043)) (node (lf 5436448841) (lf 105557948629038) (lf 5436448841) (lf 5436448841)) (node (lf 1990771) (lf 15570526312) (lf 1990771) (lf 1990771))) (node (node (lf 30238650327047) (lf 1376419) (lf 130855037943876) (lf 30238650327047)) (node (lf 106115288719541) (lf 954848888547033116) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167513) (lf 112163071557696) (lf 5839167513) (lf 5839167513)) (node (lf 2056435) (lf 138004547862576) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1105927) (lf 3260709) (lf 8559955857719852957704) (lf 1105927)) (node (lf 417827) (lf 6641530507245635469328) (lf 417827) (lf 417827)) (node (lf 11806208975238779568176) (lf 9371900839435329765406) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 738675560435449868) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049483) (lf 3424599) (lf 8560172032700990390284) (lf 95118293049483)) (node (lf 15772000427) (lf 954842291477479440) (lf 15772000427) (lf 15772000427)) (node (lf 614411) (lf 1144008871808188460) (lf 614411) (lf 614411)) (node (lf 1908905) (lf 1130511268542185492) (lf 1908905) (lf 1908905))) (node (node (lf 114358941221000) (lf 107212047974416) (lf 127553416003606) (lf 114358941221000)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704933395) (lf 1144030862041055278) (lf 5704933395) (lf 5704933395)) (node (lf 16443662517) (lf 90170355744804) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 105564055535662) (lf 135256305746036) (lf 118209782210711)) (node (lf 106115288604825) (lf 9371810766343270563868) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 1144030862041055304) (lf 1810643) (lf 1810643)) (node (lf 211114890608736) (lf 891820488761327684) (lf 211114890608736) (lf 211114890608736)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 9445480638052814864392) (lf 11208351879)) (node (lf 125906229469349) (lf 86871082516496) (lf 125906229469349) (lf 125906229469349)) (node (lf 1614019) (lf 100066832859182) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1062934733606715404) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582794) (lf 3162467) (lf 108861181181966) (lf 7527046286980976582794)) (node (lf 846771849111306380) (lf 6715317487938654404632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871749) (lf 7896071249239915102252) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 1130504671606538262) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 10939990040) (lf 127554355527716) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 9371864807339775852568) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 12080185396) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 1130537657895387172) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410069) (lf 105557948653632) (lf 1098979471933243440) (lf 3825410069)) (node (lf 1548459) (lf 819747501761806366) (lf 1548459) (lf 1548459)) (node (lf 15101304989) (lf 9371954913417183887446) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 1044943975603830854) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 3293453) (lf 1130534363923857512) (lf 1204363)) (node (lf 1269907) (lf 1008922877850550356) (lf 8781695121958818873412) (lf 1269907)) (node (lf 4094009373) (lf 918821190502826014) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 1130493675550572552) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001391241) (lf 3350935) (lf 78074720927756) (lf 92919001391241)) (node (lf 819747502366670982) (lf 8264916043329066860560) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5839069255) (lf 12215189558) (lf 5839069255) (lf 5839069255)) (node (lf 7449927719) (lf 828747553117241358) (lf 7449927719) (lf 7449927719))) (node (node (lf 86871083442314) (lf 3162487) (lf 82473304375316) (lf 86871083442314)) (node (lf 35737416622125) (lf 954855490180513816) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747471) (lf 98960878764078) (lf 7449747471) (lf 7449747471)) (node (lf 16040927441) (lf 393243) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822122132367603810436) (lf 10603749406) (lf 16509747248) (lf 7822122132367603810436)) (node (lf 9076653869361651925158) (lf 6641602571436743295004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 9371900852629469298742) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443580601) (lf 1107976778201088038) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4630814725) (lf 3473693) (lf 9445363544462503018504) (lf 4630814725)) (node (lf 10551960982613777399822) (lf 6641512492847125954576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1130533257969762312) (lf 827427) (lf 827427))) (node (node (lf 24740957888523) (lf 3293511) (lf 108861046964236) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 819734301850910736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436416069) (lf 14228455508) (lf 5436416069) (lf 5436416069)) (node (lf 1621353597059760200) (lf 1130538755930636302) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10035389090457605750796) (lf 3244417) (lf 7305793440084505690132) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 918817891967942680) (lf 16308953267) (lf 16308953267)) (node (lf 5436416017) (lf 1008911876090232878) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 15973179502) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 107213926809644) (lf 127556637229126) (lf 100615582834835)) (node (lf 106115288719529) (lf 7822230220953321111580) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510256201) (lf 9371900858127027437632) (lf 6510256201) (lf 6510256201)) (node (lf 70927023726687) (lf 138005084799024) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 9445408580458776805384) (lf 4764803079)) (node (lf 1466531) (lf 7822122127965194256400) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568816) (lf 9371954882630858309662) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 85221546786828) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 3359067) (lf 8707754992490189996044) (lf 95117487743109)) (node (lf 26941055131685) (lf 8265060158517142978576) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 7822230229749414133804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 1044920335634071572) (lf 16040943819) (lf 16040943819))) (node (node (lf 10134659219) (lf 9663963152) (lf 1107967979624464406) (lf 10134659219)) (node (lf 103916265447589) (lf 7527136356769936703512) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 17046683694) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 882795697320525860) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 7896026202252887867526) (lf 112161125400622) (lf 9445615761434799013924) (lf 7896026202252887867526)) (node (lf 7084382990303170461848) (lf 1144000075715379228) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827027) (lf 17046683720) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 1044942876092203076) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13356032135) (lf 3211569) (lf 1152996279987863560) (lf 13356032135)) (node (lf 125905692565637) (lf 810740301567524880) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 116559507521582) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1098963530625744908) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 3211625) (lf 130851414065166) (lf 25839664226315)) (node (lf 8707709974640019669132) (lf 9371648634557661675544) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 918828887084433452) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 1130512368188047382) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 107212853067804) (lf 140748495257636) (lf 99516071190675)) (node (lf 65424767508531) (lf 123155503644696) (lf 65424767508531) (lf 65424767508531)) (node (lf 1098999269653364884) (lf 7896161325630509187124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 91269867372582) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 12886237248) (lf 1044942872669356080) (lf 101715094462613)) (node (lf 1564843) (lf 1008898686111711262) (lf 1564843) (lf 1564843)) (node (lf 1008927826794610844) (lf 90170356359204) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3350935) (lf 1130533262130511942) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 1044949473161969744) (lf 90119)) (node (lf 101165338640532) (lf 112155286896707) (lf 1153035862406725680) (lf 101165338640532)) (node (lf 2056371) (lf 6715389548831227346974) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 130852286586990) (lf 6510338079) (lf 6510338079))) (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 7674737322161552801800) (lf 79791760533807327459983364)) (node (lf 8412526037914533249156) (lf 954855489643642896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 819754099502661684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 698140415144149006) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154255887) (lf 3178861) (lf 882783596853985294) (lf 3154255887)) (node (lf 61026184060967) (lf 711652308840333336) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886822541) (lf 8265060173910305767468) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735143) (lf 1130533258909286422) (lf 8523735143) (lf 8523735143))) (node (node (lf 86321931657349) (lf 10469531676) (lf 114360350015526) (lf 86321931657349)) (node (lf 65424633258023) (lf 7084261378811794538524) (lf 65424633258023) (lf 65424633258023)) (node (lf 6376054855) (lf 139650057355316) (lf 6376054855) (lf 6376054855)) (node (lf 140204310323415) (lf 1130512369261789222) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 7158066364012550996100) (lf 3522833) (lf 1130534364192292972) (lf 7158066364012550996100)) (node (lf 1279055281468424212) (lf 15033172003) (lf 8781695123058330501190) (lf 1279055281468424212)) (node (lf 12685058205) (lf 1144001175226794014) (lf 12685058205) (lf 12685058205)) (node (lf 1585337444088922192) (lf 828747552714588168) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 756688309946753158) (lf 3506497) (lf 8707502790911056789516) (lf 756688309946753158)) (node (lf 101716168335525) (lf 79169669414928) (lf 101716168335525) (lf 101716168335525)) (node (lf 1035945575395639430) (lf 1008911880922333248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1130512367651176462) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854093) (lf 3219847) (lf 107762072190996) (lf 26939175854093)) (node (lf 1369121227842879504) (lf 774702701878804504) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449665551) (lf 100060390408238) (lf 7449665551) (lf 7449665551)) (node (lf 17248886993) (lf 16845832248) (lf 17248886993) (lf 17248886993))) (node (node (lf 1237015) (lf 11274838062) (lf 129754720993336) (lf 1237015)) (node (lf 1515577) (lf 7895981168451274506268) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 918839882200711232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135256306679992) (lf 108862053597232) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 8559928836122088685576) (lf 10000375941)) (node (lf 999886538786652302) (lf 7822104113566684741648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114341567) (lf 954849988058873886) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 1107970729612066824) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3539277) (lf 7305649320498383061004) (lf 42334217707533)) (node (lf 1400875) (lf 864770298124697616) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 810742494416715820) (lf 57729259970569) (lf 57729259970569)) (node (lf 197919140249672) (lf 1130493676355878932) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 114908697059465) (lf 774708755769425936) (lf 9445624759837960749076) (lf 114908697059465)) (node (lf 31339638464533) (lf 1143997876691910680) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 589870) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 16509788278) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 94562832187427) (lf 135253889826896) (lf 100615582834823)) (node (lf 12416639129) (lf 100066027552796) (lf 12416639129) (lf 12416639129)) (node (lf 1549285556453179416) (lf 9371954901322555981888) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 9445881521099734106334) (lf 1130512370469748792) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 114358336749576) (lf 4764917767)) (node (lf 10773348927599370608674) (lf 6346391609265000529936) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 140750441922748) (lf 864785697729937452) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852597349) (lf 891797947766325260) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 3318163) (lf 82472901722126) (lf 95118293049477)) (node (lf 59926672416781) (lf 117657408552976) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 7822239236948668891180) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930162339885) (lf 1130537656821645332) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7748434236364146507923) (lf 83565971005464) (lf 9076843001849941131286) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9371810764144247308312) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852433477) (lf 864790089333997620) (lf 7852433477) (lf 7852433477)) (node (lf 65428660084791) (lf 1130531060825522212) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 31337759301653) (lf 1597486) (lf 9445669805729839185958) (lf 31337759301653)) (node (lf 1007679) (lf 116558702215196) (lf 1007679) (lf 1007679)) (node (lf 2056403) (lf 9371954907919625748556) (lf 2056403) (lf 2056403)) (node (lf 2105569) (lf 1130534361507938372) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 1071971070926241872) (lf 1204357)) (node (lf 1269787) (lf 589891) (lf 9445669815625443835960) (lf 1269787)) (node (lf 9224227824150015983770) (lf 7822194193255813709854) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1040479) (lf 1130481580922486792) (lf 1040479) (lf 1040479))) (node (node (lf 9740205143287027277828) (lf 3211577) (lf 9445624753240890982408) (lf 9740205143287027277828)) (node (lf 10846928735012479320070) (lf 1144006673993547792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111747289221) (lf 954862088324022324) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 16845488142) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3309933) (lf 8560172033800502018062) (lf 3154370575)) (node (lf 61026049777679) (lf 774711505085366296) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 116559775957036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 1130537656955863062) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108257235077) (lf 86865915265054) (lf 12348489776) (lf 117108257235077)) (node (lf 93696104730989123407855654) (lf 92369446092828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 47834326425623) (lf 9371810780636921724982) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896681) (lf 1130531060959739942) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 2483101701) (lf 3162391) (lf 1130538762373087342) (lf 2483101701)) (node (lf 990878240020267148) (lf 17046986878) (lf 9445804931310846591046) (lf 990878240020267148)) (node (lf 4362592311) (lf 98966650126366) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668572) (lf 1130511267736879112) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 80396297311661228071944203) (lf 3195205) (lf 82472767504396) (lf 80396297311661228071944203)) (node (lf 128105521160359) (lf 1008885487811018768) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 117659019165768) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130531059349127182) (lf 16040911047) (lf 16040911047))) (node (node (lf 44533509398543) (lf 3408255) (lf 135249863294996) (lf 44533509398543)) (node (lf 3557187603) (lf 7822194189957278826520) (lf 3557187603) (lf 3557187603)) (node (lf 12322920488879407022094) (lf 1008906378532012078) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 140753462198480) (lf 16845946950) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 47832447000599) (lf 105564391891008) (lf 108864805060676) (lf 47832447000599)) (node (lf 35737953542169) (lf 819740897712652316) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 1144019866924679232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007731) (lf 127553751547952) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 7231790284410349322248) (lf 13221666949)) (node (lf 303139) (lf 5829873768000938803216) (lf 303139) (lf 303139)) (node (lf 1144019871287656606) (lf 9371864810638310735902) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 698140415009931276) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720907) (lf 3490127) (lf 828739301008605196) (lf 86321394720907)) (node (lf 3154468875) (lf 105562780467216) (lf 3154468875) (lf 3154468875)) (node (lf 7047028745) (lf 954857684640055340) (lf 7047028745) (lf 7047028745)) (node (lf 1908965) (lf 828747553519894548) (lf 1908965) (lf 1908965))) (node (node (lf 936828446616682632) (lf 864780748316999696) (lf 101165136543766) (lf 936828446616682632)) (node (lf 93089501971846011145191444) (lf 9371756720948718764056) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734800) (lf 13690830894) (lf 123159329734800) (lf 123159329734800)) (node (lf 1675403390463279156) (lf 17181925504) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 140753058660456) (lf 118208171532435)) (node (lf 101716973658265) (lf 7896071240443822080028) (lf 101716973658265) (lf 101716973658265)) (node (lf 614427) (lf 13690830920) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 1130534360702631992) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 140746616209416) (lf 11208302727)) (node (lf 95119098552453) (lf 711647910793822224) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 963864889532268588) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1044920335097200652) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3490145) (lf 9529851918) (lf 6346382602072256233604)) (node (lf 90673421238059478307651596) (lf 6346382606463792283672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386380) (lf 864785691287486508) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1639370194458083372) (lf 1130493676490096662) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 29139004497941) (lf 83567716098072) (lf 107763145932836) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 7822338305145354944536) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704470319301) (lf 954862082686779444) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 1071946881670430756) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 3825410071) (lf 100060390514742) (lf 1044936275599491120) (lf 3825410071)) (node (lf 94905178124558540946620442) (lf 139648446742556) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 123159530176596) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162371) (lf 1130538759554515012) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3178765) (lf 1062977065811017832) (lf 1204359)) (node (lf 221195) (lf 13690830915) (lf 9445624786226239815748) (lf 221195)) (node (lf 4362575901) (lf 819741997224280094) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 10402988040) (lf 17114603743) (lf 17114603743))) (node (node (lf 84122371432581) (lf 3473723) (lf 9445795890026731372552) (lf 84122371432581)) (node (lf 100616656707719) (lf 774698305577123856) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026937276495052932) (lf 864791195288076342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 1130494775464869902) (lf 7047274535) (lf 7047274535))) (node (node (lf 711647915559436422) (lf 3482023) (lf 9445624756539425865742) (lf 711647915559436422)) (node (lf 91277957943850287122169870) (lf 864783497632940056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 7449747531) (lf 123156845821996) (lf 7449747531) (lf 7449747531)) (node (lf 17248936173) (lf 16845668388) (lf 17248936173) (lf 17248936173))) (node (node (lf 117110136348821) (lf 918821190502998046) (lf 15570108464) (lf 117110136348821)) (node (lf 135801968418967) (lf 954855490448949276) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038389123694614) (lf 9371864823832450269238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577798329) (lf 1130534359494672422) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 7231754255613330292744) (lf 4630618117)) (node (lf 1302559) (lf 756688309945827344) (lf 9445831973799331790956) (lf 1302559)) (node (lf 4228309039) (lf 8264961087021922041886) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 1130517864806744072) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3162439) (lf 9395634188) (lf 13624270987)) (node (lf 128104447385737) (lf 7822230214356251344912) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028807) (lf 13691584588) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1130534357884059662) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 3539327) (lf 7231952420594004721684) (lf 44533509398537)) (node (lf 12148170899) (lf 819738698689396760) (lf 12148170899) (lf 12148170899)) (node (lf 6510223437) (lf 918839882200645678) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 16846225512) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447049751) (lf 1376323) (lf 135253084520516) (lf 47832447049751)) (node (lf 101717107974313) (lf 963856087935991836) (lf 101717107974313) (lf 101717107974313)) (node (lf 6510272585) (lf 7896161332227578953792) (lf 6510272585) (lf 6510272585)) (node (lf 2056427) (lf 130852286480432) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1006706695) (lf 3309861) (lf 9445399573259522048008) (lf 1006706695)) (node (lf 1351843) (lf 6715317483540607893520) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241712) (lf 117658348077086) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 1130493675819008012) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093899) (lf 3178841) (lf 8707745985290935238668) (lf 112710479093899)) (node (lf 15771984011) (lf 963849490866438160) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 6715425585324827770924) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 891797948303196180) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 918813493921603600) (lf 130851950936086) (lf 1204243)) (node (lf 99517816152213) (lf 100065759117336) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150867) (lf 14362001454) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 137999715532836) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 105557613084718) (lf 140753863966836) (lf 6715326495144419672198)) (node (lf 12953526441) (lf 918820090991411228) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 14362001480) (lf 1810635) (lf 1810635)) (node (lf 211114890608704) (lf 1130512371275055172) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 882780298319101960) (lf 13355835527)) (node (lf 125905424130181) (lf 9371657637358869921808) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630403) (lf 105564391079982) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1130533258238197772) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980775231620) (lf 3195235) (lf 114358739402766) (lf 7527046286980775231620)) (node (lf 1062952877763674276) (lf 702645109585575960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 112713566560397) (lf 8265006130714777223212) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 882790749182656534) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801187861) (lf 10201096216) (lf 129753378816036) (lf 46732801187861)) (node (lf 1499191) (lf 116558433779736) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 1144013269854912564) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 1107975678689460260) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410057) (lf 107215269199936) (lf 1107986671322202160) (lf 3825410057)) (node (lf 1548443) (lf 864783498035593246) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 139652339056726) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 1044943973456347206) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 1099005862830047336) (lf 1335435)) (node (lf 1269899) (lf 14227767363) (lf 9445795923012080205892) (lf 1269899)) (node (lf 12953559221) (lf 954849988058660894) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 747682759421771784) (lf 17114587295) (lf 17114587295))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 6051171644292049518604) (lf 6198790635083801870468)) (node (lf 1035927981128999074) (lf 94567664025616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 98531217821732469624815622) (lf 105564391145536) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1130504671069667342) (lf 7986798663) (lf 7986798663))) (node (node (lf 86871083442310) (lf 3211639) (lf 90169885884436) (lf 86871083442310)) (node (lf 26941189365777) (lf 963862689435271192) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449698375) (lf 1008905279020367918) (lf 7449698375) (lf 7449698375)) (node (lf 17248936145) (lf 1269808) (lf 17248936145) (lf 17248936145))) (node (node (lf 7822230220957885309074) (lf 1144001175226966046) (lf 17180917808) (lf 7822230220957885309074)) (node (lf 9076653869361651925142) (lf 7084324429206577840156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804653068487) (lf 117659958689846) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248886969) (lf 1130538757541249062) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 9463472261) (lf 3490077) (lf 78074452492296) (lf 9463472261)) (node (lf 86441664369572064459407374) (lf 6715299469142098378768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 8265006123018195828766) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 1071941932593037320) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3342663) (lf 114358605185036) (lf 42333143932939)) (node (lf 1044928033423917192) (lf 7527091316375616405520) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 1008923975550238806) (lf 57729796874309) (lf 57729796874309)) (node (lf 197919140266084) (lf 1152999578523361294) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10035389090457605750792) (lf 684626312694005776) (lf 7674728321559367811092) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 954846689523777560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223377) (lf 12885426222) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 16846274670) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 810742501865848876) (lf 130855172161606) (lf 118207768879251)) (node (lf 106115288719513) (lf 8264952078723155656732) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510256153) (lf 8265105220901695832128) (lf 6510256153) (lf 6510256153)) (node (lf 115457138711704186634616894) (lf 135250333057072) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1543626759) (lf 3227943) (lf 9127198728) (lf 1543626759)) (node (lf 1351717) (lf 8264843985735028801552) (lf 1351717) (lf 1351717)) (node (lf 11806492703664571351088) (lf 139648580960286) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990819) (lf 137998104920076) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 3391835) (lf 9445624755439914237964) (lf 112709673787525)) (node (lf 26941055131661) (lf 112159850332176) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 98967589650476) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1062934734143586324) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013707411) (lf 10939924496) (lf 9445615753738217619478) (lf 12013707411)) (node (lf 103916265447573) (lf 7822284261949826400280) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 819754093060210740) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 1130511269615927332) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 112163272884270) (lf 8560181053094384680996) (lf 7896026205551489900678)) (node (lf 516157) (lf 7822338307344378200092) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 116561923440716) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 1130531062973005892) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7305793433487435923464) (lf 7305658333200028598407)) (node (lf 125906229436549) (lf 819747500822282256) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412161093) (lf 117659019165742) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 1130537656284774412) (lf 15638241445) (lf 15638241445))) (node (node (lf 1140973579) (lf 3228009) (lf 135249460641806) (lf 1140973579)) (node (lf 1062952877763625100) (lf 756691609017630744) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 963864884029227052) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 936833944711200790) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117108257235091) (lf 85766739353628) (lf 11140464678) (lf 117108257235091)) (node (lf 31339772698647) (lf 9371954879332323426328) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098995421161226388) (lf 116560312827956) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 1130504672680280102) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 12885450816) (lf 1153029265336860720) (lf 101715094462601)) (node (lf 1564827) (lf 11275583518) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 10402881584) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 1071965573368102982) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p38590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50c9b5531b849e4c6a48ac25112294e6e007800b03ad4e6600581d8922b1a5c0328294894311dc250486184a205640f3837f052a06e44308831922a20c21bac07709490dc61ba83f306e14e5e2f893958c2a18b2953c07d254d4e4e0e2861d0b514e460c585f90af94e3e6b5938d8826105466f41df99861f4c66241db83be005c0ed538b8ef64baa8bed1d722fa0d34898538984ae0124140538782ba066a9c2c01d01ae49e2436c91710d94e0e34a86c2a7030b2418b537f8d160a229bec5710bdd4dee05880ee84970fdc1f8861904950a9622482a4a6f305740ec53778fce18ca930c3170f5a49829bac89d120909a6127803505d209a29b9c15d03412166361824f05d200d442c537187ae4dbe3f480a8a6db02c408d536b816203ca9b4d291081e1d0c19f528b84364a2c2f7536784b24d9635a82a4a6c71fac319536182360b4c05882fca6bf0f5c054463587fa119a319c6350ba618ca44dc93707de22ac44d535d872224c4444c92311114d6e17b82ff05a603c2119c21904654d661eb8460a6af18643165355843e086407853538ab21d1a48cc92712314d460588118a69f0d540cd534d84b60b4c013534b87020a529a4c0190cc14d1e2378069093d246e48a891aa68b0fdc20482f4a68709643588660a6830a5499fc11f10114cf615686b100de0a8299dc08910a32144490c927101521fe490887ea6731b041499337823e23ea43dc92510f522de45b892510114cd600b801d02314cce26684b31c654cc67e883471dcd4cbe23a932d808a125a995c6610f6a1d042f753298862115a993c41708b1121e2368486a64b213c991c925116d4c8612782689493292451f81b714691cf63da873ca63f11b433484bf090d4c7640d88528e7b1cf42f7531b868e19ac01c826aa63319a426186c2a62f0ec442d892511194c5698a8135024e43da98ad09d025e42fa989c15d03394c4626884eca61f071430e824c81f3187c22687cc81eb03d400680f8a61b151409e526d889249b2985c7b30c361e243e55309842610e40d5823aa60f084c21e810f04794c1622387b30ee21f7c3e553038c4e116c980c8ef11e2229a124c21b04911ffe30b87b30fca11ae22387cc834b1ffc423419f833e003c0d2446984ae010c344836305660a1a054c46b07e211a2053c0a90016029a97fc04f092500962af8025002e16a42d386b309491fd640587f380121fd43f952fd8dba1372253c07b094d4bee3d987710f9617743a352f98c4e1f0497bc92b11d120d64918834894f11dc2d186b3094d4bd633e8490a5e709641c982af05454bbe02e813125de464a978c66b04d14bbe098805b00aa4b048bf52ed878e1ea2975c44b0f9115ce2b785730bdd4ba634886c4a5cf17dc28752e58eb61e9a46dd2d5111d1fe63fc88db0b8d4b8e0ae81dc8f9f1ecc3e74891922a2242970c47504ae014401352df8aae17ba966d2cd0b8d4b7696c86c29057249c4154913924a244a96dceb71d6a17ba96cd2d511f94b5e3458051092922ce47388b2a5ab249c42852d387522c4a968c6a925914b3e2b48b6a90b3241413487fd8ffa216205cc21f01714b3648092cb922a236a251c47709454b2623b84a4a58311dc96052c7a52a3a6295bc3590d121cfc3af4805909a189c40288f290874adc42152c58a5649964008848919b499446652c38f660a9435886b50f9d4b0635b84a4a57f1ad415152bd84b20a9295dc15d03ad49162fa9244a57310a411852b7925a23a295ac1950306009a0c7c17f031e009a118c5f904614ace2fb857aa56311dc25352af88ee1adc25352a584324a92956c2590d6e0a92955c42308cd22c6458881b9242206a951c2192545232649688c8905b2454416490b9242242a49ec92112794aa649388aea54f1adc15148d3925a234a46ac7f111d5200640088cc90d724a44354807900e232429747ff8ffe2352952c5fb2547108c11952a19166239c42b529f8b8e22bc49388d8a48f17ec923529d9106248c41d529b838a082a3e4c7b30f914a663619297915e249c47e52958436087c08c41998332123c2c0524f8796493a949c0e904654a4612d825d081d4a3e03580a3001a0462939c42f24e5219e4008825027920e645087f1925220e2168c7f110ce0b42946c26d084a0bd2945c16504914a261a988a1110324a4440495588f211ec2f7495192aa2544013528789e617ba942c0eb04f20bf2941c4770d5e01ec2525281882e2f6a93fc42724fb062422f527b821e29ba93cc233045e109c0d05277886210bc6935275862e0fa41c85273865a0e42938c3c3041549be0c8820ca4db086c0e18248a4d71a1c24b5269909e047e492885a823b047400a811ea4cf24dc22b88a9900a22a243cc80510f123d63f888f50c8d498693087c0a4cb245c4995263862e49864998875922e21d2438c92d10e1497e0ae8026a4bb086c125525b8aae15f292cc89f24af24b44215255926a212e478884a925724b4495525387e60e72928c3c9249f107c230524d884a0bda925c45b249324ac496889ea48f08640769245885208ca41fc431082e084418e845b0186229c1148803900620fa921c211018608a409e88391252208a920c6030c4d08c610c818b0461117e10c823088bb117c1ef845ca47f084420b8226a47b084c3038433047548ee1d6842f08b948e637084090bdd) (ReplayFast.packedGroup 6 0x513e1f883a4a89b0114a25c67d0929512608f828ea88f108c22f5445888a0912a21c33702cd510669381b71a8950fe158806f014550f62fd822ea87717dc9e0c57b0bca142a875d3c121d550e61e383a08d8f23ec362c6c70c6e1b12a1bc619048d4f06a1a93c122e549ae2bb926aa86b01c4251543380e24bc2a18c53b151550be30f824ca85b136405c542b9ec23d8c2f754298a762ff2a13c7fb10c54cde99b9420a84b5084334803b11fa4aa424453fd80c24ff2a11c6970525508633486c0a83f1abc95853b5a76a4d4a9edc2df068a1fda9e9c4e5263d4f263d5873b0f514f0628d9170a74b1a0c24a53a3819e009a9d0c449273f186492e537f8fd602a29a7c5f5045d4ce635882a0a62f19a49c153118cca1afa416c82d00114bc635492b0915b07a445652c389764e7a93cc21924f1490e20e9242a5271a5c99c52738d2e1b1291cc05b262d24b603493d29253096496149278f6e48e2492c475283d248e02b93fc922f016c9df463d80ca18f247cc475274923c603493c891df11bc9d048e780d24f6a472c15f269d238e12792f091c314dc98841998bee0662113c211044d08e61098238847b084c11e48df8bf64a4a133c24f04cd0996127826484d7093c1354229842208a2111c211044508961088224890b11b4242448b88da122a46ec3a924e508fe109823e8477084c11d428f84a20a3a24fc46f093d0a4e12882928523094414847c38f5a1f0a3dfc7ad0f7d1f063d687c09157130c9d1415b9156056a426c8ab109921064558840904f22ac413489591e22252467c8f111dd227647888ce9027227440947fb91ce1fea45ec8e711792076473881c815f245c05748c5922e2312412c9171049220e4918882905324a441447f792521fda461c9291185225e4968896910b24b44424819924e20623f7c9250fdd191e47c86468ba323942e8489991c2174244bc8dd0ba1225647185d09053237c2e843ef91320fba40ac89707dd1fde44a83ee82b720a40ad40af902a02ba004c7f700111fbe3f780088ff71fec004487b843221ea9abc5f526ad4d4e03493c0923b12e448e437588ee0dd2152c25905494cf612b937ea61f096499e53078f6a4d4a134c67104d14bf610d930e88f311e497e52ff8c224c1a97ac47525fd11ae3d9846aa48b11d497a47cd843249120b3c21d02cd1d1e3da874685b3096c16c47c78f661f1a3e5c7b30f951b863d987cc85430964150429f84b20a7a26ec47909b908b610c822c845f08641174235843208d2144c25705110a1e12b82868507095c141428584ae0a1214ec2590539124e23a8492893311d424c45618f6e1b8219fc25d067d11ee23d85608503095c14042478436091a126c21b0499091610d8244892b11d424a449188ea124295fc079257d4bce03c92f2a617112c98540f98f6603e2956c07d25594b5e23a92d6a83f13f424a541d8376009aa0dc113004d0bfe261940c85f30be41fa82fea74700ec9d1541980e2505e35792c88a0b1a0c2825415868206829e2c06f055a4f12a09c5d50b49504626c850ea67309441839338a81f077400e811a8d7b199c35e540d80764c6494b93a2a5f3181497c540ba66e1b0aa04c00d02354afe12c8399257d4e162fd9384a78b09649e25407868205e29d1c46d0cd24e8aa02c83908a94ffe23793fea55f01f4957537d82c217ba2bac57526f912262368488852b094414a53d184a21a5c9e85403824a02229b2c07904b20e649b252a784b24a9aa00c02d03e6022a9ffc58b093d4eb612893aca54f0e4c95353fd8d2e4efa9fdc0b30bdd4fe603b92b0a7ef19a434886c0a7eb04c404453c58d6a4f129bac81326ea1b029f9d37510254fc6457808aa7df05640f481b8a7c308049f053eda67e0212430c06510c14fae2fb857ca7d31aa4252c47700e212921d9c453076524264938908a62f0e0498b808e903f249440f53e785ce19bc27493cca7cb216c19353e3803a04829f0c04101494f7e3f086170c61224e496889307dd1b4e3698660a7bb111c3f18466a77f09449df53d38b1611bc35193d327b70dfc9e053d984b24a9a9ebc781074116060fd80a48aff15fc2ea8580a79f01a49e753d58f0216aa24bc475092d4f4e9da849e90f717e4117485b90f6216a456c03b0ad2056424481b9115a20be492882e8c7b18f431b93d186fe0a52282c4750a094f3e9dd93b5011f094404753cd8dae1baa9e5c365033d195e32b8659004d4f26237838b27424f049dad3b511794f1e23b86790a0b012c283849489ef141427b85eea6971dc4330491d80ba4eea47bc92711ee191a151c25905451eee492891c8e1b1eec386408f8d424d2a046c08d0002023a9e2c39505454b8e0fe92e292431fc442248af924222ba9e1c03126594f0612886a305294bce35592f2a68309440f5837f268202329dfc30505254ef60239312a77711bc34f8589093d4ee647d86c0a76f1134482c61f049121964828864a76b239c43153b38bbe14229d8c6650d85196e356878b0cb61c4a9d7d32311f54eb61838292a65b11b43398567091116b623b932c8b5716ac2ee85aca757013c10153a980fa4b029d3c5570b514e9639d86870cc14e8e2b48488a4d711d4935491587162452482c89d120a1afa9d0c69f0b2a127a9cfd38300ba240c408c08b0747239c40843a187420fec1d1539d807e)) (q (ReplayFast.packedGroup 6 0x498c3e1429f8d6a0a7aafdc55f02cd577e1ec95deabdb184c220876b2bd90f2e20f83cb08c957e60e5839eabef110430987c0abeb185c31755f3831208b2af8c6850509554e18b95530a5957be1c98079257557b60db87c324aa08faaf5c877062d57a61e68464abcf1a1414155e58ef61f2aaf1c7ad1bb921de4258876a7bf15242f993deabc317c4aad55df88461192aeec871062d4a9607192a4abb71c2c3e155d98a665732aebc6170fba18ba16ec3e905ba0d42aeac2892ba71a243d355d1813a0f6cae7c6d5058913be26884eeab9b185431855cb8df21bcc33055c9886a1efaae3c7e92ac9568e21480e1045a05ec0c38091013a4d34ad155c381ba570aae2c26d06d5570e0688026ab8309b415d55bf866a0dbaadec5df0a1d56ee2a68154ab731364287850b2b6f1a0c24b55b5852e0e6aad9c7e72b2913ae26884eaab6306442be55af8fc25652ad6c889108d56ae3438494ab531ac414f55a588525692ad3c55b02cd56962fa954aab47038411682fb05ea061cad055878c22561aad0c685050d567e136836cab3b155c2d3559b81c208b2accc7e92b19565e1ec937eab2b1534319559389a214b2ac8c19106dd563e04a82c4ab1b0f64054558b80d60482ac4c6fb01ca0beaac3c10f047d5616182838cab074994296558188860f04230557f8c3249b244dc7ad0ed60cb444d557d88860f04232557b8d6612822c8c10f0c221eb4385852d119623444008829109a24cc11f85910f8555e630784d12ae155de38587c0aaeb18440db849d258a08faab9c16f044d55c63e088cd0a5955be1b9956d88060bdaab5c4470fca119aab4c7eb2ac9559e0cb845eaacb0f340544895912a24d244dc89b0f85558e2fa9446aac31dac3df555f8fd65562aaec32d1125556e30a862eaaa3554427655598be218baaabd55104455556355829eaaa721e44685551918a20f2aa7c6b30949553626e85eeaa97038411955498afa15e402793a4aa8f0f0405455458bea4a8aaa1c5f50465550603d84a2aa7f110c1df8464a61b031c081831f047a4c34a9ec825109122de02d84b90d46022c45b849eaa7719dca5d55399476043c51a55378cfe010c1425535a866072c0525533a9960d2446d481580ae04ac04244d583e252e4428808c871300f4a6592a126590b86127846f1016202496a811f26464c849a9849f05c20b741c48385036620543f984d5015d497e039925eaa630574970552f8d460a4aa96d4bb02624ceaa95c3a3011954a60af833eaa4f01d4a0d53e380e64f8c0f05525805e04c499d9502aa47187412452ef81164bbc0465521862e21d440a551f8d2e5052a8ec0890746240c9c1551b80ee505a9f8d3f1265919ce2b68672aa33016c12880310fe6135429688011131545e3458924aa2b01d499c55138d2e1b0a186c66b005e1a5c02b880b10124b5408f88e304d6248ca118295065a1064185830d112621a41775511805a1314a4d550f899a1b12132c34704c953b634594ecaa1b19d41a680852a17214413554db809a536aa00c6772801542630e925caa0f01343448369050d54160258492aa0719aca5d55018d16014424c54ff816611e2a7ed459011953eea2c8088a9f31a5425d802f29ef19aca7554f585b2103aa79c6df05b151661d19458a9e319ac34892dd29754dd69ba94038056015ca0154ef854e4a9aa76c051092d53ae9ba8088a9d319a4a7254e78cfa2492935c04f24d524960258924a9cb122424394e38aa6538627794df918a2262a6ec2ab292d4eb634e93aca9b70ad433f94d986c20a1aa6bc07d25a1535634e8916a9970d24a6554d380f64b42a68c4df299f19dc24354cd8d520dd2a61c69d00560494a6154cb8cea09aaa64c4d70ac1531e19a839e91b7236c1d854c58d3a016c09694c3861e5306044933f052552fe03c9496a813502405054bd89661b0294cd299090d4db6035814326d952ee01a82e3264152e601d834704d552de01c826aa96b01941bf8294a9671a2414354b1a5b21b12a50c03d095a528413554af8ba616a2a56c0e50a1952ae0df8166a953505c39654a780da07fc05254a5856e01bca4b54a38cfe0a12a50d2d511fa4e0aa4fc03d0cee526c1a3949d916a1ff4135549b8ad21222a4cd2dd11c5525e35582a0a92b1a2c143549395ae290c0d68a6ea9230ff417d48bb8d160a123fcd3ff0b161fe445d548f8cd64b72a46c0710145522e96a88fd0d7d522602280a2a90f0e9c1034c99874e0e841bf8c98a90b062421385fb08bd520e01e866b0d8223f495492d5090e4c8426f82db2739505633586c2a80300f4244826b0ac6505299bc697266d144e02d94008a1b14342eb8512a8af047c08d9353003a515aa40c6fb0e59506e35892bca6f30574a0d9378a8ff11241cf547d91fa4aa429c931ea8cf19a4a3353ff80ce4ffaa3dc44308c551e64368814a8ef0cd41b554758d6a0a82a39c33d260d51c60b38026a8df1114233546d8eb615e2458c66f015a00dc17380cd1162121aa35c579034151a61fa8232a8cf4a649e953d180ca4f4299bd33727f91b1e36393fca8cb4aa4a31c8fd0d895186226945f8c3e4972a2ec8fb2705516e36d88f8a8b3240c36246c7823e1b1a98cd2a911fa4c62a2bc37703b951560c28166a7a700dc9e946738ce61222a29c1af093d2c6658c8caf035a2fe2a28c6692525) (q (ReplayFast.packedGroup 6 0x16c149885d25525442270c3f708120bec2f6821d0bb6087c270898904ae097c970898b1412009c2888477134638ec173964d1cf2398c7338e592c960c1c73782b71c1212bc4ed4e3b88ee176c2f68511043239d48128fe11ff638ec7c8830713be03244be4e3b8d3600dc15482ab1c76405c09884af00ba59724d1cf3907ee102417d85db0bda087c10e898925c2144450484e11d61262627083f708120bec4c489a30ada087410f96491f663ac48128f69060e3e4412c80272cae594c80b4eb1ac92087c10d8121043a087c4e78259004e11d47584fb3ac92087c10d8e791c470c240908e4a8adb388c2b68e749347262427083f708120bec2f6821d0bb6087c2888475004e096470289cf2c92388c4d18e749c470b8c1738f68939f273c18483051f29273e2f685e30bb617a474a830725b5262627083f708120bec2f6821d0bb6087c10d8fb31cba3edc7aa89cf05d2144423a802704b23df4b24830f02423a62270c3f708120bec2f6821d0bb6087c10d84e11f6639745048f5505d2273c2888475004e096432c89891efa4b241348fa7109e1a8c034811f052604840878e98939f3d54174821d043e273c2748fa308ea009c3288494941339747d983f708120bec2f6821d0bb6087c12b92e11316009c2888fa308ee13a47d38a09095a12bc7d782b71c45279e7c083051d41268e72c8e4b1caa0c1417296489317087410f89a289c313841fb840905f6594410e821f13160b941738e5504ae279c0134edf895228224f3c2e71c0a3964725830513cd381610f821b024126f699f808893470a1412b864f004d262e1fb840905f6594427089bd0bb617b42888e05139e402c29980fb0e0208741ff821f04363b7cb2d8257004e193c4c589a30512184426892510a5a27144688433109a08f2b2dc21d043e597c013965b1345597e4d0965b8e3a0afab2cc43308b1273e10e821f139a273c013500ba016139c2718e62a01739ac2748fd89dbf087410f88bd2016009c4e78edf1395402e4e689c91dbf14d47984e05843a087c10d96491d62009c4c48e0513993ac610d89cf131638160878ea109d2392a4dec3f708120bec10f821d08ea009c32892e109c259442f685db092a143c75889a1137a396438e82bf117a38147254eb1843e08749708f129c0b0c14b2449bd843e087423a80271342194424a84df04362624970867104d2214c96a890b11fa1c7415f88bd2c92043c3758ead0c7e1afa45ec147252913861fb840905f659442f6821d0bb6087c73a8f9109c2009c12b86510cb23da44de8fe125923fec24a850f117a217496a95032cb126f67c882571ed239d432c953b109e047c45e92c91ff522f610f821b0d4601a445e44e187ee102417d96511f2239d4380821f043611d423b8fe11ff600dc351806909c23da41718677264226f442744e19f2211dc7fd80690d4611d47f080370c9e087c10d82850512138480b82b71c7604c42578089101226f608f88bda77e048475844e19f2211dc7fd80690d4611d47f080371c0a083c10c84ad0cd23b7c80588b3117a122424393d3093e13842a986091052232c296830512fa03244de500b8d46087c10d886312064ff4a5e8eb1201640a60a381169dbf11d47f084771ff612b435d8f9100d200dc71d82c302620d841b180891dbe40a440592a90ce559462f6821d0bb6087c12c802708ea11dc32785112ca239d47f08ffb006e596c7b4828505520aac71d90170262131c02e86952cbb19a4a75565b88ea3f8417189cf09ca402cb2b96598e3a405ab29c4751fc219dc171803708ee3fec4d182b11c7612bcb29565788ee3fec23a8fe1095a272ab28c5db0bda11d428884772c9a0b9433889cf2ca2398c733803d2cae39bc34a84ad2931595e2ed85ed08ea144417289cf2ca2398c271871d1cd5594623a803509d2139c7ec96512cab1c747ee565380ba54b2b28c2e508ee11d47ea86710d2a593ea4588e2ac9b193c23b84752c9a0b9c4e784e91eba3f5414282a9055638b47ee84bb1395593610e82191cc6399c72a866f050a0a9c15482ab1cc238247378031098e017434a86c111fa240c95483a30912022c2b181e303e20674726564b9cf239d433283f708120bec72e821d043e3964183964905ca395412b92e1004e398c23b8e6700d212b49495649843a087c4de89b9004d15b61728e548507087c10e92e11cc600a4021804d1c12393426394250d8215b44818e7d07461a24b2381f11cc20a9c1415647843e086c04688150246046472556458d6e01f4150428386c60a0ab21c0c9045159060c883cf041158fe37886f70cc158f630e878103aa16a2451c889114558ee3db86dd0bdd58e60e781d3004d58de30287ad042220a2b1ac3692c2558a616481072c5158ce224861d03aa0922b18c6010c0a370ab17c44903860912b16c61d038a091ab15c61d038a0922b14c31f24c310fc3859260ac4f11240e88244ac4b14fc3019623ac3a2354313562181d208d2b0fc5e50bbe16a2b0ec41d018608a2b0dc6050c0e310ab0cc2970741585e05d80fb02a1582620a831d2c11585604e8154ac271a2414456118daa1ea2b07c3c3052e0aeab06c7790c361f2ab05c18b10f557ce21395f2ac130b2417755f98f1257e2b03c18b0af558162fa927eac07043cb00c70b062d57fe071822eabfb1f9c31752638e16) (ReplayFast.packedGroup 6 0x391e018965c9c8739547338e2780ba53e270fc08900ba3cb2369c06925250e5678f821d043e0e543698e091c5a4b8470f8e1a8da73c7c3698e630d8a04c401588fd12064b541d1950325de02247ae81f703da017402d8fc11dee3f54a778f808da73c7c10e8219043e4b843698e550cd600bc36288fd12064b541d1826b2c8e0d040f181ed03e6393c726804f270d1b4e70f8131043e087497094590056087410d92ef0112078c0fb81ed00b63d6477686d31ea1387ea589502872b0e5478f4e1180ba127a1cad459072a518ca3280310cd211f44558489265a158c7928e2702624bbc04481e31c22016c10c8f9927963b22708ce270262022402e92ef03da078c10e821f04b238441538e1f1dae014cb254e1f8432086c70f4e278432393473e8365033e078c0fe808b00b2393a708c219043604c4977808903c607b402e8e111c3f57bc0cf83651e19384676b92a71d810e56a318e091c4e384434786930d2e391c70f83952579384601b8669043a086436182ff11fa384495492d509124cb4a9d85631c86386c1b2804d0345518e334821d0432518c36182ff11fa240c95492d5074654747048e11006e54ec244932d1c36158c721804d06d2068aa31d4630d2e1a5410e821f25524b5445586c512060e8ca8e8e091c62387c708953b04b2386c026964b88ee009aa8ec03103ee4bbcb2353758db64d0a814c6690cd63e8c0288f54a04b1a4c36150178d06402e27d84949ff712fca334fe180ba3ece0fb808a8caf087410f86569ed33a642938fb69dbb149c74c4cdb8e46001a42ccfa70a323eaa270c381190d001e0038f1e850704d42728a98800f001c79c40cb80b20794042400789c20fdc20482fb0506001c76e85e90bb60114020857b0bda144406582e710b213a468285691ed2505c76b48598bd2176c02280410af60b9c66d88591fb2402c09a8cfd1a0a2a642e0809716592166a0b8fd52caa19c434a84b710b13e46056812701993da62f685db08fa12ac2888cfc9dbb001c70b4e759e5a12b479a456d81322a6409a8f30819700a42f685db1c12011402180410a22398c2b68e55019639bc38e900b1c9a398c2ed85e90af615a468240cb8cde238c96a88fd282e399c2569382800f394414184e100520fdc20482fb0262001c73a80cb02d63814756416b80ba199425d951c81970174237813105ce00a40568f691f223f74028804f1eca3b741278269109e214c42b87ef10360e8c065816b01093e4609884af11613da633284bb0d2a4dd273ac029282e0b9c7fa8e75101621747b4804f1dae381475293fd102a3e140f281f10d624af477d83931f893da62f685db0a223f5427484c719f939d633285ed043a178c2ed85e9043e4aa496a826928564b847ea84e9098e121a635d4592805001e14184e118d619c4a5d8853103604c417380291cea0334003952d0e3a04c4173808107ee102417d85ed0bb6143c54c814f2a363ac625c84cb1fe139d60148eb1009e139c33894bb10ae0e8c38e8edb03e64bbc40a84b91d52546c7f84c6b85060b9c27083f708120bec10e821f1cea31ac7b492e10bb617b42888eb11a113da6173808107ee102417d85db0bd20aec3ce8f6909be13a47ae804f0afa49127b4c71d0bda176c2878d08915f22bc0444c6b85ce0a0c1fb840905f617b42ed8f690e3a143c8b984e718d53da6173828307ee102417d85ed043a176c10f92e10a2231ac758c71d201539d609882e701020a0c1fb840905f639d4a8a8a790e3a053a73ac2ab1c0a0a0c09882e701021c7473a48b189d222c273ac3f708120bec2f685db0a1e053c8b984e71531388e48788b3090d21f696a887c99b7336c02880451c35336e71680431eb9331e1c9939a93831adc1ba49a3843a086c0f181f103ca3d6477686d38726075a141c2831e261b4c1418f3d0ada09a4429887f1412087c10d81211d191b4e4d183f708120bec27082831e7a15b42ed85e30bda17a449380291caa38243389321109e047c66d86d31cb21e1602d93ac8da71b5c72a867100524c8496a88fd10ae0e8c427824f0022004c7118e6f0d560abc95e8e610f0a398c23689c111ea1cd436949c18d36399ca668e4b03ee20523c2ce611caa093c008801307ee1014027867d1c9a0dac33083470e6a270466388f50d321c24740878519c1388e34884cf0d81336e1fb840905f6087c10d8e2318c1268e72885db0bda1384022851107ee102417d82831e7a1b5c2b6821f0436268c338826910a6242c43f93e70dd6402c50490291d4128261848127064d268e022821f04363d742748ccd18d60c2404c81171d21262609092da85073cf42ed85ed043e0874970851109c2013402183f708120bec4d18a091cc63824726866f13123964150868f0d560a0c7374a09843e086c1738a0909d2333466d8121139d336e66685e307fe0a8435a87cf0e16342a504c2e71c5a28247c082a10d6e1aac7ea8fdd097631a2504c30718c1268e0268043043e0874970802904e6268c1738a091c5a3b4c0988cdb1f0238ee183869d00b60c9c42d829299b7087c10e92e1054e0aac7e08fdd03e21a4426793b127e64bba504c2e7043213a433793e7199a2e8c66d890f060e22cc243848b02ee3b2470882ab098e3b724d1c04d0086087c10e92e11cc63824726866f131239641558e6f0d220a0a4c4c3070d3a)))) (q (q (ReplayFast.packedGroup 6 0x540c43e8326925b043c5f848bd860a318242dc30727ca4eb2416c37f18e905e641681788adb12e4496439583da162c45b4283800e3c7c728812702623a340358e16800f001c42d86fb10b6001c1ca8283131615b478f821d07fe087c45e82570d0a010c15b8289004e11dc4a8925113ce27dc19189ca92a311dc4c5821d043e152c4f38950917b001c1ca828313163ca478f83950506216c72884df006e3c4c171953b10a6206c7c888bc92f700f433b92c12a7522f645e8e8c90b70a0c00383f708120e5442d804305ea1c6478f8e511e7a010c78982e3117a3a3409383092cc5216e00382830e46394410f821d12f6009c23b8007072a0a0c4c5856d1e3e0fdc1ff885b0e321c944be82ad0552118c4e296471dbe0b8c7b28f591ef612b422989f6938b3c944e249b39ede149c748497d843222f44e7897d2c9203244ef485b9ca2087c10e897b004e11dc00383950506262c2b68f1f08120fdc16d82f5055226cc42d8fd50e323f9445e92a693671c6423b8ff5203622f42938eac90b711dc38c88bd139e276c2568f851d4a3ffc9fe885b141125ee00383950506262c78f840907ee086412b825905ea1c6439188bd139e59244ec897b13ba591c06484c31cdd262e3418045201515b64c58283072a3c7c20483f70ada095c17a89a12c8e26cc17188bd04b239647258305134926ce32c82572592336c4d8456d87ee10241ca89b300860bd44c5856d1e3e39347288f2905c6540c429887f18d239d4a0b8e051e7a28247464e4d80863c4a4d9c21d043e26cc0134cdb895a3d824d9c4770ada26cc4f3ce751e51262e79a856d99b60a0e003898b050615b438a90068adb279c4c59339072a279c12c966105063f643348e6b0bda176c2858f1f081208741fb821f055a0aa417a966722e652ec96a88fd0ada009c23b8ff1173b12b498b456da2e63f241fb8219080a010404c8edb06d615b41a38b9d018a2a4a141c5ed0bb60e544f382592cc2142c78f8409043a0fdc10c8405043e394409a8e4d05620ab415482f51caa11dc01380410132026c1b5964b050612fcb238ed314a228e40b78a9285073f747b282e30505395672a8fdd1eca3fd4272803705c619dc99084a925834a842434e558bda178c2ed85e91caa4b049e99467116a1a543fe950328554b067ea8f5d0d2a398ea4795029cab12cc25f8fd49c9b279c99c898b872a279c12c96611e3e087410c965b13160ab4154966d258239547378e791cc6398401e866b097e4fdc47e92a925aa1224135931b0ac60d04726804103454b0678f839513ce0964b30965b13160aa4b3692c12c9a59a476f564d8bda3c7c1ca89e70bb60964b30850b2cb6262c1fb840905520bd4b3692c12c9959b67358fd9201e401c8b9953b2ca31a44334948a93173cc41ca89e704b2087410f898b0086009c23b931c93173c7c1ca89e72cb6262c12c966108120fdc17a92c10bda176c285964daca22e542728cfd095212fc7fa4b95ac9a3f524c5c2db13162e54b33498b8086262a5cac2592cc2591c5ca84bf2cd739bc1718f64972b0964b309647043a087cb358edf08ee009c0148041172a0b8c7b28f6f0d22519a5cac2191caa39bc73c8e4d0cee1a44a1293f711fa4b541358177172959ae24d96512cd30b8c28c8f6eaccf39ac1719172ac8f591c731565f878e072c3c0839eacb7279c35583952cab0ac4150531d9e623cb47a5c5191e793c967a584531e49279e70289e69dbf17b42f185db0bd2399c171942a93cf595476f8f31072a3c7c003965f263a273c38a9657006a0b8cb32950310a6215c40d88b32cb64f4c4f3565b8d06011424a84df1f223a94022965aaccb3ab41828f8cacaf3d441828e90a63b3c7cb2f84092caa0fdc76f82f5263a19644dc82e325923d8298ecf311e3e597c09a9655072a087410f931d2cae009ab31ca9101323182b30c21d043e11d40228026acbf595479883951e3e399c72c8e4b025e0c14b2b965b8cae4b22b2bc5ed0bb601142859657155214d45535657813231e429a8c7aacab3814798851b1d19594e28d8e90ac972b4c52d80c9152d591e1718f5c9dbf3cc410f821d25c217b42ed850b04ae0e540218027263a394410f821d04ae010c01392e11e52139476f531d88ee3cb21cac21f04364c74b2383951fe2595480781210a4e3aa24c4c34918c50e5698e83952c8e592c003821f04361c544c48fff0a3a594a4c4c5ed0bc6176c2f4821f0436146428d8988aca359447335655800e0e5498e96470e2a592ab29c1211d49594628c8e78aa3b1464a8e564d8a323f92b25d0071fea087c10d851b02423ab2b23c39525a23cd2b1ac1f71f813b3e0fb8eceaa3b1c5473c54f981124cfc9d653ed80b64fb49d654b1a01e13047f25465829629ea98ec39519b63cd271fc02b0062398a71ad31d019938c625c84c51fa9386e017802b1ca938260269634872b001c71f8719000e38fc36d83951e3e102410e83f7043e38b434192e105ea51947048e1b1c6a0b8c01a95030966214c718881b2a3638347c884df0dfd519626783949c5b38b426384cd1fb138b671a84bf1c5938fe1ca84cf1c7d518e2f685e30bb617a4a1594651ffd38fea318f1f1c1238fc70d94658d2219aca459502a8c70e5410e821f25c2133c2618e2ca797032454852a78a4e3a82786d51b029d3bb67ea8e271eb9) (q (ReplayFast.packedGroup 6 0x14647d5850101ea0b6c471884f10ae4c8c459849f0a46147ca7448f182463ce42f685e30bb617a4095813711e22e5496d900f2c9a002c94a4b958d2a3ce410c8b951c364d5407a80290096012416d8f5d0cd652625cac69500ba02ec107821b00624fdc33488fd11f64aa49918487093e137c291851f26aa53a400593511bf523c679c82191ffe3fc4280964d27ca03d401480491faa0b6c7b093f725b2238a14dc1b3043a086410d829b04b231ac5ca8fff0d2223c49fb866911fa240c95483a309120224046856300aa01640f18efb03ae0e4c7e281f1277a3b5a478cf39043a087c7ea84750096009c478805529ed2e5605d8f39041e086410f805d0d2a0224405880907464aa496a93231206127c7278e071cba39647f28b950a0e238c16d80f69cb3182434a8669297a39642434e5d9c0e182434a80bb041e012c0248fe51ede19a4a6794bd1cb31344a724e4f9e72149c28c93f71c4e393c02580491dd9393e70d8219043e25f407880f7028a390e17991729c3714042838fd898d7096479c821d0432087c0148031005e2e54478852712fa01d401384751dda0bcc07b85010a323f62478c5ed0432178c2ed85e9043e50ac4788fd4972b086410f8fe511e23dba4bec219043e3a844788e9092a300a44a846bd828a4a5214dc1b305363e9c7db85270d7a3a624a8c031005e3e8c7aa88f18a0e23be17980f68d7b086c42c814502390a6e14d81b31e7a016c79c8219043e4eb4949885b10c619a416d83a3011200a407b85010a0e2e547ec429b83663ce410c821f1f0a3e547138f5105e6012407b85010a323e220d9cf39000e0a0c00580550d7a0a6c03a88ef12a206cc72c8f851f2a00ac28c80891f120e8c48190171f7506ce003829b00ea23bc79c86bd12a225f4039805505061a5c0d9802b1cba399c72788f11cf21b4c9a086671cc21e4473e41b38d2e001c02a800b05063ce404488090746047c481942303660c1c42c901728423e8a0d9c00700aa1a5c14180891012047c14a9323101601cc07d800b01023ce4107821b1ffe3c24703846f093e18242c781b3023a055429990172a323f924bec00700aa0a0c7d78e6f1f1a406c01594f892a3001c005895118d625f47fa4c6b8976386a478ce6f1c9e396474084bb11e123be14d8f390e32020410d8e4285371af414d88ef1fea3a947338f391c3631aa725d27b154d386e2668ff1098e59c47ea48ef91de3ce470d802b1c96149c28d8e790e3239aa70dc0070976015414194fa99b719a4243492d8d46245a477cead2cd23ce214dc6bd000e01541418f391c362544044880b25aa0a6c7fa8fa71dbe238c7b0429b925a0a0c14d88ef1c4e26ca477cf390e32389cb2991728537001c04082bf053601e414180551c363ce435e895101122024991880b25aa00647d78f651cde3ab4781953b2a5a149c4778fdd0cea406c810945b203d2546003800b19b6254425d897d9ed212d480349519fea399c2668ff10e32518a496d3450d7a001c00580811e72086c4be8eb51d7225447b48edf1d4a24b46304f69897612bc80b8fdc92a30a0c35e8eb50bda178c04085db0bd25194b308eb9268a001c02a828304362544a9282e3125a3ab275ccf691f4d3ad6040966e9ca31c6479c46bd800e020403e80770d7a0afc4be8081000e01f435e82bf00ee01540058f390e32405c7288f8d1ea23df472c8eb51f01394600380551ca23edc80d8f6f1cf23f9475ac4c72a49394670d9345000e01541418eb510c60e8c0448e51061e318475c9647098e59aa75ccfaf098e3e8a75ac69d275a0a4c47cc30f1d311af6003807700fa015479c86bd0e3259c447c8fb71f463df474c8faf1cba131ca6148f99d7223e475a8ead1d2a514475048f991f220241d1811f12063eec49194d520353eee7c68f9527ee3e0275ccf392ce2133c2628fdc9ca33ab42638ea08d7b020400380770506053c35e8e51099e132c8034e5180ee01ec03e80551ca239bc7818ead1f1a5994a474e5180fa01dc72889cf154d04467548eff1cd63e2447c802b015a0c140884e5180323ce436d868500361abc330807700f601f402a8e511d2a3a1c72586970056022440483a3023e240c48a86c11d76199c39d8eb89ca301f447c8809023e4ff478c48f9a806394235ec00700ee01f403d80191e723df474c8faf1cba3bcc7d5869700561334a6294031f6e202c40483a30db61abc954811f12064f4c48a8fa31f7e23e435e8fbaace313ec96b566f9e721c644bec14f12f959b67c483051d5159a6293851b20361c6480356678e323eaab2dc0492cb5598e0e58206acc326cca15565d83f6027ab2dc68505e60a124eec9cb13ba149c807564d8a024d52b25c143000d5926005803f000d523e0159403015a04460888808a8cf0c140f5837f102a4cfc14753e5809613f49aa533b829200fc0515317843a087c12c807d004d4b0633b803d24a34cec990481f86c215f2088c251103e047c149828f0222190c0d887eea017133434b94f69ef7146c7964f598c2608f2792c0771c0938b6716965d1fb139d67d5900f275a3e2272ad2ff1c9b496422c4e4382aa047266dcfaf09763e9a504c9dd139527de450845493bf21b445249dd8a3a276e28d8ffe939717b42f185db0bd23aa496d85191d49271674a8f950a3a3e224bec283151925467218e6e90fb) (ReplayFast.packedGroup 6 0x3ce40d9829b0bb61c8c98e45db83661c5479c451f80b60a2c09580891012047c9d689db1ce913560f992ce88fb19dca5c430d861a28f40b88a54861b05dc0b98a328537002c96881b38366133c79a41b39e6a06cc0408f390432087c14d84770a3e0c340148031005e00b498b8e1b09aa03dc2f68e42861b147c14d81b31e7211f418685db11f23ce423b931700961c647ec45db83660a6c28f847d061a11dc2ed93170096011c0248fa312a2048c09592951d41176e0d9829b0a3e11f41868f39043a087c2ed92e10bda45cc8078fab1f1219ac42c45db9f021b1c02d8fa31d4204ac2ed80888bdb1a0c49245db9f46273c478430d9e72386c05d820f0432087c005805500fa01dc07b935512460bcc09190171eba02247008f81061a3a8223ec51f053606cc79c8219043e11f42f685db0016015403b89230a021c64b2680f702460b6c179808925823d54b2b88f092473eac4918f888bb717b428f8f390bb623e638c8f8900b623e47288e0512473aa409589bd124523e6b338f388bb717b4334847d0a3e0a6c23b81b30102176c7be8fab1f6e016c4d18049057e381447c8c7893473ce4280821d0432087cb26802701ee048c12b82db25823d522edc6c7139e176c02b88f112fb04ac04448f190120e8c08f890328463eea2edce950bb6216602d92928d8f020407d92950bb6048c0a286911f12016c71645ed8a3e0a6c23b81b300fa4c5c02385ed02463c7c09586c7252a3a12363c6c700fa04ac2ed869128191b1e03e94168d7b04ac75445ed83660a6c23b93170092011c334851f1e7225f42f68edb27ee1c6477145ed8bda202c95488aa8bdb07cc04645db8bda178c2ed85e925b61af4807451f853606cc363851f0016216470288f092fb002c10d88fd12064aa496a83a309120224046805903c625f47608cc71d9d25f65ca89a292a3086c7ae8ed30cd63f9434886c111fa240c96a83a3263602340658fc103c6331c77b48f18016012c4788049008e11dc79c897d1eba3b4c750866b00ae022440583a325aa240c13586c1069a1a4c3488fe91fda25447f2497d801623c402480470a6611dc0408f390432336c98f84df02a603d416d8dfb10160e8c96a890311c64fdca108ec50d2619cc4be4dfb8112015c7464cdb843622d4954881311fa0224046942100ae01640f186931d0e3aec1cc939a972b05cc135497d9ede3ddc7b989518db61cec340934291e3086c0918137025a4d4474c48598a3e002c42c8123026e04b496348598366147c02386c710b20224046805b03e63b2242cc1b30a3e0124023804b00221b1c14d83a312062164478805b201523c61d1890310164aa423b8f391f023eec76486db0d5e19cca108f990d261a047ce873b0cc121667ae8f510cd2544a28fc6c7053611dc0d98f39043a087c98b851f09be141c4a8885911e2022440588092552047c5ca931f1eba3e0412b8923004e01dc4be48f1843a087c02a805b004e095c7a8485983661b1c28f8951053611dc98b88f110b1254679c8219043e048c09b80ef12a24a845ca48f19e72141c26f880b07464aa4481931f2a3e3e0228fc29b08ee4c5c36381b30432087c07b935505b6048c28f88e310ae0e8c42cc08900b63c6228fd35502463ce410f821901ee0bcc23b93171eaa3d4402d8697011220241d1811f1206248ca10851e8d8f0a6c23b81b301023ce410c821f005200c4017802d11e24c5c26a850701ee0bcc7a886c70a3f3c944be44d59eba3b4c342965b05e60a241b082c2853706cc79c829b0a3e13540148031005e2164635c5071e51216610c821f01ee0bcc2828f5c89ab3ce410c821f09aa31ac6fd812301e259340778cdb05b60bcc45a885922e537ee63584d51e7237ec02e808910164aa46fe8cdb89be336c70d4dfd80ba022440592d51e72086410f80f705b60bcc471871922e537ee79c8219043e3fc4280964d028a03dc75282db05e6015c7b0808910a2238a635c4d5026e31ac4058e1e98d704dc05d8f390bda08642f185db0bd2087c95492d51bf63ca498f84df01ee0b6c17988e318d650aa6fdc5051e71135679c800b0096011c0248dfd09aa137c06f8dfb2552336c7ea8e1b1eba37fe09b8e269bfb0124023800b05b603746fd92d511c63c4a6fdcdfb043a086c40588b90112022c09581e31e5a1a5424f8583252a076474281e51d0d37ee10f821b00ba015c08b8ea489ab0124023804b0176086410d80f5024637ec4058089011a017402d805903c63f5476b8f611f0a3bec33484d5198e3f126fdceed255231ac4558ed698d719a4236820f00ba1a54044880907464c8c481849f1cb21ebc3d88dfd049e23d228fcf390432087c7d3805d0a3e23c4044880b07464aa496a890312a22e5407b902927052e5626f85010a0e3eac98f8fa292a33ce416d82f311c63d52478c219043e254228fc05d1e72086410f81230a3e00a401880f10a0e3e8a28fc1231e72086410f851f01e2593407784df0a0e3eac16d82f31f464c7c7aa88b510b31ff4471451f82461a546ff80bb041e0864025804920523e8c7aa851f01ea0b6c471884f10ae4c8c459849f090e1344304853929d1147e0258fa30d2a3ce42808fab28fa508214dc1b31e720a6c09188f11f4e3edc02e88590052147a42ccfb72c9a216228fc6951bfe02ec79c820f0432012c0248fa31eaa))) (q (ReplayFast.packedGroup 6 0x12fc99b4ec1801a4e1275dc44b2bf13ae604a960e9d6b155cb034eb18c1e58a2065c02d019522c609388b09d5b106cab94ea980564bba752c4252b3d144e267851284cb00e41324ea18076526a74ec061277d056e10a815a815f085c05742d184a60b4274cc41d2c8538b63098e2c9c3f10ec70f4e9580e24cea748c03d299d3a1e034952e9d0b13149e14673807619ca740c1fd2bdd39f6214954a9cf317e4ab34e75888a4e7a46fc21911bd39ae21182308a071a1428148bb80a222ea733c2b72a6d3986028933c9cbb1114b154e59a80a590a728c6190c5d393e22c88392c85390e96b850505e938fe22f823301624ad2718c195046938b622087be9c3f182cab04e1b8eea1dfcb1f4e178c2e112c3e5462b8be615243154e07882a0c8c22a4e058c26495c495823b07061efa701c0e12be538063f1846a9bfb038cb0549238daa248a6fdc1ab247935163bd839e99b71f6c07c4cc7847a54f409f4c7f884e08c20bcc0ad006605e2635c60d035a08ea5cad2f70f7d2c6630f844d0f952b5e26885d0955b174c2ee8aa78eb656c2504d3010c4d279e0e184490735277620183f304da0bda4edc42507a209b4ab6959e93b30ff41f886fb05f5273e3bc87a4939717ec11949c5888e36b24dec0c5045126ce30887cb0f8e10b438095830479268e3bb934a92a3113430f80f90f961c449a5492381c210a413683d1251a0b14201809301320dac0c0934c91e301bc05048ef84da0b12457c44d285d20461f4842f1022115242cc42f063a0b2422a83ef10230de418847b18e163512281c04905e60a2227ac4f50a0617ba3d7c68126e91b1e01886bd8cd24b0c34a8669270600c447e88fb25524c8c24485b51c210a9615282488caf1ebc3d888f48bc7016ca114523a5524b54a00451f8a9650fa202c06d02ba07ec0ee421fa8160a4a107c07303c106ce0398120822319a42619292800f044470b81b3000e01acb2540079e7206cc107800700de024c0368071080a262c10f44058bc617a42d384051fe2148c77f858b18fd101679c84b109923a947fa87150a3a3ffa003d649000e195c20285052592147c7f884bd1fa9147e25584b11fb1087e79484ab1e59083e0d996491e72087410f820f000e10147468f310a3e009c23b8f7a8a3f3c7c746825913b20c1478c420f8bc617a410d807100de01b404980910b4e31e458c86c71de506ce79c85e30bd206cc003828300e201bc035806d0b4e083c28f88111f5e3e9c77986bd0b162b5a408c1b3000e0a0c037806b0a3e083c03885e30bd201b42d38f390436599435e86c715060254a4946c79de20c1474346bd93ce262c26485228a3f01c42f185e900da169c5538a7b155a02542dd8a3a841f06cc00380710bc617a403685a700de01ac1418f390e2a083c4e7851f056e29ea107c071041d147e003807100d601bc14189cf0a3e2a9c556849d1dbd06ce79c96490365176e33b803d0ce60d34a4e4523acda3eaa28fc28308120fdc5488a7b056e0bd2202c1492c990a6e01e86772641083e7d38fb700d63b720d9c219043e03bc37d80f082233ce414d8111036638c480b8eb08367044478f829b03663ce42f185e908ee1aa498b820f000e01ec03b8715139e147c25089c50b521014265900e880b02040a783ff050610143cb839b1546148c28e8eff06fe3f22291ce8706fe3a7228fc47705364c5c79c8111202e147c2628f808a3f06cc78f81110536083c141800700f63ce438a90170a3e1aa42f185e90a461e5c2d484a08a4713147f2963527d9083e0d994cd1e7206cc38a81111e72141447894b11e62130428e8ea082233ce40d98723041e3cb42ed8e0508ee0a6c98b811100b6015c74a411188ee0a6c98b8f1f043e08742ed802704ae04440d98f39278e1c5429145db822206cc79c93c708ee0a6c98b8f1f0432087c02a807b00ee1af438a89cf0a46596c17982b501ee137c2ed80310112202c40492a9023e121c73a863705263a5428e8f948bb73bdc7c08fe51f821a749a045238d7a176c2918fd91cea00c44de45db8432087c7b78fe5005e4b0404482db101603dc95494d08a47086410f852305b603dc26f85db275a218c1d180890a3a00c475045db9ea23e0401788af299d148e42d8f5125823e02088c29b1e3e083c00382830a46015400d8ff1262e01ec03b81108a47001c00d82831e3e0a6c79c81b30102148c98b8077029e2a9c38a89ce8a47001c02a8283041e3c7c0d98f391cce00ac0448809023e1c5402a8fff275a3e1403a8a08841f0a6c0d98f39041e00ac28f85232a3a39aa291c20f005e3c4c79c829b041e00c410c821f05e631ac07b451f805e00c410c821f202e38fc7ae850111dd083e02e829b1e72086410f88590bb6083c80b85012c9a051407b812305b60bcc4d992c10d8d083e2ed885909363c7c14d81b30a3e277479c881104b202ec10e821f043601d49a88027024611d47a5805d01122024991880b2552083c8078e031fb245cc34d94cf0cee127c268852329c92046155965a8a3f017410d851f023a048c0448809023e204228fc49b1396282428f8f888d7b04dc35e48f980364d2242cc05d05060224404811f000e3c7c0d980811e721c54478885909360a0c10d814f1c96272a478cf390e4606ca42cc07510233cf49d68f188d8f4a9c7f245ed88fa07c440888568537) (q (ReplayFast.packedGroup 6 0x2fb44ee8d1706460f4c75d84351ab20b2407e833527a60cc692b88711f5e316c4f3828b0e160c4a07ecebb086a2fb44ee8d591a2e0c8c20b82110f5a368c66186d501fa0cc462d94bd1f5e040c96740fd9a2e0b245f680c306460f4c20b84350f5a52dc07e92ef299d0cc65f6950d1a2e0b2419183d3082e0fc4198837b1bde0df63ad819106e10dee68b82c917da0c8c20b8211086a1eb4b0e88370fe2200c43888d31126228442c8ba901f60de41bd837d25fa0c4c6f987bd0aa6149c2cb43318186097c43782ea81fb10d45f6950d0fa2345c16480c306460f4c20b82111456289c3d692f9175252dca678837107a200c4388893104a21b442c833106660de4b0482eb01fa040418986710e021c2438286470e521fec299802f028152de061821110de0bac12f836b065650be44993d3906e5872437c86f1006587297cc0c30422227c45088930fe221ac19594cf25f20baa9a4c6ad0f15277621283d317da105c5168a291d7610d46ac89dd066a5084a178c5b1f5e21143f894cf06d609b466149dd9b4627741e98cc3269258429a5c26d05f127766ac832107a62fb420b8ebb086a1f4422d889f1142495c49587f11f5e387ca6789bd18b637cc9e98de5038a1bec10489dd0eb61e349c985ab2c3e17542d694c50a2127764ee8cc29e5b1fc4b0e4ebb87a63cb419a8df91ab2112c75d877b064210c46f9839f073a070c1458c5b02063d2c424925710ea227c188831907c61c0422d87d127153cb6a5b8fb71bf2368c9a584270312345ca8c8d59059210541908df90682048c3ed8f2d25162084434889f18b6116c08187d512764b5409c82ef05d600bc338826aaa3302ec063823529ef17ec6f2534b82460f4c661826d0daa4d14ac7934b0e224af2977c6e325dd52de7db8df91b462fb46ac94f7296e54321c2c385259f4b3c42454b78fa2356468b82c917da030c19084171bf20d043ea893b25aa3cb441b886904460bbc1758671296d3cb66ac8d17059221c41c28c5b01f21c04796550d907e345aa7bccc30fb60f4ca7b93490daa3f72a7bca2d14522544a7b54f98df60be2a7bcd5906424d024a8c0f90e1e2542a74c9df2c110e1692b8103070a172c11e54e5a03e26f2a6ac9211379534606190b6a99f05a411354c5817608a2a5ecfb71b462fb46ac8d1718b6105c16494bca98706341b554bd82060e125d4c4551c0e105c5d44eff9a2e3cb477f8e06a973105c4de4f2d9ab23cb468b54b18c1e55da945c44d0c3e4a2aa50c06b00e608127a8cf51126d527636a8730a937227ca49d2571ee5523e2198f72a8ff495411d547da9da17542f28510a8cf1fc4191945ea8cb1b54395546384be0dc2a2fc8a108b5097612e8fe0a8b7174cade545187f60daaa17c21b0892070c1cf8f0928471edc16a840ea843109413d875906d90e16109925710e20e144494faf8c263ebaa0ec1c12839503e03580a29fab03b47ea540d893a46eaa01c7db2201500622680fb28bd4f4e13d93bf8eb20dc29dec7db2715219e4338848a70b14f492153558376569a9a5c7db0daa1cac39886fb0a9d4d067ce9340a6931b5413693452b1e4d9a9a2c6d504da0af29a0c12325ed4cf6106820700da028a99bc55727214c7e21e823ca63b09e40c68370a62f479c8b2837f241d4c560c99620a61b0af403782c4a5f3097c1b54f4b820610f47a552f7823a43ba977d60925b721b441e52cf909621d444f8858a5174b1caf9402181f2113430f928b00414b1e92e80b11f19227644e88a680431c443878425089a187c10d925d1f1a008405892c3884a1be413d82fca58301e415052a78c3e49b2950c5fd0bdd4a56207928ba4ba49ee05a8f8ca05306040c98026a043496411c501f9072116a80dd25908b5403e45d857ea017496411e5007886210cc6114929925201d4a2f4fffa4ae4bfa796c2c91e593e1658c877b1f093fd620183f506d93fc60be80269fdb092494581dc9fd30ce43a34fe586721d5497d4fe1866e009a7eec7590f453f6697f843d2bd50e16188838504713f562fd82349f83117c7e08232986f10cc2178c3699a30c841918cd09f930124a514fb788623eda7e2c07505453f0602380f29f7f08cc22f804726d53eee98a90b7232a04a48774fb7885e34ba7d9c133216d00863d9861f089a49747c69291004202d43308339081d3ebe081823c9e273c4c1b94fab881e4a447d3c2d50cc13e8e08e90ef1f3b041c0828c229f3309ec17c4f959c9a4c227c6c24924ba01cc08d4f89a4b211527c2c61f089a2c64124925d0ef201cca074f81803a07727bec32119013dee3a086609eef01bc14e4f73820a184411e4f6f84f20be27b4c61f089a1f3a7b2c1a703f13d860cb82349ebb041c29c813e9c7f17e471f44ef8a7213ba7aac2d529913d4645484589e97183411e4f3d885203b417d4f39820606ac11c4f358892103a798c2d50ac13cb608383169cf3109c73c4f29836e183411d49dd884a09b44ee83729e4b06442bf4f1f875a463a78cc0bb04653c4e20182fc9e131dd43bf86609e070c5c77fc871113d3bee19a947e9def109c22f4ef3887255d2778c43d2619380e70195a29ddb00e4a864ee38f5a4be2363c4ad0d8d135626284d49dbf016ca334edd8d2e4ec276dc05b1f653b5e25c8fe085bb106416e4ed38cee5282767c69529793b2615594be9d8b) (ReplayFast.packedGroup 6 0x57e64418846abdf01ac08d55eba53a0d4aa59c7570cc1012617d82f7009252caaf2c92711f1576e096905e85db105417652fdaaea4bf4079557786de01341b65575802a002c07954c384e6530aa8fc613088208ea702c4411c093d662208f58a9ef526c22a5263a4c6010c1b554f388b249649674ebb9d76329aa31c42f08a947c641a8846a3b73d443e050cfa3e2476c17490cea6f756b41c6526386d6498c14253418ed61f0a98ac1d1039a009a96fc4391ee54b6e2fb925aa3ef011c0248370a3e717dc96f4fb7889a4b1a78fc00b02353bfe05a94f280433c7c0104a2d8bf6109c98a47898abe17ba1add24901fb105422d402180421f6c07e402181fa1f440108d591a2e3ac46fc41d5889207520cbc75b0bf2065a199c44b2bc903f605491f301fa0d6c01087090666048c51680f90e0247dc7db8b7d0f123bfa8fbc219084e1ecc226833523ed498e1b5868906dd28b605480210e124d021adcdf906b6356401080a90e1210fc68b82c9020e183c93187610f461b54661435b9bf2356421f83331cf20084054870925b6345caed8427043228a45168dc516fa4dec2fd8ec111be117c1ad8181004e3ac43858eff075a077c3a78da2a6f70b2401087091bca4bbe21f81070e16183c29c84d12aa51d3e224874e9e6b0cd479a52db98b600840548d592aee0ccc68b8103084e4bbc96d80bb018e53dc11952ef9f5e37e296dc2c90e122114424886b104a21d409e83170a661c0439786e32c123712668d2db1f5d1c2666887091a79065e0cb925aa5b7212c1f74cf78c1e498a5d4c9350f85200e15e82c500de4af23aad53d02711c26190831f19ed0bbe96d82ee86672fb419980211a2e55d43aa8cd11ab20b24401887124ae03f4218937b1bf21c2418b83110e020a2c66d8c5b175208e422592eea6f7008468b82c9100621c4ada52ef834e547a434c07303ad200e20e883710d2088c40182ea9f3b0b2417548598fbe18fa401c16928c51d569b78dc48797111c3f183ca86672fb41998755145228b43ac87db12a11d569b795db02460ccc01087091006030c42c8a2d16fa37141d68da30eb21d5419a93bd0ef6112c97749fb8e024ef242cd0b921e24d44005937a9007008468b470981f651847ce4333a6de008468b8d592bd637e4061841d04220d04b0e843f0f5a0b2418f8837107a1fc440188711126209443688a1062e0c4412a813905de0bac384870500b619c4017826b109e047c14a833310b227ec47a55eb820e3562aedc0fd1b8956f616495b5887e041cb0055b189c63a42a0dc43d24ae21c411e83170bfe506aad4c80312691fd63fa808aab471b54399559fa5b60baaac7c445249d533ea67839eaaef10f421f8c5ca98b111ca6255759a2e030c5f655738e221f223dec70f0f794c3606a930d004d55c629c9566aadb20e422c5567820e04f2ab0c60f2ae1552e20b953b82e2089aa9bd2591f5d0d66201835905ed3df67be8ca6a7a7109413c93d288cb11142324225818a0892a97c6c90f513fa62ae87730eaa3fa2a3fc4410c2651fcafb518da31a0e048d6436984120da43d3551f866a0e6a8cdc24900e649728bfc4250326039c116409f813e5474020822c861f45fc877830f2335547601f809eaa331b2c33048d391a6075aa86c03f0141533e35a8075054153163ef8464a97b11ec2f754b78c1a110470f81b728fd0d5e1ab840ea8371c0437051f580da0772010c0211b8a0f348fa53d3807e0bd214fd5a9053e1f2297ec00f03b94a562228460a3ef187c94a42a380de0a8a8fac0211b8a1fa401091f3815237128f7c2c5057a01bc9b34ea580de506a3a7c1d12b6918fe3bd8b188043008421282db01fa0d045be8a29145a35641908cc304da0f4436a9345058a01bc31f83ad1d4a368a31fd1db23de19ac133885310aa4b54485891b11fa1afc31f86410d1e1a4c34886e90e9e4af48fb91f323e247d43ba87ae9f471c2c7d141d58f0207541cf52f983560e42752c33505323a941b5875503260604ae5934d05ed3d862fc8f60a5df0e743879342a59f184c984527d853e4ab414e80790b5549d629e813e9f47041c18c4f39885e0eb422c402180420c846ac41d383a6091a010c0211e3f0f4466140218042109478f83351e7228a451694211f4609b4752934505321d54ae5866105aa0bda7d1d19f0f72077a79ccf1f004210d43e88bed1ab2105c22d889f24ae24ac7d78c5b2c6637cc30595769e3f03f45be8f1f1b4518e60828611198d008631c8df90fa2048c0108fa29d772c841d68c9a9253187c226892897532df46ac8c5b1e72368a469c33702ba0daa3c4c3ad1b4518e60918df90fb618e43ed80208ddf187c07c8b19049249743808761034e03ec93a46ed8f121f3a31cc123023a3e748804385a80a088a198c6ef0c721bb207ecebb086a03f4213818911a6345c20a83232a320f4c1c2833506d6097c6ac82c9066221a417543859d7603f44698da31a2e0c8c20a84350f5a35641648ba918b6084c7d7810307092ea668b8d590592368c1e98427031254641918415024657cc93e85d310de37cc5d4886905d6097c1b583fb258d2ea649584350c161dacaed48d381fa28b451488d3198527761f1845491a70f4c0c4842704da1b541b582c52b1e100c19b809b004e0354946486f838a081a3dec6f129910dee380872881fb))))) (q (q (q (ReplayFast.packedGroup 6 0x515626694f08ab7156ca2a4f3584363cd2727c41d1c9d5c1eb838a42a63b109413c931d06b20daaba8c41704515d3ea76850cad8f11dc35996c725615d362e185bd148d47de8fb936aa957157ca55574b86423332ba4c6b72c7d2aa65548ac8ae8f496407e57458b7e35525b0cb6116be16e46db4b618b7e16c45b05743ae862ddc2dc8deaae8716fc2d88b78ae5f2a84559831d15a13c4e0288f1286b310941ac4a73946a16fc5394fb3ae5e3eca4e1c79b06e50a9635a936505490aee12b82ba937303145c14949892a00443304947928e253c4ea831f1385251e4dc8949063a251a4dcc323064226e261ecc3d18123a645c340df81be009aa2ac33728a952ae19b94aaae5b0d84b965741a32a04ac09790669f572a0c63c8321193d26962128faa9343269418e89a0ae7f0fc43e74ff1808e3fc215dc25905755cf63f88e98aadf1094ab7573b802203dab9cc68309215cde0208ff101492fc65f88bf6ae6b04ac09390348267105c20a8baa824b04ccb9a90bf024a419ab9ac129025a40d2aedc0710086028a099d0f7213a04cc81f5195a1de576c8ca5733818e030c5c457318086503a789c4250096013c789571194d25c42b97d72f217e04c4833572f826a04dc81a4fb3a32a3ecc82f5709874e082a554caa9063a2a62b80d7012e115cb696b83630afd5cae21382191fc34a447f0840eae530c241829188ae4f233c31357119812306418f8a6cae1331dcb888c66ae035c24b80572580e601ac104572394ca2fdc1908bf29397038c4e557219a8e170c5a24a6994d2300c1908a6694d30c741918a68ae3f181c219971d8c4e210c11e40f3816200fc079571b885e0e3ab8cce4d04795c5e21880fd18255c5609893ecae27151c2a28d42ae230c7c540570f8baa059a5f8cbf3063a2fc2b86c3ad14fd5c2e1908b10ae035c0453d570986460c8463057078b7e2b52b82c415153d5c0e1908323164d3e0600a8f80ae030c7453c56ff8bf239f2366c3c7013a1b34b7656fd802e002c0d1430b887a084c18554b38c1a06dc11f47538ea652cab7dce99107203f2b7cc09d02a5317621a843318b9568617d804d2b415bde45d95e727121432b7ac18f0419220e0bb88832c695bce444838e8617495c442889304720c2c1c656f1865a5b02b77c1ab21d15bb614c82c2ad8b10e4b624eb58bf23ad22f6c0310bd92146045885126415bae2fc8232add31a1414456e79cc20a243428508a66b058c207420fa66a083a434d33510d14da677f93689937326c64883a9194d5a46b488d84adcb039cb71c18704590e5e226863f2c1a07720b1c39702c5228e21788a29ef742dc82f812521dd3c7e0068f1e92ab07fc1244119801a002c08c474392aa3dec2f7416382c60cfe3a1833eadc30cb4ad6c4392b595afe30781072d7d5b7e1ed820a853b0a747bb807904055b76340875eada717ec0c396d2a4cf499c70f56db8eb65642a3cc1c900d6082a1a1c211068651e41114fd588523f528f8c1f923e208e2718c5f90852039c718534188764d02663c103198d3ebe21f8faeadb34994b4256d78c3a4e9aaf5c32d2bd50d4e2098352adab013417a56d381d208bab68c1c3040d249eb1d8926aa6f54dc22a56c78ee65b1ab67c7730aba1692b66d07b096e41e2b65c7490f415b263b9877d2b955b1e3be963ea6571acc99543138f861d8418956c5908e222497c56c385920c7c97756c1859210643fb546f884651ba79ec6fb1e794be619683ab25f15afe3859684ad7b19243428802a9ab53547b956bb87523e22b5cc27105f1228e1d488a2ad6f09c415e55198da25462b5acf2111255ace3ab9648ad630f6cb57c6d5058557ae20d95eb2c69045e00f8019022d5ab600e80170235014e2478052ad571de49d356a987521152b53c3ab07215a963ef957c8b9b0c5caa988730b9a1fdab51c4372ab95a8641e969f904a55c294ed29d1d591d163a2855f067d5a7641b9257260d53ce22094f2ad370cf41ce5699865a0d428edc43523b54d7621d93410ed606bc9ae56978af615f43ab8494ad2b5a5409a813720795a56870813121254d063059340816b02d417d54e5882e5392b49c7f12c695a461d48da2ad1f20e4b1a568d875e55b4756568b84de026c162568984ae096415e568784e21d7a195c7810f510c4e1f4832b06255a1626885390a5957ae0bb95eaad0709bc07582f8ad03067c0b89124acaf06bcb2b567f86760e7ab3ec4452cf71084233542788de509ab3cc3c5073959de0bb90a8acb70af4b2d82c28ddb112c376567588860ef423156738d521982b37c3f3073d51e61a3834528f20baa1a1c4190685509e03494271d0d59b63e8935eacd71c0439556698fc602a24f3c2c908620c443fb828b0656279ab33c7db0c7d59962178e06acc30ef40544343906e20f4449886d0685596e021961286270e74145831286870fa41a182eaacaf10ec3b5935d1c3d533eb1781c3299e279ab29c2c928354c1e2208f7287cb19fc1434319867a1d4c983431586320f9418a564d8f02072c9eb96450b55592e33f82f8ac93123434648a391462372b23c25f05f119ee33d875e9147228c22a56438eae1eaab1ac41b02ee089ab14c7f11142588621784589e5310e4794560f8aae4e4ab03c1bb067d5806353878aa92b0144a4a48839076220c1a755ad836e18341c895ad0475) (q (ReplayFast.packedGroup 6 0xdc42bf800b241a1e4c2cc91dd0b3e1bac1a3834922951bae6478c6305ca487a2cfd205095647fa2ccc6a72591019e353800500161e4c0338735259220b2002c6cf0d4e1e4c00285990b3e1c743c7920d0dd61cd441694cd0ffa5e3c25384c52442478c8ff915f06120dfc63a87812af520b626292168ffb131488847358e3a48343c9908f299a426483e904b0612129c82e957b27521e0441690748b3f167c84284bd2125167e26584c52435166636784950f261a9c3c7920d000a1bac39a84cb03ee166427d85070e2a4894903969521c248cca6b802b27da479a2ccc6cf092e12542fb920d0f2e1e3c3c987fd29ce1c742a584f10b32481491690df245e00ac173813127da479495f8a79146e0be4ba983e48b331b3c353957b25a21dcc2cc859f2bc91ff69128a89240e1cbc25394d72a36459498b91e70762446c02c888d060a512239ac793211e1e4ca6b9075094e417403286cf092e12542fb907d0e6a13ec9e387150df640f4b4a90992be2216c17190728e6b1e4c83a920d20fa129c82e837f00ca1b3c84b87352a361c7482590932f3a0c14097828f10be21fc19382db05ca3f248394735a0fa41d43979099124a53342a58307207a412c0938a7a8dd7019c23a8497092a158c26f84b10972426c84994e7202e1c7481e909720fa4264173866d0dae1bac486891112361ff4a5d907304ae0f941428341084a1d4417d87351f4d26a603a94dc80cf12ac25c9084800b1e4c00280670a3f12ac8dc4283893612c4bcb40678d4e1e4c25291c2800b1b3c90687970f2611d424b84950bee001428f89ad0a96019c14180712f3a5b1c00f80a91355019e2a585f70d9e1a9c3c986fb0a1e1cbc17c84d704ae019a141c7930f1e48c436786a7092a26b42a5849708ea48347338283069219d486f80350bee158ca65885512361d4439a89a906fa029400c88f92c7e135c28749a99352318cb1f82e9245926b63678497241a1e3c3c9948d287e5224053940f23ca445c91890df00aa01b40f1916306fe26b47338aac935b48341bf82510f26437c367878f03c648c44d68287155b0a0c01a9532935b078c2b18341084a0644ac89147135a05640bc451f800a1b3c24a84970f26539c87482831cce0f94072851f291a029ca079117244a2ab4097862b286143a600286cf092a141c906878f0f2643a416d80e5291a50fca4480a723ca48c4916806d03c619b41a4916304ce0dfc46d50e9800a539c3678497241a1e3c3c990e9291a029c9189225201e0d2429e8a7ca1d31b3c24a920d0f2e1e4c06980a9238626ae3678495092e17dc23a878f00e250cc052878124b6063c807882f935626bc1d489a88a3f4fa49024283a7d24782002c793000a12c4a7391c880cf268c38940058d9e125424b86a70f2e1e3c3c984b100ce0014091943f2912029c00c91c913161c7427882830a3e064414380a905f21d0eb80919e8a3f17dc9f5925b0bba179c2ac87432992100c1fe839b0dc21e2a033c6cf092a1e4c03694890a964722002d20d0f2e1a9c3c9851f22ca07bc2c5800506ee0a8c98b40058f261e3c3cb86cf1512459491a920d00ce0ec4447888d25aa047c41788e70372479c00294a5299645ca544c341050e483a28fc6cf092a48343c9851f0e3a152ca079103151245a429390e89513162c5445103a3d2149c8814a8986fe2a243c08a7eaf3f01ac050579d8d9e1a9c287957b25a2135c3b988f8a7eb00ac9fa579b805e0222bccc05b01114d1e3519346a41b1e4c3cb91ac9c4713a401b8e2327cd482e90684ab24155e5e90d84ab24495e563a886412969407e80f923eae4f5c9cae4568fad1e1152bc9d077095641e291bc6152b39487e90f9236972b18145ca57918bee15e2907d173246a0d24907578fa55e1e049ec521f8ace487abc6c5f10af25e2e2ee862ea3bb478425591dc8e1b1a6438657898be2496abc3cead124231aaac8c3350772564222bc3a908ad1aa635484a094af58cc52b5785821e560abc1c41b044d5dce03a9496a68b0f449a24ed7805e3b5a760c2191d8152ce20b9772a96310e4a594465884611929aac17f26a9102621f94b087ef17c472840078812001c37183f705f50b8603482e0a8af01cca2b489b8876226a2c8c4410b2132660d38c98a6f301cc9bc48ad88da22b272cc41d1cb12d7e5af8da90b7e2d6a5afc5c30b7a2d7abc0c43b1a495dbe20b976e964b32d42e18b24aeff327c2db8ca4aefb10d4218842f1a655d2623b82592e915dee20e8228aef336bc2db8dc2a01f06443ad900f06f95ddead4923eaeeb0fc41cf5773883a33e2bb8d7711bae16c46e957718b6e16f46f5437d87a60df250dc5b70b7a286abb7d56d045152ae0be94aa98b31814303860118b15db62198c6aa64f10cc993531f82064c7a077c015001603babb5c6b70cc15da66a985b11aad5d9e6dd85b11b815d9662b85b118a533d667194b719e95cd630388370fe2495c475823d025e189a7bdcf7b2e6a40fc098909cae9b2cd42e18d02ae83012c24a5707ae9a5c1a8cad1952e8240fc09b90f685af0b5c2b057618eb25d82bb1cf1309255d8613d868caebf1814981575d882e4c0abadc07b048d5c9eb938934972b2e543135759863e33eababc32106463352980cdaf0b7a36f222ed30108b906760b0819caeab10d47715753832208227b0c4271ec1) (ReplayFast.packedGroup 6 0x296e52d808f051e130c7954a5b8816296c33686af00861a2c24a85ad0566129c15b83f91512262c49282fb14f12a26a408a79a5ca0a2252dc08f135a0a3a51bc77d0b49271e4e384b3097e3f5a4e3cff3095a3f6a4d6c4b71e5d246e25b84c31fad244649282fa8523262c815428f856e3cda047c2b712360a3c0478ff8851f246c15b8911023e0aa47c78fb126461ecc0349353268e4eb41bb8a890b06196c80e408f92360adc488811f05663f2c1548f8f1f62271c78287b50f660a44757830500c23a74147808f0d1e0ddc556902285230adc15482b312363ec423b8911023e3f2c7c789c71e0a010c3db85eb081a178420085d904ae28dc80e89ad0d3a0c1c1488a5b07024cac8114a5b8d0a1cb251bc4a7146d271e3db87b300ca52d49d6868f0e26407248dc911023e0acc15487b708021ecc2038f2312360e6c53c869727fa271c3da85e10f66179c77a8e8b00d6296c7888ad31dfa169c034878b275a1ab47854ad38d660dd252dc5e10bce1d841c093cf0b520a4477e8307283e3c2a4e3c065296a24549d68fcf111e3f4a48dc2a90d8a23f4954891b0d1e1a5c4e3888c92372444791811f0f6a1ecc48d8a79052a0ddc5448a5b0d662ab62d1878a94b74c8c08f93ad052a0ddc3da87b314b61e2c3568f3e94b71edc3d98583093e296a544c2b31e4e244408f808f1e9129e61548f1a938f0aa423b80430f6e1ed42ec85e704ae19b43308f830d1209d47cd86731d9607ec0ae946a9237246c25389c694b7223c80049c785523cbc0348f1a92370aa4159891b138e3c6a51bc2b308ee0adc3db87b504ae1abcae98660938f3c9c1c08f48935b01b40a3811d014258acaa049ab8d5e1c4a48dc2a90566101c200839d1b21244615b88fb0d8a3cda447c6ad0e2519b63db87b504ae11d43458660890b19b42b384e30909223634a86971f0d1f667fe898b1fe5149633486671fd511e63518e9d24d20a6a192c71d064a15342a48910864b11e42a6854901ea40d42a6854901ea42dc38e87190e3e188ca0c83250a4a01ac446888f1236438c86690d70cd21f6248dc0f5111e01ac44686651236437c86c86950d8223f447d811b25524c8c00680a11d424ffc85681fb2161246e33280f5111e01ac4468623216a1f6603580f50d2e1b0447e88fb11fe4aa449e87d91236434c75090ab00820804050491ba6461a5c035811b001a02840ff93ff215d1f6607a90b908a61f62447c06b111a223a46cc2e52641223696b8045092a124ca4480a10d0e17c415e82010b935e2c2be4525864a50642a6854901ea42dc38c85250b92223c0228495111a198c86e90cd0d2a195a447d0bd095a42ea446c665283212dc86586970caf21949fe45c9896e428a292c54d0a9203d429985250cd6172434b85210d82429c47e82e525aa246a2e4c66b219a432c172869525ba246a292c5490a4a433485390c90a424b5c33490d68a4b199429290cb2146148603085208a4b42743328063216a1486182821e864b50642a6854901ea42dc38e87190e3e223444788d9064a42cc34a846f01ea14cc127866b0d8223f447d890125524b5499186572596246c1728e73214e018c24f85210a4a172401e848929c63a422e4c06f0c46435c02284930142158c0f185c8923733f45d0826726420a6c268841b0072555c2764325911e437c86e90a3218e0b943628a9718d223fc08382ad10fe4344229832491b301bc25b84c321a6011424a94890d0e0ab43d5488f80de010c15480a2911b01bca93811d2afe502223cc54d0a9203d485b888d0a9a152407a871d0e3214cc380847908de0174447891b0d2a26ac09590c311b242d24d5c69500ba020407a8a9715a6296c54184d1083a0afc96b8e4709da435c463816b108200b411148d98cca3b7410f88fb063e4c8c46c9346923715242a6871d122303d4860488f8976430223cc54d0a9203d438e888f217a1abca0b84a1002a002c30a8479099e39c473784c521aa124c24a8575121b1a1cbc4488f8a9a152407a8ad9025642f4a8d909c911b15342a480f5275242f42a4854d01ea42dc2a4854d0e321c7407a90c109761a5423785330e022234095888f2186199436088fb2646384446c8323063e4dfc69a488fa18604ac25d869508de1c0433286c111f64c8c70888d9111e0a9ca8a909c91b3182436088fb138e33f45d0865709a25a1410888cb0fe2230c414822509da154ca12488f86460b9418f909f2a4e54541de8d34911b12ec56c48518fa65722416c4230459206e35286b1057d087e34b821e8ffb184c21f92ff0e16212c5d447518a961bec39746eb8866181c9814641820a14fcb8f463d8c321114124459f806219bc244459985ca21422c0c7f90b1619042e38751123223621d8c06d00821602033c37f07622234033811f0c79019e447888d1232047cbca40058daa0012014ce9d1f22206c42f40058d4e001400582a10f2648340028067009e0114375878f0f2e01441b8804b0052002c3fe87230e3a0be42cc859f105a426c84b907d06920b94631482d897248148f290df2e2a48ba3fec6eb06e21cd425382091626483c265909b069241ca39ac7350972132c9124735a12612c484746eb83ee07d482b459fa0e612e48f04067800a002c353879300ce4b24141c283244a12f490b4067800a019c01f872300860be43c787970082))) (q (ReplayFast.packedGroup 6 0xc1c2f14c8f860e59147104bf58262016ca604577a6324cb201bc0370aed2a8e1c98f76938f07bc3fc481f86ee160c20246a583be32a2342c7e9193d193e46496be811f017401681f1011502260478089196516560a3973082f30134a6c408f82f2023c79784b91c310a3e9998e3709763fca0bcc08f0112010c0bc83e5292a0a3c48d8ff8851f02240bc949509563caa0bcc17900d6023c147801b0f6e1ed412b864f138e1a147f98ea71ff219fc2ca86608d0b05e4047828f0c9e271c00d87b70f6a095c342867f0cdb1b24330464f82f201bc147881f0d4a01ac327866c8d4b12c47c5466d89623aaa327c81f011205e414788bb0cda4b5c551840100d601bc2f0806d080e146c780852720221a943278f36903f02240478179051e22ec33692d71546029c0358ff31d4e207c7fc85958d4a1652551c40b07f256222cac51d20010a3e047808908160fe42ca80a702923cbc14784ad1e5622ec4c582fa851f023c0bc806b00de01b42ca8089014e0524797840b00360fe41478f051cce0bec4c584ab1df10a3e79787b70f6a095c1478f8f1d2e19fc33086a50a4e3e5a147cf2f08021edc3da85e1080e179c12b8aa31d5e3a6c33f86610d4e1a941d285af1d7a0a3c75b4aa39e5e1edc3da82571e6e19fc33086a50a4e3cfa2cac40102f201ac2f0806d049a01bc00d808f0f6e1ed42038257012216547538f871dfa207c7fc867f0cc23ea43538305074a40141c58aa3020a305a40fc17900da023c77e806f1f0e01ac75380910112178420084070c9f193c12683a706fe0e6c53f810517e9165625b85948c9f023c2ec85e712362184a768469103d16560bc806b0bc201b4037808f0112179c3278f370d4e1a942d783d30b2a3ee42938e9a8b2b100420383a50b2a3c2c2938e8a8b2b165474b8e9f191e3af22cacd3b1efe3e7c7cb859507060c246964d3b8a4e3f3c8178c8f8b2a3262327c40102f2024400d80890f6e1ed412b86610cfe09ec7d8924f2e0105e6021808f0112102c1fc817908ea193c142891126760bec48d87231ff212ac7ef46859fbe12a480441798112010c051840b0bd605e4647829da676051c05c41798112010c05281e30146023c20583f9080e179c12b802702ae323c99d81470d0a0d04b9b816703fe06f493182fb053a262c69d8f871cd23a9c7eb8ed904a20184236856902f134ee2558e651d463e0c7d28ed5006602b41288305284d323e0448043014a023c2ec85e71222525455394ec974313242588ff89223244425e84ab1fe524467eb84b11fb51a16044840b07f20a04143868505f5023e6478f2b011e244404495db08160fe445d958925ad023e647808f099e3f7c04782570d161ab47c78089174222ea488cc8f1c5e1a2c04488bb011e38e420583f9099238dcb38891090b7018442d4c8f89863cdc047c2570cfe2a22044c0892752023c79746ad8f6e1ed423b976a811f023c3568e189753370c3858d3a94b71464720888f8d621edc3d987128d5b1ab404482ab1e6d1ab625d86c501121ab433686b511f64c8c48e8f4887331ed43d986b507321e2a356c6c71e55022678d808f011238621b1c4c91c6d0226044811f11f62ea426792728113016c5d48a5b0112133426384bb07a20d8a289cfad27fa4eb428943638d5a3e941b18fac8d5b4ff49d6851306c63f5c292cd2f1fcd0d8e1b18e608a2740447f9951b1d550d8e028840b07f2323a044cba914b6144c1b1808924e50d8e01883628a272ea4289852501121ab47a0408980b6296c5d485131e46240c1d193f511f64c8c9d693fd0d2e0a541bb8fe71d463994058888f122a3be40398d2f1fae4d1c08d858302464b8c044802d1da9223e7f387b70f66223c7f746ad9752144c29288fd25524f0a292c5252a250d8e33487b506c61a243af856309124a5ca8945139e46016c5d4869714b60ad49d68e470a26404409b86ad06c60d848168ee50cce00b435cc6c127e65e62356c05b275a4ff475b868b08ea1a5c14a87b70bd610342f085d904ae1ae4817932b200251649fa808d1cf6140c8138edd11f64c8c9a381af1e1601cc35646b980b64eb49fe8eb70cda1d8448a86b91e1601dc3568e7b28b24fd2356c05b0a0602c481392e11dba05744818ee5074600b4044451397521b145d48a5b0d2e016c14a93fd1c8e19b43568e6f28b20ddc47d93230a2539be33686ad0d5e4ff475390051fe6245409b8efd28b201cc02d93f5011239a401680b12a623b62723c05b275a391c48183a327ea39bc52d840b07f21c64a8b82fb07a23982289d3470b061a5c9ff8513123a3c447748ebd00e64b8a737c68b124a39ea723c6c5175138463578ff89a5f1edc3d989aa991f545c80b82fa9753296c15a8f3697430b6c336868b00b63ec4357901d174239c44929009026e216a5d0c66d0d5e407416d805b1f6204c442d4b13a76a4d1a544c7b70f6a11dcb394a5b811e5aba2bbc4e9090d0a3e1c585951511023e15482b3011e0a3c52d85772a9e101c200839b00861ed42f087b30bce169c48d878b0d1612543568861096e3ea47c38efd20020dfc18384c91a5a3fcc2a485b71a5d218625b8fc68aef296c147808f05660aa415b8b13111a246c25b94ed1f8e3e1c77e90050b1a218476c85770f4d2c4e52d85e10bce16a4a1a4aad898613247ed4a89860e34b253cc4c91e65) (q (ReplayFast.packedGroup 6 0x2243db87b50d06141437f87172e920afc3a589cd22e638dc73690111f1604c418380de939b27340448e211ea63e5ca2a8e5a939b022434b8aad139a38747b88e57099a0c1c0158bf4939b19ac17189cd1c152ab66348c61099a0c1c720474b81123d9c8048e391ce240747c7813705c638ea2bbc08908160fe417a850521b912167d68f37090a3d3c04487b70e9645cc7ed803d0e2e40443488e11155a438426f86ff0d0215dc8094e11811245cc7ed803d05b6238c96a88fd155a4fda502c79520291d2e2428f4f1e561c5c79f874b11eb022478b474b8d2212fc33487b721c2505426f88fd11f64b5414d82db0dfe1a047a0803d25aa09ac9548ecb049e11b43d9874b1bba1c0c47a49cd899a00bc35c44e3814225549a844859f5a3d3c044848509c61e6c34644e39fbe2ab40098fdf01123d7c7f182e50ce23f6c2ec85eb0a12102c1fc82f70f6e1ed467e89c918d2139c3968661103639949a1939d1f06148475144858bb217ac2848fad1e9e02247c9866f240e1a3450284e3090a45cc88b803d2c9d12162718089097e47fc2428f7489c7004c044840b07f20bdc3db87b51ece402417284e319fa2734254872d1c221982502c0130bb217ac284808908160fe417b87b70f6a1a3c3308a051ece402417284e31399281612c8697155a3e2c2718a04a40f1e6c7a751ff8cde00f417294989f27403480c84bf0f36004c80c80890f6e1ed4346902b23fe1a3c34b866104b23e4a8ffc0891eda00f42bb4fad8f3e3d3a785c2e71cad370e7d68dc31e1647fc7834fad98ea319418390269cdf39bc7d6502781123dc4172902698df31a424e8c6ea3ff0c1c1728c60a3f71a1c35651e9829254328f3c12701bd32d665a8c7923ba2fe28f2c04100da07ec05050d18a7e49026dfc433082e08a43f8973528bd32fe1d790d09977155c2bc487d88060fd41b540df85c621f2069c01301a6037a65cc01301b64e8a5b1c0cf03352c7658e8b63197616e465c4b638b7e16d465f4b1d963a2c842d88b1e96c32d845b14db9801e4e6239dc73b2d352d8e6dc8dbf0b6a2d8a8f1d635181d47860b4923ea3bb102492a92fea38b48fc7d88169290d470e19180fca37714fc9815169925610228b2c413075e11628b1c6170f8d3ec620b8fb0a2bf03ecb94830ea297038417a4a018c0a2802635c44118d5451e1eb95ce88cb1fa42324cd184261eb42208cd08f93111c3e44e238cde388a88dc7e928dd445e044917305ca3eb286ec40b21b944463f38630a2071844b6c92fea1d30274b5850e38fa65d521dac41f07694386334803d2531437e218845aa1bb022417b50d9883a0b9c11450d790ce08f2868d76d24b25962866c1ab0206439a865c4170dd5432622387df2bbd431e19090eea18314dc31350bb889a583285cc3d92cd142d621193dca163112c1e0877b2cde55f2857c43d2f0d42b63cb8732a157107c3f184472bd1429e97f84d1021e14dcac14cc7887a331a231d45108c5427e22481c3298d3c963ad8f24a0af187c82b509b88fe449a84cc31d1fb30b240878fd8a12f107c1e69294a12717ec0718234876b0ed4a3d508f889a58aa83ec5fb2bfd351619a844b1a8941762579068a0af11347c648399072089a7f7c4452bd13f5eb4288c9106d28463e8958c940315143134851834e48f22c8c60510a1147e15b828688ef134429c85908027004c50843d5820a439a141c6150b4d006e1ea937e80270a0c7f787e92b1a006c009935f014911d622295088507280414187d108ee12c428f84751fae417223ac477096e147c14184750e4e46ca50dc3db014111de23a851f08ee46ba28fc2830fa212ac26184bd08ee3f5c8de4283850641f482b8a1b0a3d42162299192a0af421482b4a1b9fde006c9f08013294e028c23b84750f3a1e5c2a6857f0b56286a842c4c3095611dc8de507d9fde11dc28f82b920ae12ac26191bca0af11dc23a91b3096e46ba28fd05708ee470c23a851ea0eb1864839c5f50c5d415e23b9057234611d425591a0a0af114c23a90570956464282bc47723250a0e1418477095612f48dd428388ee11d41418fef20ba41cc82b801300363fbc23b8475294e4f843ce87970b5615fc3198a1aa0e7417423b84750572415e82b845323f212c48fd505d88ee11d482e92130992484282ec4b70962486282bc47708ea482c2589208a0970b9414d503d8ba6117a81ac42127b9288625c84cf098a484a50ec4ab096e420a50dca1b144216cc50e5023893a2ea27f7c4751fde12e480bc4ab20c53fbe7f7847708ea13148d74fef88ee41927f3c51923a53f5e23b8fd723761c9c8e14fd7895611d48dc872723613f3e25e84ab210d3f2e19a84252b890e5e3ed83969f930314aa84fb9883e119a7d8c43508b1166633885989f4f1c8c17c4f9b80de4f82780c0591e013dde08f932328a60a52782c05d005e4942780c02f03d6022a4d7c2bb135d25ee272897a806f19bc01b4ef983fe4ea49e28ef58b5632bc772cee522a216348e04ee58b1616248ac4edd8a3643fa46cc67111b13b5676a91c5096e46ea76ac4c9096246f2316c5f10c593b2e01e84889d6f1ad43d34e9fa7fe3bd274dd5a908113a2e0bc93ea9ce73fe428c901c9cdf14647dc46b98d2e04dc35c4e47a7523e4a6e1c38b1e9112166e184849c3301b4b2e4dc3a55234ee47e93b0993f) (ReplayFast.packedGroup 6 0xeb4a7944d3808201b40ae81dd272e0682259c3410f32087c02083f90bb2179c3c984b300da07ec0ae9387014206844e5944d0af112ce1a0834a88c302247d08f5706923ef21a5c0130bce17842d49433080e10041cf824907f2118404487b708161ed438d87210e4e1b3c36a86c905ee0a8c33088f9003e0484875834b1cde3ea21a5c40708020e7c6e1882f1efd087e044821f1eb63dd41a58ec686c733644df8a891221087e9988349069a3b4203ec0891c223d5c72f82e91f69018e0448f79068e3ba202ac0551f5a3cda02ac055099e3d3c0318f2301123eb402a8081057e01f463c821f0d090a7602d979a843f0fe418e8c690e4a437202ac0631e4601f47d68f4f043e0152147c0a1008208d210fcd2f01121e6c3ca8363043e0a741478e831f3e12cc7bc428f86c6022434986bf11fa0a3c96a84d31ea50a3e349840b07f2022417a807106c634bc47e88fb25aa047c48a87251c220a3c2719503264239ec00093ac89c709440448f711eea0c1c36b8737137623da14ec0711d2a0f6c8f4428f81123c1c7b681ff2a0647a473b421f86c6022471082bf1c92390472282510d2e323c39b86bf134e23f447b87250dae38f202acf2300c601f47a78055043e1e6c1b1829d123622340448045096e3d8c7c386bf11fa23ec96a811f2a064ff47348ea7029213f49b5421f8aee246a02acf2300c601f47d68f4f111a02242f084010bce1e6c3ca83630b4a0a3c47e88fb25aa047c99180551c923e7c7bc900527fa4d4ca8193ff1d7a0ddc7418f11028e4b1c10740558bce17842d2821f0bce17842d28089051e23f447d92d5023e01547b18f872a064ff448a8e691d4e3bf40a4803f00d607fc0504055a64602242c493bb195e4d1c02a83db1ea647a4269d5031cb5087e04482bf1c66162465740639e4601f42998fad1e9e02243ca821f2752138c70e8e491c66093c335869308de0a743cd93831c8a23f447d87370b124c8c3dd88f70ede1db424f843b00c61c0c269956089c74ea42678f4f0f2a022478b8f491e5e19ac48e93af20490a7625b8e32843f0ab4037933b053a5914987891b043d0a7600982ad1f3601bc12c840b0bd6101c2f3804529122a8c14e9470890b5b044504363811219ac3338f74851f544c36186931f3d03de267836280fb3c8c7d68f4f0bb2179c242857700fa011407b85052b6e1c5c14784e3055a3e6c3cd857c89c7138c73884c91cd9138e04484e30a2645cc2648f668a273c6c171830719a5138e044901d1ee23e5c33584b3aa061a5ca45428f9f5a121407b85051e9e1c5c10fc8f51e7e3cdca788e5281ef121403e804501ee138c147821f055a3be4052428f808a178420089550142497400980450aee1edc2f587b50bc210042ec87b30286044c2878e11049212544e48d0319964c5432496390e1633943898cff0f161dac817421f9f5a121403e88f509c603dc0228577051e087c25994a90a260c1428d8ccb05ca3ff2289c51b1f0d087ea54821e851f17ac2ec828f0a1e384467e8f3b1e66139c729421f8f663abc74b8eb31d4e19ac1728069043e340c8ee8c0a89c703dc7d6807d11ea178420087b300de01b4035824d196a024c74784b3025e392a259d0091f1619ac29040f79f5a121403e88f50aee1784200851300de01c4036806b0ce2093427184b3060a1b1407b82e50a363ff2362ca91020a300a259c4b31d5d138e038806f0ce201ac2f0806d0aee179c04984e30b4e318463783051d4d144e7d6851289673aac2598ea68ce33e3c7c384b31f15144ea548ed489c72e8407b428f8bc210040a184e280fb12142bb8fad1e9e022403e85130e960a3c8b98f671c3a1334634872d111e0afa147c0890ce20a3c63482bf0d8a23f496a88e3005e38dc52d8e3293571a54a0a4671a012406471c8ff9026e19c425a8f048e97144c2bb87b70d06141437f87170e9639cc804474b80261d2c3da87b3051e2724681963f0d1e505466588fd0e164b54a818e7a8e9702244d545138112144c28287170e9626ae8b98f630a323dc23a5c2e31ce239b47058dff1cd1144e04480f7117a04dc2898f6d2032389c7fe4513802622f409b8e11009602241728f671ec613343328ecf0d2a01740b588fb1206146401683a3204e146c763808d1d2602c444782bf1ea626c47bb925f1ddd01f62428fad1e9e02243a5807d117a144c7b382e5203122f60448e1d05ca38f2289cf4f1f5a12143a5807d01ee022426685131eda19ac01786b91c8d144e07b84cd0112199417293a91ea61484396951b1d2503de88b900c80fb022403e80f722e638dc335802f11c64b5447e86bf0d26281207bc74b01ee546c39640f780fa15dc3a580f72752383c04482bf117a388207bc4cd026e2a5c396951b02a501f6289874b01121edc3d98f672012406471c8671026e00bc9908853121621fc193807d09be4f344d5901c80fb004c025857707f2125424986510c9201f47578077016238fc07b407d860a3e3c03e89cc8a271d2c2bb85eb0bb2143c70885132012406471c8e7109ce04dc54c8f0d0e59144e3a58e110aee144c5568e3b1c152ab62668137155938ee708813509922ab2708c0891c223c2c7b64e1185ca0b8c73b4aad8e5a3c3454b4513893602248b98e371cda540c427811f0a263e2c03e86b7139b59141e292bc8a27016c289474b8aee)))) (q (q (ReplayFast.packedGroup 6 0x14f424e852e93773ffc41b49af8a8a1baa4d6c3212acd269e18e9328934b1f7444649a38c3219b408a824690874c1c42190d088ef084c23b49a18226004a4c4c55f039e16a23c3c7870f060d8a4bec0c305de58724aac4170186519cbbd49518fa645924a4c3d3040d248e30b87e5088e1f2a41cc41710723ec248ec70b1dc5246e8b4889e922b495c91e49118c361f1a47cc619273e004c12448f58bea556a45ec09d0419223ebc292fe911b17d4afa48618f02072c2d5420f841e090c2b984d90235033617380cc905f02c402380128fb349743ddc3f104651ec63bd8e168f5f01849d6479b8db61bfa02bc05712f91db69fe933f102904b68e390ff025a41b23a9c77b25d91d2e3f3949c8e6f06f40e380d28daf05149b540138026497a363c01312911b1600989a484bb004c12e46b580265bd2356c0131fc11a4e009972a8d1f004c7f84685802640a2340c0130ea519c600993148cdb004ca0e466380265b22330c0132619166e00989508aef004c71f45678026268a292c0131c35148e00993748a43004c3d7451f8026248a27ac0132b9513860098f0888c7004cb1c418f8026063a230c0132c7d102e00992b4880f004cae143998026380a1c4c01326f10dae009934c86c7004c33040278026009a1adc4c12b610bf6335940a8583107c231429ba592194c26e4291a592128c32985a10b3613d424a9739001a13742b9426b8c361de43e34267828e503a10fc13729f903de021851e80fb01f480b906480fb131425c91ae80c70114249405581ee4ea4009829104ce03dc12c807d0d76015404487b70bd61ed42f085d90bce018ca158695043e1ad43308663270623ec99193ff26ca3bba10fc0130bce17ac04485e10bb250ac10f87b70f6a1ecc2d28dd90f4e1a1c9a187b11ee1087e04485830b12162c7bc83991ddd018e009805500fa03dc148826704b202243db87b507f217843d984070bce19ac10f868724d619841b5868f0d6a1b0c2d288fd25aa018c6458d771ae209ac14c80391abe1dac77440638026015407b82670f6a1edc12c8291043e1a1c330926b0bce178435a85a500c611847e383471db1018e0318fd2843f004c03e805501ee0a4412c86bb0f6e1ed410f86831d6e198210fc05500fa19ac07b82670d76087c7e68ffd20561a549c1834911fa23ec96a93230f4e09ac9ff80011e0e127c2c18398843f022420383f900aa0db403e866b01ee0a44133829b06c6087c34a9383009e23f447d890325aa4c8c1d1826927fe3c9c009825906923b5c73f8f0f1c8a01e40ae81fb004e2d8c050429b8112101c1fc805506da01f413386bb0f4e1d8414d90dd19b10a6e3d982671aee3d3c17287e70fd235cc6b38605086a0d6cae4429184ce01f402a8f4f05fa23d479582911f8e1a5433586c727060bfc71588fd11f63b441a593231d3d0a463358389052213843639003081600f433587b525524b54765829b04d6158c1a0875f0d020b047fe44e18bc2179c7198e450f1a169472484618b12375a148c2911e5d102e47e90250f1a4012148d49f071219ac3da86951da64e0c1a088fd11f64aa49918ecb27fe158c2058ee70f1a1d7c340829088173bac1a5c15d03f6010429142fda75203da148cee11d9a3ba434991fe84cf03dc03e82fd1e9e015403e80f705221d240448667099e12dc26493a91ec611847198ff313163ff438f90010d224c4447e92d504ce0b061728fa88523096414888611fa2130c35686871f850a4626782c104b212dc26484c308160d2c14884e10d5a1f6448d44e18d0e1a047f14291a0260a447f5440b898612dc12c840b0d5a14943438d2f2059102e00987b70f6a246c80190010d0e4d0a1a5c4b701121a449d4891b20063d8c9358ed926224b6498d42fda752246a160c2591c8a12dc2618e3323f638ba07bc07d0d7601547a7808908160fe420384e10582148407b85670aee0d2c2678e1d1c8a130c717868724d61c94492836b1c2638f470582fd068e0ba46314577899e38aa2b3c4cf1c410d2e044840707f21d241b686bb058210042678e1d069212dc1a58e33094e0e6c70a837f190d138603e86bb00aa3d3c04483f90802101c15e85210ace0ec41b589ad1e2e3c6c7938ec3094e0d1c1ce84e11e91159e20084070736022435d82bd08160fe44d68a791dd63c8c78d8f271d2a1c941bf82f51c223192290c055011201f435d82bd1965144e454850987525882230c4b706c7400c1a48fc6869739247158401080e38841ce84e080fb3cdc03e87b51e9e01541a5879901121edc20583f90bb2179c25985090cfa19e42bc82f706c63ef42308e251f4a159c2628d6e86c7022428983630a423d7c2628cb286c70d8c65945218a420b947f1902b098a0e22290cc6918c60d242628fea8a2702247158e1d117a262472245098f6a1edc25987930696022420583f90802101c2848259073a1c843f482f70a2626844d74513905e3e82284c0130f6a1edc33644b380260aeca8c43639f861314715434b81120fe4203834a80fb3cdc02a8f4f01120fe4203807d06971e641b6407d9e9e015479b834b00da1e641fc85d90bce01f433e8045289a125c2be81fb0142272c9c3407d80260fe43da84b301121edc20585eb0bb21c8439386cf0daa1b2417b850906c60ec4330807d08be007cb9d434b9e9e01543c9834a89c7) (q (ReplayFast.packedGroup 6 0xa48e08295025609a2170c035236e19dc017805b0d2e131c8ff92930d7247448e982b98e32471a01ac05b0052470401a91cd05724eb49fe91d32a3643fa15cc02f10ba4b54a8188d90527431428291d0806b00bc02d8035057243fc18280571016202496a811f11b20a4c8e886370a0a52ec86242b980520a76a6691c0852b533487f4035899600d48e34269860a09a446c91d1052a473438a872323a6471c2608ee8852b1a5c26382fd0bc509a602d884f10ae047c1d193ad27fa015c8e991cd098201a638e91c6806b00a48e094cd21fe4fa4a738f7b218a0b8c42d86a2805300a401a84b920d900d60148035095646da01ac029006a12c48e3403585c201a4134402985c201a414e906d006a471c01491b704d3262ca7391d1218a09a4485884e80530b8414e906d006a471c014849b0b1e0a548d582b903fe029a14ec29d157a471a14ec02f05c2146409b91d3053a202c96a8478957b00bc1708abd109e398e46c8d2f8e46474255ec0691217047c9d686a38e3a474a170c069239a19ac55e86a320da00bc35c8e7105c2471a351d1cd157a1a8c01a91c71cc6242a55ec4b72399242e8e684b705c3431433586a300d23d0c7a3890b20da00bc55e811f125a43fc0a280b1023601cc8ac8f7705c2022a55ec66b2771242e335945d1173047c9b693fd21fd00d6351851b21fe00d48e68e63117100d628d90ff006a22e69b690c490a749ac8ea40358a32474c4bd82e3236e513426f803510a6242c38a833123a100d601a847991b21c548e840298d4605240a390c521fe0b8c01a8e9d005211e442e84df236e4b54a2688e32399207e28c8527238e051c87f42959dfa1a8c034834b10ba22e414a881f268d164e9f4858f00da028c05082b903f63bf48d5458fa382163c15c8ef48b1f456433b828b1e863d1c8d583a111ce0dfc42e8b13157a4aa496a858f0b263a4482594bb0a7234ba77ed49f225d3be6038825f05164fa48e680a3014219ac94982bd03fe01948ac4ef1a1fe01d4777c5191dd74b448e04ee9853a4cfc3c246918d22096409b84cd29d61b0402c890322b20e8c417808d03e644ba3d7c2a905e646748c5939d0f5e43fa773d323268d3b869ff91589db307cc0f6912f105e456276ac775067a0e7a769c6cf2c853b462a493768f77091c12285d30f753a2e01884c527e10e0e007800b03b906e60ac838303ce06e2234c46905663a2a766c7d316c93b2e17c8ec7a92a1432761c71127153af63ed93bd078e1dec38787110d021e9275bc417113e228492b87f1247a07a41134e3f8a7e38fa65fc413197d3ace20f8fee9d5f1f7c8584eab80b64fd2753c69126213a8e3038ef09d3f17c4ae64d5f878e357a70cc0411c31262630e8988997717c465d4d45877635123d8c2ad1f3519fe3ee87b081ef19fc07b4e978dea3d524f3c31d13cd1bbe21b86ee868710741a1466181ce1982749d19b1fd920461f088109d073e0497e489b8c16226a64cc28b193139fe0c6931c9cf75ce4bb148a38826228a73bc6792d7939ce21f8fa299ef10fc67b4e71806a54b2737c3d32db539b621c92f886570f1c1954e69879e530a2cdc7db0b35399630d87870f95397e19e87469343111c3ef960c920b24144d094609cb74b1cb054e258b8632ca4f6cfff11d127563f6946e93231fb4b3e496b81ca53e24a7c94f12d6275400c8023089638944f681d7022e43344c84e578852452a71acf59061257da4c6c0351c6a4c82187d15f061e43f418390ec92d326344b44e5388665aec7944e4d8e922a62724c3a9065a0d4a723c4170866181c865845b0252402a722c417203d390629f956690cf0c844334e3f863e041c92149d3886a274a71ec41b1379274e3e9975e931b26340d589d29b8711ecaa648679ae2040c4334c65878e59325d0c7db163118ae3f3862a937f46348ec47218fce1eaa32cce110cb10b9e63282e72185196632c83d11995196632c89bf174227444f48721078a27c46e1832d2c42227c4f1831d05923c74b5a472184ae463c8b682e52d1246b439091a685cf0b9c85982e5216d38ee30393089c730c7422a4e258436389271bc4172ada552a719c8371d3126fe2098415137d38be30287c09c571f4c5174e258f6611349484e21914e387646790d09c370f5c6654e178e16043caf64d718c0e4c7a4d8c92f081119663f486588d8f05bc4ba465f8a96055232cd35f136901f603e95b312bd01f670981230022006405087e70cba1964328865f0c6615246b886c700fa26c412c82570daa0afa70ac52721e5384e4da8e1187b6332a45ec3db11790aee1ed809d0575380e2f895d69bff1dacad64dc3885e10c44e94d738fba42ea6b8c65900324b226b3c0a1057d12d66b384b52286130489e44b5895e12d489f4d67a0a2413c25490529abf072c9eb4d2f89a25382665c6d52d1127de3fb89f6996b106cb464c8f8c365aaa63cc3212d1d236e083810513190d1e1a3931b03ea236a637d2c90b5531a600c801f02353196173917705c64662173c2e905ce45aa5d0c97513d20ebc4fe4b63865a5a9a556c3a92dc12a661d495ea9517031c0628bac944300845454a1d94423f3c50e907e9523005400580f09513393411d4a799e4a4b5c1be49a3802a002c4d143b9866a0ee41b74a5b88620c74b7d4a0588660c8480d931e939b3f5c4de49c98c12) (ReplayFast.packedGroup 6 0x4a4c47d89011206474c08f92cb07464ff475590ff218a546c4178ed91dca171a02cd1ab01e6462c05a82ad20da00bc8ce80cb007204448ac805903da54942cc829282230964027815d1d0207f403c839303ba009c30e81110ae24ea42d24111809e4bd47609312819702d404682ad019641b205ac0b520da03cc8c58cb3019712ec06640b580721ec4046c0f3231502163458178807300e48ce4069a752462a01cc0b5238201a48e684b7010a160c046803922f61a2c028912f29da4b5c065856308d246ac0fa81110b8e0aa446b8ee72315021605a91c100d2473425b8695011a00e48bd868b00a2021487f912f1e8a3d24a7692d70ac617dc065857d08d246ac0fa89c722b204445b6806b013a083c0e1811c82234b9414340cb807245eca768563016a470403491cd096e021487f808d00d61a2c028856f23aa199c3d382b3294e0a1c05291590682078c2c040b5811a00e48bd868b010a43fc03491cd225e3d147a4951b0b5a474c96b80b5238e1324a1a85630b06155c23491ab03ea4b3497440b58d1616b496b806b00a2099c0a384f105660284a1a82070b42155c2b993ea811b00e48bd808521fe01a48e6912f20da00b404680cb2382133c8c5906d239a04441ba80b50d5e474a088d06d2316016c08891cc819741b4046918b00b601a48e6912f005a12ec0658111a38e04dca7d40cb80d24734897802d007245ecb3891d102d604c406540b58d2e016c028830725262fd433290c523a2141c17986d6811b01a48e6912f005a00e48bd808d23a202d48e0816b026e04c48e380cbaa2e431205ac085138243fa046c03922f6021487f8069239a44bc04691d32a2a0a9c8d581f10e32471c266821e811b01a48e6803922f602341d189032ce2543c8e3408d80d2473401c917b225e0234b3891c6811b133409b8519019602348e0915903e253bc8d54039810a43fc03491cd225e00e4014866b231602d4836812f23a21a0c08888fd25aa540c47190c505b6012c28386d70f36471c34891d2822341b48e68157022247020abc0291382462a097d06d0052462c8e6803911b24b5447e811113824702088c4bb135502d6014918b239a02d496a88fd138204448e040b5aa06238c46c90c505b64744283939c810b02148bd8029231644bc01c80b523a2236496a88fd00d2473406681118cd61a5435f40b5810a45ec014918b00d247348978039016a0c248e986b10cd61a0c28290c5024e02b4a8182e3131a215c26f83a3092a002c02282a1257a41b416280cb0726456205ac0292316479c86280b5019b4ea48e040b58d2a19ac28291d129162362042c069239a44bc34580b5006600b4862906d010a462c18293fd023e23ec08891c10a3624948e340b5816a41b40668085855201bcb2280850541033605a906d0d1601a48e6918b060a4ff442e811f103223ec08891c10a36471c4c592d7124a474426f90c5024e02b4066411180d247348c586970d1601447a28f490b5a129403886af25ae474c088812f0d7e3a9c33391d105224752097d1ab231644bc8ac83a103ce0dfc1038b36822301c415994a7050a0a1caed855b06d60d74ac440b580d2473489781f3016902168e086b1010902d63b6918b02564b5c9d491c102d6146c8e884fb238d01a6897806921fe467405a91c127d241b4016812b29ae462c014917b00a24b44a76807b0ac645640f281591dbe032c8d5880b056a20aca0383e4816b01a487f80b5015e471a05ac0691db902be38e80858a4e474a034d12f00d201cc035807700ea456483691c1231600b41ca4069a5a247048ce808522f604448368f4529ba462c89781f3005a016c7a18f491e8e0e5445b84b922b2160c2c385850116202408f878523a601a402d808b1012047c9a983771d0e4f8c12182410e2a0c04237825100a203ec2998515016a0ad410681dd28ae055c0aa87f5017602bc44c40b5a9460f94212812f02364b1c05a412f884a055408982f10d59044602882b7014a03dca0794ed07a64fa48e0881f23a61c6c3ad87a4810b44bc079918b233a04448e394e7299a43148e0808520da0ac40228266810b0b8c01c813103e60174776808523aa202c96a82650f3a46aa088d12f01e6462c088919d025e41b41589488825f020409b84cb03e62a0c52182af041904468ce811120da0ac49f495151fce4702088c1230a6600e404084cb03e6055404685051016474496a88d881e700a48ce403583f644ba014c029238200d483693e9239a04bc87f951b23a60c1c07981230286037c86240f381e646dc01a906d0052470409790ff2a36474c08891c727d2473402284c91df104be01a906d0052470407991b727d2473408891c7060a4ff48f3812f10be431443f8505064e0b948e84111806a41b401491c127d2473434b866b0222195c87f4111806a41b401491c101e646dc9f4804500e2097c1458267028e286c15e40f3806a41b408890ff05c2471c0a380f285c3044487f802923820b84a8d91d285c3044487f803520da1a74170897b218a00fc0a194830b264732170c029238200d48368071097e0b82079c11121fe00f401a906d00524704a669419239a474c079965111c503ce16d82e505c64744862850101e5044601491c1006a41b403880612832474c968811123990b8696891cc84d350648e9403585c2473401a91b7005e))) (q (ReplayFast.packedGroup 6 0x600991cd005246dc2618000805740f412440018056467448183a311f6047c01791c1005246dc000906d0062004c8e6805721fe546c1ba91d30d6e327c8c5402f805246dc000906d0062004c35e91cc805700a48db8013239a19a49c186c32382004c8e6869700d1000600991cd0056470434a8001231600a48db802f05520ab48bd91ab293e2e7489788fd11f60d2c9918ee0805f004c8e6802b23821a5401491b71dea0ec417f912e805701a4000c02b23a2004c8e68029236e19a48ce800123821b4c8e982b90026473434b8029236e19a476788fb1ff622e4862400181e645ec8ce80430026473434b8029236e00d487f8001005e099c8628ffb238d00d601491b7002647343348061252609a2000c07101e645ec01591d1233a010c00991cd0d2e00a48db86692a36474c94993f70002019447e88fb25324564954811f09be1ebc8628ffb238e051c7508035014100be00991cd005246dcaed8e950286471c8ce8ec521fd00ae01491b70026473434b86690d8223f49548037218a23ec45c919c8027004c0158cb28027004c8368029236e12ac9f491c08057004c836802b00ce462a009c013235600a48db802b231600bc89781f300b63a2c01c402f802646ac015918b29b60212009c02b231600a48db8031005e004c43183a31db500be01484c5236d004e015918b005246dc0188013005e22d2009c013238200eca6991588077004c8e0802b231600a48db8031299a467476f90fe802700ac8c58029236e00c400988bf005f204c76d40138056462c9a983791d0e239c017917b268e004c8e8871523a61e148ce401380b600a48db803104a219bc2cf84870026202c76d40138c12456412b8029236e11b47a18f4709023a84897803b009a1fcc055810b002643fa01dc55502b62b5a017c08d005700a48db802b056241b4262802f225e00a48db802b055645ec33b82b120da00c415791ab233a096401d91c100ba39c4862807310164b5446c805923a2471c38a8fe680e700a48db803100ae3c0405a4059805246dc01582ab22f64674158906d0062398a01dc029236e00ac158906d00620abc8d5919d055645ec01d880b101a4aa496a887f11b2532c8e891d50f321c548ec91d308a6022c015919d055645ec158906d238e04a40578309065100ee01491b700560ac48368031233a015c14a402f805246dc01582b120da00c415791ab233a0aac8bd81f108fa215c1d1881521fe0a74257808e8057467401d917b005e032c8368029236e00ac897812b21fe53348e084af00ba17b42ed8039235500ee01780cb20da467409589a921fd00be06680cb20da00a48db802b225e00ec8ce805921fe00bc45a8813102900be0178d2f019641b4015912f005246dc337951080b30334065906d005246dc015912f00761aac7e294cd06ee4704257805d010e202c40792a9112219cc8ea80cd019641b402c91ab0f320ecc8ec402fa38e00bc8e380cb025241b40148073236d04a68e3906d026e4672066c0cb20da00ac89781f103ca46ac9799158819700ac89794a522f6032c86280cd21fe04b48ce90ff218a471c0948029236e1394056867705c62632096c029236e00ec39191d109d20ba48ce8f91025a20748e0890f28324f9c8e9412d805246dc25588b0819b032c8628029236e01bca8a919d23a63bbc8e394cd0e4647048e884ab1c45032e037803f2676032c0a1943e819743fc03791c701963bac8ac805f005246dca52917b0cee1aac1518377005644bc24d84a91dca22b2065c03f005246dca52917b0d560a8c037802b225e4bcc8d59535238212a4a4f40af805246dc1ad91d10e2a3bc48e9402b815e41b401491b70056160c95791c1095e32ca057c02b0b0650cc1d88ee4811700a48db8723233a412c8e84059805246dc3ce8e8523a900e63ce91d4805700a48db802b20da00e402c91c7025a01ce26081531505016601c90ff015e033201cc02b20da00a48db80752a2a53748ce91d322f600bc8e394cd0e4647048e884af00ba1a6c8259325093d00bea8a91d30a320332015c3b1005246dc066849b095616ac6574029805641b402c91cd0052462c355806f2ca900a68ce802f007201648e6802b20da01cc1d88ee50b564564014917b29b632648d5407380b24734015906d00cf0adc042402f805641b49f48059239900ae02c91cd00ce456401594d3238100ae01c8059239a00bc8bd94db23563d14027806722b23b248c5815d03ee095c7a484b9011643fc039882f0026431405b802b1d5222dc4048583023e4d4c1bb81e1048615d4a76408b805e45ec02c91cd0072019c8ac8ec9231612e4a6d91ab03ee4674496812b2a56218a033c03900b24734017917b29b646ac0fb8081034e082c03391c10b563b942b6918b05562c7a033c03900b24734017917b29b602040d3820b235607dc33e804f25a2535ca25926b092e005c8c591d50ac6019c1a08e61248e066a017c059239a00bc8e094d7011900be02c91cd0972017401780cb22b207b4045880b10124b5499193ff0d36474c23c919c819703cc8c5803900b2473497991ab0196214a088c04f2895032e33a802f1dae0d24a8540b5a2b220bc87f408581e645ea02cc059074e1aec01c926b0f4d016601c926b23aa199c8d5805922f6095ca7680850ac60acc153919d20da462c267805b2a26) (q (ReplayFast.packedGroup 6 0x15249b1435d8592554a1a5c46906960d745018e0313f111a61ae8a1f1462185caaf435d86ba565c1ad435d86b60ca41ae846914150d763f595590c322674319853306ba110424f451b8be214663f38e50876710f41d94507abee13e628e8f5886530ca41adc34b13fd0ca623684f909be0ca450787eb237257849228493239e0114267906e865318543e8907306520d6c3e8835d8c6615344b0435b93421f4427c846d08e2048c1ad8e751cba03ecaf0835d018a13b44638827108204ec112850712ed0d764bf89810b8225921adca310f5a183c1ad835d12f10d6e236847308e20844062835a89f3185427c87d10c5e17cc50b451589ae01a2283c507010625040b889588a0f25fc0b88a0a89f31fac30a846d237218bcaf0863309f2124497a8a130d0e44c42b591d686bb11041ae45058fd6565227dc113015e41f227ac615274d13c60658027091e15ea1a5d5b309e21f9c1a585490c650e4e2c68e2c86970d2c5038957142a0e4c2f885b314250e4e1a58a070fce39441c9899689e30d2c30a862b142d139602a85ee872710cc29e835c86c712842518649001612521a5c363069635cc1c9834a89c3125465d44a980f64b221b1c34b06c60e4e25495af072512a64d2834a88d311a42e085bb143111a64b885b312e5118e3f084a12af6118a1c9c487072612a4234854306ba25e2254c487128a252c29a83b286c70d8c1a587e120ea56bc254839309c216cc4ac44e188d216cc4c0439392a60e4c4bf44a992b62834234898286c7380c1a5c34b09521f9c31985330a9a0d8c4b144a9886a4ddc299854d12c2127e1ae899c86c7267c219835c869718641a585f12bf90d2e1a5849f0fce56cc1b1895287131eb423984710711127e1a587e72b6641d44b08469130d125e9c985a70efa0dd21b1d0750c6625fc2998362869728c41a58999141610d4ad9849e86970d2c2fa87e72ab628942d98a0e869756cc254834b092e26521a5c417042210d43d6847308e2184c44b834b106e069cb1a923f2a7652e44a68169129224fa254c7ad08e611c44bc89410426184c4148845260d127e4ac854306bb04141ae449788d22512243c4310866263a23cc31d08620f52234c54306c5118e388916288c31f7407c440b8f5a11cc238860b112a387a203c1c514190f5620b83af280a3ab21d9c10f06b90ec60d788a2874717d421487cd0486117a1cbc6e30e510e4e29c836283ab0cd40ea43898812183c44a437f8fda59ea02bc5f300ad0de630c85f50c610d8e23684711f9252e21aec46f08e21844962823c86b7537c276434b842611cc23885d1109a08ea1a4c32129c90ca62998632864f1874ace427184e21b441624301820e10c429f8603260643441f195dd11d10bfe5108a8118ee0a7465542fd853a2ce2179c02115d10bc621a87ad059210544fb42e9a4ae24ac71a42e794020b9646a8e3c85c309b48f742bb9fd21d6c08589da857311c42398828856b55b411142b389a208f442288491186209440084ed027612bc29542b183ca51a405c42af82f60792155c619054f05ac12442a3838658bc1018113022a032a14ec43f0a7e247214ac32126050a4e20a89d284cb4bac1324291804e066c0d080d52dd50a16214823284d31f7c3e442678fba458a132cf691222076a12dc25b04ca2bdc0bb8b6a84cb05bc0b98bd884b72eec5a481711add050e0a1951c806f0adc2ca4011802200da12cc0111cc9095e0088ebc84a300444824243802220ba10fc0111345083e008873683fb00443c341f1802223e20f2c0111971034e00880d283bb004435a41d780221a3a0c7c0110d0905e6008868082d70044338415d802219b20adc0110cc5055e0088660825f00442cd412d802215da094c0110acd045e00885248217004427a40f380221382066c01108c5032e008818e816b004423040af8022102a03ec011080d01ce008838880d300441b140278022009a033c22d045e0fc42e9824880771c2c7ec401f8a9a054a00cc41313a5004612d80af04ae004472b8069003e26d470d82bb0032019c9db40198c4600ec32c89fc802326d412c80110032095c70886d51acd01a603e8a2880471c8c17b401f9c2626d405780b50046007c36a825b04ae395c32e865104b2006415f91e90a961bfc4e8825705cd007e70989b5015e02d4034825b04ae008c72b865d0ca2006400f87db0e6604840a880e30dfd01a636a89b48047386c0118947022e278c8778069021e250a034c1031335008e70d87b304320064011842900d2266c03981d7022e253c065895f0642236c4b490e68197045c00c802303ae4534877810f12d102d64da8e1b199601f41ed83d1078a00ec4fe8a2f13e2266c4f489750826138a057c985136a384c008802319960f440cd89e90d8e095c4da82590daa0afc891911f224244b433586970d7e23f447d92d5023e540c74e90a921ca050c63440ab8c320fdc393862c811f109c4e5408da612496491d408b8826394a043c6150c55021691d81ab204101ce3d9844b252101a610c8429252100ee01d8a2880cf0064011839680cb14fc8e44061836e439a02ec1ad07a9016641e88251c81015e30c8549222100ee71589fc806f1a0401b40399bd226f45f740378bf2102c92d40358fa62baa018c7310db61cca017c7e72ab500a616180430579004e0ac805f0fdd) (ReplayFast.packedGroup 6 0xe8c68980c701fa5a7c45243e39bc61cdc1f18df718ae47746ab43e398ae1bfc57384470fca1a145f583e30dfe1f9462b8b7915ce355c081831f1a2633042109675023a367c0ed96ee87c7355c062957102062084411941b0fe20f8c4de473796f21bfc4ea873717d51f260b380268f77041429c82b2834b020c93a4013834a004a3d8c1a50fe900260d280088c8f069432347af834a23da3cdc1a50ff51e66169816a8f0f10cc2188c208f0b10a4023476d8842560239bc6190fd63accaac819f226205bc0b88d7c8e373d64a9e813a856f0adc399470d884e011a37fc6d71be51b6e21b8b6281db03b4a7c430186420c043808cda8daf1aec5bc46d393ba0c5a363c32108620b247818e068d870c8c14946c18fa60a7235fc6d525c91af6b5f88cd08111aee2e18dd682830504184813a8d73526c8b246b7875a3e5235ac3230d5b14fc14946a382060c8497b41359b7e391c09381352e3d1a7662b8dc11aae37dc3e991dc8d370c7c01d4695ad3a5872348cbeb1aae38fc689468f87ae3302023c5f52a86117c02382ab88920aac058939e8d171c2c29b95788d0b108cab546818eee458a339c6d505c21ea2338c4250d9e1d6413d86f905f255bcbb08733008e13f49ad466d816a1cca334c31d0075198e30285370c8b134497f810f0e16560a321d6c5261118ee2fa85188c4b10d420a8409063a492a2edc7e328dd174629b85a18e16438a298c10f22011476219831d2e8e4bfa283ce9909f32354860449f821e04748804487a4ae11ce49584f888e30794b71446f8bee034c24793c088171acc33444078aba01a213fc27f277d0ece13695d087131fa4b3e434b813a053a0d2c34b144a127c0d2434b8cc61472194c1a7191d06960d28a3085731a1c24841a58652078c15c81a4865325dc28e85c3141d069628e8389034a25b42e189f4834b14740d2832908e611c4b1b834b1082228420b843508b248fc0fa897687130e241d9851d0c0a0694194847308e258dc4758627108a24bc283899287671474194847308e258dc42283b3034e48f44ce43b388e611c428e83292c6e069421a834b108248fc0b488a1082e521c22c4389865214742398471034a0d2c420963711420e240e191c5034a0ca410883b28713147430281a5065211cc238963711d6189c29d89ef0a3a18140d2832908e611c4b1b88eb0c4e14ec108838913ae0ca428e81a50422102c21d847308e20d2c42096371142105c22c923f074e05a4203820687670e244eb42b9ab3225da0d2c1a514620ae43e895990696210419489771d5a55944f5434b86521474108847308e21eb430285d08573121c4ff41a58a3a180c0d284870bb5069624387b90a620ae43eb8939122628944ce851d0c8a3ca40d2862510920ecc400870d0b410ae63dc87d106520844237847121762c6407c812f0eee1c0436786690c760ae4465834a8c77190c31d846f0fae24f447f86bf1fed19a695884a700ee22ba0d2c51d0c0211cc23781a48a631f4429846678f461b3c72f80688c5b05e43d186cf063201a2298c9f308de11c4199863f271617fc380899d13ca4bfc0878530890f14743e984870a3a18b450f85b11449199609487ca8c5b14743e98a310fa214743e9862d144a25dc12b89f30cc227ac333866507b626da333c51d0fa22c644ce89e50c4a0eca332c7611da62ab4097899c8cc30f4c792837d0eb61a2c3d287ab025229e436a870f1d2e22ea316c4870a3a16e45124487890e28c22f6c77d0ee601a22f1c3c126dd11b620b81b70c1a2a221a4c43106910ca6194846d1455171e222861d0bda11d22b5d6d301ae03a40ae856a8b2f10a407082348a634994298422b8456065431b8243025a01dc19341a5836e3ca40d2859688db261c2368a1f0b7a283a074c0d701d2009a236c46d1462171c4bb8e6b13fe121c33245c78b72171a24fc4870bc511b62fc8661133a11b495189ff0fa647744f2446d8176267422082130c0a1eb4236847308e2127c4b080e30c5a285a330c6610ccb2894331c5b7141d198650785c312ee197611883f12c55046e457832700ee02dc08d4251889a09422c3c2312c160fcc1f880db019e161a292d07d01c617ecb69817b0a4919660c494ab2be607940e480910409019e033962d030e05ec2bb46578a76189a328c70b23b518de30e85570bf20864123925d0fb2033420093fa89f313e43e046318852566a033c1c52c5658b403383fb07e2045422f970f03c918b644b88c111c117ce3f492aa8bdb090c12445c78b8e178e51285db934227fa2e3ca25090f1de41948a2b08de11c43ed826b163227942438701133a180c087853124ca08f22d6c7791741168623784710c0614a22cfc1c5031225222cdc55f039e0604a2145998e2209aa2cac6030a55164e29c84ec8b1f06f40e381e48b0f4d542bb815d048916062bb87ba8a4b08cc1f88577048a1f640e0852502b915de08a85768afb58bc2b385778226009a24fc53f093d15b60c582312da615b22b8d49311d115be1918433293603f22b6d60b07e6035c9aa815d004e0fc42b5d4a104890ac62b384490bf2091492e81cd0bbe079415885548acf0454b13439190220e422aac0af10f514962ef82b089f7045427d451d865228aa1adc7d308b10d2ea00853086530ca4512835b069614742da959712dd14762d9834a88d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a04541870b0a76438a362c4d70a210dbe3c6879506dd0d5ea1086c4811302241ab489187fa4b0a446c43510ff10fcbc042f585ea100c4e1887c90cf219c5ac83a9169d214ebbe8b8122ca214c691427d84fa0be2437c55d0b51219e1d683af1ac9218e96887a090bf58ec74b485d8aae05e42f6848d2f21213e1b5942c908f175c05c481f853a34fa1cdc33b07351d1e2ae87468a13104c28448138392204a3ebc29d183d098e06a826288bb10a42ea855f050a117c07381a082af055c3208dc902ae190422e81568ae3181c2b8862688bb11049238f7324ae23a45008db482af1f5c0ab8c5f053a30920abc81f02ae58cc5c08da51aba43441d6832108b9055e40f822b02ae45fc423885c82af207c427815690bb2d342df8d7e90a70c8491d8d6290330a746a94157a48e187440c859b10620a74641826d07a21b540ab484f8456211e9238847109e0a746a5484f882610d42a28a0113a623cc19088a922ca2cfa423c8470b7e0a7459e4847882610d42a28a0113a623cc19088a922ca2d12420c29d1a7120c61fe919b06d520be14e8d34905709b417f481f84562d7a40ec5bf1b75206669085d11af51f5e923880b0fae31046268545184a0c8462f89d3082630ba3ebc7b10fea1f5c3b08cc50b22387449a48158aae17dc5534813837e009a408c53715c1203e0df817b040d202e8bf880a901b0dac20747f9954a10f408787f890170624a5595f301aa009c0e48948901310fc345422b885217e4142822b08bd201606a80b90bae0a120abc157251900d601a8ace8ff70ea453f47f9954a2b443458ac88feb1e6cb1681c50b5626249c980770baa009c05882848fcb01dc01347d7a11e37249238db50d7a34fa3d8c79b2c5a071430e83db10de082ca3c817b004e02c414285d50b4e553c2d44755883653523a0c607100a35c2356c01700160682134c1290e2209a234ecd7102061d520afc01d02be53d21c2c3af02de0e12197c7011fb1085610a832f05e11a4608389cc84c7039c013426184c2098c323464f834e228a004c831001102163a0816508f500b60429599005a2b9c3f28dc08a2723cc1cbc4130a250b3e2a487d684471b541ed968a80b30f6c36a87a90ce61eac9e4968723dd00ae0dd817b005500b604280592b2e00b46e082cf18ae088c6fb8d130076355a18ad65b0f55088e5738dc1059e315c0168d131aae040c1118beb270a375a167c05915ce0b3c3278d56859f01640168d1315ce1f84a3093df01f6378c29c9243111a2faa111c9a500b30214acc8df3005a344c5738dc100b21ab46fb405b885e4c0a02cc02d15ce1a440168d131aae0b242188ae7010a1fd462b856f1d46040c6b887d11bc6211442492570bf621ac43a889f062e381c38093bd1b3e0ea46c18cc10312109c36a82350176219cb048533072d00b6042959900b202145738dc1062a355c6fb84351446078c3278c5702063ebc422884924ae1fc44128875113e1a745f58417297211546f185490df618aca2d80bb0ffa26b4ada8e730272088c29e82cf00b648e40b6802d0f611a763e69247017655c46f1464f9bee18643f3862b20ea378c5f594b90c9e20da18ac059134a2fac18a869d27be378a34ecc571b82105c6ab843129aa2b9a18ac0591b8226943f080852afe2c649db8d9f0ec2069c45187fb1b050a3620d822880b301646f9808515ce355c1468df714220a72146d03500b337cc5738dc1010a355c218805918ae1a746b8884524ae1fc444f828d1bc61bec18a8beb082e5d4422a80bb0ff2360cb1a83a91bd6095c6cf47f9a696330218acae7010a37cc6e08d5700b2315c34e828d248e378a146cd7124ae23a444f88450fe2181c21885452972189c4338beb0fa202ec1468d83082611541d48d9f19821b543a9428d9ec25dc202ccd571be62b9c02c86c11bed016604280591bc6491c5f584171be6355c2188ae703c6336c3ed863f0e022c646cf86030a7e041c3b087fb1b060ea44518455113e2284452887111921fc441283150a5e58d409f828d09721fe23fdc7db0ce204ba02ccd571be62b9c3fd8beb018a0164a5c47fb9aae37cc57386c11bee1fd6042844d0c3e4a2c9db87db0c7e1f2c6c181a71b3e1d8445147f380da07823f7ca9126a113b623f84ec8f3710a4b72456b8462062cb0583f326aa15aa232c3d908c9191e3cd86468da71b54b5893650f51173e2e7952087232484b0e408595ce1bfc04286d307211f5e37d87378fce568a369cd570a920c8418f8dc11a2633043f6868f8df6568a1c8cd5716f22b9c3478c5702060e4437f93df01091a3e04280570dfd0e466fb8faf109220940d28dd6810b2b9c3478dc10fca355c3eb8c5716f22b9c3478dc1010a378c37f8737020610cc3e887ef0896367c1d681ab072208e43b0884924ae458c43a889f0e021b4a3f7c61702061f44370870122050e4621983ad035608e4424884724ae21d4444889f07211f5e573868f1b82378c6ab87d717d652e406296a08faf02143e890750dfd0b061e4826d05811a3e04287d10d1e02a239bcdf707c73ebc42488012d7d021657383e31b821f941f18dc10e6e2de457386ff18ae355c04291dd1bed021608187d70866021239bcae707c6370439b87e58642355a3ebc67f1b3d1cde57386ff1bc60f8c6e08d570e6e1af46fb473786922fac2189461276e) (ReplayFast.packedGroup 6 0x1f14480407b8aae169403d93a680cb188c2a780648237155c9c981c5064e1acca55842528c209643c18f1f00ee4d841b5811b04f61584034485d8c3a086c3ad855727d617dcbc8819900aa15d442f885c920710d42178c3a826b24144818135082e388400c8c24856b3fa420b84250ef21f6cb0689110b320fec1fe842d0e1e01a413d8759258650841b980bb074e05a415a49059206434447587f12ea202eca5c88f31152105c00281d50b5a5df422d83211a9e1bec9a58c829207055c3208b8b02ae16b45f7829d1771240674b81fc91f7180c26885370a5523e6087971e80330c8486f4005800a2b3c0028819003123562ab963c903314ec56c47d790be049202cc53b156900660ab80050032181c31388e924ae48f40d388f3115223ac3f8971f0866016420991652cb20e9c3eb923f02d2081c52547d7821e294a02cc1a714aa105c91f965902d20e9c0f38207147900660ab800515720064301862711d623cc3f888a9247e3ab4284816900b228d453583c72cc5016628487f12c6a01642ab963d158901661868ac1038a23549ea401994aa293c301862711e622a42848a56800b14fc00c8157000a096c3eb825b00b21904302862711e622a447587f118922e2c2e1923f1f622c2c0b48c2f074e0ea4b318c388faf23e46e4425b8aae186c3bc8c8f0fb6244494185a4803314fc00c40598c82317a00cc157000a096c02c80191b5a37242de88430fad006646b80190b7a206200cc90b0031235e4a38ddc8f8f16f46dd40598c361de43ed960d26161f1c8e483f107fa1c6438e805900921e8212dc157000a096c46b890311f3210c62048d791f6190447c425b833e1f6c8988b5f04b6467c2e185bd11ad21fe2d485a50392505a42ec4d9019a049642996d6800b00142ab861d0436055c42e81c5092e4e4c193877d2a9e4b2400a800b10fe188c2a780f1024921fe2fb885f10a521760ab85ad0aae187410d8055120217dc42f85ef09b23e341f883fd10a65b5c066848f01d65b542bd48538efa2172417c48f01d6143240fc6052e4d001629f81570c46207c2a786fb0b5a20bc4828dad1b920014429832b10fe59ac771485382ae16b440f86230a9e20bc4828dc90c0a189c474892b0df6250c2af885301b203ac01389450c0a071443f87bf0ec216ac03b962c920b1bec2d6893f120a252c002c6cf0d92001438e93931d2e101a4a5c72b0e02438c4a3c5bd1be124162d6893f0df6250c2af885301b203ac0138905128b357c14b8c649287071430e93930b4e1df43ca954f25925bf41044905817616f4bbe88191b3a36045f483a92edd20be0ab8b5f2c6616b44174853a8fa0be2417d77d21a223ac47987f11152214c40c8905082e54ecb1a8b4c903f20bc2d6881f1b91250663286d5065520be0ab882f02ae16b449f85bd103237c249fc1c51bba4a0430284350032189c19088e911e624ac45487bf06b61d842d593a91abe24f669383a91a3920be0cf912b11f6096a24bc1c50c3a125a1a4c82f069124b632a86490efa24863af87a092271b44396401993a6006420b8bba92170c846a347418a8a1d02480c5572c7a24044858ac70b862902485d77d1216181456c8913082e248465a8a3f148a0ea42a08a0906b524862e18a3c9227170c519490b949a298c65a8aba9203155cb1e89011b5a170c5b249039b5e170c5b34901aefa240430289030a8e189c47588f30fe222a448294b9082e274c1908d4e920b2bec4a88bc092074a0448185452e262f5c5b48d6d06420f52481c6050c4e274c47583210fe22cec5d88ead1a392406bbe834910ce240422c841717dd240645087f10b862dd45a78e3d15f923fe07596831d9523ee2de85c316ed23e662385bf160d23de47b88f9095a417247cd1bd098e419247bd1af236612ec8314789843a1e22473c4132c6a0ea4b1443499b5e35246e8834917b9238e6bb8bdd02ee3752427c84f01b2009a186c30d14ba291c0b78ab6916310a4131836b030e08d23fdc7fb14f90a4629b8ade82af0a440ab87db2176491c08e91010c46153c725853b2391117617d82f9009a0daa148c157085211742fc8e31191e0a440c5881301aa08d2148cc8f0ef2186c2ab85a500f617e40cb8e31085222c40c18290916310a422f44d58c0e5c7222ec1570852117426a81c9116113560ab87790b56135403b80710c46465446dd2470a9d22c60df8263045a06fc847818710260dac08e880489ab1de430d88af0b52157c458445d82ae1de430d84290c46236c923853f0a9e1174471822d08be44ac07395050baa46c42d284d500f6028483348e38c364794471807b282e1bb495d48e38b4a17541428243232911763bc8001248e186c45785a90b56454c142855f08ba4ea4a8282631a8a461c8d880710716419c0f684c516a1236e2d681568dbb1b7405b84dc91b31c7c98548d786422cfa38bc3211905096622686f30df207f412c87171ed11586387856082af055c92388bf1c62226456c85c31495218643088d5a752357a463c43511d223cc70288a906b5230613182fa917f2b8c45cc5bd15b107561dd81d4916f233c8608ade916b2b2443f8aa50a6e2472458c2630509226644c8eb4915f1754a5748ad8a6e5c7a44cd5ab266d1bf613d8ff525851bd637e86f500d1213e427802680ff029c03f4895886a25423c6ca8f14f6)) (q (ReplayFast.packedGroup 6 0x16ac30e8869232903ae244854f0df61cac389864b05aa0bec17b80eb050d0e563d483950f5514b6a6985a489ff1fa400142fd8bd20bf227bd2ad26ce16aa277ca912a19122639880310e250ffe59f85bd16750e5634485ec85ff1cf433d42fd8bce1d1420742b5804e098c05c422b85a6201208dc55d0e8a508c034400580164e6c6374003800600143e8822b084a3fa401a811b0f66186c3bc960d05fa1bec92383fb07fa0ffc12d86cf04f61d647ee8891056a0bfa115c003000a1f4411580352176096c9238ab915622b8c53a8a61066326ecb1a422b8006001408dc7d1006a186c85d877915be0a44558815714e903fe36896b68183106c5e940038182001400180ff02360cc440a8dad0b863b3208dc0c1000a03fc3d680030236188c6b58331248e2f4c108841b06a22d941ca8c4108824c1c422884b10c21fc46c6978304520cb40b480bb07de0b1c11543958bee155c10d861d038a1f5a1a8c5c31b590cc606083279b760b462de8dac845704742ab92b3091e50b4409820707b61a92001c0c1000636d407f8c410cc634fa001c0050182000c0ea87d104560f44654422b8ce632a207fc0c102363722001c22b0182046c6da854505b635ac6e487ad0c0a2f4c2688211083638f40628837107a232444b88c52d7e154447084ef0cde1594b1e8d8d08760cb444986d90dd2241c48782d11166000c07f84890956165217ac6d507b65ada115c22b000a030408d82f50f62372440e8ecc85eb0304654411b818200143e890bb2c1a09ac15d811d02360c9c29f82f4864f1bec1fe83f10c361ecc38e89c505f643e407584ff09fa13cc8798789095a131c42790f500e240fa08dc0050fa242ec08e80c10576188c29f811a8567133c26190808237153c87b40c1800a1f4c3e8811b01821bec1598bef082e0c9c1988c5f291e21143f8822901764d2c6624331800a1f443e9811b01820acc1938331102a0d266ee85c317010cc600287d302361f4406082b3064e07546f885bf17020f4c3398cc4864f2fbc20b86fb1b0e235c2ab832718be523c42287f1110208a4756822701762e040b493eb10c21d246d283a9065a591c1a843278bee155c6c3821b0c3a217c0928853038a0cc494e8b808567491c060c11b000a1f4c6f480c118be0acc6c3948f108a1fc4a5c8bef032e235a159c0050fa6046c0608c5f086637a420982b329aa2fba159c0050fa6046c0608c5f0866181c6f4854508520c9c6f885f91e3204141598ddc864f1f4c2de8ddc826b10cc09a40c1800a046c3e98de90a8a03041938bef069252e2193c7d3032e202c193435387a219ca060c0050fa6046c6f485451b0e104c0608bef00720d26062883d104a26b46ae43319b0e155cb1e8da5065a187403d93930b4a2e04433886302de1d241a940c1800a1f4c08d8d871bd20cc43b087811b4a0cb41d4842f08263574190810708aa228c44f88a51192221441288fb2e3655c47ae80c107290cc611580050fa6046c3fa8327970209662df8df0823700143e882db0f66186c98590bb0ef25834135811d07f60fc41fe83ff085a046c26f86fb248e000412d82591fd20ad417e86cf112209ec3ac942105ff5d841b983d3033a13da12cc70104b2181c29f948f020a212487b90fb10021c74198852f21f2242434f84b71a7509666298c2f187230945c58413075231e208dc26b0e1e1c04b06842d0ef242ec2cc930b0c36046c7f4806902161b3cbb0825b064d046e08d82590a8a134408289b2826b0c8409a42598a8a30bc61c8c2508260ea430184d1020e0c8422a889d0a59046e6ca8d4f189a35eca4783210235055e268810f136504d67c48d708237104cb5d4005826a2b3c08d8135000a055a032c55728d90016032825910ba0012032c11b00c9096609a8259159d0bf62cc856100d1096608d813502ae001408d81350c4609641a482fd07a6075433982fe85fb16fc17e4531821e135212cd0bb02af047415d9100823704d400284250a62055c0c8811b0fb62b4440a875b077222d208dc531000a055c09a8623023620ac1be411b8c460014298815702361ecc09a853f05ea09642a741578a6204d400287db02ae1d745528ad123ba1acc536475d8fb604d43ae85bd069321049804157800a1f6c09a87c5026a1f6c0ab87c7069114c63c680050a62188c09a87db0f061f1656887f9116a0754536478d800a14c431181350f1a1e0e37d87db0eb61e0a3c6c13502ae1f6c17e85c306910bf617e8b668f07276c17f475d9a6a0a746d74531826a2d7a17ac11d21ee0aee082810718310ad62129284826b0aec09a8005056a14c41e988150d660bd43ae87810ce61e323aec11d22021ea436a88611c9649f42de89bf15811c7e3ac86cf0f550bd600282bb056a14c409a86b307a652ac17a811d109e072410580950f191ace37d83d3295610940e2962d129251e40c6802701b21172298c005026a0aec15a86fb0f1a0f4413693450daa5a0c47882c4856b04d400281570b5a1f6c15a811d14a614c452742bb800a0aec53c8135117d0aee09a80050e3e1d743be82bb04b61aca3aec25b0d661afe1e886be8e3f04d4b8346b3950a2a3c2e88a7a85eb109413c80eb031a0bd22b0c2d50f790c9e24886871cf5096630d86fb0bee155c21287270e3e0c9c3e7825904f61d74b24432787fa0ffc94382fa84b3) (q (ReplayFast.packedGroup 6 0xe7c1ce86d5297d1ade21986b69297227c92b948e92931f4c6f449478b461e8248ec91d1a352516ad18cb28a27144c8604943a6be2c8a49fc323082a26ba496d73d15f5247e31186a4923b1f4c67c4915861a067c8544913949e0324533490f882a346a484cc410fa6317a0f7c41712123adcb2c883703de2452484d23f082e3adc0fa9658920f03ec404482da5560ff4ae3882c85df3a6406482ee905b4d7c41642bf81320afa482c607214d240e108942e9203211497f48f9906e58d2416c42301c2395cad0882c9037191458040038006206c3e8935f11e3389459148b59716304c71f8a74913b10fc3d696f09037000c40d87e926be32da448c70b0a763b8a40dc537103521a671f8bee90cf10245754863818e26e227cc60309f10f9e464925704261344294849b0b4a16ac2a881a7112e0f9c11d45038a061cb240dd721000626843f4881b26be2c9242fcb0d0b86312a420c40918bd202e37c8f98867b0e7c1d0840306760cf414c82970216202a1ffc48107fd046e08d85a4903f207c06280c71735207e9e58a5290232a2c53180c91541203630190c089ff008c27f42b586d60ad23e7c7d3103d0d6e21a835a88db10e42364471801e11c2359c5370d650d9e37c891281130d9c04442698ca609a2330c7db0cc1030620980c08edf10cc4814739800a00b22ccc7db0b31050e0358142855b0ab45514703882a279a377c44d0ddd1a662198a8889a707ec26945c98be21722345c41d12f9198e21884350866309a05fc431086a2aca001c0bf000614c629d8dce89d714fc4084483875a21020f3c5371b6902fe29b8003800602fc0f387d3168a357412d84818b7e354a0f3cd3f017f000c34580bf0fa6079c5c087d30f9d079e3e8861b00be20343bc825b0b7e055c6ef41b98f8a0f443d1405f8c362c2c02f8b7283530ebc2098e38817f1a2c05f8c411b6a04263318dc8817f1a2c00180bf0fa2186c3bc8c4102ae16fc12d8db0817f2c145ae80bf0cc62d9a05fc61b160a1f4402fc77902ad000e34585830a62120c42f80bf168a309430384330c4e23cc45491651aba34846a78197103e438c21986070c4e23a492b823b03525c7c02f930911d6160c4f08d530006334c34c87ad1186084c26881090e0620a439c876f0902247c27586e70f5d000e0018c82817f02fc61286070866189c47488eb11e6495c3f888a90476079c5dc40bf968e02fc5814159875e104c8ed40bf8866181c59e896715e2207c313971f11d223ac47992570fe222a411d923f2ea23ec40ac805f037200cc05f800890bf120c69f45a1a3ba37a2241c4830b42217a001c51f0005217e24185310d1623e462f464785520be20f3c417247e079cb2c44838a62217c345961b13da189a240c4830902191a42fc68b0a62586c31388e91256102462145318a62217c303843310c6189c47488f324ae22a411d81a7168a37ec8b28d311a8a3482431c85f11f214c242fc68b1616203612d880c909f211c609480d8b7e314a298c68b0a622ce460c86070c4e23a492b93090f623492298c5310f631f6c98545318d16180c31388e924ae14c43d8930918811ec697f8c328a632c1421e85308d17203434587d30f620d22415c7d306911f3e2e18ddc8f6320ac345c68b0b5a353c301862711d224ac3d8468b901a213c43185ad0d162d1430190c111e622a46ae8867086a25440ea8d208d171a2c21887cf0b36217a345c7cf08621a2a433ccd31a62105479c4863901a213c00196ff0b3658cc2d6977d10c62d1443388a7119e189c302974490cf459469048638b361a2c42fc6030ba2430447988a922ca361a42ece9919a5213e2d6884f168a2ee430190c111e622a447587f11d5a35746908fb1075a0754698484f909e10c430185d1218223cc4548bef22ca105c22c83ad10a7361c0ea8da4909f17445c047cf8862180c2e890c111da23cc41288a9109e45944238aa119c20c840ea87ce908f10c4423484f949a207459a4847863a03f2420c4172c4120ae3e890ba903b031c18f9570903710fc48e480d86a22ce42d68b67087e1c2c7668ee28d1758cc30e859b0d15033606682488d172d5c5a68b810752104c196868b081203ec4988937048e222445481a72b0a4ca2402c415134d1f1e03e81508c6f17e430e863701b61f622cdc61d0b361f1c06d80cf0aee033412347c78c3a166c4028581019a15dc3e3480b80fa0bea402c427032608b23fcccc9018e34da3ebd7591a811f3e59a923b19d91f1e92e83fd108e1f623e2cfe90eb201a216bc4db05ad1ec62048de88f1b04cc060938e8f1352cc11447838f2a16aa27fcab3021e29da002c00309fe00143aed35f15191d163858a7a8ddb010c376473d867a01a2376c04110fa4f4a374c33f10191b6696b8e4305ed1ace30195928cf319e4b25469f8ba64eca33dc40302ce0daa339c61b0dd919bea9382c28c6b21f494645ed8aae15942ae80a08b2b0b4c05c4565808a01042bd455d80da01c4ace411ba6ca169a075c2bf10364af2002c00309fe00140544023820a041c613400580060f641eb83cd09fe1084abe8623014e03ac36786c90f2e046c2338005023a0ff41f280232329046e210821b0c3a111408d852d8a5a16a2075c3d907ae029c1e684212afa2684075877d125a1e842ab855d0a9e1bec31a80488abb1df439886af146e) (ReplayFast.packedGroup 6 0x7b4826499ba12212dc8434999809e12524cbc0dd1edd19ee1c193868337002c0cd427985f20bec13c83fd05a6057412482450bba04540be867a896701a425996ec83af58b4a55857682cf05742ea85d30492091c1fd81150aee075c0b3481b88320b2440d4995878e533a0bfc33b02fe569a4c9c8a110f9263696795f91c9125fe18e8c808c8b184c322492d81a624b24bac43f2c05259e04e92708a233984af38510925b1434287848f09b2009a48ac7f12ef521de43b938085db0b2442389df05d923d61d7928912ed226e75c82d302f9125e24b962c90371c2c44d47ff81960812151c09d07860a8a2c0c97525fd070607085770b02070415a47c7886a499a3a5c1cb0415163eb05818b0b1e081a39bc091004d1bbe42294b082fb05f40c680268c6b09b41e7863484ab05f4013425384a6095444946938fda23d2340c107020a2c0a2a1caed036e2bd2276c5f5005d0f8e164831d24c10d76385810f06b90c96994889f10e2221437742c189a214d427640cd8c3a0332112c1cf0f8d017e5be805f064a26443f68225167a2c241608b750ffa1d841f187a90daa2c6a160c22507c61e62112c9910fda1414160822516150b0628282c1132204743b684210fda17d4aa280bb2cf64dfcaad83fd07ae24b42a18afe858340d45c042258c22292c57d8b45263e21143f88e3d044a2d340b482c11645150e30984d10a724c1c08288490e36200436c96bf0a5643cc2578b3a864b017c1928b7c87c70f5c58d43798c32557a192c505064a2cb459e881b14890c9628283e301ea1a4c19283790d02150c5a2468195de2c0430c90972abe067c4b345438a860c7c85b4543946a186484b955f12290de65a2861316661d2c52543258d262e043ff89a10cfe0c941bc896d217e150c49643e38a0a1fb42fa89d52ab600b4340860b07c61cda496c1db023a54e452490e68d030de4340481b863e206c07a831f1036534457c481b93aa1a14584803b16e91d2e98f892d10891cde593873710350f8e52596c316890de611b83792a8a1a1427f80bb07c62cd45a38a4d0a721844216831f21ad0de63f68b81088e0de457d47378a7228e2340c9d50d0a2c321dec3bd26fd0f8e3f692aa86f32ccc7198a4b17022d14599831f0206594a1b7d2d31629017e02f8b7286cf1b3c37c873280bf2d945be805f06ce2c8c5a283e30d02292c1908b0b06f214ccb5f88d1104e0dbc4d64379886a1b543f383792b461d2c01886f915f6265c20b94b916ae26543f88b4d11425aa21f1c681168a0f8c52546818e6e1b543f3897f168e28ec30b868109a214e4308948f020a26cc42487711002042cb35968492ff08dc35182370fce293430b867f2a7228fc52184d10a6a263239bcb8112da2c2a1b3cb7d00be2c8cad2854d06ce26642a687370de61be43a587e72b4a2bec58589970c322654aac8b4d16da264c5bb819f12fd266639b86f30df21d2c36a87e715f6265c5ab8995169a0ea44c78b7902b63a7c3d08e4d16ed265e36a87e7078a03cc3d443678a9a1cdc37c8367170204bc58543678fce0d9a4cac6d507a24d1475288ee86cf0d9c5c042e9886a20dc3f882e928bd0d9e30b8b450a9a134497f8611021e21244008b6d0a6a223c0ab852b0e0212741b3872f16f21bcc0fe45438a862c1a4c9d739248a1cca4c7c32d1bfd261e0f2823280bf2df44c38b73168a017c4c78b2b16ce5b0c520498f80be2ccc525831d05924bbc5c0405f80be2dca4c6c1571de61de4016405f96ca2d144b6805e8fc3134408385390c12554a02fcb3308620c743f08a4b16162db406381030a86435c02f860d00591a063f087110d01261ead98b7c930b0c7458749838192567c74c436d8b360db2242c43107520cb4242887c85e30c741d4832d05e1260697f83a912e925fe0bb909a92fb3d44ae4497b93763a624b3cb292cee2cba236c31d01150d661d4846c80930d6402446ffa432131484846938d26031c0628aee8d2728cc0648a3886df02ec06287cd15f5099e3bc826684eb1b3c1e8827523dd09763bd83c1088e259cac0418f8b721bfa039c4270f66113430f8073276e466ca308f8107060974349818f1dfe03e41b78f68880b1f6c20249799a12587456f4977875e104c22a43d5863a0f524bad25910fb10542188e388f331084a624405866a112c3bd83bb12990ac62d88dba825b159c1588113025a155405783f301b607940b595a686db10a4070887d08090226212821b08920eec19a95bf2aee0db4a119421011203cc3cc4973908e30924b8cd13108e355a4abc5b91aad01ce21480e100e519c6301895684f704bc3ac86f90d9e5d84789827b0fb619c4128956e92df187c226927b28c125b63ed8f848db706bc36d496985760474a0143df87be26f227cc4f91d31259e1f9894c92cb1f8caa34073a76e51841c180730459258e30389ed218125863ed833292bf33b44238d3292b710542098ce0880b45fc73e822d0ba606042bb840492b330544238c2690fb0384214917f050a08b42b385d903020dac79a43b781c20edc136928d10fa0b4c0c78093052e57023ccc7991df5253e05d894e92af229c46790c092a716e439c49518b722b9a4a7c2fb05f2100c169826f02d60e7a202c247080a052a117c44924ba09142e98567056207340f292790296010411746bb800616e435d494d8f52)))) (q (q (ReplayFast.packedGroup 6 0x4a9c49484f6938b10ac25e465fa76e5184089815d012e06ec226861f2336034c32f44f7a1d2324a0e0c6311cfa1e6c0bd85d70381102e03981f5081613dc6c385d11af216dc6b644f7807201cc0e296332c5a045427b90e9192a1744646440b80e61bf4039803903ea102c4e1c54b01ca58544da446f822a044c9aa80cb08de15da205cd870c4a337a0fac073081607d4399803883eb01cc0fa840b8d762d320fac0730dfa07d403980391b0e189420489371152270c22885bf08162f04923812d271e3ce466b49c395e6491c594440b977a491c66e41f580e61bf40398d87082e10c438581f51699061607286fb2e9e25aa039c07300720614205898514f25da242ec85d1a9d261635d8b448e6b387c59b440b831a000a0c2c073007206140c6840a8c6b219c21286c0881709e44339768830b00e40398185011e2ee20c2c073081606122adcd5302e22d120c2c957168905962ad818502ca4faa205c5ad00e609fc0ea8073081605a45a285bf04b2354a205d77d082e48fc3f888a108b234c41d68b4484ff1f4c6ae427b863a4e02052c625175501ce01c80a50c3e113413f80730fa22c6413d9667025e09d41b6c6bb164509ee03987d10a9618d4097407380e60db413d40738c3e1134039827fa8c24edc8cd811302fa057409783d304fd01ce39986bb0c0610c4b33812f0fb62c6413a89850006599c03981330d764c0c2999667025e1f6c58c82750006102c9db83830e3e0e9c22c88a7119e529c31387350a6e2da2399c54b025e1f6c31ac6cf0dee1cca0ebc415063a3e72052c03908a2188c0eb80a50fa21f4c31a89bf0ea30ecc3524635884a0b5637d854b2b121d4439982d50d921c4a052c1d70072029431a83b3198918d613c81670c6a17445f146358c0a102449789350fe2233c91f97510c4e05a405d8635138314dc65b427981ca109437d8278937f1aec5c040a5814a0d224dec2d32859265e2af8576814b075c01c80a50d7617445b940a581ca1bec2a5934b132e05440aa8115014925562a596f883af00e40eb87d3105606346fb885310cf0f4c792837d24de027445d41d78072219c0eb8167a4fe57cc06d80cf02cd075e4de8d1b137a26fa0c6c1d7031a25524dfc4310e163b8c29d8d00937b04cc218831d0c4a180c981853b1bb925560eb81c5012e0812433c03910ce109c4e586bb12aa1aec3128b8090cf219c487cbab0c4a2fba433c13310ce1aec4878955965a174459a490f94b618945ba486790ce2ccc4338d1b08621c2c0fa4867908e219c48d8b8090cf18942dc8431063a39140b8816910ce09646f848678b8637620fac60523b638bc0fa97768eb32a6c3128ae488f74edc0dd9461211e187c3d9821b0bf615b482b80b70bde11ec345c64d025d080e3e9843512a9063e164868a80b72fbc68d961d15d500e60c780391a42016c002820286ef10941e9821b08920cd484f9421284603ca101cc8304da0df4bb8405b87a6016c3e98d5d1562334c09783230eb214fca3080fb06ee490c5dc405b9562334c20a8323040635742d69667005a34c4300853f00b5080e191843501fa228445387f1119e58745008bb9290a353a01cc18f0072080c4338ab886331dd418c486790ce04bcb33892905ea324a433c9bd0dfb1f4c6c34203840600e42b5c7390b6e2b62101c18f007215ac3e987d1084a1ce4002820310a61b061e9875b1cde56443d287ab067258022b5c18f00721ce42b582038c3e0f4c09787591f6e1bf2073c1892be63bdc07380d50ba6057412395ef040515ae14e83018b6e377201cc039157200e40c783d308a20c043e880350e3e04ba180c18f07a61b04180831d153d0c06218970508b6227c4958866807300e41908431031e0c043e98cdf1b0e0b242268cdb0b5a1c040168e3f0fc22f046bd856b0b6235fa180c451271e0c0201cc18f007221a61e986c1825e1f6c38f4377a90a47dcaf94039831e1b0401c83770b3e109c016823110a716c46f8437788a221a448e40398d82243c190843106ee00e42cf8427005a08c430093030a8a16c46f040398266006445087f100710ddea4281330603388400c42598eb64b6a0c7c18f04b21f4c4b68b8084b3292c5a28301053a2e020c7c259031e188c4df8ab8831f0964b3383770c4627043e98853031d2706b3389c1137a34824e0c623137f07540c7425984b2114455889bf12da00d24dfc9bf12da2baa4dfc5b90e72189454f425984b226e2076c26d01d926e62e18d4684b326e43e982590c46361c2d6818e84b30c8421885b90fa6114401687390b5a24746d28415075a115445087f12c3a2fbc0cb8258937b0a746c349b98b7200b42d685c3053a37724dbc91b10091a3e2a5868e936b152c07286fb1d8e25aa25ec21b0f66113407c8b1928c212f49db49b3813a070c101817b030e15f20afc3c50892086c04e926d038657442f08203009a15f4144864b02bd26be05a8514935b10f4ac347a38a960f1436a95a3022e1e8a4d5c7db0ef64ef43d1870f0e2205e24d4c54b01c658523d3ce090f4d13c62fb84f0934f083c0bf80d29347152cb7b47c9812e08043e44511a71214420dec1bd2cfd18de27d8636854f112415345158a1a4b9c2468514933f0fcca2746ff801e002c0f042d985b210ac20744bd9dfe4cd2159c4bd05661bfa25ec4bd0992132c841499da23a) (q (ReplayFast.packedGroup 6 0x22e62c188bb1171241e42389df03ad235e1c88f4a918f30e462f8e1f18ad22ee2d894b719cd22e668885b11a2922b667a8cfa88d7181c4638627086611aa434c5371a11218e2de8bda90bf16c4687485d908633ea415c64110862f52405c8632e6630323f9d62517851f16a478ac48ae314fc2b8478b836e1a623a8cd9b1c3e37c2397c00316f11a063408dba8daf36b43e98ddc8d3b2fbc3e98bd28d170d041c346818fa637c2337cecd1701199629b8b748cb31e54856450182a614040a5464d8c9a19243c542ef883a0bba31ac6812a710e1e1c3808f0b8f16dc5b645a18b065d0a2b0c03916150e1e2dc808e86d3495c4d643378d362eaa193c2430415059653a81651825023eae3808e85ab1b543d541ef8e5e1cc436480b48333299c14e8c1482cb58945c5408f87fe023c0b2802d1b8206640f782d5064e0ecc66043278266344c164831d17d6260c18dc25f2ba2330216ac1ef044f31fcbb841ef8d762de20ccc08f02ca378a0c2c6bb16e1059604783ff0072188c001868b02ca06140f787d31212066432c8bef12f61d4448e41ef830a05942e380030d1607bc00283b30ba230020f7c68b0f8a213a0c2c1650d16061408489088333001401a8ea3123906160b28963188105963458db51292313434585a0823747745f240d7a55a046a047c3ff011e035c6e081650fa637dcbb886610dad05960168dc10a96477497f8df724ae1f6c44f89710df603940b2880b0ac2516c33240d7811e0ffc06b81850fa21a2c0cc81ef102a20aa0c2c185044d096636a82d4844f1f44345819917a64bfc48e94b3108a0b2471f87f1006a089c0b482591b7654ec97f884910ea212c087843d04262d946e483370f5a1ff43858d8d07de0e1c18d42d58cde1cc20c2c1970fe606140f7c7d30fa2235c1b4826b0e02426459981898b7e343a0c2c197064d035e16a808f07fe035c40a81850d16477428e8d1a81af1a2c06b82d507fe023c01c8635121e07bc42e40d78fe628b42fd8197084e0b5404783ff0d16217ca5583d30cb2062411a80bb01ae03a4409820901020254b80869d11721d6242fc55b0b7e21768ee8b808fe7065c0c2455ba3ba37c216ac3ff011e1a2c0dc41858e72152c0c241b9a3ba37220ccc42505aa1ce2047c039011e315c3e889091fd21de42cc826b0e1e01a436781b917fd05961fe83f12b121ce2047c03918ae00e41ff808f0eb606640b2855b04b62054620884f1236217a2adc4250e721becac480e506d6152ca2d855d02a906160c28738811f00e41ff8c41011e156c2a5868b0f8a061442747c5913e24ac420455b800a29a4b8b889f0d1624ac204855a8d173fa43ed87790b3209ac38787c500d21b3c3d0408f811e1a2a3efc54b03091c4620489588d8350a45fc468b945a17ec2138c41000a29a4b8b889f114e24ac467868b29560f4c0c4823501ae03a4409820900e216ac3b087790b2231542de8c4a8d174344539466d8fb60da231ac4250e725624072854b05a60544ac581548b8f043c456455b94ee2e3441f8c1482fb07240be43ff8322348219ec0e50a9626d41ed86d5013a43a44ec9481029e549c3c081cb2cbe0fcc19e419187fe56640c844fb8d7e0ee6874809d26ca59021bec7db066a1dec225894c832306441ff84fb06fa09b4641419183220ffc01c84fb06fa3c9463f88bb013a59040d38c251a7e2ee491e88450fe2217440a8d470b6e355a1b4c3d30b32273c135870f0f890cde1e987810396319404e86d506d257420c8c3ff07a600e42ad8425000a13ec0c8875b1cde0ee419b82070fe649ba2adc3ff07a600e427d837d0eb630949378e670f561f4469f8641156113ee6a984878b7a351a235c607090d0ffe69095c7007211ac5a283ff04ff09fc69f43ff880a34fc6128d310d7638ec42287f107fe2ee420b822702d2156c12c895687ff39e41ff446b968a00e42358c251a7e07bc5dc446b9cf212021bbc2bb1549039eacc8d3e8073039c01c90971a4100e607380391a7d0d469db81bb0c3e11348cd94610f66086c2ed87df260a0f6423581dd0dba17f4a5e42b18fc6187c58c80a90a96380438887e3260a1e5c33642518a96094213cc9072c59060e09684fb030609148fa814c84eb086c3cd8429005649b47db8831045a103c345952882cf3c7cbcf4029857a00a4b7440e78072039c6b5816707ae324a0b3c0e700724dbc6b5407580ea589a02cc53f00b1039e073886901ce00e40b390ab04f204bcb3387db163209d458b42798e661aea0c6c0bb0a6614520b3c96d01cf00e41a880e72b1e37240c6837702ce1f4431a82b082cf0ddc0b3818d2c621b0413c8a790b8d1b0643382b08b8f1c2c204892f126620042d88db10a6e102a1bbc18d1b81059e0b38bd281cf425c01c8dc906a200e407383770fa2171c01689c7084a1b0415849c7806a38fc67c45c7800a247471f803486ef0a7456740e7a12e0ddc5e983d301ce00d46e4891d290a167eb618db486ef167c5ea8a590b8e00145e783771786387c49988010e16041c4e48bca8b8f3ac45cf459f884e08c42cf82b100591616474892b1c3e363227bc5fb288e171c119440b89a258dc2c2852886a300e4205909706a1063e18f818e81131d6c044440ba12e2d92039c49b0b5500e601c80731a410946071907d04a207d60208154807301cc01c81f50816) (ReplayFast.packedGroup 6 0x355c72e8d3e864b084421d83a910720bc47278d4c8547039c05285870a2e05fc01c80a5075226dc101c587177105fe68d8203014a05fc01c8053085e0ea47278de881cf014c052858701ce0a8c70f892f126620041928bab1a121c2c29b840b8c02102a192c2a31c3e24bc3d680a50b0e039c01c832d086e1064b608995042256645e942a39a360294073805302fe56646e48a5b1bd105fe2c38bee81cf357401c8e1f126e22a428480e681970f1c28340538372029419285f724da58bc2b381c30546177c08989a702fe144401380cb012e014a192c525014a00e428995990a9611bc2be8dc91b820c946c6457d8afa37dc5f58d9f1a260844178446fac5658b41fd846e8afb15f44e7862519d515f65f78d1b1b4a084424285b72bc515466898e5d19f1145e4c18bd2864b33e41928bd28a2700e42928d5d1a622ee4acc8d3f075220e44e78d5688e3155c24b43258422206a05fc4130f8d029628980a5017e11c49538d531a1e10642ed83248a2711c40dc8d7e864b343c6dd83251b3511c605f908f0a26029405f908f254e00e42ed85b11aae113430f919b276e06eca30857708e210446e08d9f1a260c961d4831d0fb60c9223dc52508f502fe35f80bf014a145c23285510a7e1b0c2be46bf8a2e37c22a8cd391d6233ca05fc0bf15c6145e05f85510a2e16c401680a52c5a58ac1f88fbf0baa03ecb198e5d111a18149c987610f7e24d446790d11562202456f45ff878e5b422a8c5510bfe39746e445ff817e144a2a8c517017e06e44ad85b1005a58b4b1580fb085a2bacbab845b114a2094275813d1a36031c6f44517817e02942fd85131cba58b40e2962b2d5a0fc411980e928f201dc1ed87830e8502fe05f85172b3236ea28bc0bf014a019c2d8838fab323702101d5991b9102fe05280bf0072149403384132efa080c1c78d11199e34346828ce708121dac404832d07521f1c49883052de50e3e0338deb017e00e41c78d9b063a104c3e38df0871f5df46aa8d2b1c3e1dac19683a91262222463e838f077f0a2c8744203814a019c10185b11a25080e05280bf0072019c2d882031b3e0ea4402891b1bed080e0338d56817f49b42b38449078e174c4d994cf07e60cec4c340a58406343c05280bf04060efc4bd96250406257c1dfc0bf0b5a00e42098203014a00b430083bf1536333c218832123750efe1df9625176a388442343bf8b6e2b52101c2030b5a02fa101c0a50a2502fe1df80bf040658946874203840602fc052897084070efc05f85170aa2080c2bec29d199d1546688883f1aa9145e05f80a50eb22aaa05fc0a5077e02fc01c96350fe223ac2d8802d1cba434456745138b6200b205fc3bf0422029401c9635106e1fc449588eb0b6200b405f87ad0c0a10d42c886271c5e1d849c985510a2e225a05fc0392c6a1fc4475817721a2114405f972f1c890efe0528bef138e2eaa052c0a5077e423c6f5857d077e0294a308113276e057404b908f0a26197c4d8451380724a9c32f85ff0c021afc682851319cd1afe2188601063a296cbae853b1b9517fe6678d2b1172352a2becbe7077f0294a308113276e057404b8039211e4a9c31183bf2c6a1fc445088eb0b62273432f880d13590efe052908f0b622faa052c751014a0efc283c449129102963a88989014a217c6dd926d0bfe08440dc86bf199e15f42838d4a8d7f58bc07d81c30d7e259c63646bf8f5a211c44f88a110e20f1c381457da4da177c2e983c70a9615f4007833b2dce1afa2bed26d0bbe174c0e185670afa034c04b93ab0a15217e3a8926d0bfe262405281b91aaa34446de831d08625d74722853b11c51d4605289892b32084401c8751121e36f442f8d38921f00e448788390752274a41cd62b07f60714b16883902d257ec4e88204921f08446aa8d111b3a0c7479084848ea300e410887511b7a34e44878cf28ea308443a88ded1b3234341788d508ea31d444e789d399ce189469549cf9c3e492428447519aaa3444423889f12561d424c4c0a5176a2fa45d2862512bf56645e648b9885e0ea472740a5814a566401c96350fe2228441b892b0836273cb19895f1a7e33e445c8dc892bf58ac21681c52c5a58cc01c850908b2257c1d386052b921d844c4820b13a3025c2bb49cf807258d43f885b1114216f46e089cd0386259c65749cd8a1234b44238ce8814b56645e98bef014a2ee24e3ca611d622ee24d8c62306a236ea4d6c3511b65265618e87c787521f1a4c1ce5d17d509e65d18279174d25ee85c8aca92e35664565495788561f6c25e49498386259c10594cf012e0cec2be485f90be26c245cc211117200e2487cdb71036362245cc409125e22b644e8d8c90bf33cc44e8d888d7f1124ae8899489f71374950441f91d224ac70f8b56870f23ac47987f11152211c61e41b9868200e40dc808f044f16dc62441b986820e1c0dc808f0b06089a0dcc1b907730d0404783870b061984bb841b9877222ec1a0808f0b6e064421e86010372211c44f9257125608ec2c685911bb906e61a081b903210ee61a08191070e023c30085b70b620ee40998a051a1e403c27d8a9687730d0404785b7077233bc19a8341070e023c20f8e6f10bd0ee61a08387011e0ee4330885e87730d0404786010b0606441c388bb115a04cc50288b9201e1afc2db83b9152d22ee1a09599070d))) (q (ReplayFast.packedGroup 6 0x666a1d8e612ba21b02099c00901f60c943038433047a495c44f813308b62ee418e8baa817b0774b0a400980a600240cc821d08d602f421d8ace88d7296421d8b86843b0664004821d0c821f6c8808387821e2ac210ec3870332014c0048473043a014c243962508d6434210ec487043a4342243c1b92c4a3012239c05314e90e1e0cc8009070e298421dc10528050e1e09980530012293c29f860317060c8c981843117090666029800903320e1c05e8acf2c4a21721c3ca5910562e1a0ccc05300120e1c0cc8641153d06660cc8c02870f0e1c21d800903721904303846f08e6206410144738c822baa237c6411571080e108862711d623cc3f888a9247e080cba8443b870e5894029800914e90e1e0298009070e29445c1884317590e1e00483870ade0024530438780a6293c35a8b8c817b3024b128a6c801302f4004834b9a7e0a4c6d642539a820a4c6d7411b887e224205ec1750013094c00480bd0236258c27c8cd28237353c08d829319f9046e28e8d4e817b0024129811b174614745d940098012094c05e805308760d2c02981b9070e296c602880d08d723cc454850904ae301a1c3c4f918050d2e0298253087630746068387108e228448a80bb00a6180c313853306962fea21dcb8317122e141c3880c86b73984ae842e9ae3e1bac18490e28237258c5dc400984a6014c0dc878d0236014c174800912c610ec6ae400986b634246f4800908750d6e0dc8d7a85d30d441748c0d1806174460a411b9716046c5f78bdb0a825c7c37590e306122ee21accd4323ba374208dc11b17650ba630182e90a763122174c62711d623cc45487f12ea248fc1088e990406313a129c0bd0372094c3c682e906b611ac30381b904b6095c23784730a3a33fc1ac8ce488e724f4a20869888df16dc1498d5688d70ffc0dc851d19bd0d6e5ed825b0b6e0a4c5db42e980a6096c62485b718ad094e12982e906b6477421dc3ff08d60e4c6ab88611a610e4e2db8d4686b73574149851d1a050ba61298bef23ba2ee2129c05306a2180c17484170422198c2a5835b18be0e4c43082530a76306c60582f11869094e02981b92606094c871439398421894608425397e21c04129435b86b616dc60d862518150d6e2db8c4a86a306e460283ff0c4a30c2174c05317062e143128b8c845314eca0640bd817a05d41148d391b520a4e21e810f0a761352129c1dd069508a605e8175045206e46b59635106e495c97f8d3e845302f45e9417580a63102086d25712560e4ca8f40bd86b60a4c086835102ea02f48ee8cce817b10cc30380bd2c6905d66879635106e1fc492b88a10a1216c468d92ff08dd05b64b183fe821b0a4c243843a817b20dc3f8925711d611ca004c46b0f5a105c21986070426211c18e82e9113e391411492571256094c0ba816d017a48f411e87bf0b1a043400493ee88e711cc313446b882e1424235889e890f121c28e8d52890f10cc0bb8e45063a121a237cd570f6234c221dc51d07fd0e3e1d4878a85db0c7448384e705d90a4e5d582930c0e189c431853b17b10d6e029835b071e2e2c10e843b0c06189c29d8c46887758d42d887f111421424427841198421ec460b438f86b6014c1928c5f071e303c1cbc625183d0e3e0299635106e1fc449588a10e2230921adc053037230ac2de8c2886a306e466f421d91d608743f891e2864b014c5c542e5a5fe0ffa149c8f31152211c5dc427988960e9210ec8eb11e61fc44549635108e307a0eed5d10daa140a058c7f12c6a314a052c1a3043a4df2029c0b1014a014c1ec81dc80a702c4226861f00a6029472d8053016206e421580a505265ab413c8ba0852751840584279889a1ecc10d825726d2336a0eec12f0fb63b4a0bfc1c32c0d04f62fb85ef09b213c2058c0530162077405280b100a600b430e81c5274e197409e817f0a7e1d843c087cf172a10ec3f98ce283bb3974016413d80a604f4058802d014a13ac32e81dd0c060a4c5d641dd80a602c401680a50cba0c94b128bee827b02940588053005a04960e2821b0bee155c30e81250de2135c49340b1816204f413c8039014a062c73585ff03ba16dc67741dd939e33aa058c279027a02c429f80a51cd6062c2ff86010d86161431340b185ca09e405280530b06188cb05957504620fc40c5854f09460a8c2ee925d01624e749b581dd00960f6c2bf879d143a2a0a151c18b0bf24e442bd87572e8104f617280a504f2062c735860100a606e409e8ce1054633ec31385ff11e60e5c676413d84f20294172832500a6582c11880bb082239ac30084eb1b920c8c313930311da10bc412813d01f658bc6d2432580a62baa172c0a50ada09e2151caa10a8a342a149c1b91542342c67082e50c4d09e60bf853f2b3205fc13c81b90f1a180431388f3115233e400c8cd284f305fc29f817f0c02588c2db8bda82ff05fc0298a9e840710643d6843505264f6c1ad417fab32014c567805315d6014c3128ab081cf2044570405380a64edca30811302ba025c05284710b0e06e431180e706a2255a073c65f00a7032c0298ceb00a6039c065817f2b3236320bfc0cb0c4a34c2073c05301963692029c05301ce05fc1518551040600e41d488391a25080e052858704f2080a151c05301ce05fc3028039087602941518211064a11bc44e892f0f7e1d84b07838e88df) (q (ReplayFast.packedGroup 6 0x58d42848d9a868b002401c81c10c060d14299862711d60c9c3f891e111790d160a981550226045406e815d0ffd0c9e47988a90a12327218dcc010ba22fea174c6030196094e0cc862711d224ac4208c2484470714102421591f6408c35941c18012088c1cc80e11cfa05540a585d30a6603ec17481c109aa10f421c8441042a094c4b08d2485db1de443f826a83830ba400482230382085462042e98012088c0e080e125720e640aa8533029603ecb8f82e3989216f4629427da75223da0ddc12f28c24edc08a81130df206ec0ae807d04f9088e0048b99013a0ecc874822307b609c436a89c32752125447b8bda85bf17dc49642d18836220a166c43308a901262018048859718444474269aeae1f5a086c413021906160018184843b26d44d142158fd220b2058c4330161077621184f68397192413441b987fe347a0dac2db0011023e1a0808e81b303644de4191868206420d8c4df0d7505960f186ba82430c7410a40fdac2a090cb7c40919d921e9a004d5990011014e193820c8013002407e809100a6310456787411a7d00260488121001206c40b28dbb01220b420d8c009012206c46dd818b117a32a20d8c56301225d9a07ec091024236d2048c09101fa06c40908d09153e1d0466941b1836203f40488d010c0e150431388e924ae48f40d3805918e506c604881211a1103f60298c13012306d407e893f0c0e024409081b1116e229a0d8c0fd108e02440da893f156103f60da80530ce225ca048c1b501fa00240dc81b103ba181c20a8091013a0f6c02c874b034e48f434c92570752227c4238d308123105430381cb012232f42de8cb28397069c0e58699075232720eec6070a6e189c4748c9324ae214402c40918316155c118887b040e08141f980cf01221f220d8c053036201645ff41b1836a06e402980fd185e069c0e5880d00a623a44428c39085e0cb41d481b1071906d607e8121001205940908ddf0b7a373a0b2c18b1d6a21ec025889881fb077410e82df03ba087449f8607001203f41658415037205940b6c2570369059620a860702ca05b41c789631a6106d60da8ab8843b04846f181dd0866181c00480fd0596105409081b9059a087422d889f24ae3ca412b8d29140a2afa166c21302ca1f6c7a68d7b1a9e12146ca42cb83ba0b2c16682df92c6355a166c5b112c6354a165c1211bc60484165421d86462aa20eec12100a6313462b80530a6e180431388f3115225ca086c42f08ad03f607e8053024215bc62f84352386229c4678a01189903f6086802d01fa11ca086c10d001206e40b281dd042608746fb8d831b3e0bc46ab421d83ba014c004816518b206e420a85b7043a52dc6c8421d9b0e0e3c6d241dd8012014c0dc81dc821b048410e810d1bc637dc20a8d5705d20c6c176410d90a616c46a9810d108d0b2e2d88dde843b014cbb241dd82ca317c62b8c2f118e30e4498832d07521dac444971b03630efc5ff4165878e163a090c1b121a205940908ace83630594090805311d2495c6208acf0c0e4c7c69f41758b6e36b20b2c17502ca06e49c681dd0c0e28140b28cd282eb05940908a9e82cb05942b78165037204840ba8ab9036200b43bc87db12222ac438090988363181c20a81b104ae06d61c78ac4836316c4571417582ca048400481b902ea00b410e88bf266e21843a487ad0866181c109841512ba2ae45628509065a0ea444f88a111261a648ed892b11020b2c16681b1036a1c1c2c896990eca098210ec12115d505d60b2812101fb2bac07e831d156103f621980fd021b043444f416580a60484239853f064610543019303029b10c46124121801204844d48ca8824300244e583f520fa05ecb6980e31bfa17ec029814d0866059407d84d50a66055404895b902410596a1680270122052a0a6c053001226a45ff4133a85a1cdc0a64009826600241a54133801205d2058c441087a350202cc09d2dbd002600480fb026602c40b28607086608f442287f1043a3a6402c8978843b04cc0b28607001203ec219823d24ae227c99383a7108a1fc491f81690c8202c40dc8a930a122a54b318325152d01660b28053016204cc303800901f610cc11e9257113e4c9c42287f1247e5d4420b845b2e3e08440dc90d905be0b8c05d8533023201641a287f7043a5ba478a416580a602c40b243258b6e00b2058c133001202c4192860701f610cc11e9257113e212c422971f10d210cc20b845b264e1fc4ba8923f042206e474c82df06a258d4284834507de1eb46f48ddf04ae36521a8c53b1ad90c9630380fb086608f442287f1247e05a492b889f2ea202ec425971f0a6606e419283512c6a343c639835b28750d460dc8c63013a1b54ae88e6105663362192c7f12ea210cc20b845b264e48fc108884705be0ffcb1a8509068a0fbc3d68d5d1aa6095c698421d8a1a39847b540b183ba014c09980b1184a296c62642038a1230e20ccc53b0a6e3112058c133033202c40eec053182502c60ee80530162180c12b8c490406229c4678656840714244238c16816302c44508509108e10442d88c1e83bb0ffc18e8431082e014c0dc8603260614ec614419980a6066460a80531806046c605419980a6180c09983510a9606e431181dd1142229c3f888cf247e5d44b1a862702d202ec0cc839718bd07760298603108e2564101853b1835) (ReplayFast.packedGroup 6 0x4ce099937102665664101c5b9164506ee40180291cee0a2400592bc8367128caa08077048902f6b7c9527017906a637e8d6a82bf188c3e889c308561a944e1815f047904ce11481b3026606ec34587d104a610cc101854b017e1e34118976d108a495c3f8889f03525e1ca9d878907fe337c6bf80bb10fa06141d68d6283532ee45e081a9175508c611889fb02f1094e3458bd316ca35ac8578d3e841f1fc44c941bb84a606cc09987d10d16071c0dd8203017e10ac1078b0b184a11e460942038366080a0ddcafb171606ec0b242538366088e2db85b916b5083e05f84bc838f00e461741bb817e27120d9c1bb0a9604cc3e8803302ea06cc1e3844b04ae4ef44b0877b1d861c3c2ee85d30bbe199c11181c7041e142c28780b51fca1cec1ad82a08447531c76a875f016a1a1c34f41b3836600cc2c185b72ee2198411140338a9600cc3ef423d8a9602744aa83db04b106ee0dd86010382095c33081750866015411e88490b6e20046e78d911a8e35d42688aad021e1624295423d9e5208f40878d30836b06d41d08ed5073e14841f98403256e0bda0ddc1330fa206ce113803903760d044e24133826606cc12992a50b7219ba13ccdc9115a34fa129c13302ca06cc3379371164508a62db86d6843b26a435241b3ab3204cc31181b3031622f435241b3ab3204cc2d8868082f32d1484c8b32826704cc0d982510a9617ec07185830fa208740bc81b30fa204cc34580bf04a208a2118cb57168a2d342368b3284531a2c11385b7044736446808d7508da351a10ed3bd12c21dec76181850bbe516c2858715016a56dc3d487a10e7e002c6dc83c5054209e20bcc1b30a96038c3e8822313960fcc1f883f5043a1ef40bc92fb135d088e2c18623026642d45b041338366152c07185830fa25b4c4d489cb20fa0fc41fa817b026608749fc8229196508763bb9572836706cc101c1650b8d06ce0d987d1038208c40c5819907e222f42ee86e10e022ffc6418905196d07062c19770836b1c3c2ee86668367160c2c3977083330a8cb05418393960fc483e80e30305054e2dc8152830b1f6c9de89610ef63b0c387945b02f251cc05a41639f02058c16c4153803a171a0a5c01d16c904f600e8b44817f152c07286fb12d626d415b8154812f00740b2809716e502a60879718812f025c00e89631309025e00e8165161602fc22285f3017e00740b285610d16000c04b90350fc621649db80a916320e0c33d879122fa4dc41404097803a059405f85610c0604f43978097137e189c2f1841e827b0e2405fc153003a05945b28199003a05942b081850006052c59e8b71165a0c742d88b6f027a04b405f414b803a05940c28003029606cc5a085d116f5052e00e8003027a052a0d9c5370c0200740b281850c4e26fc20f812d029506660c296ff029506160c28152832300745854153803a054a0c2c01d000605942b080c116f218045b28185168a0644313853716e5061600e8184832323cc45481910a12599c57a419191d61fc4b1a88f3115210c42848459074e2ddc5918b570daa26aa0c2c16502ee20345b9417791d224ac5a28409170102fe5ba8b5d017e2d4a0a9c1651615052e00e816500062de400e85a0827b17e43d993b7025a518430f844d1f020454749855529fe336a056c115288a01b40a9409782ca007404b80ad0cca084400e813d02ca14dc596881b0bc62d4a09ec537030902b629b8b3c812f14dc57c401dab32004e04b834b012e04f400487df012e06d40e0801d027a137c00480130a6600ce37d821d0fb6568a009c6072e3e432c31388e911d6495c3f8923d2ea248fc01980ad1f22205c00992ff13c104f60a580558a6e14c200ec097003a01543ef800880ab06640e086070c4e23a447592570fe248fc17281770ab6354a00ec009003a064440a833c803b025c31182370c42064400480e5000e052c29982030866181c0e08055044602740a780fb047a21143f8923f02d20824b9281b327c60074366813d05be156437a42238a660644004821d8bee039437d89b525ce179455342038866070420b8607074e5c64b0b976e8323025c0a585330406027436a95d125ae0acc0c842039382052a0ccc53b032314dc1ac414b8c0e070431388e911d623cc92b87f1115248f491f9327034e05a41d38209013a32cc1498c82814b125cb1680a50abe274204bc009012e1f6c0a586fb12d6152c34794ad043a1984a76414b8012025c0dd814b07662ffa0a5c097029600240dd8c41001206ec0cc8191185d06660cc9240832323cc4548202829700240dd825705c5025e0048097084a052cac484031cde1f7a0a5c009068200e41d981910636310204bc00913860ba41298c410296027404b838f2efd052e02a8009042a070411080a5029508564468d41086e363a0a5c1e7042a5de4301814b068908566d385b71b65052e4998801125e052c69a8dab0e16102a0a5c4d11266200449788c3042a16dc07d8ba9029614a405d84ab11c1029624b962b2c5a187423882230baa17942af83f107fa0454052807d2da90d163018e2f0f7e2ea4204876b1a49094e1a2860304a50d16bbe8039068a0274193860306a2189a1c7c497132e58b21a8c53b101a373a1a2c03903820d141a8860303820024313853302a6055408980bb01ba0574b84976e86a323ac47987f11152))))) (q (q (q (ReplayFast.packedGroup 6 0x17601980ff00ba1f443ae405d81fe1f4402e966100ba03fc0e587d10ef60f042238eaf2afa4b04929405d806603fc4d0802d00fe1f4409481db01b24d7c07f8033206a0474099805d00c104ce08190e7035a150c46b8b0e81b303fc06c83d717fd04a607f81cb06821f441ec879902661b540dd88030e561c3c3d487ab0d1204a2099c0d901fe1e6401989a1005a01fc0998c6118ea3ca442287f12c3a2e3a099c79918e6235c5cc40d980fe03fc3cc8c25006622d203fc0ff2192268421196a503b6180c019802d088e4d6403f80d9184a16e4030c11d0c6a018459b40d9806604745ff85b9263e21140818b57087a084c19681b71d125b04587407f806603fc08e81331342111c21193592192072c3e8876d03b60a7c1b680d91faa02bc250807e826703fc4d0844708464d648648623163903fe07f803312da04ca0afc10705920c7c2e785cc826700cc0998acf026600cc07f815f0f6205d6111802c82bf00cc08e8133057603fc6208b651b1a2d7c0d590e704b6076a099c03301fe04cc5258a7502ca2ac41d7858125fe2a7c42292470fe23ab453041338066057c08e813321de114c19090f1078a320a0afc03301fe0474099815f000a096c8779703064606220afc03301fe04cc01681db21ce431c5a281ad184904ce0838105184903fe0af87d107b61b540ab81332cce24a41ed812f01fe1b541a0831482af1de43d44133826600cc0ba802c82671f440ab8033005a057c36a83db0fa216dc3d48761026636420afc0330fa2057c00290bb04d61de438081bf0fa21ea41d380332e022ffc0e38c771fb2319a0e3c03308262a3409a8c82837f09ac38785990c361b3c20382ec82bf1f440ab977f006600b430087d102be2c6407c87610e022a346418c9d0a7e041c19083a91146042444f858b100d057e019802d02be2ffa0d8c53f0521057e0198a8d193a1c5c0454157a77a1c3c76183c70ef6112c3a9894d0d9e1cf2099caad18910426209946281af1114a9140a58dba17ba019c03326e200ccacc88f080cf02fc1188cc080ab4b5c47b4033806602943e98d5d006604cc04781a901ae02943e88133011e01540338003017e00cc218866f123a0f5434e40d7814a10c40198133011e1f4402a8067000602fc37e866f123a0c744bb889f24ae035c97f890881af18dc2df8680814b02943e88133011e01540338003017e152c01981570daa0f14ad1873100521ac424440a59a7e04cc04780330352019c0528033042a1f44099808f00aa000c05f866f1b1a247434e80c1065a0b241088ead106e224c3d68dc8814b00cc3e88133011e01540338003017e19bc0d48d8d123a029448482131c7609e442240a580aa019c00180e30a9618dca1e8ec113960fc40fa80cc80cf00cc03387d31aba00cc03387d301ae1f44099808f00aa042405280bf1282055c87483db2ba21b5404e92ad0f52056c96b872b11ee1c046e889051895055e019891e81af035c084c03300aa1f444a08133011e247c87483db2ba21b543d487ab26ce002cb09406780aa04cc047803300ce035c05289090fa204cc04780bf006636d40848d3e814b58ac20080a481af1f4402a89410066188c73e85d50ba6035c87486a480cf00cc3e88055128234fc099808f0352247403381570d3a057c108890904f224020abc6230439019e099808f006606a448e84191a7e0b243e88055128208546da80670d3a084474c8dc91b1a20dc3d6955c80cf00cc6da891d0066015403389092c36218469f810f087a084c099808f035209e442288cb047e1acc0d3870b00b232aa02ac133006637043e98df6806700cc099808f0fa201541ff81c71b06000c13580bf0e0235ac84c8cde80ab00cc099808f0fa2015400190bb0ef216643d8826b2c1a02fc38083fb085a096c5af815702f2062484c848082af104c3e88133011e000c05f854b1616304c6128c3918a60c74196817311ea1d243a380b52b462ffa02ac0330266023c3e88b79036237041d78d571bc602fc689887d113e228492b87f125fe3ab462b825117d500ce099808f00aa0ffc3e881c71b0610f413587011ad6043c97f8905109235ec43a803304f6337a02ac055048a1f440ab81bf0c361de43d8826b0e02096c0f2803303ce083c6988bb91aa60cb41d482d104be5744641420f841e4bfc42287f12c6a4264687420fa1322eaa0f3cc3918a6304c6128b8b0752083cb1a41e585c6181c0f28bb91a9e354c29b83e711f1079697f8905108a2f8cb498dde837f055c02a80c1048a04cc62b8d570f0e06fc6f1803303cd06fe109813325fe043c48288451092495c3808801113e4ef447d8d9f1bae12e419683a908aa330418183db013a38a43fb415780aa09140998dc104b631045e98d3f066236ea02ac24502661f440f280551bfa272c1f8960d2ee10156129861b0ef206fc02c805519062ffc0ab8cb684a7315c6ab81e72dfe5dc20f3cd13063a079c6cf832f2779079e4c08d1283cb04cc3e881e513960fc4b068dc083cb09143e881e50c361de40df805903ce31dc5fb8157194107960998dc0837f58341f8861b037e07240f282330baa0bb2122c1330fa242ec32f9667163203e4a3093b712521d8438080fb034e43a46cf8ca511ba378c44588010d6508f61f9977484630f5c36a95a30e6200a435881ba840756643e8935f0405) (q (ReplayFast.packedGroup 6 0x1f6c014801103c600cc4b680ee811f00a465f8b8a80230044014808f0b5a25b40a98b78811f00440148009025e599c49482f5011e00cc0148013151a0c9c868408f825e00a4004966712520bd40198ca880230044014808f003a025c0a987db068202fc078408f8fb600a408e9101011e02be53a81071849023e01487db023a440403dc105070d004601980290296023a001c0ff0052000c04b815304a2152c071807b082602bc00881850c06315c35b8d9e815f104c05787b10c0601ca07fc0290006025c3ed8341017e054c128801d00f603c6585817916f21c0413540af80521e1c8b2889f0b7e495c62892ff1aa1000e0788002800b4ae40044003800601ec057800504b60c946244005805200243038005166615bc52540af800601ec2098029248e1ce40338601015e29d46268c250a8a0a52057c6010052059420983410c8205b4525400588260ebc65f8699065200b2001c341005202bc30d8779000a000c00485fb0fb609acb0683f111be117c356937303420584a0b85ae815f00a405780092e8502be03d802d248e180420980290362019c313930311d223cc92b88a90a1211641d380af14ea0c8461240af8fb61f1411d844b0ef64ef44b08ec3034e06d203dc02901fe025c09a814d00231de430d82190f66155c8f985a509ae136403d8011015e1abcb9f9092829b00a407f801d00662d7a099c029006604ca09ac03301fe00a4099c1531b8103c6078896c81ff023c2d68033011e05d4078c44d0c3e0d043d9802904ea0022077c11d22020ddc0878c40811f00cc567802912d1000e0148003000a0022039c0290b7e314c35b8d9a80cf10cc0a6403580524a9404b4033805200d401982b1012d00ce01a803312d900d64d080ef0fc600a401a809702a609742a58066806b00cc4d087e3005200b408e91010b7218d2019c029206a0022014c029006a023c0398033006a30bc06cc68b0cda1984bb24033806600a401a808f8352023c014822880670ee406c803500661f4407f802d0e7209ac1ff870101e2337a07fc5b7006a35d206cc03301b21a2c336802d0cc216c40c440f1863e03fa014c8bb006a00a401c80f0805300d45088b4d006600a44a98cde805300d41ff82db006a03643e8831f059235c421e810301fe2124380887506220a2c64983d70daa00a4a3240f1806a30ba077c3cb0d15036601a8033157101ce01a803880bb0a643bf83a080b703a41194035806a016c02e803304521ce201ac05b00ba09fc02d805d123a00d402d805d0cde170c36b403581de1f4c06c805b006a01740788de900e61a0421882c9063e041c40e8821104a16c42de88711192229418888fb10fa0ea4589407380ba3a8c48487d3031617fc6d283a92cca01cc45240f181b2016c02e80f1121215b4099868081e303bc3e980350832016c02e8135075203c46d241338b7a1b5a078c0330fa22504114802c81df016c01a80ef0b3e03bc21f87ad059200d418f841901b2016c02e87d101e224242b6853f0e1656d4bb3815f10e625041f5827881e303bc34d803481df016c02e8dc881b300d402e805b123a38fc34e4073904a207202dd66d00b605943e8958d1645016e3e8805b00e65634b90405ba48e016a039c7d12b1a04cc02d842300e600d43e8967526b210b41eb946f08320c7c06c80ef0f5a1a6c61c832d0a7e1c2c0af40ef80ba180c019811d0a7e13fc88283ab1872364c0418cc681b3016c3e8958d28de017406c8b8080e7016c3e8946f18e600d418f807300762ffa06cc035063e00ec585407380ba331202dc05b0066080c0168e5d00e62bec2e18bda80e7016c0198203005a397439c80352e42397406c883d10da03c43d6843f00e603bc099cb330b863402078ce5d00ba38fcba640ef87ae106c019831f0592030c0c782eb06861b8c12f90cf228e03bca8640739c7e31ca02dc03500661f4402d935f00e61ce40788c25177200d402e80d9106e495c9838d5c81e32e6406c883724ae35c45ff40d9ac3a3ab459940738fa24d7c0398c251772017464284412f0e2d12039c7d126be2e643e88073215e250a039c5b91615016e01a805d006606dc016873900b630945dc81bb0fa2250466a80d91a65016e3e88941006a017402d8b8b178e084c6b8884517de22745d5405b8fa2250401a82110836016c03987ad01e220dc92b8d71187204cc60940f1ac3a58d4687407380ba01cc41b92571ae2317a039d61d2c6a344202dc41b0fa2250401a805b0f5a10fc0398c3918260cb407840738c0a155c2fb841b0fa2250401a80331ae2040c42288490fe22004b0e828d2f0633ac05d8169065a15ec6688d01091e0b1c2a3811d285a1ff438588130ec201cc297405b80ba317c01a805d006635c442287f100b506de0db839283771a5466941b78b060f6402e87d10376071c3b686fb17321b540db9464838f00d402e81bb17160cdc5f741bb806a1f440dd84212cf61bec1fe82fb01760a3441b92571ae2089a0ddc035037616dc68041bb91ae089a0dbc65b0f5104ce16496a282531bc408b952f0c5900d601a81330b8604a201ac05d0066284401a418980662b8a099c033149504a60198ad88057086c214919b0f3600ac37440ff9ae2040c21e887681e30b2448140d987224b7a02ec05d01fe00cc03fd59912d9018617b82f90d1a0b4c02584fd01e1) (ReplayFast.packedGroup 6 0x3c2084c013005a0424b16962b2d5a0fc408d85fb046603a406094788237025408180031bca37e4b618d5882130254009802d0006316c0018c5d271a046c081810906461b5463280d929ed046e001811a8267000c62d411ba91e495c44f91c31a2d04260018c5d0fa20cac06c81031c0e227c92b948f18b5040e0018d1681ff13f4a8240cd819a000c38440f180062ff206bd4e910f903360018acd153a0c745574095ab3200be04a863b005e03061ed80ad8006330a017c013005a00bc04a815b2c560ff4b1696ad085251e44604095802600b42768013005a00bc3c08779089e056c3be879b248e10a408e822b102602541ed87950f2e02b406680c108be08b410285d30b4e3a5432c40ad8852086400b833f28461c4c2a78728812b000c009802d1026203c1058027012a326c06b402f802600b43fa811d002600b43cd822b102622bc0178003002600b43fa879b0456204c2d588af2c3e10a422f80ad00e2082c1ed83a710c2035e01c8f7d0052000c06b40ef8006376a071c003194d0366001969081af023c62d40d3800634f461f87fd1b8d03362148219030e05ec05685eb0dd1030621485d50abe22c417e40ad830e05ec15a40a99e6201a204bc745151d023e0018d851b46252c084407587b60b52009c0752c0a004c690803580ea565c03a863b006a01d4b028013185e1a8c6b54035806a01d2010c003004101d6009805b00e7000c179405b80063612019d437049200ae1f88fbe8027004c31d80031ab2004c31d800300e6004c0478321005637e404b8d17059202a42fd810719ee1d843b58da30892070c1e38033073e06f403a805a8153000c0398013011e00ac1908df9012e345cb618de4812f000c30587ad248e4ae46f28def0aa65afc97784d111960fb4414402b800601cc009808f064210c41a087b308f64a9c30f844d1bca336c3ed87010f961f8401582c91a2d023e00184651b8901ce00980678c7600e60018ae8803b0c7c6784013802600743f390730c66351c2ee8549033216cc6a9401d80063564009c01d00261f9c8398633189217742a481990b66314a009c0130d46007401ac7e720e618cc56c85dd0a9206642d98ae2803b000c009841315d2316c190860d020628147a5808b1092368c43a8801003a37e401a803b1a2d00d600196bf12ea37941638f3c803b000c3e8938b0e0227246ed4013ab32004c00e92470052152467c86330fa234fc7588ace8053000c6e2401d802631045678d3f08ee36d2009c003002600a486484691bf1004e001801d0fa200a42118e6b2a7e004c8648df918be35746f48df11b4a5514109860d0206154ca5880bb108a21344618ad70582578a00ec0030c12047401484231cd600746fc8c5f1bd237c427f87ed042613442a98ebf2a7e20a43778da4803b1a1400e4029800637144d28dc8803b000c8648df88027000c575868515d1004626885288013152c07286fb13b2054447f8113019900161f882488007000c01a89b8800700d40018b450052002400e8738800700d400180290c02054c00880052b322d1c5788a3b2c4a14fc3138b2711d224ac3b68734802300a40a980350006004451d817721a100460098005005200440a98039001201cc4e780970df6019c0478029001200d400880391a6211240e183c70a7e43443e788eb0ec21fc41cf8c83051a0fcc4a74097802200e4014803500ce023c1738d4e811f00d45dc4073806a34fa002c035038200145a24067956200d60148013053a019c0b28013002200e4014803500e6023c0a9854b015a025c2fb8409125e1fc47568beb01ae155c23a81cf0aee034c2b28154812f00a42df8409125e1fc47568be6811f00a404b8a6080e7019c01a801102ca07749528950806b019c0098605002200e40148035011e00a4204892f0fe23ab45e9403580ce05940f1801100e600d40338013002200e40148409126e22a444a8ace80e7019c0f18013002200e40398937115222545af4067802600a414e801300ce00a408d8b6c80e700a42044067805200742b580088067070ca1c40138066078c00940358c6e152c0c1403380062e040018029001200741808738802300cc61280330052004400e868b185e00d40398067006600a45c580979d363ab201ac011005200743458033185e01cc0338605006600a4008808f006a3102047c70b02b101ce019801100520642033c067006700cc4dc8033005204f400840338052477401980290022007434580031702361c4dd8eac806700a48ee803300062fba019c02923ba004401a843d0c0e00a400e868b000637245c08d8708260ebc0544011802230940148033053a0044033c00318bd00ce0088a74800b00a4002401380060d22008c0290022210c0018d5d087a00a42b8401180222ac401491dc80232bac001c0030072004c06c8010802700a400880330d16004c00183ff0fb6127a008c0030072000c6178067005200440a98097003a000c01986070fb602fc9c78b4d1b061adc3d88d628023000c0088067800600cc6b54011802230ba02dc3f300b50046014846e800700440b287db03c6000c1a080330f66019c10d844d19b616b4b33896d16324edc38780bf02c5019e0718003006600a400880c100ce459445087f11d5a023c5c58beb0c0e1ec412d807281c700440f1803301c604cc12d8b5e81c7))) (q (ReplayFast.packedGroup 6 0x10bc1018321020e11544528825034a03ba004c00900b306fc2dd80ee8013016409980090406166c02d81c3011600a42d6811b011a040c178831d1e39023600496ff03821704077400980b204cc0e1808d0012157c0e7808f04064edc08d870b0c3a091c07583750efa1abc000915707164622075c61d0b4d023e30e82a5255a16ba046c61d022a074a004c0590266080c04580290c3a00240e183ad011a15dca30824702361c2c05686d5011e0c3c39591a9055a4ab428080ef274a09fc835408fa8c2080c08d870b0052070c1d6861d24ba023c43e810300fa089438c8134811f183c01481e7082e070c217889f114224ac3f887c32a761d840e08557282e1692046c0590266080c045802903ce0844004808d02360a8c38580ad0406048c0e186d50132023c15f80eb22f24ab48e5906b1c4e46fa047c27304de0abc02d408d81f22c6438781fd015a0264368827701d500260458059026605e43e881c300520eb400481bf0c161dacb2b83e1052100263e881c300520eb4217808d011e047c2cd805b04060cb43858409126224dc454810d100a040c00481f501de14d444484d1071a0c14ab0411f8c1e070c01483ad03ce105c8ed870b0405023e3b0861d075a10bc0d3808f03ce38dc9d381c0811f183c2cd805b0406104c328408d8c1e1f4421795c9126e22a424181e70b36459402d408b8fd2022a02cc08d00b2022e9af80ac80b302340f1808f02a2070c1d681ab00b2022c0568203044e0f4436a934511de0b847528265229d022e0e18151075a10bc08d92cf24ae227c08f8455082e022a08fc151023e05ce0ad8102823f05440e1811b023e06ac1d6823703c61094352826d0daa0f44477809311a6453a08fd2cf24ae227c1d6842f08b2120c045c41503ce040c28f80ac80b3023c0a8805b0826070c19681ab075a10bc04680590f72022c08f81dd22ca1a6444f85cb0616080a045c16902de05cc0f381c10bf2096c2cb81bf0206022c0adc31d0405047e49c811f1276246402d8413065a06ac1d6842f02b620cc4228887114207e411c8e6d071a1a8448b82cc82b7016c209832d03560eb43f888811c920d3c12f8675039606fc0ad820306d2227a0e5c3ad0b6a5b843b3874c82b7583412d820307fa070443e954b0206395c0f3405982a2016c20981c3065a0eb4217821302360a8c967805909c6211492b81bf11021fdc44f82cd0396056c36a86a4839705a40b7817303ce07042fc925b0b2e1d2416e8102811f070c014803900e60eb4047415b8c26190c3b096cb1319023e01482030642023a046c2370fa21fa4046815b038e087411480210d72072a0adc7d1005201cc02d8413054102363f487d102a2070c0d587db0236184c0ad947f011a0c1c10142278b02040a013c16b0736009a0f2c4d10b250616aac819e82f31f6c08d40c9830a07940648178830b031c061818481cf0b6c11380e68583138465d804f2f110aee0648a9a856f17d41d18fc0856b504c3174175875a0ebc0e5416d856a05d421f816c856b10d4218816285671b54053414d8d921b3c0a641b983720c840da42b1818a031c5d542af890a040a151c7ad0235095e2b48256844b18741128246853f0a7c26584c909624222150c6110d6d0a7e4cd84cf0972488a14ec5890b16459a135d50106e61a0c13541f3a09e414c25f905483d326740f981e920b1068e96894d3002e002c105820507a6068a14ac577286d0a4e20b8384852310d44be428d8eb65e22144c16b2cfe009a140c3d10f5109fe13f84bb095e487213fd227098e485213dd793098a12e48fc4279ad9a12e42679200843f174c73e4187843e18642fa82af030e15dc3ec42758fd63aca12ac81f01862eca113c81101862f920d4c20f03523ac4113413d8ed61c2c67b83e926b9042609e826d02123f2c0688eb904a909ae027849884bb0be412cc54925ad095e261929f1155094e2c591bc848b183c1f1423f83c60884b4040199236006211dc9d502a5000e00190068467000c4bf405f8006017a118c00318b908b60018eba8457000c7be4229800630da113c0031661088e0018a26843b000c56142158006308a107c0031685080e0018d5883eb000c6f241e780062fb20f2c00315b9077600187d483b7000c2e241cb800635820e3c0031b15070e0018da28383000c6f741bf800637ca0dec0031be906ee0018c2c836f000c5a541b5800635a20d8c00316a906a60018b7e8343000c5be41998006341a0c8c0031641063e0018c908317000c638418980062f420c2c00317c1060e0018bbe82f3000c52f4177800632c20bac0031a7905b60018dc682cb000c6f341638006356a0b0c0031a31057e5d796bf1789056e3098433075a06ac271930907c24dea0acc6f92d71055e548933a82a717d493f809482a3000cad98dc4829b1ed43db80688297105ca02954a827b09b4212928d113651da09ac3f12921046e0018df8821310941e7968b1cfe39a43658339021503f62fa8ef6817b02f4874405580060154ad98de50a9603f466140598006361406c898f1b45015626f95b30006330c0018ddb013a0164ae886d52a82015207ec8bd01fa0162078c00315d20256009802d09da000c04a8dc48057004c016962d005658aa04ac013005a13b408487db002600b4084861b211e025419981bf019a055c1d383db011e) (q (ReplayFast.packedGroup 6 0x18ba13cc5f12d2d060e2eb818284a7094c8aa4019898a006213bc4c7003109d6261801884e714d400c426f8b760062136c5b30031099e25d801884cb12e400c4261896e006212fc4af0031096e256801884ab12ac00c424f899e0062114c611045107a614e81e881cf204407340eb8d2e03aa013c449004d06c609181b0830f11241444109878604220bdc17b030d03c622880f080930fcc024422fac5e08ba11dc1230475054e0918152812b048c04a424782a22b3a042c59d010908ce33e932e8457093c1304229887e0d72112c3af075a321a0cdc36f162d005e00b819a815f006413d924504f101ee03d80ae82eb089413387dd0ef2556c0ec9283115d047e0ba811e844f575416242258c3608764b08008831708cc0c542158ee621ba109c58b0b1245720fed15b0b1a480a0f4d1610b1a48aa0eec105020e2fca0ecc6150569074e0e787eb0c26074caca81d9010e10e400c8cb7151a03143dd41d98fd6074c34995e1172d074e282802c839f170400c4083810600620e5c53d003106de4e48018836309541588ccc81cf039c68541a786465d2a0d2c06d23ea4e840ec4189840a06220bfc019034a4bc425a413d893a006208fc1b1075206da077c29f003103b650e8018819323dc00c40b788fe006201dc0b70fc9006600c80c91aea03bc01d80ed1d5a2f6a077d59916d90326ab480ee8077032441b92572b3200ec5a4959901de09d409e8b06807703246ba80ef106e495c01d81cb04ea047c1e687eb0f5609d436a8bf8823f1d6c0bf403b8076073c08f80ef0fd603249af8c8a823f26840778837119209d462580870a0a311460d96bf14dd00ee41b9257039e268401d811f1b224b3c96f8ada823f03bc3f583b50f02268407787eb019220dc92b8d772a3e069c27a811e839f03bc3f5935f195d072e7948c6b1b2219fc6ee417f8b6a311a0bbc52d0f5104f6acc92ff1675047e30a83c10f0216a4b0f88af0bd2073a064c0c901de0ef465940c9906e221492b80ef2b3236445b680c906f2047c62492cf1bb90326acc8b6d01da2f6c0b7834101de374c0cf85b51bae021c6e7959916da03bc3f680ed17b62684aca8ddd15b24b3c06280c91891047e3f6959506f2248c4d08761005a39b436d8c1a81db006407687e926be05da076c0190fd618cc2a480ec803300646d640ed803236b488d80ef0fda03b49af8bf881db351c21180ef0fda119c2218d9100761a142fa8ddd0fda03b470b955b1b9903b63f684d11c2e1c2c16595d90059036687782b7229900ee28280ee803303bc00c867f1b2203b40ee803b027a017c1d68bdb082e49dc3ee8451023e04bc06c871f07a23eac22a88a10fe22a0ca5c8cac81b303bc00c80ed03ba00ec08f8d73005a11843808bdb082e2b640bf8d1d01b235b20bfc01901de1f7458c876103ba35cc01680ed007604f402f867f1b22242c1d8413d81de1f7433f86170f66114409e811f0436113458c812f049224a43b8896f02fe103c21582f51f5603bc3ee8b190ec2072c6ba413d81de1f741e9871f025e047a076c01927be03ba01dc019134a03ba00ccddd01da31240ee8ad900323404191803b1a8d03b60ee8ad900323404076813d17b6587441b8871064656f46a3413d83ba2b6400c8d01086a381c19180ef08a2054c5b68977075a074c6ba40ed81de077456c889f1192015c6e796bf1a8d00660ee80ef027a00643e88d7501da3124659826d07a21b549a282c500de1bb4050957f06a503b60f480ef1a8e3ebc42287f101da2f6ca5c8dcf059e32ca076c1e91a8e3ebc4248801027a35d465980ed2d7e373a00cc1e90032373c35e8d46803307a492392810032351a023c04703f30f7483041f39e3e503a09ec1f303d2114407781dd027a054c5ed81fd18921f9c0fc41fd83e607a42098613140a351a0fcc0ef2afe0fdc6c888e71ba507ce0f4845101de077409e815317b61f440f98c492afe0fdc6c88dd315321d2403a8cb283e707a498384510fa207a407781dd027a054c5ed88450fe252e40fe8dce827b104c0f48435027a31245b683af1a8e0c84a9b413d83d210d40f987d116da0ebc09e8bdb03f203bc0fec5490df625120fccdcf018a242c149413d83d2077407785f50f0a556c6a38d91005a0c84083813c83e707740778b6d03e62f6c3c28d91139e13b401641f3886a32d20f4cad903bb56cc07741d38e1a36420e7c7a505fe1ea20e5d57f1b22193c9db41c39016244c53841a583e6069489f84cd2281069626384c1229106661588bdf018634120c7c4a3002a005c6e1418983d2017a0c1c5df0c5d038e07183af031d058611b84510246008408e810502c206e4877416188660584082823708a2048c08e83af21e208ac0bcc3c500110586a4d8976823f4f7c5ed84170cfe49dc6e78c4929aa2b62017d5a52c0a00ba08ac4d10595043624a890d092503ae43293d081b3182434840c9932203d485440bd817a06d420b8182817b104c20d8188813b3cb40b0408f820a041c10a4009811e00240d080ad00420f6c9b8802901b202461018321231d023e01c8009034202b404795d107661b5487483db013a219c05e88bd0416129c04840bd81de53b447b408f807200240d080ad2ba21b54874809d017a152c96b827d01dd023607a90b7056203240cc400981160024014803900e6016c20981c3075a) (ReplayFast.packedGroup 6 0x11c386935700d6109caa18067006613b4741406781fa0d841aa83650326060473c84272a86186406a8831249a092413585f5043213b439186f30192063c32a84a0803f166c2bb8295034a007a023c05f008e02b4041812300d6446c030905e808f096402f804700ce02b406d911b05560f74077918e816f08ec01c4047951a09640708143008e0514125404784b20384023808101b6050c06780b7028a50da05bc5f508be07c4120801e808f096402f804701c202dc0a1c18b04a902de06d911b0bea0aac0a183dd01de4182023c05f223600e4035825d08521e14023970d016d097688d970084b3096454680ad04b201ac02f911b00c2020c82f4259815a18642fa9543269e1f641f8811303e20104add414382860524125943709a6117a0a2c14526ad09262fa840107f207c422f40338bea1864019409fa0ee41e412d907a80d701ac0368e192a3a4d3a035c619286e092403583f1013d095688d802882ab1124b1982a7001e0104027845d02aa1c8c0d980c884775694546422d89da2b9a0d3c26504c2095482f9197289a464200ec1a70039089611d801904ca46ba0fcd06100324682000c381000100f601e848a83e747ac12a91ec83bb441c12a9108838f1f4431484e4833726642ba86490336005496441b59c061e842e4864d1331066e325848d09b905de130906481c7236433940598ba617540bb400382ea000c02c87d11d8618fc02a84a1007200b408e808f04fd01660ba80032cce1f6c02a8039023a023c880400380060e9c1be80030342038c3bd83a70fb65842001d667005210140a98003017a080c099805926161f4472a41978e16041c9a088cd036d030e06190d682a706849ef805e826f099412a907682634dc4053412782c204ca046c08d007102a608580a8823f047c0e383ab0369046608e808f21dd018638b8ca880a7006c08c805f039e32f400d812300c2014c03983dc80c317c40308123024e4e54016412780360464032c26f00bd018600d811900be014c093813107ba32a4b96875b0be2048c191826f005a0a342ab819700ca0b04088835f2a92018463941318036046402f81cf1979014e029801b0232017c041807720c1049e08c81230a9d046602980770036048c08c819100e607e208cc01b0232048c043812a82335c2c58b405382323b4402941198036046402983a7024e1d6c09892d706e20444390413180be048c65d812b84de00b2093c01b00be049c0e78ca2824f006c1908b1108a6014c03b80830fce41ba08cc19b01df089405bc19b192e0eac64440778246006c0534053856a08b200dc0b700ee014c00d8123251e3eea05bc0531f6601de0a9801b056a0a94029811900ee048c2a482590e3a04ac0778127016e047409b40b7a7b25334824904320820c1c05b40ef825603bca6681dd206104ae098812b003207cca6690a084b3046412c81310032093c86a42598232048c08e81dd03c907ce098801904ca434a0f2d04304ea411a0a9c123054a5c0415a85490246006c94782a502a6014c08c81e50e46077416382b683cb048c00d928f05f2576c148411983ca07cc12c854902460be408c93a483cb262c12e81f2826f07940958136858f32a41908c7b018a2e3a09bc1e504ca04c4851407780ee04dc00d829183ba0a420f2c0ef024e411412a904280ef14cc15a82a502a6006c0ee854903ca155c03b41e5856a0a9402981232e02152400d81dd0be214cc0a9857b0af2541c17c87252bc201de2318076826f006c091811c81df40dc12a903880ef32a45cc876f196e105ca5c80c5106e20f44648825118a04eca6a8c0109a20794307825f0a55014e15a82a502a6006c09181370fde0ad42a482b50c6604dc09182c700a604dc00d8123058e4d4403b879f01dd0b1e01f940e826f0ad41528153024604dc01f80a31da22a4215fc2bf221609d488a42bf84aa098488740b7858e02dc63d4137826e006c0ee423ba0ca09548314137856a0a940a98123207e04dc15f8549152208ec00c8265049e442c968910e8477539c4928649259208ea15fc01904ca093c88691132232012ca2580870d510ade850827521490a96acb82b484cf004c01640b381660a9211dd0f504ce43e20f9c1232e01046608c8f7a80370adc15a8123047639d400d81f284770adc11d809b057e0ad430c862b0daa50d414e851b09250ab6249829c8477048c15a8619057e00b431582b704760b2c1908b8f18f603149bb8157286a0ab2165cc77056a08ec5c986190c5632840628123057e00b415b81070596055ca1a813d03e6428a165d37705690b1e651832118f90afe15a82b7038a1f9c14942b7856e0ad409183db0fce14641fb85d5197a125c136c26d00590ade15a87e704161b4c15a87e707ee4a6c9bf8123005a1c5c1368ca2807717c42ab959d007617ba15ad599055f080c1908028855b04f485e42a589e61372129c649094907b683081ed229d06460418190840324ac4388313112502969db80f91632518404280a4818303040ff82012b663b4412942a1915e556a14ec29d237a09548d942538fce0a4ca1a802d1dca1e443cb85c904a6018c14e429f808a043214ec26104ea46ba149d55b0baa22bcaa78282852343d412a90f28513041413fc13d21e909f606281050a7204ec410882324ae1fc41ef8f7284f718542d387830baa)))) (q (q (ReplayFast.packedGroup 6 0x42f48df90f50612216c06f9185055245c2024c04904b638548da4049a396149c87c402f802200bc36a80c8805f15342a5817904e24b5c4928fa70589009e96b80c880234ea401380112d5d009e013854d094a194ca1a93e9275205e41ca82bc804f4ea42a68027028e0c3c1014027a7521c9c00fc2c3002315340bc4005acce178c008802902e605b403c802700be00a4008802f11aa046c1118103040606fc0fa84150c16012422d96fb00ae227c0f387690ec624ac09680051cf21f0401c801f078a016c38280c7075e035c37387af11fa3a9c8d24049823600bc46a81bf0c1600440818203059200a420a802703ea05b403c805f054611243e88049025a001473c8039003e0f14028805b1c0e031c090889f1142229406b892b10d6209437186e503ae013410087c30d8e085c3b48763020208aa026c7010e5214cc04181408093040c164841503ea046c15181e704223a6472c82ef015a20dc1d386e30daa59ac100402780f200440268039003e012401380830351009e03c8011009a007c024802f005200e403980cd271a05b422d88a100ba079c00283c511aa112403e802700fe55041628e61013d01fe1e285f707420e7c11e8297067603a411a8195044d01f6101802f00f20044014804d007201cc066938d02da007c024845b114a209418c877f022e041c09f818d0271009e00283c50bee009c1d0823d052e01aea86828e804f00141e285f7063207448f2950d014208d4247804307e6009c37b96b280bb3cb4081401f819a00e436a801e80930044081804d007205b4014807900e6014470388a5104a227c43888a10fa2033402e8b8102c6027416481e70092020c08b8107027e0c5c299837a80bb56f4101405180b60ebc0d0404d802200bc18c854b009a1f4435281ef2b460f1436a87a30dee148c3ad965a809b00a400881030406189408d4049800a1b541e287a8804f0014224874f073a0e7c14c81cd00d202d407486c4802301e40178319011201ac01c812d00ba017c00886f302161be4014801781e6079c02d83af02de02b491f83c509660a6441d8081074220d47b2401180f200bc035803900ba017c09681e702da022446a80170a6602b436a802900b605bc91f88370fe2232445091650fa21cac3808027037a0594304813d0021009e0b7923f106e2324495860f0f8606fc0fa85890021005e03c802f00d600e402e805f025a079c04488d5002e002c06e82f900a20134021817f02de016a00bc06b007200bc0448449002e07440e6816b06d601f42bb80b905f20bec0a784db01ee0fcc39687130c921dfc3589679050d005e03580390892005c08980d1049a177c2ca401780d600e4224802f00ba04b4044807911aa01fc0138017133e0e841d284030092239417b94950afd005e95780170e5a4ce435887130c9601bc24a80ec802f5dcca4b944b049a005c2ee85d30af5009e03f806b00721964013856728e9009e2b3802680ff01ac01c802f00ba23541e286d50e5a01fc3bf87130c9602441618093004d02469578085892a0a7203fd619030d017604483190a9617dc37d80e5136a20bca088515078a05ac02e406b80f2048c014802f11aa00b4044844900fe06cc09e9193064201ac0dc407f824600bc46a802d089206cc09e91a3078a029c0c8906480f300bc065807311aa099c05e8039056a00b40b6811b0052080c0e5870b020e06dc46888a9104e21e422d813f1ce6077c040828b2d6101ae1d7820e80af182c21a924b2b9100be03c8039019607040d0802f03aa16d40df402f80f200e4017806b03ce06842f18029038205c402d819f075e015c05640798246178c019402f8072040c2f1802f03ce10740e082030592000c08d82a300520c7401481e70422080c21f84492c66183c38580550342552c0a58837074e0802017c2030006046c2248005223608bcb19802901f606fc18e82450fa20f140d9802e80d708bc089856701c210a473e86310ba6055202bc3c5224900ce039805b0052015c0d081c1001201cc1d7803303ce08fc033c3c5015900ce1d78033001200e400283c50121015e00480730382016c001816d00e600e404a81e7017a0ad4b1a87f1114200a422d87d1128209b2019c073007200cc09981c100b6079c001811b2c6a20dc92b8faf040500ce0148039012a04cc01c8161034100be09e8013a3da421490240038066004c02b800908a2000c10f821c8027004c01990350051004e01c800902ea00bc2288003005a004c09381a0806700cc02bc00912ca00a2019c02f0266040c004815b277a0cbc101402f806625b40178033007201cc04a804780060022019c44d0066054cb1580548067518408987db16324edc04280f90e1e187c10d87b300661f6c0f18175000a094458c93b7094e187c4b086d507060ab2019c73309f500be03f873322361f8c30f821b0f6617f40524005800a02b2015c21303f9007e053819120bd001602b911b003e02b401786190bea00ac0bd934f08be036c067815d0009007e056804701fa06040c9801f008e03f40c0870d084e550c02f911b00d600cc033826301aa01e4a1b80fb016e463c82f81eb01b102de02980ef229e29fc0d7822c80f3446c1218079016e014c07790f123020c1453d40efae1a2a0205bc06b20be020c05b4067806601ac02f911b2e02463c0fb905e8067) (q (ReplayFast.packedGroup 6 0x1e404280a1010e068c0574053815607140438861005200040ff91e509364dbc06780ad00a64a3c03d81dc815b126c36a829c8157005c066820b002e011a051cca90ede028a023c3d300f2028404280cb018608143be8046814732dc5cc8bff0eaa324a04dc011056501b60369068813341541309050801b0d8c03c8099015a003400592c9053619242488573015502660cd92f480fb01f48468261212901f6132824f245501be87a825b21f100c603c80730aae034401c4019806247f400c907a80db093c0bb405da396093c835404180f201cc2f6403da4d60832000c079013200f4000809b092a124c129805c807b000401e83db002e03343d485a3053900fe879827521f100f636a8001800201bc03c806d00e202fc2ea8039018e0a72000c06f0182078c0518041000200f489c913727d209d489d403d8b0600f412b91a0807b46949f491a2800303040518041040e2184021806f0b06078c01e93d90b464fa401f807d000211f442a92cb0ad2076a000c07d23660d1c000918280fb44b413a9126807f00fc8998275226900fe8b7825722e900f60219171008244a4014806f01a600fc02091af0cee01f485e856908fa2e5c5438857018a22cc01e40a38052028a069c079005201cc2ab855d0aca028a037c079005201bc2ae948880df53b401480d322e201bc01480d30182468a037c2330052034c8de8029008a030499e866b0052034c0fd948900de4544075918481a70114a4640c78f2616aa00ac00d002a028a05ec01700a90176063855703f602f2001c05d000503460e380028093012400140cf853e000a066c2930005032e13d8002818f48dc00140c38542000a05fc283000502f613c8002807700ec00140b98d26000a043c087000502de0c18002816b076400140ad821a000a055c2c1000502960c28002814341cc001409f88c6000a04ec0ab000502663158002812b41d400140938c7a000a048ce750005023e1fb8002811b550c001408ba73e000a044d55b00050216aac800280ff50dc001407da69e000a03cc615000501ce2f8800280cf1864001405b8a92000a02ac633000500e63178002806717d40014031849e09d483b402f8fd6000a014d5b30005008600185e10bb218bc2f5840d0bce071a00fc7cd0005005e3f380028013002409b91f8801304dc00c90788007000c05640058eea5a6a001c00508a2005c00483c50daa26ac0014005800a4dc41234017803e005c0f38005023600bc099803902a2002405683b70051007e002811b005e04cc01c81510406477438590990fa2040c05f81f504e6007a00bc00500720544017813302360024010805b006606841d7805500ce00443e8822102de44940cf8319231e02b40b986d506ce00c400b848880cf4774101405580ce0022019c0050072015443080088043001401c8151023600bc09980210053040c33482028043002401081a1000a00e42128151082e00bc09983bb04064bfc42287f12a7607043ad91e12b7d00860028039001204240564005811602b40178029004200cc05e80050fb61f4411882af08b6227c92b948f026500ce0148021024603c40d08161005e04ca002c02f0246001403981a10daa00cc00483c513561ea43b08123023a023c06990f102c201e2002c009024600cc03a875b012a001436a83db0f523b4c15780f302521bcc0464005824600cc1ed8ed3024600cc1578119025e001436a83db27921ea409195a30e56153c092934880f3078c08f83af000a06ea02bc08103ee07b2023d6fd2591009e02b810501161524acc805f00ae020c01a8533004e1c6c09d882124ae4bfc6ae40278116011c03e8443002201e42a4959900be015c01a853306fe039c15881b10c26009c18f8d08808f01e404585492b32017c02b8083006a14cc21c81ab04722124412813b008e2fbc0628de8808f01fc02b808b0a92566402f808304fa353c04585492b32017c02b87ed008d01fe03c808b0a92566402f80570fda01fc5d98047832e1ff40e98761008d01fe03c85330c8a2ee203ec07901161524acc805f00ae020c01a807d1eb22124400815f010609f46ca407d979209f46cb407981161524acc805f00ae020c3f68035046e004429984232a8a558c9bf8467017605a408e83a7085a110c082903f0e3647c405391e9035606b41e486ad2bc2368202ec26f039e2b9c30a95e120e6297202bc08b0a9200d4008853315be2bac028c645156101365428a8f14f61d1408a4049836a5e32023c3d72c2100d611b8011006a0474023817508c60a240164047806a00442a48adf00222ac400885330c22043c26892ff10922004295813d02ea2b9a01ac035009240d40234049806a004446d4035802200e408285330012038c0818203037e184418f843d004e068401a80c303cd009e0418cc680231534008808b00510046008854d0206002410182c9000a04cc21e810f0c22152c0fa84d10a6605cc114955313f6046a003d555292e002c1f283bb000d007e08d81f50c8a080a008c0110a9a02b2003c335000e1c8c355814d026a4b0476a83568023004438e8719003e01249d4854b004e004438e854d02f20b12024c1490c8d007e008871d0a96007c0a4809928320564042401f80221c7400f402f800a0022008c0110daa00bc0a481590a96026424a82db028e048c0249193237a) (ReplayFast.packedGroup 5 0x43ec391803e8027004c00c8011023a000402d805f005243d400a8265207d005602080628027006c05d80190002016c02f80110a66020c00980a7008a12540ac81c3002a009c01a80b10c71006e00c8011023a006c000805b00be004484e80ff27ca5d0432580b3006200a61378ae68037004408e800100b6017c041909d09de40fa00cc0190022047402d8001213a43d487984ef04be40fa00cc011023a006c008811d0026006415f401b80b6004456f90f309d201bc39190fa802b016c0088533002a070c56f8035103e191407340198002026a00ac05b0022070c15881b1004e0072009c00100b6017c0418011023a40fa007ce0d1c1e016c00692d103c9001e32a84a9042900163918018800302f40088001005a02f400a805b000a512c922809d00161c8c96b94e705f2003ca26811100021aa4003801303c20f1c106401384121e5c01540078daa0044acc9700800b005436a80bd002a1c9c05b871d0e460044014803d0182006c009803700ee5c0433c82f9026a1b240038005015100de00080bd002a1aa402d81a72325004e014803d0036000406080bd002a1aa4393805b048e00dc0d38012806f006c05e80150e46004402d85332e020be409a803701165c8c01a804c807b000400a86a9044900a600080bd002a1aa4008826700b6055c112401b81824dba00ac001002e005400d87a90f5655ec01e80c88037005400080bd002200b400b826700b60e9c1ec83d307b60f1c00d80c92af6027c25087a10caa19243af808f0146299453f8a7d131e2a3a00dc3c7002a000405e8011005a005c133805b06c6006c0148049092500a696b83db07a6012c027813d0086093c8388099207200a48454043a28a477c86d922900530d346468a7d018a2e4200dc3630f221a1c15c8495011e1bfc0f4826103d201f4127858d20b500560608017017a016c3d58015008a56aa00ac001286a0a72000c079002e021400d8017010e00a400082b900ea2a32000c001002e022400a80470415005600a80010192005c0e480be80030054000849b0539005605e801b002e218401480790daa1b24367871d2b3201a49f480c1002a02dc06680b52d9e204c8f2878f0152010cb80837100b207ca034c079002e02840348797034602d2034c1f9017a566438e87230d9e1b2436a801b10c200a402c8fe900d20b5c105817d041901663fd8a8080a7005c36a87a9094e032496b82c48037014c0558087002e01e40428089003601d436a83db0572016425380c88037218400d8017011201e404280530156072405680af017f4b2425386550c9201641e98920815f014c03c8017010a021c05740ad802e))) (q (ReplayFast.packedGroup 4 0x534c0b38f1f28960892007c00b005e016c00883890122000407a80670436017c01c807302ce003c0e78198801f40ec705826104ea40e400690368017000402d805f0022047400780330032006c00f80232e225c8c214801300d6002c03880170daa00544c586d9092a1cac36f8649003a1c4a009c011003600640119723003e000402d805f0026020c0078219023a383c36a904704c209d4822800d2085008e000805b00be003c00880b90255006e00d801f802201ea00dc0130002016c02f801901060044299813f0002017c00d8c5f003b05d4095401b9042232462696bf18490066000805b00be004c0418533004e00d40588019003609a431c401b801e10a400980350032008c01380b10002016c02f80830a663dcc4248825003604ea00cc0130032003a00dc0bb0119006601a80270162000402d805f010600cc29981050c721c6c05d801906420c8c1428cd2803300d401380b10002016c02f80830a66041438d80bb0c72007c3fc86450039004e0088a75006a00440098aea802b1b5415f40138022016c56f853300a1003e008807b00220474000805b00be004c00780831d1e3a3481f800d27d200fa007c0130022047402d80011d1e3a3400690f3002a427454884ef25a2003c13b90f8802b3a3402d8e8f001a43cc0088adf09d2) (q (ReplayFast.packedGroup 3 0x5c0428005000e018c14e4007800600240368005802e002c0338085000200444b680210436016c003800f002600344a3872b094e5b7414080a7000a018404b805c8027008400580670436016c000801100fe009456981671e3e00ec2d4819d0311003e00580672a365d6ca0b40098016019c001805b0e4e00e405b8073248a003c00980b50d4e004438e800b00ce1b3c36a80088027002ca6994cd00fd002600080a72d9e00240549700801f016c000805f002204aa001c00b00b600440078adf088a00bc7dc838901ea019c000805f007201cc052830d026240cc0e782bb0005003e005805b002202440498001001e) (ReplayFast.packedGroup 2 0x2e0154008805b00060014000805f01060204003805700a62a32003c08307a22a32002c00b00ce0014000805b00be000c0418011002e0214052830d0106073c1278a870daa44b2001c003000b002c00b80948007000402d80110006019401640038012000c005806700b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38590 : (runProg 6 (evenMask 217) (s38590,get4 s38590 0) p38590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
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
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38590 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z6588,(R u1 Z3 1)⟩,⟨Z605,(R (R Z4548 u62 62) u126 126),(R Z7654 u88 88),Z605⟩,⟨(R u93 Z1492 93),(R Z5207 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z5915,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z141,Z3564,Z6840,Z141⟩,⟨Z930,(R Z4788 u20 20),Z930,Z930⟩,⟨Z1729,(R (R Z5335 u20 20) u87 87),Z1729,Z1729⟩,⟨(R u113 Z2553 113),Z6094,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z306,Z3797,(R (R Z7081 u16 16) u80 80),Z306⟩,⟨Z1149,Z4922,Z1149,Z1149⟩,⟨Z1966,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1966,Z1966⟩,⟨Z2787,Z6264,Z2787,Z2787⟩⟩,⟨⟨Z491,Z4163,(R (R Z7412 u16 16) u80 80),Z491⟩,⟨Z1369,(R (R Z5056 u62 62) u126 126),Z1369,Z1369⟩,⟨(R Z2188 u108 108),Z5637,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),Z6410,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3392,Z6666,(R u65 Z30 65)⟩,⟨Z671,Z4676,Z7765,Z671⟩,⟨(R u93 Z1528 93),(R Z5229 u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2433 u103 103),Z5980,(R Z2433 u103 103),(R Z2433 u103 103)⟩⟩,⟨⟨(R Z189 u100 100),Z3615,Z6891,(R Z189 u100 100)⟩,⟨(R Z985 u87 87),Z4812,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5364 u20 20),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6130,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z3854,(R (R Z7189 u16 16) u80 80),(R (R Z352 u87 87) u103 103)⟩,⟨Z1209,(R Z4947 u20 20),Z1209,Z1209⟩,⟨(R u39 Z1990 39),(R (R (R Z5519 u62 62) u87 87) u126 126),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u120 Z2877 120),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z509,(R Z4254 u20 20),(R (R Z7434 u16 16) u80 80),Z509⟩,⟨Z1410,(R Z5092 u100 100),Z1410,Z1410⟩,⟨Z2233,Z5697,Z2233,Z2233⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6452 u88 88),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3458,Z6735,(R u65 Z63 65)⟩,⟨Z767,Z4740,Z767,Z767⟩,⟨(R u29 Z1569 29),(R (R Z5266 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z6016,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z260,Z3671,(R (R Z6940 u16 16) u80 80),Z260⟩,⟨Z1039,Z4842,Z1039,Z1039⟩,⟨Z1831,(R (R (R Z5406 u20 20) u62 62) u126 126),Z1831,Z1831⟩,⟨(R (R Z2651 u20 20) u56 56),Z6170,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z3979,Z7251,(R Z379 u16 16)⟩,⟨Z1307,(R Z4973 u87 87),Z1307,Z1307⟩,⟨Z2041,(R Z5541 u87 87),Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,Z4319,(R (R Z7459 u16 16) u80 80),Z543⟩,⟨(R u124 Z1446 124),(R (R Z5125 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u44 Z2257 44),(R (R Z5741 u62 62) u126 126),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3235,Z6494,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,(R (R Z6782 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z900,(R (R Z4766 u62 62) u126 126),Z900,Z900⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5313 u20 20) u87 87),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),Z6058,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z287,Z3738,Z7015,Z287⟩,⟨Z1106,Z4875,Z1106,Z1106⟩,⟨Z1931,Z5442,Z1931,Z1931⟩,⟨Z2731,Z6216,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4043 u62 62) u126 126),Z7364,(R u65 Z441 65)⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨Z2133,Z5593,Z2133,Z2133⟩,⟨Z2999,Z6366,Z2999,Z2999⟩⟩,⟨⟨Z564,(R (R (R Z4413 u62 62) u87 87) u126 126),Z7538,Z564⟩,⟨(R u29 Z1469 29),Z5160,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z5801,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3298 120),Z6550,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,Z6608,(R u1 Z18 1)⟩,⟨(R Z615 u108 108),(R Z4556 u100 100),Z7688,(R Z615 u108 108)⟩,⟨(R u93 Z1496 93),Z5211,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5954,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3575,Z6850,(R Z164 u20 20)⟩,⟨Z934,(R Z4793 u20 20),Z934,Z934⟩,⟨Z1736,(R Z5341 u20 20),Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z6107,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3811,(R Z7109 u88 88),(R u39 Z315 39)⟩,⟨Z1158,Z4928,Z1158,Z1158⟩,⟨Z1971,(R (R Z5479 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2805,Z6278,Z2805,Z2805⟩⟩,⟨⟨Z497,Z4194,(R (R Z7419 u16 16) u80 80),Z497⟩,⟨Z1377,Z5064,Z1377,Z1377⟩,⟨(R u44 Z2197 44),Z5656,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3044,Z6418,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z35,Z3410,Z6678,Z35⟩,⟨(R (R Z695 u16 16) u46 46),(R (R Z4702 u62 62) u126 126),Z7784,(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1534 93),(R Z5237 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,Z5987,Z2475,Z2475⟩⟩,⟨⟨(R Z193 u100 100),Z3619,(R (R Z6902 u16 16) u80 80),(R Z193 u100 100)⟩,⟨Z1018,(R Z4817 u87 87),Z1018,Z1018⟩,⟨Z1819,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6138,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z357,Z3875,(R (R Z7193 u16 16) u80 80),Z357⟩,⟨(R (R Z1226 u20 20) u56 56),Z4953,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u39 Z1998 39),(R Z5523 u87 87),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2887 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z513,(R Z4262 u20 20),(R (R Z7440 u16 16) u80 80),Z513⟩,⟨Z1414,Z5097,Z1414,Z1414⟩,⟨(R Z2238 u108 108),(R Z5710 u100 100),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6460 u88 88),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3464,Z6744,(R u65 Z67 65)⟩,⟨(R Z773 u80 80),Z4745,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6024,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3680,Z6954,Z267⟩,⟨(R u29 Z1044 29),Z4850,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1835 44),(R Z5420 u87 87),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6182,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z392,(R Z3994 u87 87),Z7266,Z392⟩,⟨Z1322,(R Z4981 u100 100),Z1322,Z1322⟩,⟨(R u120 Z2070 120),(R (R Z5550 u87 87) u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2946,(R (R Z6344 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z547,(R Z4330 u100 100),(R (R Z7467 u16 16) u80 80),Z547⟩,⟨Z1450,Z5137,Z1450,Z1450⟩,⟨(R (R u44 Z2268 44) u60 60),(R (R Z5752 u62 62) u126 126),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3259,Z6502,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3527,(R (R Z6787 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z906 u20 20),(R Z4770 u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5317 u20 20) u100 100),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),Z6068,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z291,Z3758,Z7067,Z291⟩,⟨Z1114,(R (R Z4896 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1943,Z5448,Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),Z6228,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z459,(R Z4066 u87 87),Z7394,Z459⟩,⟨Z1353,(R Z5012 u100 100),Z1353,Z1353⟩,⟨(R u44 Z2151 44),Z5603,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3016,Z6382,Z3016,Z3016⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4462 u62 62) u126 126),Z7629,(R u44 Z569 44)⟩,⟨(R u29 Z1477 29),Z5177,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),(R (R Z5816 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R u120 Z3308 120) 124),Z6558,(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z6616,(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4584 u62 62) u100 100) u126 126),Z7733,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5962,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z172,Z3585,Z6857,Z172⟩,⟨(R Z958 u20 20),(R Z4799 u87 87),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5347 u20 20),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2576 49),Z6114,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3817,Z7136,Z321⟩,⟨Z1169,(R (R Z4938 u20 20) u87 87),Z1169,Z1169⟩,⟨Z1975,Z5493,Z1975,Z1975⟩,⟨(R u120 Z2818 120),Z6288,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z501,Z4210,(R (R (R Z7424 u16 16) u80 80) u88 88),Z501⟩,⟨Z1383,(R Z5075 u20 20),Z1383,Z1383⟩,⟨Z2205,(R (R (R Z5670 u62 62) u100 100) u126 126),Z2205,Z2205⟩,⟨(R u124 Z3082 124),Z6430,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3427,Z6713,(R u1 Z39 1)⟩,⟨(R Z720 u80 80),(R (R Z4731 u62 62) u126 126),Z7795,(R Z720 u80 80)⟩,⟨(R u29 Z1555 29),Z5246,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2485 u80 80),Z5994,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z6931,(R u65 Z221 65)⟩,⟨Z1025,(R (R (R Z4824 u62 62) u87 87) u126 126),Z1025,Z1025⟩,⟨(R u44 Z1823 44),(R (R Z5377 u20 20) u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z6150,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z365,Z3883,(R (R Z7201 u16 16) u80 80),Z365⟩,⟨(R u29 Z1266 29),Z4961,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2003 39),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6318 u16 16) u80 80),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z524,(R (R Z4274 u20 20) u100 100),(R (R Z7445 u16 16) u80 80),Z524⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5105 u87 87) u100 100),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2243 44),Z5718,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6472 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,Z6755,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4753,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z276,Z3688,Z6983,Z276⟩,⟨Z1065,Z4858,Z1065,Z1065⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5426 u87 87),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2667 120),Z6192,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4010 u100 100),(R (R Z7298 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1329,(R Z4992 u100 100),Z1329,Z1329⟩,⟨Z2083,(R Z5566 u87 87),Z2083,Z2083⟩,⟨(R Z2970 u60 60),Z6350,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z555,(R (R Z4362 u62 62) u126 126),(R (R Z7481 u16 16) u80 80),Z555⟩,⟨(R u124 Z1454 124),Z5143,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z5760 u100 100),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3264,Z6524,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,Z6797,(R u65 Z118 65)⟩,⟨Z922,Z4775,Z922,Z922⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5322 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),Z6080,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z295,Z3763,(R (R Z7071 u16 16) u80 80),Z295⟩,⟨Z1127,(R Z4907 u87 87),Z1127,Z1127⟩,⟨Z1951,Z5455,Z1951,Z1951⟩,⟨(R u120 Z2763 120),Z6242,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z472,Z4095,(R (R Z7402 u16 16) u80 80),Z472⟩,⟨Z1357,Z5023,Z1357,Z1357⟩,⟨Z2171,(R Z5611 u100 100),Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z6388,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z579,(R (R Z4506 u62 62) u126 126),(R Z7638 u88 88),Z579⟩,⟨(R u93 Z1484 93),(R Z5193 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2356 109),(R (R Z5852 u62 62) u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3318,Z6570,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3373,Z6656,(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4651,Z7742,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5224 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2412 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z179,Z3595,Z6880,Z179⟩,⟨Z971,Z4804,Z971,Z971⟩,⟨Z1763,(R Z5357 u20 20),Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R Z6122 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3843,Z7146,(R Z348 u103 103)⟩,⟨Z1173,(R (R Z4942 u20 20) u100 100),Z1173,Z1173⟩,⟨(R u39 Z1983 39),Z5502,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2869 120),(R (R Z6298 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z505,Z4227,(R (R (R Z7429 u16 16) u80 80) u88 88),Z505⟩,⟨Z1406,(R (R (R Z5086 u20 20) u62 62) u126 126),Z1406,Z1406⟩,⟨Z2229,Z5687,Z2229,Z2229⟩,⟨(R u124 Z3089 124),Z6438,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,Z6722,(R u1 Z43 1)⟩,⟨(R Z745 u16 16),Z4736,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5256 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2491 49),Z6008,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3644,(R (R Z6935 u16 16) u80 80),Z244⟩,⟨Z1035,(R (R Z4836 u62 62) u126 126),Z1035,Z1035⟩,⟨(R u44 Z1827 44),(R Z5397 u20 20),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z6158,Z2626,Z2626⟩⟩,⟨⟨(R Z374 u16 16),Z3887,Z7239,(R Z374 u16 16)⟩,⟨(R u93 Z1287 93),(R Z4968 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2034 39),(R Z5535 u87 87),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u49 Z2907 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z536,(R Z4314 u87 87),(R (R Z7452 u16 16) u80 80),Z536⟩,⟨Z1442,(R (R (R Z5113 u62 62) u87 87) u126 126),Z1442,Z1442⟩,⟨(R u44 Z2249 44),Z5733,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3211,(R Z6480 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R (R Z6764 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4757,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1629 u16 16),Z5302,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2514 113),Z6050,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3726,Z7000,Z283⟩,⟨(R Z1091 u87 87),(R (R (R Z4866 u62 62) u100 100) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1906 109),(R Z5433 u100 100),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2688 49),Z6200,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4023,(R (R Z7305 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1342,Z5001,Z1342,Z1342⟩,⟨(R u109 Z2115 109),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6358,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z560,(R (R Z4382 u87 87) u100 100),(R (R Z7488 u16 16) u80 80),Z560⟩,⟨(R u124 Z1458 124),(R Z5150 u100 100),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),(R Z5778 u100 100),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),Z6538,(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3543,(R Z6820 u88 88),(R u65 Z128 65)⟩,⟨Z926,(R Z4784 u20 20),Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5330 u20 20) u87 87) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z6086,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z299,Z3773,(R (R Z7076 u16 16) u80 80),Z299⟩,⟨(R Z1144 u88 88),Z4912,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1961,(R (R Z5462 u62 62) u126 126),Z1961,Z1961⟩,⟨(R u120 Z2773 120),Z6256,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z483,Z4123,(R (R Z7407 u16 16) u80 80),Z483⟩,⟨Z1362,(R (R Z5045 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2183 u108 108),Z5619,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3031 124),Z6396,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4527,(R Z7643 u88 88),(R Z586 u16 16)⟩,⟨(R u93 Z1488 93),(R (R Z5198 u20 20) u100 100),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),(R (R Z5868 u62 62) u126 126),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3324,Z6580,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z6592,(R u1 Z4 1)⟩,⟨(R Z612 u80 80),Z4551,(R Z7658 u88 88),(R Z612 u80 80)⟩,⟨(R u93 Z1493 93),(R Z5208 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5923,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z159,Z3566,Z6842,Z159⟩,⟨Z931,(R (R Z4789 u20 20) u100 100),Z931,Z931⟩,⟨Z1730,(R (R (R (R Z5338 u20 20) u62 62) u87 87) u126 126),Z1730,Z1730⟩,⟨(R u113 Z2554 113),Z6096,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z3799,Z7106,Z308⟩,⟨Z1152,(R Z4923 u87 87),Z1152,Z1152⟩,⟨Z1967,(R Z5472 u100 100),Z1967,Z1967⟩,⟨(R u39 Z2801 39),Z6270,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z492,Z4167,(R (R Z7413 u16 16) u80 80),Z492⟩,⟨Z1370,Z5058,Z1370,Z1370⟩,⟨Z2189,(R (R Z5641 u62 62) u126 126),Z2189,Z2189⟩,⟨Z3037,Z6412,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3393,Z6668,(R u65 Z31 65)⟩,⟨(R Z692 u16 16),(R (R Z4685 u62 62) u126 126),Z7770,(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),(R Z5230 u87 87),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,(R Z5982 u88 88),Z2435,Z2435⟩⟩,⟨⟨(R Z190 u100 100),Z3616,Z6892,(R Z190 u100 100)⟩,⟨Z986,(R Z4814 u87 87),Z986,Z986⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5366 u20 20),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2591 49),Z6132,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z353,Z3861,(R (R (R Z7190 u16 16) u80 80) u88 88),Z353⟩,⟨Z1215,(R (R (R Z4950 u20 20) u62 62) u126 126),Z1215,Z1215⟩,⟨(R u39 Z1994 39),(R Z5520 u87 87),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 Z2878 120),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z510,(R Z4256 u20 20),(R (R Z7435 u16 16) u80 80),Z510⟩,⟨Z1411,Z5093,Z1411,Z1411⟩,⟨Z2235,(R (R Z5700 u62 62) u126 126),Z2235,Z2235⟩,⟨(R u124 Z3100 124),(R Z6454 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3460,Z6738,(R u65 Z64 65)⟩,⟨Z768,(R Z4741 u100 100),Z768,Z768⟩,⟨(R u93 Z1580 93),Z5267,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6018,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z261,Z3672,(R (R Z6941 u16 16) u80 80),Z261⟩,⟨(R Z1040 u88 88),Z4844,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1832 44),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6176 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z380,Z3982,Z7257,Z380⟩,⟨Z1309,(R Z4974 u87 87),Z1309,Z1309⟩,⟨Z2043,(R (R Z5542 u87 87) u100 100),Z2043,Z2043⟩,⟨(R u113 Z2934 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,Z4326,(R (R Z7460 u16 16) u80 80),Z544⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R u44 Z2260 44),Z5742,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3237,Z6496,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,(R (R Z6783 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z901,Z4767,Z901,Z901⟩,⟨(R Z1654 u88 88),(R Z5314 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2522,Z6062,Z2522,Z2522⟩⟩,⟨⟨Z288,Z3739,Z7030,Z288⟩,⟨Z1107,(R (R Z4887 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1936,Z5443,Z1936,Z1936⟩,⟨Z2734,Z6218,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),Z4047,Z7369,(R u65 Z446 65)⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨Z2136,(R (R Z5596 u62 62) u126 126),Z2136,Z2136⟩,⟨Z3011,Z6368,Z3011,Z3011⟩⟩,⟨⟨Z565,(R (R (R Z4414 u62 62) u87 87) u126 126),Z7596,Z565⟩,⟨(R u29 Z1470 29),(R (R Z5163 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R Z5805 u62 62) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3299 120),Z6552,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,Z6610,(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4563 u100 100),Z7689,(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),(R Z5212 u100 100),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z5956,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3577,Z6853,(R Z165 u20 20)⟩,⟨Z936,(R Z4794 u20 20),Z936,Z936⟩,⟨Z1737,(R (R Z5342 u20 20) u100 100),Z1737,Z1737⟩,⟨(R u113 Z2558 113),Z6108,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z3813,Z7128,(R u39 Z316 39)⟩,⟨Z1160,(R (R Z4935 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1972,Z5480,Z1972,Z1972⟩,⟨(R u39 Z2807 39),Z6280,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z498,Z4196,(R (R Z7421 u16 16) u80 80),Z498⟩,⟨Z1380,(R (R Z5071 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2198 44),Z5658,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3051,Z6420,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3413,Z6680,(R u1 Z36 1)⟩,⟨Z714,(R (R Z4703 u62 62) u126 126),Z7785,Z714⟩,⟨(R Z1552 u126 126),Z5240,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2482 u108 108),Z5988,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z194,Z3620,Z6908,Z194⟩,⟨Z1019,(R Z4819 u87 87),Z1019,Z1019⟩,⟨(R u44 Z1820 44),(R Z5372 u20 20),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2605 113),Z6140,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z359,Z3880,(R (R Z7194 u16 16) u80 80),Z359⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨(R u39 Z1999 39),(R Z5525 u87 87),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z6312 u16 16) u80 80),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z518,(R Z4266 u20 20),(R (R Z7442 u16 16) u80 80),Z518⟩,⟨Z1416,(R (R Z5100 u62 62) u126 126),Z1416,Z1416⟩,⟨(R Z2239 u108 108),(R Z5711 u100 100),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6462 u88 88),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z6747,(R u65 Z68 65)⟩,⟨(R Z774 u80 80),(R (R Z4749 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),(R Z5276 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6030,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z268,Z3682,Z6962,Z268⟩,⟨(R u29 Z1050 29),Z4852,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1836 44),(R (R Z5421 u87 87) u100 100),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u120 Z2661 120),Z6184,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z3995 u87 87),Z7291,(R (R Z400 u80 80) u88 88)⟩,⟨Z1323,Z4986,Z1323,Z1323⟩,⟨(R u120 Z2072 120),(R Z5552 u87 87),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2956,(R (R Z6346 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z548,(R Z4332 u100 100),(R (R Z7475 u16 16) u80 80),Z548⟩,⟨Z1451,(R Z5138 u100 100),Z1451,Z1451⟩,⟨(R u45 Z2304 45),(R Z5754 u100 100),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3260,Z6512,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3528,(R (R Z6789 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z907 u20 20),Z4772,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5318 u20 20),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z292,Z3759,(R (R Z7068 u16 16) u80 80),Z292⟩,⟨Z1116,(R (R Z4903 u62 62) u126 126),Z1116,Z1116⟩,⟨(R Z1945 u46 46),(R (R Z5452 u62 62) u126 126),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2757 u56 56),(R (R Z6236 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z460,Z4078,(R (R (R Z7399 u16 16) u80 80) u88 88),Z460⟩,⟨Z1354,(R Z5014 u100 100),Z1354,Z1354⟩,⟨(R u44 Z2152 44),(R (R Z5606 u62 62) u126 126),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3018,Z6383,Z3018,Z3018⟩⟩,⟨⟨Z573,(R (R Z4463 u62 62) u126 126),(R Z7633 u88 88),Z573⟩,⟨(R u29 Z1478 29),(R (R Z5181 u62 62) u126 126),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2325 109),(R (R Z5841 u62 62) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3309 124),Z6560,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z6620,(R u65 Z23 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4595,Z7735,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1501 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z5964,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z173,Z3589,Z6862,Z173⟩,⟨(R Z959 u20 20),Z4800,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1760 u100 100),(R (R (R Z5350 u20 20) u62 62) u126 126),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2577 49),Z6116,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,Z3818,Z7137,Z328⟩,⟨Z1170,(R Z4939 u20 20),Z1170,Z1170⟩,⟨Z1976,(R (R Z5497 u62 62) u126 126),Z1976,Z1976⟩,⟨(R (R Z2839 u87 87) u103 103),(R (R Z6294 u16 16) u80 80),(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z502,Z4211,(R (R (R Z7425 u16 16) u80 80) u88 88),Z502⟩,⟨Z1394,(R Z5077 u20 20),Z1394,Z1394⟩,⟨Z2207,(R Z5671 u100 100),Z2207,Z2207⟩,⟨(R u124 Z3083 124),Z6432,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,Z6714,(R u1 Z40 1)⟩,⟨(R Z721 u80 80),Z4733,Z7814,(R Z721 u80 80)⟩,⟨(R u29 Z1556 29),Z5247,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z5996,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R (R Z6932 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1029,(R Z4825 u87 87),Z1029,Z1029⟩,⟨Z1824,(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6152,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z366,Z3884,Z7205,Z366⟩,⟨(R u29 Z1267 29),(R (R Z4964 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,(R Z5531 u87 87),Z2030,Z2030⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R Z6320 u16 16) u80 80),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z528,(R (R Z4276 u20 20) u100 100),(R (R Z7447 u16 16) u80 80),Z528⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5106 u87 87),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2244 44),Z5719,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6474 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3491,Z6756,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4754 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1624,(R (R Z5296 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2511 113),(R (R Z6044 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z277,Z3716,Z6992,Z277⟩,⟨(R u93 Z1076 93),(R Z4859 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2669 124),Z6194,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4011 u100 100),(R (R Z7299 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1330,Z4993,Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2975 124),Z6352,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z556,(R Z4374 u87 87),(R (R Z7484 u16 16) u80 80),Z556⟩,⟨(R u124 Z1455 124),(R (R Z5146 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3274,Z6528,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3538,Z6805,(R u65 Z125 65)⟩,⟨Z923,Z4777,Z923,Z923⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),Z6081,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,Z3764,(R (R Z7072 u16 16) u80 80),Z296⟩,⟨Z1140,Z4908,Z1140,Z1140⟩,⟨Z1954,Z5457,Z1954,Z1954⟩,⟨(R u120 Z2764 120),(R Z6246 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z475,Z4099,(R (R Z7403 u16 16) u80 80),Z475⟩,⟨Z1358,(R (R Z5027 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2179,(R Z5612 u100 100),Z2179,Z2179⟩,⟨(R u124 Z3028 124),Z6390,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4507 u62 62) u126 126),(R Z7639 u88 88),(R u44 Z580 44)⟩,⟨(R u93 Z1485 93),(R (R Z5194 u20 20) u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),(R (R Z5855 u62 62) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3319,Z6572,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z6658,(R u65 Z27 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4652,Z7747,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z5225 u87 87) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z5974,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z181,Z3596,Z6882,Z181⟩,⟨Z972,Z4806,Z972,Z972⟩,⟨Z1765,(R Z5358 u20 20),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z6124 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z3847,Z7151,(R (R Z349 u87 87) u103 103)⟩,⟨Z1174,(R Z4943 u20 20),Z1174,Z1174⟩,⟨(R u39 Z1984 39),(R (R Z5508 u62 62) u126 126),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2871 120),(R (R Z6300 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z506,(R (R Z4246 u62 62) u126 126),(R (R (R Z7430 u16 16) u80 80) u88 88),Z506⟩,⟨Z1407,(R Z5088 u87 87),Z1407,Z1407⟩,⟨Z2230,(R (R Z5691 u62 62) u126 126),Z2230,Z2230⟩,⟨(R u124 Z3091 124),Z6440,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,Z6725,(R u1 Z44 1)⟩,⟨(R Z747 u16 16),(R Z4737 u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1566 29),Z5257,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6010,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z247,Z3647,(R (R Z6936 u16 16) u80 80),Z247⟩,⟨(R Z1036 u88 88),Z4837,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1828,(R Z5398 u20 20),Z1828,Z1828⟩,⟨Z2628,Z6162,Z2628,Z2628⟩⟩,⟨⟨(R Z375 u16 16),Z3888,Z7242,(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),(R (R Z4969 u87 87) u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z2035 39),(R Z5536 u87 87),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2921 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,(R Z4315 u87 87),(R (R Z7453 u16 16) u80 80),Z539⟩,⟨(R u124 Z1443 124),(R Z5117 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u44 Z2251 44),(R (R Z5736 u62 62) u126 126),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3216,(R Z6482 u88 88),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6770,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4758 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1630 u16 16),(R (R Z5305 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2515 113),Z6052,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z3729,Z7003,Z284⟩,⟨Z1095,(R Z4867 u100 100),Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z5434,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z6202,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z429,Z4027,(R Z7334 u88 88),Z429⟩,⟨Z1343,(R Z5002 u100 100),Z1343,Z1343⟩,⟨(R u109 Z2116 109),(R Z5580 u87 87),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),Z6360,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z561,(R (R Z4384 u87 87) u100 100),(R Z7501 u88 88),Z561⟩,⟨(R u124 Z1459 124),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2317 109),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6540,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3545,(R Z6823 u88 88),(R u65 Z129 65)⟩,⟨Z927,(R (R Z4785 u20 20) u87 87),Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5331 u20 20) u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6088,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3793,(R (R Z7077 u16 16) u80 80),Z300⟩,⟨(R Z1145 u88 88),(R (R Z4919 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1962,Z5463,Z1962,Z1962⟩,⟨(R u120 Z2776 120),Z6258,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z486,(R Z4134 u87 87),(R (R Z7409 u16 16) u80 80),Z486⟩,⟨Z1363,Z5046,Z1363,Z1363⟩,⟨(R Z2184 u108 108),(R (R Z5623 u62 62) u126 126),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3032 124),Z6398,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z593,Z4535,(R Z7644 u88 88),Z593⟩,⟨(R u93 Z1489 93),(R Z5199 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2364 109),Z5883,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3325,Z6582,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3339,Z6596,(R u1 Z5 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z4554 u100 100),(R Z7659 u88 88),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5209,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),Z5935,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z162 u20 20),Z3572,Z6847,(R Z162 u20 20)⟩,⟨Z932,(R Z4790 u20 20),Z932,Z932⟩,⟨Z1733,(R (R Z5339 u20 20) u87 87),Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z6102,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3800,(R Z7107 u88 88),(R u39 Z309 39)⟩,⟨Z1154,Z4926,Z1154,Z1154⟩,⟨Z1968,Z5474,Z1968,Z1968⟩,⟨Z2802,Z6272,Z2802,Z2802⟩⟩,⟨⟨Z495,(R (R Z4182 u62 62) u126 126),(R (R Z7414 u16 16) u80 80),Z495⟩,⟨Z1374,(R Z5059 u87 87),Z1374,Z1374⟩,⟨(R u44 Z2191 44),(R (R Z5645 u62 62) u126 126),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3038,Z6414,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,Z6674,(R u65 Z32 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4687 u62 62) u126 126),Z7775,(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1531 93),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 Z2452 44),(R Z5984 u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R Z191 u100 100),Z3617,Z6895,(R Z191 u100 100)⟩,⟨(R Z988 u87 87),(R Z4815 u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5367 u20 20),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2602 113),Z6134,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z354,Z3866,(R (R Z7191 u16 16) u80 80),Z354⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4951 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u39 Z1995 39),(R Z5521 u87 87),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u120 Z2880 120),(R (R Z6306 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z511,(R (R Z4258 u20 20) u87 87),(R (R Z7438 u16 16) u80 80),Z511⟩,⟨Z1412,Z5095,Z1412,Z1412⟩,⟨(R Z2236 u108 108),(R (R Z5707 u62 62) u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6456 u88 88),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,Z6739,(R u65 Z65 65)⟩,⟨(R Z771 u80 80),Z4742,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z5268 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2500 49),Z6020,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z262,Z3675,(R (R Z6944 u16 16) u80 80),Z262⟩,⟨(R Z1041 u88 88),(R (R Z4847 u62 62) u126 126),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1833 44),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6178,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z383,Z3983,Z7259,Z383⟩,⟨Z1310,(R (R (R Z4977 u62 62) u87 87) u126 126),Z1310,Z1310⟩,⟨Z2045,(R (R Z5545 u87 87) u100 100),Z2045,Z2045⟩,⟨(R u113 Z2939 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z545,Z4328,(R (R Z7462 u16 16) u80 80),Z545⟩,⟨(R u124 Z1448 124),Z5129,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5745 u62 62) u126 126),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3242,Z6498,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,(R (R Z6784 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z904 u20 20),(R Z4768 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1655 u80 80),(R Z5315 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2523 49),Z6064,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z289,Z3741,(R (R Z7038 u16 16) u80 80),Z289⟩,⟨Z1108,Z4888,Z1108,Z1108⟩,⟨Z1937,(R Z5444 u100 100),Z1937,Z1937⟩,⟨Z2744,Z6220,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),Z4051,Z7376,(R u65 Z447 65)⟩,⟨Z1349,(R (R Z5010 u62 62) u126 126),Z1349,Z1349⟩,⟨(R u44 Z2138 44),Z5597,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3012,Z6378,Z3012,Z3012⟩⟩,⟨⟨Z567,(R (R (R Z4415 u62 62) u87 87) u126 126),Z7604,Z567⟩,⟨(R u29 Z1474 29),Z5164,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R (R Z5809 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3300,Z6554,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z6612,(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R Z4567 u100 100),Z7697,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1498 93),Z5213,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z5958,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3581,Z6854,(R Z166 u20 20)⟩,⟨Z954,(R (R (R Z4797 u20 20) u62 62) u126 126),Z954,Z954⟩,⟨Z1755,(R Z5343 u20 20),Z1755,Z1755⟩,⟨Z2574,(R (R Z6110 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z317,Z3814,Z7129,Z317⟩,⟨Z1165,Z4936,Z1165,Z1165⟩,⟨Z1973,Z5488,Z1973,Z1973⟩,⟨(R Z2809 u56 56),Z6282,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z499,(R Z4198 u87 87),(R (R Z7422 u16 16) u80 80),Z499⟩,⟨Z1381,Z5072,Z1381,Z1381⟩,⟨(R u44 Z2199 44),(R (R Z5661 u62 62) u126 126),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3079 124),Z6426,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3417,Z6692,(R u1 Z37 1)⟩,⟨(R Z718 u80 80),(R (R Z4704 u62 62) u126 126),Z7790,(R Z718 u80 80)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨(R (R Z2483 u80 80) u108 108),Z5990,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,Z6916,(R u1 Z195 1)⟩,⟨Z1023,(R Z4820 u87 87),Z1023,Z1023⟩,⟨Z1821,(R (R Z5373 u20 20) u100 100),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6146,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z360,Z3881,(R (R Z7196 u16 16) u80 80),Z360⟩,⟨(R u29 Z1255 29),Z4957,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2001 39),(R Z5526 u87 87),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z6314 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z519,(R Z4267 u20 20),(R (R Z7443 u16 16) u80 80),Z519⟩,⟨Z1419,Z5101,Z1419,Z1419⟩,⟨(R Z2240 u108 108),(R (R (R Z5715 u62 62) u100 100) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6464 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3467,(R (R Z6749 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z776,Z4750,Z776,Z776⟩,⟨(R u93 Z1595 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6034,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z270,Z3684,Z6966,Z270⟩,⟨(R u29 Z1051 29),Z4854,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1837,(R Z5422 u87 87),Z1837,Z1837⟩,⟨(R u124 Z2663 124),(R Z6188 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z401 u80 80),Z3999,(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z401 u80 80)⟩,⟨Z1327,(R (R Z4989 u62 62) u126 126),Z1327,Z1327⟩,⟨(R u120 Z2076 120),(R Z5553 u87 87),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6347 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z550,Z4334,(R (R Z7477 u16 16) u80 80),Z550⟩,⟨(R u124 Z1452 124),Z5141,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),(R Z5755 u100 100),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3261,Z6516,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R (R Z6791 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z920,Z4773,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5320 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),Z6072,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z293,Z3761,(R (R Z7069 u16 16) u80 80),Z293⟩,⟨Z1117,Z4904,Z1117,Z1117⟩,⟨(R Z1946 u46 46),Z5453,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2758 u56 56) u62 62),Z6238,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z465,Z4079,(R (R Z7400 u16 16) u80 80),Z465⟩,⟨Z1355,(R (R (R Z5019 u62 62) u100 100) u126 126),Z1355,Z1355⟩,⟨Z2156,(R Z5608 u100 100),Z2156,Z2156⟩,⟨(R Z3020 u60 60),Z6384,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u44 Z574 44),Z4470,(R Z7634 u88 88),(R u44 Z574 44)⟩,⟨(R u29 Z1480 29),(R (R Z5185 u62 62) u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2326 109),Z5842,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3310 120),Z6562,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3366,Z6624,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4599,Z7737,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1502 29),Z5221,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z5968,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z175,Z3591,Z6872,Z175⟩,⟨(R Z960 u20 20),Z4801,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1761 u100 100),(R Z5351 u20 20),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2578 49),Z6118,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z331,Z3823,Z7139,Z331⟩,⟨Z1171,(R Z4940 u20 20),Z1171,Z1171⟩,⟨(R u39 Z1978 39),Z5498,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2867 120),(R (R Z6295 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z503,(R Z4215 u100 100),(R (R (R Z7426 u16 16) u80 80) u88 88),Z503⟩,⟨Z1395,(R (R Z5078 u20 20) u100 100),Z1395,Z1395⟩,⟨Z2209,(R (R Z5678 u62 62) u126 126),Z2209,Z2209⟩,⟨(R u124 Z3085 124),Z6434,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R (R Z6716 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z722,Z4734,Z7816,Z722⟩,⟨(R u29 Z1557 29),(R Z5248 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5998,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3641,(R (R Z6933 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1030,(R Z4828 u100 100),Z1030,Z1030⟩,⟨Z1825,(R (R Z5381 u20 20) u100 100),Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z6154,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z369,Z3885,Z7209,Z369⟩,⟨(R u93 Z1281 93),Z4965,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2031 39),(R (R Z5532 u87 87) u100 100),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2893,(R (R Z6326 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z529,(R (R (R Z4306 u20 20) u62 62) u126 126),(R (R Z7449 u16 16) u80 80),Z529⟩,⟨Z1440,(R Z5108 u87 87),Z1440,Z1440⟩,⟨(R u44 Z2246 44),(R (R Z5723 u62 62) u126 126),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6476 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3493,Z6758,Z88⟩,⟨(R u49 (R u1 Z850 1) 49),Z4755,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1627 u16 16),Z5297,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z6046,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z281,Z3719,Z6995,Z281⟩,⟨(R u93 Z1077 93),(R Z4861 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5430 u87 87),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6196,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4012 u100 100),(R (R Z7301 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1336,Z4997,Z1336,Z1336⟩,⟨(R u45 Z2090 45),(R Z5571 u87 87),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2976 124),(R Z6354 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z557,(R Z4378 u87 87),(R (R Z7486 u16 16) u80 80),Z557⟩,⟨Z1456,Z5147,Z1456,Z1456⟩,⟨(R u109 Z2314 109),(R Z5773 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),Z6534,(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,Z6817,(R u65 Z126 65)⟩,⟨Z924,(R (R Z4782 u62 62) u126 126),Z924,Z924⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5328 u20 20) u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6082,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z297,Z3765,(R (R Z7073 u16 16) u80 80),Z297⟩,⟨(R Z1142 u88 88),Z4909,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1956,Z5458,Z1956,Z1956⟩,⟨Z2770,Z6252,Z2770,Z2770⟩⟩,⟨⟨Z476,(R (R Z4114 u62 62) u126 126),(R (R Z7405 u16 16) u80 80),Z476⟩,⟨Z1359,Z5028,Z1359,Z1359⟩,⟨Z2180,(R (R (R Z5615 u62 62) u100 100) u126 126),Z2180,Z2180⟩,⟨(R u124 Z3029 124),Z6392,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4515 u100 100),(R Z7640 u88 88),(R u44 Z581 44)⟩,⟨(R u93 Z1486 93),(R Z5196 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2359 109),Z5856,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,Z6578,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3378,Z6660,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4656,Z7755,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5226 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),Z5976,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z184,Z3613,(R (R Z6886 u16 16) u80 80),Z184⟩,⟨(R Z983 u87 87),Z4808,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u39 Z1770 39),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2588 49),Z6126,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z3850,(R (R Z7173 u16 16) u80 80),(R (R Z350 u87 87) u103 103)⟩,⟨Z1203,(R Z4945 u20 20),Z1203,Z1203⟩,⟨(R u39 Z1987 39),(R (R Z5511 u87 87) u100 100),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2872 120),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z507,(R (R Z4247 u62 62) u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),Z507⟩,⟨Z1408,Z5089,Z1408,Z1408⟩,⟨Z2231,Z5692,Z2231,Z2231⟩,⟨(R u124 Z3093 124),Z6442,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3455,Z6730,(R u1 Z45 1)⟩,⟨(R Z748 u16 16),Z4738,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6012,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z255,Z3649,(R (R Z6937 u16 16) u80 80),Z255⟩,⟨(R Z1037 u88 88),(R Z4839 u100 100),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1829 44),(R (R (R Z5401 u20 20) u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6164,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z377 u16 16),Z3889,Z7248,(R Z377 u16 16)⟩,⟨(R u93 Z1293 93),(R Z4970 u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2037 39),(R Z5537 u87 87),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2927 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,(R Z4316 u87 87),(R (R Z7455 u16 16) u80 80),Z541⟩,⟨Z1444,Z5120,Z1444,Z1444⟩,⟨(R u44 Z2253 44),Z5737,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3219,(R Z6484 u88 88),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,Z6778,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4761,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1631 u16 16),Z5306,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2517 113),(R Z6054 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z3733,Z7004,Z285⟩,⟨Z1096,Z4871,Z1096,Z1096⟩,⟨(R Z1920 u103 103),Z5436,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),Z6210,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4041 u62 62) u126 126),(R Z7341 u88 88),(R u65 Z434 65)⟩,⟨Z1344,Z5003,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,Z6362,Z2992,Z2992⟩⟩,⟨⟨Z562,(R Z4386 u87 87),Z7530,Z562⟩,⟨Z1460,(R Z5156 u100 100),Z1460,Z1460⟩,⟨(R u109 Z2318 109),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),Z6546,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R Z6828 u88 88),(R u65 Z130 65)⟩,⟨Z928,(R Z4786 u20 20),Z928,Z928⟩,⟨Z1712,(R (R Z5333 u20 20) u87 87),Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z6090,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z3794,(R (R Z7078 u16 16) u80 80),Z303⟩,⟨Z1146,Z4920,Z1146,Z1146⟩,⟨Z1963,(R Z5464 u100 100),Z1963,Z1963⟩,⟨Z2779,Z6260,Z2779,Z2779⟩⟩,⟨⟨Z488,(R Z4136 u87 87),(R (R Z7410 u16 16) u80 80),Z488⟩,⟨Z1364,(R (R Z5049 u62 62) u126 126),Z1364,Z1364⟩,⟨(R Z2185 u108 108),Z5632,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6402 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z594,(R (R Z4546 u62 62) u126 126),(R Z7646 u88 88),Z594⟩,⟨(R u93 Z1490 93),(R Z5203 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2381 u126 126),Z5899,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3328,Z6584,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3341,Z6606,(R u1 Z8 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R Z4555 u100 100),(R Z7666 u88 88),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),Z5210,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),Z5939,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z163,Z3574,Z6848,Z163⟩,⟨Z933,(R Z4792 u20 20),Z933,Z933⟩,⟨Z1735,(R Z5340 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z6106,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3810,(R Z7108 u88 88),(R u39 Z310 39)⟩,⟨Z1155,(R Z4927 u100 100),Z1155,Z1155⟩,⟨Z1969,Z5476,Z1969,Z1969⟩,⟨(R u39 Z2804 39),Z6276,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z496,(R (R Z4183 u62 62) u126 126),(R (R Z7415 u16 16) u80 80),Z496⟩,⟨Z1375,Z5062,Z1375,Z1375⟩,⟨(R u44 Z2194 44),(R (R Z5652 u62 62) u126 126),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3042,Z6416,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3399,Z6676,(R u65 Z34 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4701 u62 62) u126 126),Z7783,(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1532 93),(R Z5234 u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z5986,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R Z192 u100 100),Z3618,Z6896,(R Z192 u100 100)⟩,⟨Z1017,(R (R Z4816 u87 87) u100 100),Z1017,Z1017⟩,⟨(R Z1817 u103 103),(R Z5368 u20 20),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z6136,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z356,Z3868,(R (R Z7192 u16 16) u80 80),Z356⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z4952 u87 87),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u39 Z1996 39),(R (R Z5522 u87 87) u100 100),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u120 Z2883 120),(R (R Z6308 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z512,(R (R Z4259 u20 20) u87 87),(R (R Z7439 u16 16) u80 80),Z512⟩,⟨Z1413,Z5096,Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R Z5708 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6458 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,Z6742,(R u65 Z66 65)⟩,⟨(R Z772 u80 80),Z4744,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1583 93),(R Z5270 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2505 49),Z6022,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3679,Z6950,Z263⟩,⟨Z1042,(R Z4849 u100 100),Z1042,Z1042⟩,⟨Z1834,(R Z5418 u87 87),Z1834,Z1834⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6180,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z386,Z3990,Z7264,Z386⟩,⟨Z1321,(R Z4978 u87 87),Z1321,Z1321⟩,⟨Z2048,(R (R (R (R Z5549 u62 62) u87 87) u100 100) u126 126),Z2048,Z2048⟩,⟨Z2942,(R (R Z6343 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z546,(R Z4329 u100 100),(R (R Z7466 u16 16) u80 80),Z546⟩,⟨(R u124 Z1449 124),(R (R Z5136 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u44 Z2266 44) u60 60),Z5746,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3258,Z6500,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,(R (R Z6785 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z905 u20 20),Z4769,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5316 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,Z3756,(R (R Z7053 u16 16) u80 80),Z290⟩,⟨Z1111,(R (R Z4892 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1940,Z5447,Z1940,Z1940⟩,⟨Z2753,Z6224,Z2753,Z2753⟩⟩,⟨⟨Z455,(R Z4065 u87 87),Z7386,Z455⟩,⟨Z1350,Z5011,Z1350,Z1350⟩,⟨(R u44 Z2150 44),(R Z5598 u100 100),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3015,Z6380,Z3015,Z3015⟩⟩,⟨⟨Z568,(R (R (R Z4416 u62 62) u87 87) u126 126),Z7611,Z568⟩,⟨(R u29 Z1476 29),(R (R Z5176 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2323 109),Z5810,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6556,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z6614,(R u65 Z21 65)⟩,⟨Z618,(R (R (R Z4583 u62 62) u100 100) u126 126),Z7711,Z618⟩,⟨(R u93 Z1499 93),Z5215,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z5960,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3582,Z6855,(R Z167 u20 20)⟩,⟨(R Z957 u20 20),(R Z4798 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1756,(R Z5345 u20 20),Z1756,Z1756⟩,⟨Z2575,(R (R Z6112 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u39 Z320 39),Z3816,Z7131,(R u39 Z320 39)⟩,⟨Z1167,(R Z4937 u20 20),Z1167,Z1167⟩,⟨Z1974,(R (R Z5492 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u120 Z2815 120),Z6284,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z500,(R Z4199 u87 87),(R (R (R Z7423 u16 16) u80 80) u88 88),Z500⟩,⟨Z1382,(R (R Z5074 u20 20) u87 87),Z1382,Z1382⟩,⟨Z2204,Z5662,Z2204,Z2204⟩,⟨(R u124 Z3080 124),Z6428,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3422,Z6696,(R u1 Z38 1)⟩,⟨(R Z719 u80 80),(R (R Z4730 u62 62) u126 126),Z7793,(R Z719 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5245 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5992,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z218,Z3633,(R (R Z6917 u16 16) u80 80),Z218⟩,⟨Z1024,(R Z4821 u87 87),Z1024,Z1024⟩,⟨Z1822,(R (R Z5376 u20 20) u100 100),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6148,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z363,Z3882,(R (R Z7200 u16 16) u80 80),Z363⟩,⟨(R u29 Z1260 29),Z4959,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2002 39),(R Z5527 u87 87),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6316 u16 16) u80 80),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z522,(R Z4270 u20 20),(R (R Z7444 u16 16) u80 80),Z522⟩,⟨Z1425,(R Z5103 u87 87),Z1425,Z1425⟩,⟨Z2241,(R Z5716 u100 100),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6470 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,Z6754,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4751,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u87 87),Z5284,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u113 Z2509 113),Z6038,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z275,Z3686,(R Z6971 u88 88),Z275⟩,⟨(R u29 Z1056 29),(R (R Z4857 u62 62) u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u44 Z1838 44),(R Z5424 u87 87),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6190,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4006,(R (R Z7296 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1328,Z4990,Z1328,Z1328⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R (R Z5557 u62 62) u87 87) u126 126),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6348 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4336,(R (R Z7478 u16 16) u80 80),Z551⟩,⟨Z1453,Z5142,Z1453,Z1453⟩,⟨(R u45 Z2310 45),(R (R (R Z5759 u62 62) u100 100) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,Z6520,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R (R Z6792 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z921,(R Z4774 u100 100),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5321 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),Z6078,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3762,(R (R (R Z7070 u16 16) u80 80) u88 88),Z294⟩,⟨Z1119,Z4906,Z1119,Z1119⟩,⟨(R Z1948 u46 46),(R Z5454 u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R (R Z2760 u56 56) u62 62),Z6240,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z471,(R Z4083 u100 100),(R (R Z7401 u16 16) u80 80),Z471⟩,⟨Z1356,Z5022,Z1356,Z1356⟩,⟨Z2170,(R Z5610 u100 100),Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z6386,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z575 44),(R Z4475 u100 100),(R Z7637 u88 88),(R u44 Z575 44)⟩,⟨(R u29 Z1483 29),(R (R Z5192 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),(R (R Z5845 u62 62) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3317,Z6564,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3372,Z6654,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4615 u62 62) u126 126),Z7740,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1503 29),(R Z5223 u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z178,Z3594,Z6877,Z178⟩,⟨Z970,(R Z4803 u100 100),Z970,Z970⟩,⟨(R Z1762 u100 100),(R Z5352 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2579 49),Z6120,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3830,Z7144,(R Z347 u87 87)⟩,⟨Z1172,(R Z4941 u20 20),Z1172,Z1172⟩,⟨(R u39 Z1980 39),(R (R Z5501 u62 62) u126 126),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2868 120),(R (R Z6296 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z504,Z4219,(R (R (R Z7428 u16 16) u80 80) u88 88),Z504⟩,⟨Z1402,(R Z5081 u20 20),Z1402,Z1402⟩,⟨Z2215,Z5679,Z2215,Z2215⟩,⟨(R u124 Z3087 124),Z6436,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,Z6721,(R u1 Z42 1)⟩,⟨Z724,(R Z4735 u20 20),Z7847,Z724⟩,⟨(R u29 Z1564 29),Z5253,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),Z6000,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u65 Z233 65)⟩,⟨Z1031,Z4831,Z1031,Z1031⟩,⟨(R u44 Z1826 44),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z6156,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z3886,Z7238,Z372⟩,⟨(R u93 Z1286 93),(R Z4967 u87 87),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2032 39),(R Z5533 u87 87),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u49 Z2895 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z531,(R (R (R Z4307 u20 20) u62 62) u126 126),(R (R Z7451 u16 16) u80 80),Z531⟩,⟨Z1441,(R Z5109 u87 87),Z1441,Z1441⟩,⟨(R u44 Z2247 44),Z5732,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6478 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3495,Z6763,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4756,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1628,(R (R Z5301 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2513 113),Z6048,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z282,Z3725,Z6996,Z282⟩,⟨(R u93 Z1088 93),(R Z4862 u100 100),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),Z5431,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z6198,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z4015,(R (R Z7303 u16 16) u80 80),Z406⟩,⟨Z1341,(R (R Z5000 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u109 Z2110 109),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),(R Z6356 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z559,(R Z4379 u87 87),(R (R Z7487 u16 16) u80 80),Z559⟩,⟨(R u124 Z1457 124),(R Z5148 u100 100),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),Z6536,(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R Z6819 u88 88),(R u65 Z127 65)⟩,⟨Z925,Z4783,Z925,Z925⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5329 u20 20) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z6084,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z298,Z3767,(R (R Z7074 u16 16) u80 80),Z298⟩,⟨(R Z1143 u88 88),(R Z4911 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1957,Z5459,Z1957,Z1957⟩,⟨(R u120 Z2772 120),Z6254,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z478,(R (R Z4115 u62 62) u126 126),(R (R Z7406 u16 16) u80 80),Z478⟩,⟨Z1360,(R (R Z5040 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2182,(R Z5616 u100 100),Z2182,Z2182⟩,⟨(R u124 Z3030 124),Z6394,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4516 u100 100),(R Z7641 u88 88),(R u44 Z585 44)⟩,⟨(R u93 Z1487 93),(R Z5197 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R Z5862 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3323,Z6579,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,Z6662,(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4667 u62 62) u126 126),Z7762,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5228 u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z5978,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z188,Z3614,Z6887,Z188⟩,⟨(R Z984 u87 87),(R (R Z4811 u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1789,(R (R Z5363 u20 20) u100 100),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6128,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z3852,(R (R Z7188 u16 16) u80 80),(R (R Z351 u87 87) u103 103)⟩,⟨Z1204,(R Z4946 u20 20),Z1204,Z1204⟩,⟨(R u39 Z1989 39),(R Z5516 u87 87),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2874 120),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z508,Z4251,(R (R (R Z7433 u16 16) u80 80) u88 88),Z508⟩,⟨Z1409,Z5091,Z1409,Z1409⟩,⟨Z2232,(R (R Z5696 u62 62) u126 126),Z2232,Z2232⟩,⟨(R u124 Z3096 124),Z6444,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3456,(R (R Z6733 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z750,Z4739,Z750,Z750⟩,⟨(R u29 Z1568 29),Z5263,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z6014,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3651,(R (R Z6938 u16 16) u80 80),Z256⟩,⟨(R Z1038 u88 88),Z4840,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1830,(R Z5403 u20 20),Z1830,Z1830⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6167,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R Z378 u16 16),Z3975,Z7249,(R Z378 u16 16)⟩,⟨Z1304,(R Z4972 u87 87),Z1304,Z1304⟩,⟨(R u39 Z2039 39),(R (R (R Z5540 u62 62) u87 87) u126 126),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2928 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,Z4318,(R (R Z7457 u16 16) u80 80),Z542⟩,⟨Z1445,Z5122,Z1445,Z1445⟩,⟨(R u44 Z2255 44),Z5738,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3234,(R Z6486 u88 88),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3501,(R (R (R Z6781 u16 16) u80 80) u88 88),(R u1 Z99 1)⟩,⟨Z883,Z4763,Z883,Z883⟩,⟨(R Z1632 u16 16),(R (R Z5312 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2519 113),(R Z6056 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z3735,Z7008,Z286⟩,⟨Z1098,(R (R Z4874 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1924,(R (R Z5441 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z6214,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4042 u62 62) u126 126),Z7361,(R u65 Z440 65)⟩,⟨Z1345,Z5005,Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z5588 u100 100),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),Z6364,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z563,(R Z4388 u87 87),Z7533,Z563⟩,⟨(R u29 Z1468 29),Z5158,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z5800 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3297 124),Z6548,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z139,Z3547,Z6839,Z139⟩,⟨Z929,(R Z4787 u20 20),Z929,Z929⟩,⟨Z1723,(R (R Z5334 u20 20) u87 87),Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z6092,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3795,(R (R Z7080 u16 16) u80 80),(R u39 Z304 39)⟩,⟨(R Z1147 u88 88),(R Z4921 u20 20),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1965,(R Z5467 u100 100),Z1965,Z1965⟩,⟨(R Z2785 u126 126),Z6262,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z489,(R Z4151 u100 100),(R (R (R Z7411 u16 16) u80 80) u88 88),Z489⟩,⟨Z1368,Z5050,Z1368,Z1368⟩,⟨(R Z2186 u108 108),(R (R Z5636 u62 62) u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3034 124),Z6408,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z599,(R (R Z4547 u62 62) u126 126),(R Z7651 u88 88),Z599⟩,⟨(R u93 Z1491 93),(R (R (R Z5206 u20 20) u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z5907 u88 88),Z2382,Z2382⟩,⟨Z3333,Z6586,Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38590 ok38590)
