import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s38682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 7674728322658879438870) (lf 57349)) (node (lf 10847144912193109418018) (lf 1144037461594194016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1098968479434702884) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989884648439812) (lf 3244397) (lf 9076861030542101807152) (lf 1188989884648439812)) (node (lf 130304812884133) (lf 1117009263874179088) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551661581) (lf 7896107283534492270646) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773452463) (lf 1071984265065775208) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361882121) (lf 810737553593761820) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308936883) (lf 117658213859356) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 136353804124246) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372058511608756486326) (lf 7674521151578461880332) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286299) (lf 954858789453594670) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 900819992307105846) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 1130484879860072462) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 9076545759876487626766) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3359035) (lf 9076590807967389319204) (lf 1204363)) (node (lf 92919941079177) (lf 900806791724777488) (lf 92919941079177) (lf 92919941079177)) (node (lf 1761481) (lf 100067235512366) (lf 1761481) (lf 1761481)) (node (lf 66527500738633) (lf 1098969578946330662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3342711) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 34637770711055) (lf 1008898685977493532) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 9372062982216054931510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329169461) (lf 7231754255613330292744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 783715955963707422) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573477) (lf 7527046288075924013086) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134423) (lf 698139315229851656) (lf 14430134423) (lf 14430134423)) (node (lf 991337) (lf 8707655913298387664908) (lf 991337) (lf 991337))) (node (node (lf 121506572181645) (lf 1144013272338382900) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 1117004869049188428) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 3293449) (lf 8560226076996030562318) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8707655927592038826022) (lf 10000343173)) (node (lf 3154485291) (lf 11543085072) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 9150539919346505515054) (lf 5436416009) (lf 5436416009)) (node (lf 7449976939) (lf 1098975076504469552) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552966797) (lf 11274575888) (lf 9076897090125446414440) (lf 112711552966797)) (node (lf 131403384938639) (lf 95667980976156) (lf 131403384938639) (lf 131403384938639)) (node (lf 1958031) (lf 138551351017536) (lf 1958031) (lf 1958031)) (node (lf 1135041812513849524) (lf 8707610875103090622472) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14295408773) (lf 95668787241006) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 112160789856286) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549304248956272724) (lf 1062934733338279944) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056427) (lf 9076861010750892507148) (lf 2056427) (lf 2056427))) (node (node (lf 1302685) (lf 12886237248) (lf 1302685) (lf 1302685)) (node (lf 9298023808193998979228) (lf 95669054717996) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 794719) (lf 1130517865612050452) (lf 794719) (lf 794719)) (node (lf 3277079) (lf 7231916391796985692180) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 1044931877552980016) (lf 2617434119)) (node (lf 33538124849165) (lf 12214255632) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679563) (lf 109963242962996) (lf 1679563) (lf 1679563)) (node (lf 138554371817676) (lf 1130531062973005892) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 9961376916589078724614) (lf 117653516083216) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1369129474381414416) (lf 7822320292945868685340) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123159329734856) (lf 117661435084876) (lf 123159329734856) (lf 123159329734856)) (node (lf 140204444672215) (lf 8707800026287440527368) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429708439) (lf 864785697394393132) (lf 14429708439) (lf 14429708439)) (node (lf 35737953558581) (lf 810742502201393196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 792718755963994124) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678942) (lf 7674521152677973508110) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773132750418740527108) (lf 963886874261880899) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819292335) (lf 9371810775139363586092) (lf 12819292335) (lf 12819292335)) (node (lf 1892515) (lf 936833944711200790) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 7231862349700968775702) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 90119) (lf 3211569) (lf 9076861016248450646038) (lf 90119)) (node (lf 100617059377319) (lf 16912449603) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 123156845821996) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 91269867438118) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490004103) (lf 3244399) (lf 1071964470836232248) (lf 13490004103)) (node (lf 8707709976289488486564) (lf 16912449552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 112162400469046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 1099008061853302892) (lf 1990771) (lf 1990771))) (node (node (lf 10035389073414974177288) (lf 918820090991370268) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1482805) (lf 9150593952646429409308) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 138553498501216) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393785) (lf 7231862344203410636812) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1286173) (lf 1116988376039227438) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 12215189558) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 747682759824424974) (lf 8389369885) (lf 8389369885)) (node (lf 3260675) (lf 8560081961807954444302) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1107975676205924388) (lf 1089541)) (node (lf 128104447402121) (lf 95668786282512) (lf 128104447402121) (lf 128104447402121)) (node (lf 1892567) (lf 7896071250339426730030) (lf 1892567) (lf 1892567)) (node (lf 13282196222757368004680) (lf 96760781733915) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 42334217674763) (lf 3391869) (lf 8707908145663846449220) (lf 42334217674763)) (node (lf 91277957943850287122169894) (lf 7084324429206577840156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854107422429315212) (lf 9371864829330008408128) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028083) (lf 6493893499862860808200) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46731190509587) (lf 900809546275553310) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 7084333437505344225310) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 738675560167014408) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554793) (lf 1044912086343680012) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 52228882882575) (lf 963870386754863158) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107757) (lf 15033761888) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130538755930636302) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 9076842997451894620174) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 1044926379994841126) (lf 11074117765)) (node (lf 15772000427) (lf 900815587817930768) (lf 15772000427) (lf 15772000427)) (node (lf 14027399365) (lf 9150593962542034059310) (lf 14027399365) (lf 14027399365)) (node (lf 16040943819) (lf 138001863180344) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 94562496643088) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 7084369465202851627036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 44535388905489) (lf 7822338331533634011208) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528440148023) (lf 8560081958509419560968) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1237015) (lf 109962438402120) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9150539910550412492830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 139104664527069) (lf 6493920524759159963662) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1843357) (lf 1144019866924638272) (lf 1843357) (lf 1843357)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 123709958095056) (lf 1071941933398343700) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391773) (lf 882786895388934164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 1107982273275691056) (lf 10134610055)) (node (lf 90673421238059478307651596) (lf 918844280247222288) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 117659824472116) (lf 1663115) (lf 1663115)) (node (lf 138554371571884) (lf 1098986071620747332) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 11745222795) (lf 1335312) (lf 11745222795) (lf 11745222795)) (node (lf 106114751766697) (lf 9298059818845317169180) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309199059) (lf 136353133035596) (lf 16309199059) (lf 16309199059)) (node (lf 136905775308983) (lf 9003074032256896827400) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 11544059948) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058262908980) (lf 954857690277511212) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1826971) (lf 882790748511567884) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 6493992582353198022670) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 1117009263874179139) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 109962706092076) (lf 17114325167) (lf 17114325167)) (node (lf 133056612319394) (lf 1130538756467507222) (lf 133056612319394) (lf 133056612319394)) (node (lf 3326245) (lf 6494001593950499291158) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 8707610890496253411364) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 1144052854756982908) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 138550008840236) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 936839992360697894) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3482023) (lf 1071971067906097208) (lf 13490266249)) (node (lf 8707709976289488437388) (lf 8264852999531353325596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443662515) (lf 1130538762238869612) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 138548935098396) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269653364884) (lf 138555109113976) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147497) (lf 6494001588452941152268) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606868) (lf 1144009971319988270) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056363) (lf 1008911880922333248) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 85221681070094) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 882783596854050830) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 128104984289417) (lf 112161460944912) (lf 128104984289417) (lf 128104984289417)) (node (lf 1646665) (lf 9298023799943902789678) (lf 1646665) (lf 1646665)) (node (lf 136904835915945) (lf 882802294390292528) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42334217805837) (lf 3359103) (lf 8781695128555888640080) (lf 42334217805837)) (node (lf 105015240155303) (lf 8264916049926136627228) (lf 105015240155303) (lf 105015240155303)) (node (lf 1958097) (lf 8265105220901695832128) (lf 1958097) (lf 1958097)) (node (lf 139104664576181) (lf 7674512142180183867400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981046450943836164) (lf 1008895937332641822) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857884217955877012) (lf 98966650126366) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510272585) (lf 85221278416904) (lf 6510272585) (lf 6510272585)) (node (lf 16712106216) (lf 8707745985290935238668) (lf 16712106216) (lf 16712106216))) (node (node (lf 10551960982613777399822) (lf 1116992774085738550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 16912810108) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 792718756500865044) (lf 17114603743) (lf 17114603743)) (node (lf 3375377) (lf 7231799298206673846292) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 8781587019075087368230) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 1135002771930857488) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399305) (lf 138550143057966) (lf 14027399305) (lf 14027399305)) (node (lf 59930162339885) (lf 138004279394360) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 17043571204107) (lf 100060054863888) (lf 17043571204107) (lf 17043571204107)) (node (lf 35737416622125) (lf 100066027552796) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632368042000) (lf 9150548940839411433544) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 113039213253971786519593014) (lf 936823494652919816) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 47832447049751) (lf 1376419) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 123155906297886) (lf 105015642742935) (lf 105015642742935)) (node (lf 778315) (lf 698136016963354636) (lf 778315) (lf 778315)) (node (lf 1139548161054703804) (lf 8781316789903305113614) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 319523) (lf 954875282128011340) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 7822239236948668891180) (lf 8523341879) (lf 8523341879)) (node (lf 827459) (lf 738675561106538518) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 7674728321559367811092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3309923) (lf 9076680886557006659632) (lf 1237127)) (node (lf 130304007577771) (lf 13422362640) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162635) (lf 9371954894725486215220) (lf 59928820162635) (lf 59928820162635)) (node (lf 13503584176538450182190) (lf 1130531063778312272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 783713206178758790) (lf 138546787147792) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105564995944616) (lf 112160655638556) (lf 105564995944616) (lf 105564995944616)) (node (lf 1089988771796639890) (lf 117661971955796) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140204310323415) (lf 7674485122781442850828) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10134659209) (lf 1144008874291871788) (lf 10134659209) (lf 10134659209)) (node (lf 499755) (lf 864786797241565230) (lf 499755) (lf 499755)) (node (lf 2056395) (lf 1130531059214909452) (lf 2056395) (lf 2056395)) (node (lf 8523817057) (lf 6494001589552452780046) (lf 8523817057) (lf 8523817057))) (node (node (lf 99517413499013) (lf 14362001475) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362543153) (lf 7896125292435443646508) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 90170355810340) (lf 7047258149) (lf 7047258149)) (node (lf 3260711) (lf 7231916392896497319958) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 8560081973902582349860) (lf 1335429)) (node (lf 8486285992611741450374) (lf 900805692213133328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284611965060) (lf 7379517380278345973806) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2023655) (lf 1062940781927301158) (lf 2023655) (lf 2023655))) (node (node (lf 9597722763) (lf 3162487) (lf 1108013059601662008) (lf 9597722763)) (node (lf 61026184060967) (lf 774711505353801756) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224480056519836713138) (lf 5534653800828964536328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 1144003926019784732) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 864783498035593246) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 129752774959212) (lf 1761367) (lf 1761367)) (node (lf 8121131065) (lf 792710503989641228) (lf 8121131065) (lf 8121131065))) (node (node (lf 12684861581) (lf 12080021539) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 13423149128) (lf 4362575925) (lf 4362575925)) (node (lf 16980353229) (lf 936833944174329870) (lf 16980353229) (lf 16980353229)) (node (lf 3178761) (lf 7674728318260832927758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8707908128071660404772) (lf 2483200005)) (node (lf 1044928033423917192) (lf 783720896249823248) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7047028805) (lf 112161863598126) (lf 7047028805) (lf 7047028805)) (node (lf 128108541313192) (lf 1044931880975925296) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112710479093899) (lf 3506559) (lf 9076870055333542608976) (lf 112710479093899)) (node (lf 131403519221903) (lf 6715398554930970476572) (lf 131403519221903) (lf 131403519221903)) (node (lf 1663119) (lf 9150593972437638709312) (lf 1663119) (lf 1663119)) (node (lf 139104664330421) (lf 7674584199774221926408) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 99516339626131) (lf 1134993975838007326) (lf 99516339626131) (lf 99516339626131)) (node (lf 65425170178103) (lf 105563719991326) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120967253) (lf 936833943771676680) (lf 8120967253) (lf 8120967253)) (node (lf 1007723) (lf 8707800028486463782924) (lf 1007723) (lf 1007723))) (node (node (lf 12819095703) (lf 918839888039215168) (lf 12819095703) (lf 12819095703)) (node (lf 16980091061) (lf 7379481350381815316524) (lf 16980091061) (lf 16980091061)) (node (lf 2089183) (lf 137998641856532) (lf 2089183) (lf 2089183)) (node (lf 3195157) (lf 7231871355800711905300) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 9076861025044543668262) (lf 1543577607)) (node (lf 24741897609229) (lf 12080021520) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 100067638165556) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 138005084799032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 109955995164688) (lf 25840603766799) (lf 25840603766799)) (node (lf 11215908654132681342992) (lf 105563585773596) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027432137) (lf 139651399532616) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672243) (lf 8781532959386884407304) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671546515) (lf 783720904101576748) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 138549069316126) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 738675560435449868) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 6124994650483552600078) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 13690830915) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 7822284272944942678060) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 1130500273559961622) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 8707908119275567382548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338245) (lf 3260777) (lf 9002947953457562779696) (lf 40133315338245)) (node (lf 103915728511117) (lf 13690830864) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 1130534362313244752) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 92369916755996) (lf 26939175854089) (lf 26939175854089)) (node (lf 7717953587) (lf 8265096193911231774748) (lf 7717953587) (lf 7717953587)) (node (lf 5704818709) (lf 138552693194836) (lf 5704818709) (lf 5704818709)) (node (lf 9372063017957968363702) (lf 7231790286609372577804) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269787) (lf 864786796906020910) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 954862088324022324) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 1098963530625744908) (lf 6510321749) (lf 6510321749)) (node (lf 8389599297) (lf 8560036925811680657422) (lf 8389599297) (lf 8389599297))) (node (node (lf 810742502000967812) (lf 15033720928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304816) (lf 9298077842039919706156) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852564517) (lf 1130517866685792292) (lf 7852564517) (lf 7852564517)) (node (lf 3391789) (lf 9076590800270807924758) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 9076680872263355498518) (lf 90117)) (node (lf 10847144907794593103878) (lf 16644333688) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 9371900847131911159852) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1107975678689460260) (lf 7047274535) (lf 7047274535))) (node (node (lf 1188989885118226438) (lf 3260781) (lf 9076897059339120836656) (lf 1188989885118226438)) (node (lf 130303739076749) (lf 14362001424) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947140) (lf 109963377180726) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1130534363923857512) (lf 16040911023) (lf 16040911023))) (node (node (lf 44533509398541) (lf 819744752848519196) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388627) (lf 9150548916650155622428) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 138552827412566) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 8707538819708075819020) (lf 2039929) (lf 2039929))) (node (node (lf 1302683) (lf 963865983540813870) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 918834390816620598) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 698140415144149006) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 792711603501269006) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3391803) (lf 882795691481956388) (lf 1335435)) (node (lf 128104447402149) (lf 918821190502694928) (lf 128104447402149) (lf 128104447402149)) (node (lf 1892553) (lf 9150404811357684154414) (lf 1892553) (lf 1892553)) (node (lf 13282196222757368004680) (lf 1130537658029604902) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3449251) (lf 8781587035567761784900) (lf 1155085)) (node (lf 61027123585063) (lf 11275567132) (lf 61027123585063) (lf 61027123585063)) (node (lf 8117504253868195217548) (lf 109964048269376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389332) (lf 7674476113383164837896) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 810737553727979550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 8264916051025648255006) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577716439) (lf 1130484879457419272) (lf 16577716439) (lf 16577716439)) (node (lf 8121032761) (lf 9002803818478277361676) (lf 8121032761) (lf 8121032761))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 14228455508) (lf 4094074909) (lf 4094074909)) (node (lf 8523620447) (lf 1130533258372415502) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 8781587005880947834894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 9076590809066900946982) (lf 11074084997)) (node (lf 3154468875) (lf 1116987273641295888) (lf 3154468875) (lf 3154468875)) (node (lf 57729796874249) (lf 8265105211006091182126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 1107982275759226928) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 11275624464) (lf 9076870070726705397868) (lf 774704907278172292)) (node (lf 7010555477762724118670) (lf 8264952078723155656732) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159822) (lf 139650862661696) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1135043461982617780) (lf 792708304966385672) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14295670933) (lf 98967322124340) (lf 14295670933) (lf 14295670933)) (node (lf 65424633159703) (lf 9150503881753393463326) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248285167688) (lf 1130533257969762312) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 2072701) (lf 5534689832924518449166) (lf 2072701) (lf 2072701))) (node (node (lf 1581215) (lf 12885450816) (lf 1581215) (lf 1581215)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 794705) (lf 1044920335634071572) (lf 794705) (lf 794705)) (node (lf 3293463) (lf 7674638249566820237332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 1062946276330897456) (lf 9597689991)) (node (lf 59926403915789) (lf 1116992771199516688) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 112162266251316) (lf 15772262603) (lf 15772262603)) (node (lf 138554371817644) (lf 1062957274601717828) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 9961448974183116652550) (lf 123156241842192) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526761) (lf 8265042150715703230492) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 123158993305676) (lf 1728595) (lf 1728595)) (node (lf 140204444672183) (lf 9002947931467330224136) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282159239) (lf 918828892922937388) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 864785697729937452) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827027) (lf 792710508485935116) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678910) (lf 8559964868217642598414) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773348927599370608674) (lf 1008922875703066708) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 7527172396562072010796) (lf 12819292319) (lf 12819292319)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 7674584207470803320854) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3244337) (lf 6494001601647080685604) (lf 155655)) (node (lf 96218610196615) (lf 17046986878) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 9298167914032467279916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 137999849816102) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3285391) (lf 1098986069003108408) (lf 11342520453)) (node (lf 8707655931444491223180) (lf 17046683664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 9150503894947532996662) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 1108015258624950299) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389090457605750796) (lf 954852741669879836) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 31339638579237) (lf 9298167905236374257692) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 139653010145376) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147497) (lf 7674584201973245181964) (lf 8121147497) (lf 8121147497))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466523) (lf 1116992774421282870) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1130494775464869902) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 8707655914397899292686) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7674728330355460833316) (lf 872488965)) (node (lf 97318121808009) (lf 100066832859152) (lf 97318121808009) (lf 97318121808009)) (node (lf 1761415) (lf 8265006131814288850990) (lf 1761415) (lf 1761415)) (node (lf 1621361843598311496) (lf 96767425577008) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 24740957921293) (lf 3416479) (lf 9003056050843736145988) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 7379472334386467536924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898083468) (lf 8265096213702441074752) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641320661) (lf 639585917635510280) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29139004465157) (lf 918823944785068062) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098981675319574692) (lf 8264925058224903012382) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510272597) (lf 747682759421771784) (lf 6510272597) (lf 6510272597)) (node (lf 16712122612) (lf 1062926485121597452) (lf 16712122612) (lf 16712122612))) (node (node (lf 10551816850382935736334) (lf 1008906383028650038) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107741) (lf 1117015864165466208) (lf 8389107741) (lf 8389107741)) (node (lf 8523603999) (lf 698140415546802196) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 9076861011850404134926) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3457357) (lf 7674728331454972461094) (lf 13221601413)) (node (lf 11745452171) (lf 918829986595848208) (lf 11745452171) (lf 11745452171)) (node (lf 15638012101) (lf 9298167915131978907694) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 114359611818040) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 95668450738192) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781505959783715618958) (lf 7379517370382741323804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395921) (lf 112163608428616) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975260727) (lf 8781442887394336833544) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650327059) (lf 112161461657676) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730988573316399126) (lf 9371900839435329765406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 139104664527037) (lf 7231790287708884205582) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1843393) (lf 918844286085726280) (lf 1843393) (lf 1843393)) (node (lf 8523358271) (lf 9371756731943835041836) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1098963531162615828) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 936830091722686484) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 7674728336952530599984) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 954873077803057168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15772246155) (lf 123157382692916) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1107993270875504708) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 548880) (lf 10671480967) (lf 10671480967)) (node (lf 97318457409704) (lf 9371846795140289593372) (lf 97318457409704) (lf 97318457409704)) (node (lf 14295916691) (lf 138552156323916) (lf 14295916691) (lf 14295916691)) (node (lf 140204310421719) (lf 9076861008551869251592) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118209782210711) (lf 1116987276527599660) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405189058732695606) (lf 1008900885806055468) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1728715) (lf 1130511268005314572) (lf 1728715) (lf 1728715)) (node (lf 8523849849) (lf 7231862345302922264590) (lf 8523849849) (lf 8523849849))) (node (node (lf 99517413531813) (lf 1144030864524427348) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325151) (lf 9150485875051465343020) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 747687708499165220) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 7231871356900223533078) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 792723698129174564) (lf 1106053)) (node (lf 100617059360903) (lf 1144052852273938499) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 139649520484396) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577847527) (lf 1130517866820010022) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3195253) (lf 1098992666072973368) (lf 900812293645844612)) (node (lf 1433647) (lf 86871887822876) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 123157516910646) (lf 121510062301381) (lf 121510062301381)) (node (lf 16577880275) (lf 1130538762373087342) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 10469531676) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 139648446742556) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098995421161226388) (lf 139654620758136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440295481) (lf 7231871351402665394188) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606860) (lf 819754099167117364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056347) (lf 12886278208) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 137998239203342) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 936826793187803150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 8781587017975575740452) (lf 1409392645)) (node (lf 792726454291169416) (lf 116559507521552) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416069) (lf 109962840309806) (lf 5436416069) (lf 5436416069)) (node (lf 136904835670185) (lf 1130511270421233712) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 80999653353768227677749252) (lf 3383707) (lf 9003056057440805912656) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 94568469331996) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712271) (lf 117660629778496) (lf 1712271) (lf 1712271)) (node (lf 139104933028053) (lf 8707529810309797806088) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10182981059645083369476) (lf 10940039198) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098981675319459988) (lf 9150395795362336374814) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120967255) (lf 137997836550152) (lf 8120967255) (lf 8120967255)) (node (lf 1024123) (lf 8781532961585907662860) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777367054) (lf 1135007172595253302) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16980123837) (lf 17047027838) (lf 16980123837) (lf 16980123837)) (node (lf 1827031) (lf 792714906532446228) (lf 1827031) (lf 1827031)) (node (lf 3408145) (lf 8559964871516177481748) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 9002947947960004640806) (lf 7231862348606289805445)) (node (lf 1417261) (lf 864790088797028368) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 139649654702126) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 129752774836280) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25839664226315) (lf 105564055535632) (lf 25839664226315) (lf 25839664226315)) (node (lf 26941189365777) (lf 9150404801462079504412) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513254010118275088) (lf 123158724870216) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 113039213253971786519461942) (lf 7674728314962298044424) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10256632915856606773254) (lf 136350717468792) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322663) (lf 9298167906335885885470) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 698139315498287116) (lf 680011) (lf 680011)) (node (lf 1139548161054572732) (lf 9002677718788222386190) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 8264961094718503436332) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 747682760361295894) (lf 827427) (lf 827427)) (node (lf 3359007) (lf 8560226080294565445652) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1368199) (lf 3178857) (lf 8560226095687728234544) (lf 1368199)) (node (lf 103915728511141) (lf 1117002666804314128) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 136351522422836) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648378493627318318) (lf 1062963871671484496) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 9346855575561) (lf 139648916504592) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 9150503880653881835548) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 123159530176596) (lf 1744981) (lf 1744981)) (node (lf 140204310323383) (lf 6051198665889813790732) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1237129) (lf 1144008871808360492) (lf 1237129) (lf 1237129)) (node (lf 417835) (lf 900815594260594734) (lf 417835) (lf 417835)) (node (lf 1663131) (lf 1062934733606715404) (lf 1663131) (lf 1663131)) (node (lf 8523817025) (lf 747675607227482126) (lf 8523817025) (lf 8523817025))) (node (node (lf 810742502202319010) (lf 1117010363385823299) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11806208975238779568176) (lf 8265060173910305767468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 882795697320525860) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 7674638250666331865110) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3211577) (lf 8707655926492527198244) (lf 1138823)) (node (lf 8486322021408760414342) (lf 10469212176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112163609419908) (lf 7527091332868290822190) (lf 112163609419908) (lf 112163609419908)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3228023) (lf 1108015258624950328) (lf 11476770955)) (node (lf 61026184060943) (lf 819747501627588636) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 136351656640566) (lf 130306960629957) (lf 130306960629957)) (node (lf 2007157) (lf 6124949611188743929864) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1144000075715338268) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 11275583518) (lf 64324987297813) (lf 64324987297813)) (node (lf 7986667543) (lf 698134917183275016) (lf 7986667543) (lf 7986667543)) (node (lf 8121131113) (lf 7231916387398939181068) (lf 8121131113) (lf 8121131113))) (node (node (lf 14832345229) (lf 12080930868) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 1117002670025932872) (lf 4362575917) (lf 4362575917)) (node (lf 14832738461) (lf 1130517865209397262) (lf 14832738461) (lf 14832738461)) (node (lf 3211529) (lf 8560172033800502018062) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 9076861023945032040484) (lf 4630683653)) (node (lf 1044931881915957384) (lf 810742494416699408) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 4899512329) (lf 9150503890549486485550) (lf 4899512329) (lf 4899512329)) (node (lf 1117020816129196200) (lf 1130531061630828592) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 112711552835723) (lf 89620666875920) (lf 8781713156148537688168) (lf 112711552835723)) (node (lf 96218744414351) (lf 7084333436405832597532) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681615) (lf 9298167925027583557696) (lf 16040681615) (lf 16040681615)) (node (lf 1135043461982863572) (lf 8707601867903835865096) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12147990677) (lf 1144003926154002462) (lf 12147990677) (lf 12147990677)) (node (lf 31339772698647) (lf 9150449838557864919070) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868937) (lf 1130517864806744072) (lf 8120868937) (lf 8120868937)) (node (lf 2072827) (lf 8781587004781436207116) (lf 2072827) (lf 2072827))) (node (node (lf 12819095695) (lf 954868685058244672) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 7527055302971760164908) (lf 12684992669) (lf 12684992669)) (node (lf 1826975) (lf 882790749048438804) (lf 1826975) (lf 1826975)) (node (lf 3277077) (lf 7674593213570546450452) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 9076897053841562697766) (lf 2617319431)) (node (lf 26941055082509) (lf 900819985864507408) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 8265006135112823734324) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639725) (lf 138005219033144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25840603750411) (lf 112155286593552) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369129474381430828) (lf 9150449837458353291292) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206733) (lf 9372062992111659581512) (lf 15101206733) (lf 15101206733)) (node (lf 136905775538391) (lf 9002893888271801679880) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12282159251) (lf 810742501865848876) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 139648580960286) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643)) (node (lf 8523800687) (lf 6493929531958414721038) (lf 8523800687) (lf 8523800687))) (node (node (lf 1351717) (lf 1135019264605519939) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 137998776074262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 9076861015148939018260) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1188959098322862084) (lf 3309929) (lf 9076734929752535203888) (lf 1188959098322862084)) (node (lf 130304812916909) (lf 1117004865827602448) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 105565330604086) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 1130538760359821392) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 774708756574732316) (lf 44531361898505) (lf 44531361898505)) (node (lf 3691405331) (lf 116558702215196) (lf 3691405331) (lf 3691405331)) (node (lf 7852433429) (lf 139652204838996) (lf 7852433429) (lf 7852433429)) (node (lf 9372063017957968232630) (lf 8707529812508821061644) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 237595) (lf 900815593925050414) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 1008905283852566580) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 1107970729880502284) (lf 6510321741) (lf 6510321741)) (node (lf 8389402689) (lf 8707610878401625505806) (lf 8389402689) (lf 8389402689))) (node (node (lf 1368103) (lf 15033172035) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 9371864818334892130348) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 1044925283906158628) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 882787994900561942) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 8560226081394077073430) (lf 155653)) (node (lf 10847144912192639614982) (lf 16643981379) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336097181701) (lf 8265105209906579554348) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986864231) (lf 792724804284579878) (lf 7986864231) (lf 7986864231))) (node (node (lf 1188989885118226436) (lf 3309933) (lf 936856480001851448) (lf 1188989885118226436)) (node (lf 130304812884109) (lf 15033171984) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 9371846809433940754486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 1130538761970434152) (lf 17114718383) (lf 17114718383))) (node (node (lf 44533509398537) (lf 864780749122306076) (lf 44533509398537) (lf 44533509398537)) (node (lf 16308953267) (lf 9371909845535072895004) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319253) (lf 139652339056726) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440393833) (lf 6493992581253686394892) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 954863187835650102) (lf 1564827) (lf 1564827)) (node (lf 8389369933) (lf 1130485979371716622) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 7231916388498450808846) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3473723) (lf 936838887815708708) (lf 1335443)) (node (lf 97318121824393) (lf 10603446288) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646727) (lf 9371765740242601426990) (lf 1646727) (lf 1646727)) (node (lf 1621361843598311524) (lf 1107976778201088038) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 15944059559947) (lf 3187075) (lf 9002947964452679057476) (lf 15944059559947)) (node (lf 61026049777679) (lf 1116985077034582044) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 112163071557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 112434528969722038816768052) (lf 8707493781512778776584) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1220629) (lf 1220629)) (node (lf 134702859460773) (lf 94568603549726) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967038103) (lf 698140414741495816) (lf 14967038103) (lf 14967038103)) (node (lf 991289) (lf 882782497342423052) (lf 991289) (lf 991289))) (node (node (lf 1302559) (lf 918834390481076278) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 1117009267095699540) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 9076734911060837531662) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221568645) (lf 3408201) (lf 882796790993584166) (lf 13221568645)) (node (lf 11745468587) (lf 1144008871808172048) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 117659421818926) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 1130538758212337712) (lf 15906726091) (lf 15906726091))) (node (node (lf 918820095354028164) (lf 11274838032) (lf 9076897092324469669996) (lf 918820095354028164)) (node (lf 8781505959783715651750) (lf 98966515908636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712209) (lf 9298276011418640646208) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 7231916385199915925512) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 100066833752118) (lf 117110136348821) (lf 117110136348821)) (node (lf 93694038668630720082395158) (lf 7896161313535881281566) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549304248956272712) (lf 1071941932593037320) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 8389566573) (lf 6051198666989325418510) (lf 8389566573) (lf 8389566573))) (node (node (lf 1843359) (lf 1135012667535679552) (lf 1843359) (lf 1843359)) (node (lf 4362592311) (lf 7527082324569524437036) (lf 4362592311) (lf 4362592311)) (node (lf 15101321425) (lf 1130531059751780372) (lf 15101321425) (lf 15101321425)) (node (lf 3326231) (lf 8707655917696434176020) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 1071953475719856176) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 900825483422728208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 9150503893848021368884) (lf 13758980235) (lf 13758980235)) (node (lf 130307833036972) (lf 1130533261996294212) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 9961448981879698046982) (lf 123151745310736) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783085) (lf 109961632350236) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 136905775440087) (lf 8707908112678497615880) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 14429642887) (lf 954857689941966892) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 900814494748966956) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827019) (lf 85221546852364) (lf 1827019) (lf 1827019)) (node (lf 1148555360443547838) (lf 8781325797102559870990) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10773348923200854310916) (lf 14228414548) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 7822320301741961707564) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8707601875600417259542) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 7231871364596804927524) (lf 286727)) (node (lf 127005338443943) (lf 17046683715) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 9371954890327439704108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 882796796832153638) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3309935) (lf 1044949469739221048) (lf 13490004101)) (node (lf 8707709976289488486540) (lf 6641539521041959993372) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577896691) (lf 1108015261108060268) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389090457605750792) (lf 963856087936163868) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638579221) (lf 9371954881531346681884) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653364932) (lf 9372063005305799114848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 991351) (lf 8707601870102859120652) (lf 991351) (lf 991351))) (node (node (lf 10478020865789331144716) (lf 1135002771931029550) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056371) (lf 1144014372185554998) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 792718756098211854) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 8781442890692871716878) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 8781532974780047196196) (lf 1409359877)) (node (lf 128104984289445) (lf 105564391079952) (lf 128104984289445) (lf 128104984289445)) (node (lf 1892487) (lf 105564793733166) (lf 1892487) (lf 1892487)) (node (lf 1621361843598295112) (lf 96765278093360) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 42333143965709) (lf 3506557) (lf 9076861041537218084932) (lf 42333143965709)) (node (lf 97318524510375) (lf 7527046286976412385308) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712331) (lf 116561118134336) (lf 1712331) (lf 1712331)) (node (lf 136905641320629) (lf 7674485120582419595272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 46732801187861) (lf 954852741804097566) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574676) (lf 95668115193886) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5839167561) (lf 1130494775062216712) (lf 5839167561) (lf 5839167561)) (node (lf 136905708437736) (lf 7674728317161321299980) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10551960965571011592206) (lf 12215148598) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 1144037461929738336) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 738675560972320788) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 9076870019049658892302) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 8560226090190170095654) (lf 11074183301)) (node (lf 15772016811) (lf 954858784151683088) (lf 15772016811) (lf 15772016811)) (node (lf 13490495625) (lf 9371954891426951331886) (lf 13490495625) (lf 13490495625)) (node (lf 9224444023324234301610) (lf 138002668585016) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828892453707908) (lf 98966985670672) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8781505959233624260750) (lf 7822239228152575868956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 116561655005256) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826975031351) (lf 9076590792574226530312) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47830836371475) (lf 116559508168788) (lf 47830836371475) (lf 47830836371475)) (node (lf 100617327796375) (lf 117658348077086) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 1107970729612066824) (lf 1007709) (lf 1007709)) (node (lf 139104127525053) (lf 7674512145478718750734) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 123158188507292) (lf 13423108168) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309039) (lf 7379517379178834346028) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 1107970730417373204) (lf 876645) (lf 876645)) (node (lf 3473693) (lf 1044916484390191124) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171591) (lf 3162467) (lf 8560172052492199690288) (lf 1171591)) (node (lf 97318390292645) (lf 963880277192015888) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 1130538759554515012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222791) (lf 136350381572112) (lf 11745222791) (lf 11745222791)) (node (lf 105564995961004) (lf 7822338307344378200092) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309215443) (lf 139651667968076) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421687) (lf 6493893502061884063756) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7896026205551422750854) (lf 1135001675037114412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405189058732695604) (lf 11544100908) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056403) (lf 936833944040112140) (lf 2056403) (lf 2056403)) (node (lf 8523849825) (lf 7674584203072756809742) (lf 8523849825) (lf 8523849825))) (node (node (lf 95119098552453) (lf 14362001443) (lf 95119098552453) (lf 95119098552453)) (node (lf 9371810785588483047582) (lf 9371846803936382615596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852597349) (lf 792723704772952100) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 7674593214670058078230) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 7231916400593078714404) (lf 1138821)) (node (lf 127005875364007) (lf 711654505045000208) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747289221) (lf 98967723868206) (lf 117111747289221) (lf 117111747289221)) (node (lf 1958119) (lf 1044926383417786406) (lf 1958119) (lf 1958119))) (node (node (lf 1138699) (lf 3277173) (lf 1107999865461932088) (lf 1138699)) (node (lf 26941189349415) (lf 9150296715071022415900) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 9150593966940080570422) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577880243) (lf 1130538762775740532) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 1116982328255512604) (lf 5570207763) (lf 5570207763)) (node (lf 31339638464533) (lf 783718704742776862) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002017000365523092) (lf 139654889193596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147449) (lf 7674593209172499939340) (lf 8121147449) (lf 8121147449))) (node (node (lf 85837127663780156267462668) (lf 918833290969448500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150015983770) (lf 954873083440300104) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 882790748645785614) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 1044913185855307790) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 9002947946860493013028) (lf 2483134469)) (node (lf 1044931881915957412) (lf 1376272) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874309) (lf 9150485876150976970798) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 936845489918836784) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017446539126980612) (lf 3408255) (lf 9076843033735778336848) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 9150359765465805717532) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040730767) (lf 9298122889031309770816) (lf 16040730767) (lf 16040730767)) (node (lf 139104933028021) (lf 8707538817509052563464) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 882790748243132424) (lf 8120885321) (lf 8120885321)) (node (lf 1040507) (lf 9076680866765797359628) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572064459407374) (lf 1144014371850010678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 1144050656069271672) (lf 12685058221) (lf 12685058221)) (node (lf 17114587351) (lf 1130500273425743892) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 6493992585651732906004) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3424599) (lf 9076734924254977064998) (lf 1105927)) (node (lf 26941055131685) (lf 900818886352863248) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107132035269) (lf 7822239241346715402292) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 138004547862584) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17043571204103) (lf 109955994902544) (lf 17043571204103) (lf 17043571204103)) (node (lf 35737416622097) (lf 7527136358968959959068) (lf 35737416622097) (lf 35737416622097)) (node (lf 1513262256791027728) (lf 136352864600136) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 113038991888536552793096246) (lf 8560172030501967134728) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10256777031044682629126) (lf 138549740724348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 9371954882630858309662) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 666609718919331852) (lf 1007699) (lf 1007699)) (node (lf 1139548160517701820) (lf 9076464695083194810382) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 1130494776001740822) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 8707800032884510294036) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8707800048277673082928) (lf 1122313)) (node (lf 97318390243469) (lf 1135017065582231568) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 138550545711156) (lf 42336231399437) (lf 42336231399437)) (node (lf 1648386740300103726) (lf 1130533262801600592) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 26939175854093) (lf 139646432993296) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691421747) (lf 9371864809538799108124) (lf 3691421747) (lf 3691421747)) (node (lf 5704933445) (lf 9371954912317672259668) (lf 5704933445) (lf 5704933445)) (node (lf 140204310192311) (lf 6493920523659648335884) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220745) (lf 810743601377476654) (lf 1220745) (lf 1220745)) (node (lf 94905178124558540946620442) (lf 963865989043896366) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9224371956932425629850) (lf 1130533258238197772) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523620417) (lf 7231871352502177021966) (lf 8523620417) (lf 8523620417))) (node (node (lf 774711505958748292) (lf 1135024762163740739) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575601) (lf 112161729380396) (lf 12953575601) (lf 12953575601)) (node (lf 7315693605) (lf 936838887815544859) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 8560081966206000955414) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3277113) (lf 8781442902787499622436) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1116978477548142608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561655931012) (lf 7896026214343152943150) (lf 116561655931012) (lf 116561655931012)) (node (lf 1892519) (lf 1071947981182058534) (lf 1892519) (lf 1892519))) (node (node (lf 13624254603) (lf 3252619) (lf 1108019656671526968) (lf 13624254603)) (node (lf 25841409253391) (lf 918826693429919772) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 138550679928886) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867061) (lf 6493884492663606050824) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 92369916772382) (lf 14161191059) (lf 14161191059)) (node (lf 93089501971846011145191444) (lf 1116985077168799774) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12618104422856248672278) (lf 698136016694919176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306077753) (lf 7674638245168773726220) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14832607389) (lf 12080144436) (lf 14832607389) (lf 14832607389)) (node (lf 4362575901) (lf 954875282463555660) (lf 4362575901) (lf 4362575901)) (node (lf 16980353181) (lf 1044920335231418382) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 8707745986390446866446) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 792724797640802342) (lf 4630814725)) (node (lf 1044931881915941000) (lf 900814488306286608) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 8265096203806836424750) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355079848104) (lf 1062946279485440048) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 95118293049477) (lf 85766403489808) (lf 9003074085033454960744) (lf 95118293049477)) (node (lf 131403384971431) (lf 7822203199355556839452) (lf 131403384971431) (lf 131403384971431)) (node (lf 1958111) (lf 9371954901322555981888) (lf 1958111) (lf 1958111)) (node (lf 1135043461982863540) (lf 7231871349203642138632) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14295474325) (lf 1144001175226966046) (lf 14295474325) (lf 14295474325)) (node (lf 65424767508519) (lf 109961766567966) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120967241) (lf 1044920334828765192) (lf 8120967241) (lf 8120967241)) (node (lf 2089211) (lf 9002947933666353479692) (lf 2089211) (lf 2089211))) (node (node (lf 14966579343) (lf 963875884313002048) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 7822203208151649861676) (lf 16980091053) (lf 16980091053)) (node (lf 17114587295) (lf 1130511268542185492) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 8560036929110215540756) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3293529) (lf 882802288551723056) (lf 1543626759)) (node (lf 59926672416805) (lf 918834384642424848) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249731208) (lf 105565196386356) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130307900154029) (lf 936856485035114564) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750407) (lf 112161125400592) (lf 25840603750407) (lf 25840603750407)) (node (lf 1369121227842879504) (lf 9371810766343270563868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206729) (lf 8265096220299510841420) (lf 15101206729) (lf 15101206729)) (node (lf 136905775538359) (lf 9076680864566774104072) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14429642899) (lf 810742495423397932) (lf 14429642899) (lf 14429642899)) (node (lf 1107986125593821334) (lf 9372062969021915398174) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 1130494775330652172) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 675618013189423118) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 29140078338053) (lf 1144026466477916236) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 882790749182656534) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 6493992586751244533782) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 9003056039848619868208) (lf 9740205138888510980100)) (node (lf 130304007577741) (lf 1144026463994478608) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 9298023804341949300790) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040943791) (lf 1062977065811017832) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 783715955829489692) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282405043) (lf 9150539909450900865052) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 123159664394326) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 6493929530858903093260) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 253979) (lf 918829992434565166) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 12080971828) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1130538755796418572) (lf 6510321693) (lf 6510321693)) (node (lf 8120967233) (lf 8781397854696597929998) (lf 8120967233) (lf 8120967233))) (node (node (lf 56628540203047) (lf 1117015863829921888) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 1062939682415673380) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 936831191234314262) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 8781587010278994346006) (lf 548869)) (node (lf 88859811120685952352403462) (lf 16912769148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 117659287601196) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927719) (lf 1130500274633703462) (lf 7449927719) (lf 7449927719))) (node (node (lf 11342520455) (lf 3162479) (lf 1062957271447273528) (lf 11342520455)) (node (lf 6936768500368374268044) (lf 16643981328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827885064449117683724) (lf 8265060179407863906358) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712696983726) (lf 1071986464089030764) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035244958226898321416) (lf 918823944650850332) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929043885775664726162) (lf 123155772080156) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 136354475212896) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147509) (lf 738667308461096972) (lf 8121147509) (lf 8121147509))) (node (node (lf 1269899) (lf 11678277678) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 1008906383364194358) (lf 2056383) (lf 2056383)) (node (lf 6241755165) (lf 738675560569667598) (lf 6241755165) (lf 6241755165)) (node (lf 3252619) (lf 7674638246268285353998) (lf 3252619) (lf 3252619)))) (node (node (node (lf 729663413244969092) (lf 3506491) (lf 1062939679261130788) (lf 729663413244969092)) (node (lf 128104984289447) (lf 94569274638352) (lf 128104984289447) (lf 128104984289447)) (node (lf 14430052487) (lf 7527136368864564609070) (lf 14430052487) (lf 14430052487)) (node (lf 1621353597059760200) (lf 1130538757541249062) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 24740957888523) (lf 3219847) (lf 9076734940747651481668) (lf 24740957888523)) (node (lf 91276186993368266130636814) (lf 1144006674798854172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132620) (lf 9150503900445091135552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 112434676557187076642734132) (lf 9076428662987640897544) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29139004465171) (lf 864780749256523806) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 9150359766565317345310) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 1130485978969063432) (lf 16577650839) (lf 16577650839)) (node (lf 8121032761) (lf 936825693676175372) (lf 8121032761) (lf 8121032761))) (node (node (lf 34636696838159) (lf 954863187500105782) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 14362673238) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 1130534357884059662) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 8707908115977032499214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 936839987327336486) (lf 10000375941)) (node (lf 11611234443) (lf 819750793317302288) (lf 11611234443) (lf 11611234443)) (node (lf 12101532530700077006856) (lf 123156980039726) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726059) (lf 107762541953080) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828891447050372) (lf 94568939094032) (lf 9076897093423981297774) (lf 918828891447050372)) (node (lf 8781442908838841073806) (lf 9150395794262824747036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395977) (lf 9372081002112122585152) (lf 53331750395977) (lf 53331750395977)) (node (lf 69827109511223) (lf 7674638242969750470664) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7822230220957683957892) (lf 105564391891008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 116558836432926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956256328) (lf 1130534357481406472) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 114852565098911132447113276) (lf 6124985643284297842702) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581213) (lf 1144019869408149568) (lf 1581213) (lf 1581213)) (node (lf 4362592303) (lf 8264952087519248678956) (lf 4362592303) (lf 4362592303)) (node (lf 15101305041) (lf 1062934734143586324) (lf 15101305041) (lf 15101305041)) (node (lf 3375389) (lf 9002803822876323872788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122439) (lf 3539291) (lf 1098975073886732336) (lf 1122439)) (node (lf 90673421184014633310388236) (lf 12885426192) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1925323) (lf 116560312827956) (lf 1925323) (lf 1925323)) (node (lf 1135037413930401964) (lf 1071964473856475204) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671480971) (lf 286736) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783081) (lf 9150485866255372320796) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 9371954907919625748556) (lf 14430150867) (lf 14430150867)) (node (lf 136905775440055) (lf 8781713103371979554824) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429905047) (lf 1008900885470511148) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023605) (lf 918828893258481708) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056415) (lf 137998104985612) (lf 2056415) (lf 2056415)) (node (lf 1148555359906676926) (lf 6125057700878335901710) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10773348927598900822020) (lf 14227767363) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 8265042159511796252716) (lf 12819226783) (lf 12819226783)) (node (lf 1990819) (lf 1130534358420930582) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 9076536757075279380502) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 7674593222366639472676) (lf 548871)) (node (lf 100616656707719) (lf 1135043456478969976) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 136350985551916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908967) (lf 1130511269750145062) (lf 1908967) (lf 1908967))) (node (node (lf 110512261111941) (lf 3342703) (lf 1062963868517138488) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 7084261378811794538524) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323595) (lf 9150539923744552026166) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662547) (lf 1108015258960576620) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389090457605734408) (lf 1008895937198424092) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 29140480991253) (lf 136349911810076) (lf 29140480991253) (lf 29140480991253)) (node (lf 990909030104334484) (lf 9372081019704308629600) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147449) (lf 9002749775282748817420) (lf 8121147449) (lf 8121147449))) (node (node (lf 10478164980977407000588) (lf 1144009973803499566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1400987) (lf 954868685393788992) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 1130500273023090702) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 9076590795872761413646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 8560226089090658467876) (lf 2483101701)) (node (lf 128104447385737) (lf 109962437656592) (lf 128104447385737) (lf 128104447385737)) (node (lf 126458200129670) (lf 9150449847353957941294) (lf 126458200129670) (lf 126458200129670)) (node (lf 136904835915977) (lf 138000520904752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42334217707533) (lf 3539325) (lf 8707908152260916215888) (lf 42334217707533)) (node (lf 97318524510351) (lf 7895981168451274506268) (lf 97318524510351) (lf 97318524510351)) (node (lf 1827025) (lf 9371900858127027437632) (lf 1827025) (lf 1827025)) (node (lf 139104664576213) (lf 8707502788712033533960) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182836931262867980292) (lf 963859941058854942) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 9150368773764572102686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120885333) (lf 792718755695558664) (lf 8120885333) (lf 8120885333)) (node (lf 16712122600) (lf 8560172032700990390284) (lf 16712122600) (lf 16712122600))) (node (node (lf 10551960982613777399830) (lf 12214362166) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 16644374648) (lf 12953559213) (lf 12953559213)) (node (lf 1843423) (lf 747682760227078164) (lf 1843423) (lf 1843423)) (node (lf 3293455) (lf 6493929535256949604372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 8707800042780114944038) (lf 13221666949)) (node (lf 15771984011) (lf 11677319184) (lf 15771984011) (lf 15771984011)) (node (lf 15638077641) (lf 136351119769646) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 127553751547960) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 100066497314832) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 8264961085922410414108) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060552) (lf 117661166649416) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 113039213253971786519593046) (lf 882780298319167496) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 30238650327047) (lf 123156577935456) (lf 30238650327047) (lf 30238650327047)) (node (lf 135801968418983) (lf 9150548917749667250206) (lf 135801968418983) (lf 135801968418983)) (node (lf 778323) (lf 1130538755527983112) (lf 778323) (lf 778323)) (node (lf 1139548161054703836) (lf 8707529813608332689422) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 303139) (lf 13422362691) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 7527091331768779194412) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 1130538756333289492) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 1098959680723943444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8781532981377116962864) (lf 11208417415)) (node (lf 97318390292621) (lf 1008916274136809488) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 9298167918430513791028) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438291503) (lf 1044949473161969744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 138549404860432) (lf 11745353871) (lf 11745353871)) (node (lf 105564995961000) (lf 7896125283639350624284) (lf 105564995961000) (lf 105564995961000)) (node (lf 14430134419) (lf 9298276018015710412876) (lf 14430134419) (lf 14430134419)) (node (lf 135805995245751) (lf 639588116658765836) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1237141) (lf 1135001672419401772) (lf 1237141) (lf 1237141)) (node (lf 499763) (lf 1116987276863143980) (lf 499763) (lf 499763)) (node (lf 1728667) (lf 1044920335097200652) (lf 1728667) (lf 1728667)) (node (lf 8523849793) (lf 9076536752677232869390) (lf 8523849793) (lf 8523849793))) (node (node (lf 99517145063557) (lf 14362632278) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 7822338316140471222316) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130500274499485732) (lf 7047258181) (lf 7047258181)) (node (lf 3227943) (lf 792716001547780118) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7674638258362913259556) (lf 1204357)) (node (lf 8486322024707362447522) (lf 92369445945360) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 116561924391109) (lf 9150395804158429397038) (lf 116561924391109) (lf 116561924391109)) (node (lf 16040911015) (lf 1130531060959739942) (lf 16040911015) (lf 16040911015))) (node (node (lf 1006739467) (lf 3309941) (lf 1099005860212703288) (lf 1006739467)) (node (lf 26941189316623) (lf 9297870667660967264284) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 9298167919530025418806) (lf 114912724033677) (lf 114912724033677)) (node (lf 16309182643) (lf 5239505895649074839560) (lf 16309182643) (lf 16309182643))) (node (node (lf 82814444134824463330082835) (lf 1134992876326379548) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64325255864357) (lf 819747501761806366) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653250196) (lf 85221278965768) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8121131113) (lf 8707610877302113878028) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312397) (lf 1008905283517022260) (lf 10537312397) (lf 10537312397)) (node (lf 1548349) (lf 963880282695057480) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 1130511268139532302) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 1107963581578018830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 9076734923155465437220) (lf 4630618117)) (node (lf 8560081976655523119240) (lf 136350717116432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120437257) (lf 8265060175009817395246) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080093864) (lf 1130517867491098672) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 81000834017453136196747268) (lf 3441023) (lf 9076861048134287851600) (lf 81000834017453136196747268)) (node (lf 105015240155279) (lf 9371720694350722990108) (lf 105015240155279) (lf 105015240155279)) (node (lf 1958091) (lf 123158187999296) (lf 1958091) (lf 1958091)) (node (lf 136905641074869) (lf 6493992579054663139336) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14295408787) (lf 1134996726899245086) (lf 14295408787) (lf 14295408787)) (node (lf 31339772796967) (lf 9150404802561591132190) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256201) (lf 1130511267736879112) (lf 6510256201) (lf 6510256201)) (node (lf 1007731) (lf 8560226075896518934540) (lf 1007731) (lf 1007731))) (node (node (lf 10671546511) (lf 900825489529700416) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 6641611587432091074604) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 85222083723284) (lf 14967038111) (lf 14967038111)) (node (lf 3358995) (lf 7674584206371291693076) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 8707908129171172032550) (lf 1006706695)) (node (lf 26941055131661) (lf 918833285130780688) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 110016824868412175078228012) (lf 138004682096696) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 25839664226311) (lf 109962102112272) (lf 25839664226311) (lf 25839664226311)) (node (lf 35737416605713) (lf 8265006121918684200988) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396644407632368042000) (lf 138551887888456) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 113039213253971785714155574) (lf 8707745983091911983112) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 10256777044238822162438) (lf 139649252352126) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 855784546461073558) (lf 136350046027806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 698140415009931276) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 6051207674188580175886) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 13691543628) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 7527136367765052981292) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 792718756635082774) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 8781587009179482718228) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338247) (lf 3228009) (lf 8781587024572645507120) (lf 40133315338247)) (node (lf 130304007577765) (lf 1144024264971190288) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 139650057355316) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538450182190) (lf 1071971070926241872) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 44531361898509) (lf 734173611149213724) (lf 44531361898509) (lf 44531361898509)) (node (lf 3557187603) (lf 7896161312436369653788) (lf 3557187603) (lf 3557187603)) (node (lf 7852433477) (lf 136353669906516) (lf 7852433477) (lf 7852433477)) (node (lf 9372063017957968363734) (lf 666609714423037964) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10067542152) (lf 819750800632234030) (lf 10067542152) (lf 10067542152)) (node (lf 1564861) (lf 11678318638) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 1071941932861472780) (lf 1810525) (lf 1810525)) (node (lf 8389599329) (lf 7674593210272011567118) (lf 8389599329) (lf 8389599329))) (node (node (lf 810740302977712260) (lf 1144031961552699459) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12953559217) (lf 9150503889449974857772) (lf 12953559217) (lf 12953559217)) (node (lf 7852564549) (lf 936838892849070116) (lf 7852564549) (lf 7852564549)) (node (lf 3375405) (lf 8707655918795945803798) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3309881) (lf 9002803831672416895012) (lf 1335431)) (node (lf 97318121824421) (lf 1144000075715018768) (lf 97318121824421) (lf 97318121824421)) (node (lf 116561924366468) (lf 8264961095818015064110) (lf 116561924366468) (lf 116561924366468)) (node (lf 1908841) (lf 1130534359494672422) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3277175) (lf 8560226106682844512324) (lf 11476787339)) (node (lf 61026049810471) (lf 954855490448949276) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 139650191573046) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 630578718380752904) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 7084324430306089467934) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 1130481580922486792) (lf 16577650899) (lf 16577650899)) (node (lf 8121131065) (lf 8560081960708442816524) (lf 8121131065) (lf 8121131065))) (node (node (lf 103914386137229) (lf 1135006073083625524) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389140541) (lf 13691584588) (lf 8389140541) (lf 8389140541)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 3260681) (lf 8781532962685419290638) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 7674638259462424887334) (lf 9463472261)) (node (lf 1400875) (lf 918828887084204048) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 116559910174766) (lf 7047094345) (lf 7047094345)) (node (lf 1925227) (lf 1071953478740197424) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835717) (lf 89620801110032) (lf 9076861061328427384936) (lf 112711552835717)) (node (lf 105015105872015) (lf 8264925057125391384604) (lf 105015105872015) (lf 105015105872015)) (node (lf 1826959) (lf 136352327729216) (lf 1826959) (lf 1826959)) (node (lf 1117027414004367540) (lf 7674593206973476683784) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 12147925125) (lf 94569275613228) (lf 12147925125) (lf 12147925125)) (node (lf 65424767508503) (lf 9150485867354883948574) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054145634376) (lf 1130531058946473992) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 2056435) (lf 9076734909961325903884) (lf 2056435) (lf 2056435))) (node (node (lf 8191210140077751713934) (lf 1008911880586788928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 8264925065921484406828) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 936833944576983060) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 792714902036152340) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2617368583) (lf 3342681) (lf 936845484885475376) (lf 2617368583)) (node (lf 59926672416781) (lf 1008906378532012048) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9298023803242437673012) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 1044942876092203076) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81604190059559036492267526) (lf 116559171977232) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369129474381430800) (lf 7527172387765978988572) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556937) (lf 116561923440716) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204444672231) (lf 8560226073697495678984) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12282224791) (lf 819749701120606252) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 783720904437121068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 792710503452598284) (lf 2056413) (lf 2056413)) (node (lf 140204310388927) (lf 7231799294908138962958) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 55528894341157) (lf 1144026463994478659) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114341567) (lf 9298023798844391161900) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1130511268676403222) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 738672806019235862) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205138888510980100) (lf 3195245) (lf 9076843016143592292400) (lf 9740205138888510980100)) (node (lf 103915460010125) (lf 14227767312) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162573) (lf 9371810780636921724982) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718439) (lf 1130533264412213352) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175837705) (lf 783712101566103580) (lf 26939175837705) (lf 26939175837705)) (node (lf 12148170899) (lf 9371900838335818137628) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 9371954913417183887446) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372063017957162926262) (lf 7231799293808627335180) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 221203) (lf 918829986596020270) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 1116991674909655092) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 698139315632504846) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 9002758783581515202574) (lf 3162371) (lf 3162371))) (node (node (lf 10846928735012479320070) (lf 1135030262339436640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 680003) (lf 116559775957036) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 1044917583901818902) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p38682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc8aa805900b6015c02a91331eb312cc7ac515582de45528a9c4f9001600048a9510f8266443c2a15157914e1f828aac07700b6015c02a9133095a12cc25884af1b1636247a38f731efa13e48ab8f79089e45628a5c5190a853e3608d8394816f02dc19a810100ee016402d805700aa3e3457f8b05096612c47ac8f6503aa187410d8227043e3d8c7ab8f5d0e4e44a62ff85ef001a00048948629015e21f40f287e98f221fa257fcf8d02de457c57f810100ee016c02b8055001600048a58f771f76411c15c84f920a2455c826860f085e1464293915520a9452e02a81d5056a0acc30e8fa31e9a3e4c10d84f9044e455c7d04aff8802040403b805b00ae01d402a800b000211742108aff1c223ddc7098fbb208e0adc0db82af097e12e427c816d023e04841ca8575033a07342df87250a8e452c88e515f9f1a028c8af916582de100403b805b00ae01d402a84ad096612c425791631ee63d1c6c58f7d1b1213e48ab8f7922b3183c21785190a4e14848ac8f80a2c70754156861d043610bc10f815d00a6009c8b0c1870141457e0b78f8d014645840c180ef02b2100403b805b00ae01d402a84ad0962113c8af87a583aa0ab43d280a1043e014c013516189ba028c0e6818100ee016c02b8055095a12cc25884af0842113c0b6811f024230042af819d22a2457e7b98f471ef23df48aec4f922ad454615882ad07293e3607f810100b2015c8a880ff020201dc0b78f8d224f016c02b8055001e002c0008f87207e3f0c82f84c103aa187427c90770436455c8398223224e405a7c6c16f1f1a456a893c5fb062a449c2065157801e00042f785ff0e4e455a8adc0ff00ee016c02b8055095a12cc2578d8f1b1a3dc47c18f490c3a13e421785190a4e14847c791598aea1c542e3911308da13827c6c16f01fe01dc02b8f89801e000425984b1089e3e0c7a48f891f1a1c9c27c85ef0bfe455e31491050819455638a91538a86444c8a5c859114e02b43dc8130a25f150c888840ca24b02b40578ab29f17222c42d4c018aea0dfc0d14b059ec20acc7f64aff844e1e960ea8854816f03fc080807701462c1405b80ad0f492aae2c6846109b6128a3d2c3db066a016402d805700aa19dc5558aff0f4a072c7c58bf295ff072c1ed8aff08c210048928ff3094605bc2cc85931f8613e45fe876d1801449626c8be89f171db41fc83b317f1300e3b68c109557015c02c867707b60cd402d805515561e9489a8bfa95570f6c5558aff875e091414381d315fe38dc71a8f871fe640fc1ca80e90c3a047c10d8bed83da009a57fc24515d312cc8a44aab88c20f6c2008aab09b23fcc251816f0b263f0c27c913518052aae89a8bec8f0f00840b6467785ca0b9c5b640b7960a0cd407f810100ee016402d8055001e002c00081c7016e2ba423684810f0e19dc7f9903f02de075430e8fc3043613e409887bb0f1620fc20685ef0bf641cc3d4c223202d19de0e3878707b6015c33b47a587b644ba3c3c2e505ce2a6205bc1c7160a070c1ed80ff020201dc8a580b708da1204555805700b2452c1ed833500b6015421086771c6e38d47c38ff3207e41d40b682bb023e0e541d983af0cd119de25984b11f160b2412682450cc902de080914b038e2c141ed80ff00ee028c0078009000202dc3d287a90f021e1c443883d0816172c2e68677155744bc555467780b2015c8a59125038e072c149840115fe1a1433b84b31f192c1607f810100ee028c05580af15d22c128a8cff3229b12cc7ad4ae9a29a0f6c0e581c722a22b8c3b683f907662ba28a8c059229a44940e39150a24b003c00580011fe605bc7e184f902624494204515189b22bc2582c3db038e2c1489a8aea960b071c0e5840115fe1a142dc83db229d2bfe57a8b0d09b2118425184210b262c142958afea29f1cf43b3514d85ce071c551514b85ce0f6c0e39135154d452625882c8a20f1c443009106a28f0acc7af51458e7a087430b861b0ed1450e0ea821ca2830ebc17483f8a27f091417182c8a27b04dc0a08026a27703bc12282c8a273164c28751378b26145a89ac73d0b721a143b3513383aa187410e51319076229c40d512f875e0fe2896c83d225722743d451298bfe441a893c133224b20fc891c88b0f75220644e8880a21f443c3dc51218b1e0ee488fc73b0ea9447600780010a8e4444204511b914e20ea42ac61d04351fe645587f88f271e4c42a511985ce0fe288bc84110d21f9a88ac63308b9444e00780010812150c888c83b221f229c42c510d9022228c3e5510b8c661cba884c73d0ec5441e00780010bde102c31491059076229c43a51038d1e13c2880c245058943fe3068634915b1e5c45650fd8c261be287dc389059943e60eb81d9072943de53882d717d143d639d83bd0cbe1d5a879c3c521c11e563ca87b5021543c641790ef91561f22876c1eb076a0a1a407c8ab101d43ae46b8026a1d302fc0f8828ea1cf0bf4872c245076a0e52871c17b0b120642870c2f50691437e3ef90dd914a1faa86dc78110da176a401c89110051ffe45987fea1b3046401350d789ce1442454c8ab1151435641687d391661f4a3edc86b0fb522c645988b0a1a70ed414450d190e6229443647978f2e1f3a867c17b0156064c866c10b21971f2445587b2948729ec5fb80ad148529ee05580b114f54326326838f0ae9) (ReplayFast.packedGroup 6 0x1ea60ac80ff02020a0483580571f0e18740ea80b700ee01d402a913304360b0415d82bf20ee1ea4225842f097e149c83d8f850eb632123d4d05f20ee0a4c0db8e351c6e225c8394281820203fc0ac861d03aa02dc03b807500aa0a04899821906aa41ec82f84010c3a01540b781671f8610bc38a845d1b021ea2140c10100ae03fc0ac8f87036e38d471b81d5016e01dc15d82bf15960d54104834d20be41ec1ca816f1f8613e438a8d81202e1b2c18481f307760a041d781cd20ea16fc240911c8d97002c00086cb06d12b2e0ac80ff020201dc0b7912682b318740ea807700ae01546c784b315e605648998219044e087c5654aff8fc20792565c05502de059c21784b108923e7c7c88f9b1ed61e947a5415995e6363c02b805502b20d3410484b30c3a059c0af842f09ba11246cb8d9522a20fdc17883bb039905666c7861d00aa075410d82e315e612cc05b80770146015c03a816f095a12bc0ac842f179a458c29080ab22b22b2c0c08c0095e7363c259861d03aa015482a842f095a12c426c844f15fe44cc10c8355043e2bca6c0c5fb001e000427c8315081a44c41b44af3880201dc051805700ea01540b7815b1eaa014c7c48027030e028412382ed038e1cbc55aca4315e602bc55a4aff8c3a015482a842f089e136425884ad1b1e12cc57f834d04120d5420080770146015c03a8055001e00040b7815b1eaa3e247a285ef1b0218043148f5110ea13e43c2883b08193d1615681d51b3a367c0509151004e0fdc029827305e13606302800f000217bc88391290c52120443a87851076103427c84f71b0235fc7a28f4f1ea6454413b874b0cd13d567d48f971f5a45747aa4aff8c3a01546c781d504360b9c57f50559b1e028c02a905502ce44ca82ac42102ce45927c4c7150e223e527c2c73d0ed1363e30e80ff00ae01542598d8f1b1a3e248b38f849f13015c03b80ff0c3a015482a842f02de3e2282ac42102de456a7a1c8790373222c40e40b781fe040405180b703720cd402c805b00ae01547a18ff31fda2c148994f43866a01dc02c805b00ae3d6433bc05900ae01540ea861d2266086c82a8449085e12b425984b1095e45346c28d831eca0ab4113821f01423d8c7ab8f5d22b215d42778027009e19dc18a8f42a0ab451c7f8419d833a171c0e64cdb83a601440134cd189ce15d25f5c41f09b210723d2c3150ced1b2e0999169103519de00680010bfe1c9c2f8916c837302dc19a810100ee016c02b807500aa19dc89981b9209638447bb8e13036e03c425c84bf02de00540108fbb208e05b428c85270a42108482a85750e2a3dec20e41b9866a44cc2598f751b16362425784b1095a112419a8f731ede10bc2ef86190c1e3e0438a86cb0aea0484278850102da1cb40dc8cd10ed21b3466d46cb892621b411c8bea8cef1e9405b833501fe040402d805700aa1b2c825903f1c223ddc70981b7056e0abc25c84bf0cee05b400b811f02420e542ba83f7033a0734887c58d0b16107a33bc05b0202015c3d280ff016e1b2c7bb8077209605bc7dd9047036e40fc25f84b91c26384428c85270a42108482a85750e2a3dec24d904f083a105c028858d0b36403c0e682630ced126e24d8416a0f3126c20f4f7b89e6141c887831920a51b2e149833500ee016c02b805509663dd47b98449095a12c42578f7d1ede10bc30c860f1f023de438a86cb1ef61254270841b038a005c0b64f6f889236246c5915e97d71cbc5cd4bc3883610742c985748f4b0cd402a81d50c3a086c05b80ff020201dc02b8075001a00040b787a517863e1c7a68f93056a089c10f8fa31f423db439385ff22dd2f0e19a805503aa187410d80a305660aec160906b1f86417c71b8e351ede41cc2258223085e405c25c84bf0a32149c290831520f615d438a910f09e613ec20b9079093641d4326828b04c617a45f586ad1785443e0058001221d45a645387b89edf0acc16090771c6a38dc82f82bf057606dc19a805503aa187410d82930c3e225e39385ff047a014425c84bf01d2009c08f8121072a15d444b90750bd61904314867310e6369e4528886912f0674028849b0502107c0fc858b075a07323c7c78f112d1e9619a805503aa187410d80b701fe015c8b482b3044e1e946ce8d9f22ce3e6a573c4ad095e14842ba47a5866a015430e80a301fe02dc8b482b302de015c03a84ad095e05648b1842f22b214843d28d931b2215d23d2c72700ae028c03b80ff016e45a415a82b30c3a05bc19a805503aa086c10f84ad095e01d40ac916322b210bc2908da50a4e0a4c3d28ae69b4b369c6d285748f4b17fc3658f6e82b312bc25681d50c3a086c17382b302de13742248d951b2e1e9408f812102b245442ba819d03992b9e25784ad03aa187410d822705c60b9c159816f01460584290842122c645648b884e103921cbc5218ae6a2e3136c24a81cd1b4230027b7c00d00023d547b7916f8be20c548b6c62903ce45ae8ab8874a2d3015430e805709663e146c78d8d22cf112421784ad095e457e290857522b3171c24984e090db014420d46cb8c0a003c00685eb0c8218a4439878110da221c2ed86cb0ce145564348840816f02dc19a810100b2016c02a915522b244cc7f6515982de040403b805b00ae01548998f771f76411c0db80f1004205b428c852722a61c5482a5155866a)) (q (ReplayFast.packedGroup 6 0x41fe83f909320fe4232849c71f21654246415887c83cb073c01a826303c941fe393871b212541ee04c80f0a0f3026406346ff8d1a1afa37dc6fb0bbe1bfa83bc1d520ab186c10e482986ea20dc41448179146205a829c099018941460c381810189411e27486988cef229c449463d8c7a19da123c1d7048e009a81fc33d0409401e00f85e89fdb1c6c393909c912b1f9444588949faf0bf41ca4fd583aa185c2f44fbb840a3eb686e87989f5301fc3f0c7e11f47229c3cd480b913a202a7cfc62704063e6e86e8872909f21a44274f97914a201a7c4c2450585214645188509f03011420e4f7f8bd21cfc34985749efb013c20e4f7b8c1618da7bcc0110fbe22943bf41e9839e445c0f44f7587f6102a7b9c035007a3be27b7c5610ae6128a3c8c79110853d9e0e781e49ec71cfc7b14f6587f617bc21a840a9ec71a3c2ba4f61862a17c401c81e69ebf17bc21c86289ebb0da47acc7eb114a20627abc245013e03c27aac6b90ea53d4e0b085b7037d03362de83eb0ecd0326064801501993d46265810a9e9f164c20884a29e9b1cf42da86f50ec93d2e1ef8f478e7a1b643b24f458d5e17a23aac73d07be16c43b286130766163c3aa854b8c863212245c5b11b81121e243854b0915370639e83df0ecd366e3c987d69b2f32dc685876f1a11363e2cc87549b03119c3a085b90cf21d9c1c1864c990b1cec3a98c018d1a17a2582c04f08311e163cd878380221e143c14af382e608f23c5c73d0db21d942b186988f03003c000912e8cef418438a907e8c7b1c9c3889068855b0fa47c24159844618e205bc5f103c902861f29108801b056405b80ff020201dc02c805b00ae01540508ff31ec23fb458281d50c3a0d4410c9005043e3f8c7fe8723001a1304803400da00a17fc2f88ffd001a00043c040a182b2016402d80571eb202840ac805900ae12cc2588f648143056402c805700aa2bcc05083510c7a12cc156463d95e601540ea861d0142086410f835102b202dc03b805900ae003400084b31ec63d5c7ae85ff0f150286579815900b2015c02a82b301421c0c33b8209055a113c31e46778c3a075410d8227055b3d8c3938f5c81432bcc15986770412056402b80590c3a01d425684af02ee02847b1819d889e18e2050c15900ae01641598d83056206fc05182ad014236140ea807700aa0674013804f009a30047af419d855a0ac4181811d22a20fdc0ce467795e618740ea815901fe01dc051805900ae015433b821b044e087c7b18c01a2523d5a579c15901fe016402b914c9597140428385748f5316fc0e647a58c22086a3c5c5f10f0318a443a88790f0a1e2c3f0881d03ca0dac12983ef05d90d460ea8611044e086215bc75b17650a062ff862a84f7206440e87810f16226443c82738daa173c314415982b202dc080807700b6015c14083511eee411c39281b7208e05bc7dd8e131c22028c02a87a90972130413d904d0c1e10bc225904b1b0213e480786cb03a608b418481f703e6005400b826d04e609dc078816d0c9a0adc2f482af860a0e5213dc4c120a2384c70880550f4a4574807904b03a6014456580f119b60adc157827b023e2bcc1ca4acb898241448ae904b0f4a403c02881d3097e12e4010809f18022b2c211886d083a164c2534c0180a2074c7098e1104ee07e418486cb09e613ec83c9053220615d2565d0511c26413c3268aca84f701440e98e131c22015415b82af01d20b8c66d81f9023e0c241ca86cb04f613ec82947a9836e411c0b78fbb1c26384402a85190a4a14840b391532096108425c8b810aea3dec20e8417002a166c2c680f105ce07321a8c15900b6015c02a84b31ee60d4438a87271f023de42938afe86a3056402b805b09663dcc0b78f47016e01dc02a835109623df457f8f790f521e948ae8f671eea074c2248051085e2e6c5f581f70c321adc3964aff889e225e307842e8f53015c02d84b11efa12bc2568f731b12362c03a8f79047245747ba844900a221b45f5849309e615d4365850106323dfa1a8c15900ae016c259816f1e8e01dc28c852522a63dd42568f6e833b15d40ce83948503056407f810100b6015c7b884b3207d09ee0288273064a07e20acc897069a0d441aa828102b218740ea80b7020201dc02b8055001a00040b7815f04f63e4c7d28f4d0e2a1ea410c8227043e3e8457f8f6c8f53015c1aa8fa51f261c540b78f4d1b36366430e805502ce10bc1a681d5056a08248a88fa30f52112c7cc8d8109f23db43658273061207ca3d4c05700ea3e8422e87a91eda0144579c27303e909ee30e81d500aa003400082b30972130410c80f1044e087c0c3809f15e609ec85c90331fae42448588aff8c0245ba13dcaf304f52b2e2f4868915952bce579908d0e224252579c7270e2a42d213dc00d000209ec8128e4d211a17c41ca85ff0c520fdc43a82ed0f0a094c57f427b84f637046fc87a51ce109ee0068001072a0fdc176827b0c9a2bcc7e9902f215e0c542fa836903ce2f368ab881a95e717a43448acb1faa1e948184acb8bfe003c00686410bd6176c868862a912f0a040ac861d03aa040403b805700aa44cc10d82b3056a089c10f8f931f463e847b687a982de1e947a6428182b2187407f810100ae3e1c140906b0f520d541a8805502ce10bc26084bf089641dc7c2907b20be1c54397875b1a25) (q (ReplayFast.packedGroup 6 0x112c013842f097e13bc294488d8bc2009a33ac60d0cea474c8b746758cea405c8ee91c311194786025844b23bf127c20d51c38cea477407f8f0b01f23db43068df91bee06f4815840b1076229c3cd91c31fc6016404051c383aa0d54293821d224e1bea0dec1bd2385477607f8f0b006200b48158fb72367127c16f46758cea45be807916f0c1a37e46fb802900624594815844b085e106c28f8523234312742488574a2df409402d80810f361e84453886910761fcc40f91b2a2a3147c2ba488da02e403c02d80750466470c3c8c08120561e8c3c8840a8ecf16cc2ba4763808e3eda33ad0310c1a37e46fb81d50cea086410d91c3069e0d548158fe307f600c402c80810f36229c41d91a122fe1034205903509e6405c34686bb0772454233ac1d50c1a37e46fb8227202e03e407f8f6d1e1606f481580310816210441d8869114e22343cd808100b23f8c1aa8527043a130437d829320661d643208674881700c41fd80ff1e16102c206846d09f20b7c7db41bd889606f216fc04701f245bc7b642b7832e011c06241bd81320754025841b083a009c24e849109d615d42d981bd20f616e410486fa810740bc3b185d30b96477481b8083204a47743b380850f4221a440f880d0c22075438182df202e0d4411382b104360cd415b836a85bf18440ea91df066a0b7c10e51df8e063e8a8eec7670e06183439490350bee021481587a31056217c225914aa3b31b642f447678ba6172c3b3903723b2020e807805b01061e8443487f323b7081419e9024a3b3183c3b39025010a1e84434880d103e40dc38a91d3202e3e8c19a913305bf0a4c16f51d58d220e527d1c3f106d51d9e2e585d30ece403c02d80830f361e84453886910761fcc10283351f4640942938fbb1fc5474e11386368ecf02143cd88a7107607548e9860f1bf237dc31a844b205600c42fb90350d1a17a4321864723aa475c8998fa30df2148c3b351d7869e0d4c1ca51d58ba21d2c35e86bb076a13cc334846d0811474e81885f323a340ac8e7c60f2371473641588a090df229c43785daa397075410d478f889618e2351c03109ee45fc351878f1081472645288988ce31d6c33851c78c1e18e28e1c60f089618ea8d7c6d700f9468e00180e284df011c0cb809b04de030a8cfc02101951d8e817902523461c0c042879b0f461e84453882b10d220ec42f87f30ec6403c0e8805b22fa40d4394903f206d45f6307914b089640ac1fd803122f9452e217919d22951d8e04287a110d2203430781d50ec6470a8cec4f3235d1d8e8d1919d03aa02143d08869103e1c0c307833506d6467c10c83e1056f40dc6fc83f1202e46648198763056d46760ea80850f4221a4406879b114e20ec30791a7233a41528d1d1a3204946fe81984c11ed9468e8d19037010a1e8443487f3237e403c8e2c1d100b640fe304903ea37f02143d08869101a468c81b87150c1e07548df8335238744cc8ced19d043547063218664810b020c0008084a37f1e84434881f06d6183c31b919f844e467a8d1d1a3201e016c041879b0f42229c434883b0fe6207c81291b3a36646f6392805b03a2183c1b48205061217648d091bba05646e62258634a34740948d1800100b202147f1879b0a4e0d54453883b1f45468e0ea860f01061e6c3d088a710d220ec40f87252346215411390170c6a112c81583fb23420c248dbc3f106d9468e04187a110d2207c3cd88a710760cd41b48309234640ac1fd91a0a36b0fec018840c976b1d6c5da476787d21d9a8c0d1810cc13df62258f7ca3670cd419d8fa32363149c7f151af89ee13ec8158f7d1f6d46b687787d4a3571e8443491a9901a0b7a7d1c60f085e1bf4225868d2056469481a46d79f4620ea0cfc19f028d1b4e36b85d70da5469e30786e90e5210bc81a844b20564696018917ea347112c53951a1806210348bf84f30dfe40d28cfc3f1202d46761138293202e0b7e1f882de9f77074419d8fbb0105466e14b8202a3330ad41a85197809e05da8cac7210c51459e8b387f4a327463404051918c060cec393915b1f36461a8c7c8a50f3202028c6c7a3105621f4313427984f209bc1ca518b8bc61a1a8c4c27d018e11b424f902b0062102a8c3c5eb0c5145ee016917aa30b067c84e51838532080a8c0c5e30d7545fe1fd85f722fb13dc206517b82de3eda8bcc5af03993e062268f8095e7139c294489380ce024430e842f0a3208940ea861f0e4e45e42a1885910b6215c453888b114a224c43c87bd050240cc260867d1eda05d47db8af31fc601740898157067e40dc60090350bda0c6435285d70c5145e6048808b09e610728bbc1751f6d45d627c840ca2e701640ab8005010145c6023916f832e414a8b6c34322b5459e415887d0c494596017802b1e15458e43487a0a2bf18641afc067085d0d761ae838106bd457601f90789ec3073c7b0515b83a244c28acc1d1067a08147cd862aa29b1fbc3d6c89d0f59451e0e88203226b3eb404051318c060184102512f83a2044c19d820502ae1fc4199c88b0f810cbe1998379065d21560398854a25304f42cb8510a24f0fa489a511d88aa18d2883c55f0ab20f943b251038dc602823fdc8910ff5434612082aaa173140c2ba50b18c861a1a84ec099018504e634686bc817307e409c8145004e02e420f509587c20d5a849c5e7004d) (ReplayFast.packedGroup 6 0x1e6c3d088a710d220ec3f9881f237944d619d81d10c1e08143f588a50f32020401891baa227074407c8297010a3eb40ff503f822613e401d8132978707448cd47878b5e17222e9c68d0ded145e1dc8328810740bc0418eb90f0e05cc3078453085e14647f18bc3204a024c28b8045008200fc8158fb71e16174c8a987030c752f0e7f1860f08a610bc04581750452403c0309025057e16cc28c84531bf237dc7db903f225e40dc2e585d90c0e147c0cc9033205612dc5e1503f8452403c0308609225d145e19a833b0a2d174e39285d28f0f020c75c902f0c1e114c3c386389beb075442a4787a04a1e1c3078453085e08a480782bf02e637d27cbd14d01c537d611487a514b5226e41f868b0daa1ee68e687f48f4b1ba41ae4787a04a114c3928a728d9f08a431d4517a01e07543d245138a26156c28b4671875e0a1a2e9c11309f2055c2a187c51056217a158c157022645da10dcf970fd506f61bd82c2833300ec27c8113081a055c41c8131914a1ef2041d02f0106102c0cc85d30b9640940988f0b001a03cc8f38f6d201e451c04082930f4221a43f98b79040a3f8c19a82bf036e1e1c0784131a04a04c4205860f0332174c2e581bd201e016c04087a110d21fcc41f8205206e0afc394842f206a112c2fb902a837b04c4381840b0c1e06642e785cb03aa1ee47f18df5206e086c04080571eda19c444484c1113a40cc44d875b0da21b3c19a85190379086e6fa903703aa1c0c3078df91bee1e8c3d0882b10d2223c40f86711eda03e480b822706a2086c1588335069a09e41b583ef05e119c62e585cd036e41ec26082930ce240ca6fac1d50c1e149c1aa81bd837a10ba3dcc7030816016404087a3105622843dc8df5206d2ed628d86d48f731e8c415885f0f36229c41d81d50e06183c3949035234e452c0dec63310a904c6205819902623c2c00691e70102403c3d088690fe62de441f8fe3207e40da098c199081606f47f1903f206e1c5489a805b00ae403c7b681b720f612fc26082ad20662ed46fb8df9036e12fc0ea8099097247ac815907b0016183c104816f1f6e13e464d91372226150c2368859114e1ee4098818920a618d400b842102d944de3668d12a26b06640de8fe3207e40dc20585cb0b9a02043d187a1105621a444787f3107e403c8e9901701f23db40db907b09820a4c3399032a07f102c30785d30b96149c217844b205617dc81a868d0dfa0cd41aa900f00b647b20dec1990816173c2e5805901021e6c3d187a1114e20ac434883b0f7222843f98b79201e474c80b81bd206e1c546fac51b067e1b525bcc5d30b96210619d8204837b03e47b6840b0c1e06642e88df91bee07540de902b0be617dc81890350d1a17a44208fb709f2044c2048131026611b40c483090192196c35e484181f23db4023819705be197484e47818096477a3b1c2930ce50c4e23084c2833306643b1831320491d8e02d805723ca403a189c40b062602043d088690fe61d8c81b883f201e479c3c08f0a907f074481f47818626102c0408763206e1e84434881f0f4620ac450860f0f0206643818df91bee075410d835123320cd41f0903306d60fbc41f8fe3069a09e4178483f8e06146c3ddc75b0da51d8e3d1882b10be1e6c453883b0e061d8a3c0c19906261c0c3198631044e403c0e8805b085e0afc20580810f361e8c3d088a7105621a441d885f0fe6081430490370ec71ca48be90348817478c8b242bf867a0cec8d8903683331d8c80b80ff1e1603e47b6809906261c0c6fc8df7204a1e0481b87bb0526183c8f182bf201e075410d8199066a0fbc1b5881b114e20ec20584bf097247ac81542bf80b618248a341998c1e1eec18987630f02405c07c8f6d03aa086c15f82bb03aa03fc78591e301f23db40cc8fe300b202043cd88a7107645ba0ccc1d501fe3c2c07c8f6d01320c4c3818df91bee06dc1a68395097e12e40cc91eb039a40ac0b785bf08163edc3e4c83b09f2229c42c85468f770c4c3b18781206e409480b80ff1e1603e47b6870320f606dc7f18059067e478c04087a110d2207c1b5879185aa2dda3c0d025202e03fc78580f91eda0264394903507e22e4c3c883db07f206641d683af0192030c025804720563edc27b8319226e2de23b1c3130c66405c07f8f0b01f23db46fc90250f021d8c81b84c1097e40cc3b0875b19b11d8e03a82330c661ca481a8791204a026415f83f903320eb41d78c6101860c643b14791838641ea3c0c3f119451da632086548ceb044c0ab43139bf237dc6fa8675206e1e4402d805900ae00348078fe31eda3c2c0ea80992386409480b81b720f60afc16084b9097e1da48f5902b0816210441d883f10d2229c445881f10b21eec1898fb70673011c86c43138e2a002c00084f90f0204c4099854703120c4c2df857d039a064c1f787c906d622ac19c86cd0faa06ac5ae47918cea40dc3c8900f23b6459489a51db8f22403c33a903723c644d689a860903a2476a8f6d13504091e468f38f0b0f22478e3078df91bee00a4018802d20563edc225841b083a1274248842f0a061d9a3c8d1e323ce3c2c0ea8df91bee02648e19017097212fc3c891eb8096112c20d841d093a009c8f4c4eb0ae9479e07f80f3202e47968e18f6ca3c73db407c901723a7089c3078636a3870acc1a8516f8132183c205902b0096)))) (q (q (ReplayFast.packedGroup 6 0xd5482a427390fa228413945d590561e8c3e2917285bf172c316427b9d722e5c0418445059e187c812823d0e4e0b7c7f18527206e180413d8df5201e016c8ac427b8106146481282df1fc6149c81b86010e4e111419a827b1f450b7e041844500b20b7c80781d10c060afc8c88fbb040a40c43f591dd231d0b7e02c8519010611140ea8855066a17547db91b1010a020416f8031205546c619a80830e4e468a2eac0592352175433a51a9805a02028a8c6010e2218aa5cbc0831d721114167861f204a08f43938b9708ba46a402791b11fc601c408c915100b6015c8078f6d03aa187410c919b81d2009a8a8c11900e2020c8cd90370c0245448ac900ea2a3013c0ea861d0432009c149809501d245447b6879901f244d28cdd19b201e46cc8bdd17b010146ce04187a30f4220ac434887d0fe60a048c491bea363020c393844500b246cc8d8900ea367016404184450c0646447dd903101fe46cc78551b183aa2154039833522a2468e8d187a0a2a3013c042808101f245947b68099097e009c08e9150a353020c30f8eb9204a1c9c167823d088a3edc0bb80712352016c02b900f1eda075442a861d04320b0419a9033050221e4445881d1f4546a6016808301021e8c3d0882b10d221f43f9881f050240cc2608f6d2312403c8cec1d510aa0cd47d14b979d7240940418727059e187c11e8445172e46a47f1807102de10bc7db861d005a403c02d919ca353020c222851b00b240dc30c842f00e601b48078f6d0c0603e47dd51a78b1617228c1c1d12305468e434881f1f45467604180810f461e84415886910fa1fcc140919d2066468630a842ea33b020c039806d201e46247b6519b83aa0d5442a51898c062f0a8bec5ef0bfe189a16fc04f03aa37e46fb80f901fe3db4785806b01320b7c013849d092204743b351519bf237dc07f8f0b23420b7a848d0910f4544be34282aca25317ac313502f8dae0202291c52322a1315603d825f0f420b74434880c971b1fac452879900f51b3e25f85748a0701c4293842e8817468c03d415381f201ea041c153201e140c81b8609204a40bc30780830862102c033842f057e07445c68fb70d9e081403081711fc52e360a9900f0a0640dc3048083086240bc307840b00ce10bc2d99025057e14640e88df90e123f8c36782050402017c7b684c120661d8414c875b202e08c40b38b8c8d9f1b3c381902502a6403c817860f010610c42058067085e0afc3f588a510320dac1f8916f202d1c26030912e8a07102c0ba808308621b3c8178729206a4674307840b00ce10bc374851f204a054c80782bf0a0601147c0841b0b261442281d035204a3edc197851306323152205c153201e409404184311d72016c205801300e23f8c19d8503206e182428d843b0e1244bc81590351f6e226e285841c8a07102c009902f1d72020c8c4843b205610c420e841b0b261ca481280711fc6054c807833b00da1c0c6fc8df708c2226c25e85750a0605da44dc05b03a240cc26186070ac616bc2dd82050fd6229440c836b07de44a40e6440b9d72054c8079025205e183c04184311bf237dc2178519057e16cc20590350e1240dc293851f087640ac0bb8899809e107420d850922a5102e8128153201e40bc3078083086210bc15f85191d72102c8c4870300b61ca481b843b107e40ac3fa87eb1056229442f88a10f322064369807b06d61d6c3ba90330a8213042798f6d083a03cc0258f0a8e13016c304870911351b3e0418431205e126e307863482a740bc0a98229205e183c04184310c71054e3678eb902a61cac81780831d7210ec81580730d9e10c4307842f0b6607546fc8df70a4e147c36d86e90bd20874233824d0cfa15d4326917d0935054e81780730816409436787030c1e075444c91990982405c7b6805701f2054c03d83350f420874434829323512266367902f0e5240dc041843b205601cc81287030862183c21785b303aa37e46fb90330ec21d6c44c83351bea0874113901707e2330c1ed83f906f62a2c16480ff097203a48f58f0a91331d6c81780730c1e020c218842f0a321b4c44c88a510323e8c80b82270c71054e817807308164664260901702a63db2367c083086240bc30786cf231340bc0418eb9087647428bec50902ed054e07c83f100f6054c1b5516f846218e243fc8a710fd454e23085749ebb0cf47ae883ea26b038c447c8a50f55222644e88889043097c2f984810ed11f0610d82dc8d4744bc8bb46578ce61fd4415888e8baf22cc410837482a7054c40e45d58f82054e445879e810740bc0418073201e07440368f6d00ce3ae40388fe300aa004c00d90250676444c80b913502a617542e585d90c1240dc394903502ee175c0ff87ed0fd6229c452887f10761e64040803122ca46248158197018640c4225841b04a61d1423686568baf01c40338073201e3ae4812801300aa01b47b691351fc6054c30490370e5205dc81a86072066175c2e587030c1e007c14986a30db2183c8a5c6790bd11a8e0338eb9002637e46fb868708ce190c21284bd20621d14351902b226f106c20e85932171054e381833b03a23eec10280f30fd61fc478588a511161e6440c87c101020dac0028031005a0fbc0a9902b1f6e0694225841b093a065c3c381cca26b403c8128fe3067644d42e58609206e473c81580310102) (ReplayFast.packedGroup 6 0x37e442d82b108723edc815883b0f8a40d431284fb063221d48b4813290b7020c8128fe304e6150c137806505220cfc81b872700ba3db419a913301de053c4498b3e85233f8c139805d1eda13041489032903f01940ea822505660862148c26f089a40ac218916520490a2e145837b05211fd62ae84c284e709bc8bb8df904de37dc13984310a861874032842f0b66020c21c902b107640d43fa90250e4e14647f1867506321f0c434881f06d120ee0228f810836141c28091528feb09bc8bb85430c3a09bc0328083204a3f8c19f9037066a44cc39381d50c3e04943fa85ff206619f46009035065e0c643988c728feb04943fa8fe304e610c42a1861d04de019421785b3010610e48159025067e40dc28f87c5066a44cc14980450e4e14640ea862510e621e4452888b110e207442d883b20661a1433e8c01206a0cbc27d83190a820db442ac77518ed20ee3358673098618fc2ae84611802144420c47c584de01146fb8df90f8a454c20d47f58a8609bc19a861d00ca09cc218842f204a3f8c19f90370a3e44cc1498083087240ac02287270b6607546fb8df9058212e407490330aea009c2ff81230d2a1f143128873114a221c339863f0bd11f1613780830bda3e0428390348d47155c1ba886b10c9087621c821c8a8709bc7f1900f00c2020c301902504e610c435187c504dd09ce7f1826f010640943938273201e0744301833b22621fd4415885f10fa3d7c815844d1f0213cc2a187c58a32146c8af903684e709bc03381d50c3a09cc112885504320ad415987c5085e16cc261856b08ce14a437785e88f8b09cc1379025089a40ac04185ef03aa18741378067044a086415a90330bfe1c9c311883b10e90ac60ba826e84e718747f1902501061c9c13780671e8610bc28c9017112640dc19f827310561f1415848938c3a09bc033842f0106409439386e90db637d48998893205645d48739032a2eb075433e85e89077229c41d903122ed405e041872719a93d0e0419025202e0754393826f0122113442a902b066a17bc7a1516581061c9c13790e78bfe0b7c8bb4f4387e20dac7a1862ca0ab025c0715031807608727cfc02101853c2e32186609d730f8487347cf8f9e0dd4435c86b104d2e6e0db80f08fd720ac3fa47bd83a20a647cf47a19f36189a368c6130d97190c2f442df80763d7c882821c857f1c4c41f827b9f3618a2137ceb901061114072421d87f617bc8ba415580620202072c0e50a3209ec80b8eb901064094393815500aa016c02c8057201e3f8c7b681d50c3a149c1599037043a0cd40b5827310561e8c042800d20f63c2a0aac6cb02de4094041872701ca3ae430f8fe304de40dc0aa842700e6403c11c82bf17361ba45c0415581ca020c81287271d723f8c13790370da2186436582df01063ae47f1826f206e186439380e50a3209ec80b887310f221ec452888b10d21ef43f5885b0f4221042a2808122e6403c2df800522ca0cd46fa821d02aa065c17387ab834a0732368d0250106187c0ea900f04720afc4a986e912891b2e8128eb901061c9c0728fb723521e8c415887d02ee149c81b86010c5509e687883f281cb03940b78eb904f2403c02d80830c06074430f823901ca01c4812872704f6405c7db802d2352451c3d0829310d21fcc102883f066a40dc30c91cd004a05b40e182ee84f303940388eb9204a020c393861f03aa1874217845d04f2015c7b684c120661b2c7db8119009e009c368809910f63c2c434800d0f420212365c0e50c3a01c40ea827b202e3ae413c80571eda0acc10e8335098240cc25c84bf0106187c217845d204a1c9c6fc8df70d961b4443c887b111621a440e87a106d2021418c800d206a3c2c2ea804b093b127420f46d18502020a365cdf91bee13cc3658319159640d213cc0e51d7245ec0418279206e180407280710c3a4094393827b202e1e8c415887d114218a48c385cf20621eac0ea82b50c86087434383350eb21b423d5c08310fa46ea2eacf630aea048427842798106039430e81d51d724094393827b202e2e5c8c782b320663db42ff8057239a45ea072ceb9204a020c393827b202e187c7f1805904de40dc072900f04720cec42091910fd640c44528799103202041b5916507de09f4178426f8a361752072c08300e618740ea8eb91fc60164812872704f6405c6fc8df7237e46a40408fb722ca09bc07291bd0bfe40cc15a905506a60d3c8eb827907ee0bb2072c8791116207443988a50f563ae481291bf1fc601640409165000600a48d48fb70106187c039861d085e11740ea872704f6405c6fc8df7032e476c8e891dd23a637d482a829305660b8c1738f6d0186039404e81a522f2130a8eec50b0e61476e03981d5056a12f425b90552172474a8e8c26f032e216c40e80730c3a10bc0ea91db23ae474c1fb91d0a3b701cc0ea8df520aa1bec15982e30b72030c04e84c2a3a70cd41a9834f06d209e418480c30042051a8e8c19709e604dc2088547004e414c2df809d098616ec0e651cd8f4620ac43e91bca37f1e8c415887d010618740ea90250e4e0b7e16f91bca173142485c51bd810618a48c385ed206240d4600864323770a0481945d58e260cfc2ea82738c0209ca8d9c1d1054a080a206c3fb081946c60e88204908307443018840a31f0ad45cb4fa381e601fa5cbc06f03aa)) (q (ReplayFast.packedGroup 6 0x3d848b591f4a3ef079c81d51ef862642dc218881f1f56017c0ba8fdb23de42fc3018439215a019c02280930456426c81d8f610fbe437410182a50962430a8f7c43123db08c48e3503f80760fec08988a5207d0c4e218881f098a10fc21990bf215a019c44b912f10d216cc189515d82ea3f6a40fd1f7046242fc8ae90ad103e10d4903481fa2ba42b48fb8231217e207c8f691ef240d4576226804523ee08ac81d8231217e45747a080350be2426c112905924163f6c44d8171218a402418b806103ce437c420520ba3ee426c11890bf045640ec40f8f6122ae21d48fa9209887e481e25990b6a403448c3f251f780c605d47ed9201217e4814856803b240e010c81d85fb21360c540f387e5224640fc8fb520780c6024c21891eca40b011422c8092a403480484d52038e4209ca900c81f02ea3f6c3938273215a018c02291ff889a024a8f6c06323da42fc11891fb88a6024a8f6d1ed103f17f4301881f20b147b68ae91fb23da42da8fdc06308a247ec04951fd8e4e426a8fdc225045640ec82c909b0be2180c8fd8fdb1ec2455c43a87230c5147ee0b8900900c20cec041515d807e12cc85b91fb044a08ac82c903b0c0647f4856843522b947f621f85f10c06426c313887510f2455c0dc8f611fb6113444d90c51fda05c418b8369067640228fdc03f00c6024c8fd844d215947ee8fd903b00c600fc049843123e2457482c85fd103d47ee01f91f984ea07d28aec03d0be2189c43a911b22ae3dd47b3846d04a645728fbc173201147d6115909b20761c9c2f88628a3e7130486151f18c0637dc43a8873223643744158fdb02e2426c8b49008a3df00fc8f6d1e51e81479e8568fab00be180c84d8727010609cc19d8fdb02e240227a9c6031ea512ae02d91a8894b12942ae84aa881300ec20442c18582185c8a148a78582229a0b4c02702d203c28f2cf551b1d478e35485e8a31f191c8c751df8ff61eda8eec5cd2385476e17e8328a3a709342f451d18ad6130a8e6d1050c59470e14d8672a37f142c20f51bd8bba19828ddc5bb037d4646325918f813609428c4c47b206944b62f98097006e097c05a912d1ee945ee23c8f64a06b40d4269440989f210228bcc58d0b9145de23084a0a2eb0f941ca516f8b1e1d3a8b4c0611081459641287c68f931f2441551598b16143a7a9cf531e8545168a28f42a28f05343c15145a1ba40c2041c5ef0e4e020a38ec5ed0e3a18a26c7c0371b1d17de2fb840ca267146c81051318b760f8c0df512f808a106a87ac29711653e5e7cb81fea1e71c9c31650e78452019404950cf8c1a1ca42e950c98b963dd2823c4f9199140de1128065115540d6413883ca0670cec52d47dd8fba155a818c8730c5b18b42e5862aa057209c269502983a20cec42080830fda17443c1502580ce225a80bc229201f184431c4fe78b7a06fa7f1c5b10b91119623291609fbf0ccc0084fb79fbe0d0c8144f9b86760cf47f348d183a223448d8878d0fe53dce23d8f749edb1dfc41c4f55a20a37da7a9cf9b1bed1c5e38b8cd49e9b37dc2f7803b10ea446c2064f4380be46226fcc603040537de2f786269b1f11ec7b24b798e621a343974b3f854a22ce071914d040522ae15a88a78c2e0862452d1230021227e389889e91471874217483b889a20ea44fc60322b1227602d91468173074c05c4893874e433a3dec6030f790afe30182be9123016c7ae488b83aa4512443c741219121c602b918890d3182c8b7486780b62f0a431c06116f102de0e780b690c31cec7aa47558eaa122a0c8c17b032106ae0be81aa836305f40d847478e661d1a0f1c1cf03c507860e781e083cf073c0f3419382f6064a0cac17b032906360bd818c831f05ec0c7440987f61022207c3fb081d20de1b090f2836b05f40da41af82fa06ba0d6c17d0359081e0e8820683ff07440ff420383a2080a100c1d104011d7639a875c905710e481847dd906e1f723e8c8370fa11e8e41587a28f1b21a43c6485d90d221723e1c8690f851ebe43487ae9097224442547b591221ed2408c8a31021208e45588228f1322ac3c4484991562122412c8b31049045e4598116902722cc409484d9116227a413c89d10991e9e45387a68eff22943bf45db90e2176a2abc8670aad209643085569047218c2ab4375904e0dd23dbc82506e91e264118374822f1edc08b40118f1200423bfc77f00211e363c6801090fb1cfc82341e58bea0792435c0391ee521960c18f5290b71cec6c741598c220562091c18502451a6639f869884a3075c12847618e7a1d823b2c73d0ec908660ea8218842f075410b41a38302068a0fcc1d303f107de0e981f683e7074c0f941f583a607d2326c7410c991d4e39d87528ea31cec3a8474f8e761d3a183c1d9060d06fe0c181be8eaf1cec3ab481d8b7244ba281c6190a051f1603591c28a870f947a640cd8e7a033216fc07322650ac62cc90f48523180c139427b892e106a139c43905bd09be31282058b9a19ca005c26f02e6002a041c60303a209ec102400b80163f8c139805d1eda150c30e826f00ca0a442609033085e16cc81280830e4e17fc6fb826f1bf20ac4815883b206a17b43128879111620741b4831922ed0ac6041843922c9002e04190251fc609cc2a1861d04de0194148842f067e40dc393851f00ba3db426090330bfe16cc00580011bee) (q (ReplayFast.packedGroup 6 0x664775819d1e8200ac9028e8b1d223a347478101241a47bc03f8fbb1f561e6c3cc900900da446c8ab90dd112e482410191b10a4a148425c90ad053e0a8c19b85750aee22647ed831503c2079c13085f91052431445785070e8e105c2cc8a74a41f17e40f3520d88620664775819d1e8200ac902810100fe1e6c88d9209089642b2904c5fb1ee547e6307863923f2113c85b51f9a3f242b40ce8f41098a11ec2528b9ea3f3183c3c751f588aa18e28f5c1430659118e231864ca1eb11ec518440b81e6462485b419d83323bac8f5819d005200bc8fc903a833b47ac90281991dd6067482c840b0f3243d4040440ba186181c205920521ba47d20cec40b23d618440ce4bcd979a0da2902c1991dd6016c02b90590f8a3eaa900d201026547ae861822720b2181c0cc8eeb00b608b481d840b23d647d610182a5231147ae0cc8eeb005e1fcc8b18081086210ec8568b9b809609ea205c1991dd642dc22090c30816089c82c860703323bac02d822d207600bc84d90b723de3eac04c91eb01021e6486e8b65201201a45cd51eb83324814775440ba16e102c82c87c51f56066477580fb1469102e86181991dd6016c30391eb1f5603ec15282030fde1fcc3d69163081547ae861860703323bac02d909b013247cc8f5806d089642b40188081113a1e6414990dd01e22d940db9008a3d725248fa81b7013206647758e911d1a01b444b85b3097247ac856803101e24816149889ca3eb07ec84d900906ba0cec5c051f38332110477551f183323bac014802f03ea40ea8f7c60700b603ec8f4c2a500fe3eb410151e7a15a47460cc843b1dd5470e0cc8eeb01fe11ec269518989663eaa8aed1350f3143d621891c6a1cf112c20d50378c3a0862819c4c508f612945b3488980be2222818c723217d3f7e01a825b1ecd00ee01d831503cd2d96030833b2361222604b80f521e920ee17e83e106b520662ac85288ecf050c86b467582ba048a311c4e70ecd0c4e01e85fb04de0c5442187e903cd09be27c840c833305cc18990812012188c7a0803f10323eac02e8067033242fc22990e7112e416428c829721360cec0ff87f1066619d48ae419980ce20647d5831321023a44746861f0332180c2ff90592186426c393826f114616cc25890b7087e03f43168a7311121cb441d90ac84df426c3938431089a42b4444862c8333402440c8fab00ba0664137905916ca10c422690ad1bee222643a911b1fbd09be28c80671f560c4c84082972062080c8d087ef21ba430c4448873238609bc2e685350f790666804819920b205d47ed8709213540c621891e68333402440c8fab00ba2d94218844d215a0fec2f780911bea0cd40cc915c96cb019c3118f41007e228c04982210b66426c81d852909ce40c4110903b0be2426c393803f16ca18a4856843f0832125c85b4fdf905645725b2d1fd1ebd20663118f41007e018c40c809316ca4164218844d08a642b48f890be96cb018c3118f41007e206404c81d50c3a37d4013821907c22306181835a903302443118f4121361c9401f9009118240ec189908116ca206c40c81b922ae437443c90331fbe42fc114905900c207fc14c91f29fbf3f7c81d503380c60cd419d905921ce0b0485f90c30be217fc3124b65a0762d9419a9033067642fc1149058a06740ec03183130c3e17c411a82c1218617fc312903190ea455c7efcf6122b92d961b4831522b9230604c80631d223a34110822f2136416485f80610c06210439390dd10e63d7c8568cdb089a3e0425c84bf10da164c8f44623a012188c7d588c116ca40c47ef8221045e426c82c835d217e48248194fdfa062028c189908120760a2c01a825b147a3f7c856909b008a05d481d8fdb02260c540f087e5224610742798132a0630c4c8408103240d40a62fd8f67222e10325b2c06301460c4c8408093008a010c856903b0516096c5b28fdf8866481a460c0a31182113422890ad216e129423d8a7891830c4c840810308a242da311c623201205d47ed81130066426c0488313210203d404b805d1182114c85f48c18e4e23147ef88c10efd3f7e21890309ef31844468d1cb043207dc75c81f48c47188c8ae481f87060a32311c0332012044c189908101ea025c02e909b0c4640ec021881f1193019c049481fa1364024110822f20b20d7485f833b0c062342311c0330146076c0e7825b062a0a2c4648f7903c10c4e40f8fab02ea3f6c814905900ca0894311843106263f7c04990ad008600fc81d8f41039e025c6fa88a302ce402484d805d062a40fa189d0b70626188a7efc04508ae024a311d02920b240dc861822500ca05d47ed8fdf1e8200fc049844d08a642b485f85ff0bde20ac88d887523fa188a7efd02920b208946fa833500ca05d47ed881f1f56025c019918908a2228c0498519008a010c0b390ad207640241fd81cf00ba044c7ef8156a31340a482c903702ea3f6c40f8fab216e03dc8e8844d08a642b485f91891055474603288a30b6605cc8e88528a05305cc81490bf23ea47bc0ba8fdb00ce183c2299205085e42b42d984f90a52139c5ca51e7889a479a814d1f523de207c7d5805f02ea3f6c906903b0086426c39381f504ea3d0404b803302e640240899028a41b17c49058f612135482e3019195a2ae21d48ca51f5a3de05d47ed8231045642fc84d903b0c06) (ReplayFast.packedGroup 6 0x1f862fc831b00f61f840f34219843242fc7d5909d2102000c30b916b215a426c7be903b089605627bed1b7062a0c5c7ed90c50a163df28b5c1991dd600c410c90bf1f56427484080f90006185c02b91d100fa1e7c0dc909b233a088c81d91b703323bac0188fab00ae427484080f9043242fc8e8807d0f36446c8ab879f03724674111903b0bf63dd4236909b1fbe3d047b38253062a3f6c8c48047003645aa8cec00321363dec381919ca313086485f8e911d1a467c2fd9188a33f0c240cc8eeb00623eac02b909d210203e410c90bf23a201f43cd915722363a44746840d1eea13cc236826f1fb6011c7bc903b1ece094c0cb919f028d47be3488306a36f0664775802f01f2015c03d879b22ae1e7c0dc81e70bf642b422586350e0646da8f4c79f03720da28dcc5fb0e0646e4856462b8b721d9210ccfab213a08620cfc047033d086684081991dd6086407c862b010947760258418a33306640428eeaa32717c47ef518d80a2107a8c2c72506d945ae0cb80caa29b458c43d862ca247202c16e44b98be212e284ec003213a42fc0399198a13b000c7d581991dd618ac84e81991dd6015c0b48f41224640ec0178080a247087c13a90c3809207d2315c00303323bac315909d888612c485b462b8c56426a7d1c3e50ec918ae8b1887b21e5102e08e84f0833b17c42ff91951fbd05a601580571f45000e001916310f605a4861819d217e17fc8fe862a800705a40018f4103323bac205800d801a0212205c16903323bac0018f41005601fc080840a89ab014420e44bf805617fc08084b9a31a01fa10cc199088a3baa0b4c1991dd6067422290be8007067485f81991dd61114001412fa402079a001c1991dd612e402d90590c3a015c7d58059201201540ce90bf025e40ec2f88003218617fc7488e8d213605a411e8df50432189c1f0834d057621d41ca9157016e3d841298fdb008e46120b4c1991dd612e402b8fab0132016c82c81d500b2402402a819d217e04bc81d85f1218617fc15982df02d2012c02390ad1fb637dc8b5803a8973067485f812f207617c400190c30bfe06648c98eea84c311b47ba412f80060664775812f1f56015c040812f1f56430c0ce90bf0bfe1e648b182611b4e21ec84091dd0c4d04be02481d300da0264013811109723f6c00181991dd63a4474684bf210209d483c909d0312166c36781f902420c248048059010204bc891879e897f430c0ce90bf096642dc0cc8eeb020a29c42108a83020a02143ce9163104e21ec26a8533050112e60cc8eeb0092074c25c8fab00da026401381192012016400184bf00fe1e74413811d1d223a3425986cf216e0684269846d20a512fe02491e9240d12e60248003097e12e484044bf83323bac02b90c3033a42fc2ff829b01f201fc3ce9163101621ec16e862704a617b40fc8327218912e60cc8eeb00ae000c040826183323bac02b8049033a42fc861879921ba098482c849d854a37e2001c19d217e430c0cc8eeb1d223a340008029000600bc018802d207642b47ed91c3216e47a424e8fab097209d48f8821f20b20a94071914d1bf112e686181991dd6420414d80e30f5a1e74042449d813201b466d811d097212fc36790b9093902e605c80c2a3d3066477580fb020a3eac840819704ea42728e1c4491735460e2ff8627067321ec8b1808484c309d410f81f4833b0664775819d21020ce408290b70966098259fc4551735141e027889a867309840ce908103323bac7488e8d00da12cc85b8b3f0002016402d900920b21104042879b0f3a141c88d8827215a0ce481d8f790092470c7a04339896642dc0cc8eeb08820754036920923063d047ed809906712cfe13084b3216e06647758441167d46ae12d82dc967f430c0ce908103323bac59f8fdb005a01ec3cc90dd226a41643ce88270f36446c13084b3216e01b47488e8d0a0e42b48e18f412306462681d80491ef1460e0cc8eeb005a45762fd826e8a0f1e74413879b22ae12cc85b806d1d223a3422588970972134c236841710da439c311903b0096141c7a090c50bf23f7a59fc261096642dc03681991dd63a4474691f3167e00a40178031005640ec8568f410896107443688970a1212443114b3f833a42048618261096642dc03681991dd601fc3cd87990f3a446c86e880b104e44d482c81d522ba3d0404c8047167e009c08c9008a2bb4574026804f20764824856515da2ba134a7bcc2231ef14576236847b21ce42b259fc14921860674840913520b2075413084b3216e01b43078099008e2cfc8a18219004e088c181819706b60ddc1c1828909a611b406546cf89721b3a89ac60723052cfe023819d2102098414982dd04a6065c84e42619f56098484d489989a6209c3ce426183323bac0ce908101f2430c44c8f4104c200a40018031215a2cfc3cc80850862110413d90b6967f066477580f90536015c89a4a75862e483a130c19d2102430c14d81991dd603e402b91ab04c122660cc8eeb033a420407c90c30536015c015809722ba09860cc807b1dd5067686181991dd648140ce8f4123f2089c82c860704c222647d5809701e62cfa44cc1991dd612cc22090b684c3430c8fc822720b20664775819d1e82481413090b7053e4622292c46d054717ec7ba429f8c0e00ac07991e884c3430c8fc822720b2181c84d822d2076))))) (q (q (q (ReplayFast.packedGroup 6 0xee4430522f8162064a916c209047529ce29b853914e520c640b8830a4571d04324c6490ae948a60eb81d50585489e2d1873502f615f44115225864e07e2911c24b0591488635885e886e315f490f426b8ad61594294426784d60dc4133521f874e02ac0c9521d8b2e1acc90c521b841e0d7290cc3bf0ea546262ce9188a4230e6c168921085971b842da8764858f0b2c1c182c6a42f16cc0ae8528a42b1b8440e521380da10ba908c24104d1483e104835ca3f31bd48fc51d7a3ae08e2906c5b124170fa48a752078d420c7a902c4ef024548061d9911ea3fb156c29451f982ce0d6a8fbc5b51b8147ce2349160a3e3028c1324473a23e11cc332518b8bbe462a8f3c69309e1474612a831ca373467415551b78b7237028cfc6e30ec946763ed8804a33308241625189877e447a8b5c20b004d436635a8752a18b084c84a50bf8b1e0ef42d883e5223e1d948a7865b20b142de1de90ad8b1e1d4a84dc1430a210d1e0fd8346836b0f3c2d481510d9206d41a49081902e1f5a82cc613190940ee2758122a06307dc143502f83d60caa812c4290bd1402603580269fb73d8c35f4fab89ce14327bec38305113d462a884889e83194c5884eeb8d9a05441a443118622175a748c2f50bad3a2e74584849d1f0e842bf80b1025a0652745c84b0f992996124866094bf139c529c5110a1a2316027841a914f2c940588a92913708241614863815e036416981b11ea221063da87d8905317ec7ef47b7808607d236bc453204917de53a83171799054e02b81528ba300f453a911722fd06860238147030206842ba450980d2436227ec5cb04050b0603582c0892317c4017879b0f32455c86e80b703ce37e41d08241092112f601780ff1f52464a006c00d01011246301805b1bf212448d840b390020aaa001c0b30982000a248c2f5079a0aac40187b688fb180c2f8862686db16c43b2436b806240bc8bf42d9805a46a436b821c843313f42fb419980d6229a0c5c6030e4e3d7a059c36b21360b640cc8eeb1f56015c0c590ad00620db403f879921ba1e6c8ab821920b202cc804833b1082218c0ff9113217e0a4c8b59080816705bc05944738bc61afa1b5c3ef21360b640cc8eeb1f56015c0c590ad00620db403f879f03721e6486e879b223602cc10c905902de072c804835d0676218c52f836b0a7210321b6cfab03323bac07d918885b3062c8f342a182961e0a0cbc5f1005e180c02b879b0f32455c86e80b703ce21c46fc91b105ea0e8414e82a10bae1fdc134418b83163d047d581991dd6065c85f8b3f216e03ec8f98472832f0b640c58f410166086482c81991dd63eac222836d08e603e407d9081216e065c24b80c904a609d481d802f241602da239c2d923310db60c58f410166013c7d581991dd617c42f6903b218a0c9c0fc8275210203e404242d9843241640cc8eeb1f56015c3cc90dd06da42fc30182d886db062c7a080b3009e000c7488e8d0896439c20e8491097a42e20c5c0b3009e086482c8fab03323bac0c590bf0c060db444d90c50bda111438d8169212218a21b6c21920b20664775818b217e180c7d5843102d21e6486e805705b346c484d821920b202cc19d816f2011062e059804f21ce1184059804f0896107428490e70006028c08ac4b1094d0386016843b04dd02ce7ed81991dd6426c10c9059005a3eac02b80e107de02cc53290b701f601ec3cd87992236437416c8bc30406420414982eb06da42fc11c818b215a363c08a8f4086db0664775802d00ae03ec03d879f03721e6c8ab80030c1608b481d831503ce46e41b642d99f56066477580571fb600b453290b701f601ec3cd911b0b9611047be818b217e06647758fab14ca42dc07d80e10896072c2e18a6e831706647758fdb005a426c7d5805714ca42dc07d807b0f3e06e43cd9157016603841f78f61207601440fc83090e4e0db208ac0490f3e06e41f781f903ea0c24116903106d902ce8c4825301c20fbc7ed81991dd6086482c802d1f56015c07d807b0f3a202c0599081052e0b62059cfdb03323bac016909b043241641298fab00ae03ec03d879b22ae078481d80e1075e3a4474682e905ca09b44628a2907ea0a74150839505e602ca070cfdb03323bac84d821920b200b47d5805714a6172c2e88a65216e03ec03d879b0f32455c86e8bc3040646c48408293053a0a8419b82ed04a602cc0f0903a816706647758fdb005a086482c8fab00ae03ec03d879f1f161e64447879b0f4e07447458e8f04a609d47a08097016a02cc3c1846d08f611cc23e818b022a04a4856882910da155c21880e10b52169429f41e1862a0782529ca53231342dc532c4b10005294e0cc8eeb1fb600b410c905921363eac02b80fb00f61e6486e879b2236000c52990bf0c164624840829703fe110413790ad089618e4532823306c243dc0f58a54a313066477584412136086482c81991dd63f6c0168fab00ae03ec03d879921ba1e6c8ab8a53217e45ac14981ff0006182c88d826f215a112c31c8a65045a0d848fb516b85de0bb411682531ece40ea529c1991dd63f6c016821920b2426c7d5805701f601ec8b1887b0f3243743cd91570c063d848b584431bf246c481d90810c520a4c17782ed06c60d940f58a52a2d7086482c81991dd600b47d5805701f22e347a1509da2c601ea7bec26f2159) (ReplayFast.packedGroup 6 0x1ca428786be901b0df42b0911f03022ab45e285610ade22145e28385071636ec6db880d17ee1af41b1868d06b22f3a406c63308762f8a28ac5610ae612a41be81810ade1d5c28a880d178a2ab45fc8bef0d4204b46e5480d8902391c7348dbb06322f223d3c0750465195e12f92328cab097c1be838f051a2db4302860b01fe097c08a80290ac215bc11184c11b0e195432b809710421e6c3d380b508da12046f9804f08aa447420b8fd50d56144232bc6570c0a182c07f825f022a00a46c38655012e20843cd87a7016a12046f9911d101a19f48a148218052054a406c703066a468c5e546578cae088c6f846578c0a03fc0c28187033237c466d8159086236447238481225919561be838f051a15cc2b084a7001611fc51f4605871e1814149811500520df4146865710422034590825d0bea3d9c3f188810caa35140228e668cab2c842fa825d071e0e14320865512ba0114574923e92bb0e3c1c28bba901b0df41c7828d052620841c282c90ae6158420084a9101a25745ddcd1b02062ba469c495d8ac215cc20084a9008648d44ae8d58901b17cc014825d1ece1f8c440880d1aee35144aec48101162d9a406c5f3080219044068654904300a44ae88211a3601140218d69246a35642f982dd1ece21fe8ab88089043097c16e880910fe455c41081e516432c8402880451a512c8669a80431be525762b985611aee351412f80450952399c2408a3e8caf0e3c1c2860505920a4c08a802912ba48d432b85f51ece1f8c40582dd071e0e14590495d871e0e1430282c9022a2574590c10501fe2ba46b6495d809a061c0c28cdb052600a44ae8bbb18aa2c825ddc187030a336c5dd807e92bb061c0c28cdb12ba02145ddc79b0f3a446c40582dd04be35a46a985f301c12576004895d16412ede2598e76964335a421b84b31ad9257612f82dd10121e9c05a880d896648fa32bc029246a356407f82dd101220343d3916300f6002405a847f176d181608a837d071e0a3432b923516422eec302895d1a5203fc86d91291bd5436e32b8bbb12ba181469480ff022a48d430e91431be22f2c3ce909190160fc41704bcb8052003407f8029086201ec02c8dd102ce228a5dbc4b3001525763028bbb06fa0e3c14681150cae2c8491a8187030607943f1880b212225740788d1c92bb18141be838f051a195c91a80ff148118165dd837d071e0a3408a8657164248d42b085690ae615bc44380291ab2346c2fa8f670fbe43743028d5b00b644d2302c6411ab217d40148f670fc6220432a915710ea1f9c8b187df247635bc30891430c0a48c491f468982a63542302cd651ab2073c00c837d0716013c6a983290bd20c54344895d176e436c302866f1af61bb45e5523b8bfe1114313523386fa0e3c1468b6c97770df41c7828d022a195c5909235177648dc6a8829b01162d7a5ddc5610ae6045402284a906fa0e3c1468657164248d40c38183177607943f188811016208484880f11b29424614d80f505b92eee0228187030637cc2408bbb053603c46c34b21a46a15cc2b08d771bfe2c849198d45008a12a48488e66a4672c846bb80ff144d42462408b66964317d46bb802903ca1f8c3f3912b22c6455459080451a8a03fc8488e7708fe48ca848c5730ad215842b78153212148ce05a800900f52c866bb80290ae615840c184a91cce12045dd8b211eea48cc0458d44a46715cc2b485610ade03fc21b80b51cee036c848c4b31b49195e08a837d071e0a342b98185030215842b7818719b6013425486571cce35dc6e4848104be2ab45b381ef178a2216096850f17dd195e2b08573030e061466d84a9022a010c1be838f051a190444290911a36195c81b8d5aa2f712045fa509184be2db2442c04d0086061c0c28cdb005207bc8bd825f110a34d407f90911c1a44a614c860700b60b7410d8202a123061c0c28cdb0446397c2ff844522524244006488584be060424085f310422eec5568bc5110a0a648aa8f75081e04b46d78d21044610f46e1517b8c82010c0c3818519b600a46b48d1b0be6195c6ad82231ade10f42ff9233225235b443a911b22f5195e14c860700b6195c1014115a4920df41c7828d022a48d40c28187248d48d691d92351ae548ee12d825f1bf948e691c829b052e387291cc5730ad215842b78d890532369291bc187030603c208ac11506fa0e3c1468185070a061c0c18e3d1ac238fc6f68263004e07541628e05246e0a940788d8c822b0df41c7828d0ae606142b08187247238f46b092491bda098c91d84a9004e075408a893ea47737b41318185030e490423f84811c6a38c401381d50836115c22a8237127d48e6924838506fa0e3c146923909820b0c91d8185030e49349258026a49f383414b8d94a49b356c6a88d59052e097491b524b86fa0e3c146923b04be25a2924c185030e490a923c969004d49167d6807ea487074c0135241830a061c4b18026a47f48fc23f84791ad148fe6b684811cb948ee1be838f051a48e40c281871ae6009c0e98dfd04b624fc91d8e63022b15cc2b0923d022a106a91ec44d089608da91dc37d071e0a340e98dfd1ae6096c2b98561080212a44b1847b096239ca91cc185030e07540135237830a061c4ac8026a46b09746ac5233830e061466d8d690052010c68d843d0c4e21ec8b1923182a612cc6a848618b2a)) (q (ReplayFast.packedGroup 6 0x18a4139887510f6446c8ab9163111a346c6908037105210348bf8d2909e635240268949864e051a44ec89d10ea18b244ec603030a061c88d9157105618b443d9163111a346c6958d2110520754694804d004d22360188085001a04149188d6c8d97190c7ea4053801235840298e391c562524697802b088a00343cd91632236455c43d8727111a38c42f7917f03163d7c44e8e411c0a17f42ff8e430d1a07543658e3e911b06140c38cdb111a37b401385f103aa18a43018e049293014c71c8e2b0e4e3584004838f06fa28fc52681d303aa0a1c6f68e05046a00d42f8860314ae2524314893f10ea02c488d8f75089a38c2526c0531c7238ac0048a3f149a2a9e0c28187004d29360228043008238c46f683131b6128fe21c8a3f1499295e0c088f8949b10c421c843f1c621e9c71a4a3f808a38c24aec643229d227630087110c512236028804f1bda3d846d84881830a061c84947a7892a106a029c185030e014c01381d306fa0e3c14385e503aa014c0f280090f4e2204332844f247a3dba440c1d51c0a074c6f6837d071e0a1c2f2818503020e142b0838b0cc618d43a987290d661ad471583591c86051c19e8db1062a264a406c6b30ea51e9e6b081d306fa0e3c1438181127e23e42f9c0ab118507960c28187111904562e18ce280a70454718802900120e3c1be81e50c86014c697804300820a1c6f68db10cca17ec27c846d081e210c3f4803b1c55014e0f280090c86045425880751c6235842b0856f1c6a3dbc23d85f30cca36c402986898a1e07b428ac4f91739079608a8e31005235840f28d2f0876145471a847b0be636c440684088be710ec014804d1bda20349044515822a38c40f28d2f087638fc01480091ac20e3c1be81810ad20e1428a804d050e37b42fd800d0f36446c8ab91a51eea10347b381e71c8211b405884f3061219942f186bf229e1ca4721875b154e18cc5754515822a38c40f28d2f087638fc0148d610ac215bc6d880530a1e13e4006879b223603842e585150446381444e82a50966363228ac44f1729079608a8e311ac20e3c1be85610ade010c02082871b62143c27c81e508b6405c71f838f03020e1470282c5246e36341528bbd157a02ac52641e5822a38c40208db109f215bc2b0850f0086358471a8f6f08f62e746f68db1071e0df41c2838b030e060c11482c51c560ca407883151b1a03dc52b4115801235841c7837d00a20a1c225860f008a34bc02785610ade045424a911d082e19a43598510822b38d40808441010a1e744138e35030215a42b085c30b922b8c5f380b109a1002608a80091c7a35842f98e31008a34bc0288ded005207942208e350966363402b80f30f4d07960228d2f00a237b4014851503c917ce0048d611c7a045401485f30d12098c6f68043009a34bc6d8843b01c2203642187a300191a262b08573080212a40048d611c7a120408a837d071e0a34406804d1b621004344480d8ac215cc20084a90012358471e8481022a00a41be838f051a20346978ded090217cc0f287e722aa10ec7ba480d9bda01046d8880d062a38aa406c37d0716257205ac10308f628fa004c00906fa0e3c1468115101a398c4408d41008648d42b08573095235cc05a84c11b4203d455684b11ce611ec2198be2955b114451f847b1ce522162598da0816b002408a88811a82010c6fe837d071e0a344068e631ae620a43f1912b005248d40208dc71d0e22141c285610ade2ab473984b315d2368414d80b50a1e100c5de4aad811640ca442c4f920512206004837d071e0a3408a880d1cc635cc01488811bfa01344428e7d087a2ab42608e870bfe47944104aad80120df41c7828d022a203473180291ae622046fe804d110a39f421e8dc71b42015c16c48859cc610ec442879b2236371c73181810ac215bc287840909f211ec739844f17ca02c4570488190521f9c8b1800d02a610dc440480d9ae600a40288045009e48d46fe8d411b8e2034442c00d02a61104440cda1104312cc739480d8f36455c0f08e528c0b10c40424009822a0df41c7828d0ae615843028009101a097c410804509522214556845111012ab612f917a910b15bc2b080450082143c2b984a90086203412f888509022f8c5f78aad086612c46df4aad83022ab41be838b025a25761948bc4910b011412f84b11103397491f8103147d20861be838f051a04543028009101a12c441040b5812e03d405a482184be0df41c7828d0ae615a42b084a71a7211fc2e485c317e520362b985611a3601140218041095248d4258923f1aa635a4344c5610ade143c27c8bee8beb13e466640098c0a002408a8029030a061c2588d6d020a17d466d8d69247e17cc21b90351ee917d60048605022a00a46ac85f5101a1f9c8b184c10d11203691a8f671ab1002630284b100111e9e0f2909d0fcd195e240843d1ee900260048605022a00a432b847f247e39bc028800b23261f9c8b184c102a6366232bc5730ac2129c07f825f06fa0e3c1468a3e8a2b1f9c8b1800c8013181408a85150f4e17d47ef87e722c61f8c89580ff04be00a403d800900ae02d423f86568f4f12c430246578982366232ac3f117b9145607f825f022a00a41be838f051a15cc0c285610ade061c32a86570f4e336c02681ef0952145440684811c8e383402d807b0f32437441f8e6b0d1a) (q (ReplayFast.packedGroup 6 0x190c1be856123823dbc3318f81101a473a053c41300a6295c0818385071e0b0c1be8a39050e045400481810ac229a42f2895911fa096c05880a71bd6361c4be805f1ede3e0407187af0fe6296c6f58f431bf529a61c7837d14720a1c08a80090ae6158453b84a30ae615a45344a77830a061c022802694d347042614a57871e0df451c8287022a00242b981850ad215840c384c314d2009c0228a5694d3104c1c2838f0586014c6ad8d5101fa0a5c4654a5ba39e20343314a578946470251eca69143202c451e4a17942e28c40588a269477096c6f94a39822a22760c2818703a622360218026882735b402988291b3203d42094829871e0e140c3818301e213041624689830a061c49f80268c6f0a1c33244139c2235b408a8053071e06141be8385030e0b0c6cc82971196009c02182870016096c51c4409846618e208ac637111a014c0c28187081207540138029022a35bc69e8e6f0826336c0278dfb1b86096c220889d0f36455c0f08e4e8827014c4468637022a34f42048e5f030e06140ea8027005235bc737847b086e295c34441b3886e20a208ac187030a10240ea80270c6e00241c7837d071615bc08a86431faa06cc11182870cca198c7b78413239e228c36d88998d521a620d9c6431faa18742b98561071615bc6fa878f1ef61b7425186990d52198208ac1b3022a18dc5dc82e18876110472e411580a618dc44c8a570ae615840d984a306fa15a41c283f90b9228ec1708e4b1c8e11ec08a42e1810a1e74405818107e22b6465280b105c128ee2b085690b9235b46b283f10b8632da44cc5730c6e15840d984a300a6346c69c8d3508f634c41be838507f20fc465248098b92201e1fc81cc8d13226444e41b3830e061420481d5004e18dc0298573071e0df42b48cdb0896013c14384c30d12295c40481b304af140c0bb41b3945e0df41c58329114615a41c2856f1f0a14a40a488070306033c0bc81810412288450c8a3d14aa29dc52d83a305ea1cd41eb85ab03661f543c4825504ae3562404c0530c6e10241be838f030e061466d82870d12295c40484411ad920260c3818503aa009c0278cdb06fa0e2c220800b1b7e096c1948e4b062a28ea403c16705bd1a260c3818503aa009c02784010052346c69c8b210206096c6908d3103c242443f144098c6e014c0c281870812346c69c8d2b02061a245758d450532181c5dc8cdb1a5200d412d82dd1012201c8ab8da7040a3d9a5dccd39086634d2575c689086218dc575860f17ee2f3c7b746898c6e102469c8d1b001215cc0c285610ade061c5dc86431796074c66d8027094634d4026866508f61a2469045158a1e14525e5c00915d62ee432186370ae60e3c1be8561050e2f2c25186649773102469586371a362bac029838f030a0df41c28187058a351414c8bf919b6112c1438d2904b62ee25fccd391a3615cc2b084a31a6a11ec61c440980a618dc52b8aeb0c1e00242b9838f030a0df42b081870812356c02d8bf9179e128c51f8d6900fe1e6c3cc911b21ba44d46bb86430cca198414381d322fe009c2f48d7903da1aa47bd4bf9881218dc6b68437179e35a2204c40915d6183c5e784310056014c31b8a570ae615842518bf717f22e3462a4ccda35637ca62ace11086e38325c6c05b171a44d25fcce77086e399a5fbc009071e06141be81870c86199431c828703da490a204c0530c6e295c575860f001215cc1c7818506fa15840c38bcf0946102432186650cc20a1c0e980270bd207b47bd8be78d521d4a204c02b030a061c5f381d3004e01345fb805b00fe1e6c3cc911b21ba44d473b8e671b9211ec2044bf79c22383423d889901092f9e0158be71c2238346f588299052445c9044be78056016c03f879b0f32455c86e91351bfe20a47334bcf95d606140c38cdb1797183c119878e95d718dc4468053071e06141be81871ade34f47378e1501fe2bac72f8cdb050e37ec11b825b144d2bae5e58e8100b603fc015847b086e01fc3cd8799223643747ba85cb10ce2baa5e5c05b01fe00ac0c28187053244d43f787f31016458c16e807f04b610dc6fd8cdb1cbd2f162598d9c8c6f014c44686371a7a12c42598d6f1b3a025c740829b00ae03fc01580e30f5a1e740a946378c1e0e3c1be8637050e074c0c28187089e009c0f68638947f00ac0188d688c6f014c31b8bc5096628fa5e2c4b1071e0e145e284b305912f161be838507f2014c444ca4f14ce19561688a408c6f12c46a28d1b00a60e3c1c286371a560b1430392371112347231bc0530962002468d86370cd2198c2ee84d90c72346c02982230ca918de6a2838f070a195431b82c50c6e34ac14c8bbd9a620df41c283f907e230b231bc37d07161844111863703e6492435a804d06591956694825b1a620df41c283f90ca92eee86f820295d713046ce4aad809a4892446caad09622232571cae3087a110c72e4ae39a7210d469a4aad955a22364468445157b10fc69c4aad911a014c1c78385088a346c6a284b31a3a0b2407a829b149d295e08280ff1ad928fe07c80ff1aa122360298185030e223451f8d1b1a6a336c694919322ae21d4526c7210c5928fe3908a3f149a35a251fc053030a061c66d8a4d1ab200bc316887b22c628fa526d14d001b00ac0064a3fa4622276042800d020a35b2446c0530e4217bc0c28181113a) (ReplayFast.packedGroup 6 0x430c13a8e3d05860a5c58a8b73084e2dd40a89112897f368407d8de5092212f470c84bf1cfa180c7dd8e52897f37946d08e19071e0e141c5844b045a38f41618e5306ae0a5c19d8c1889231e3c0338490897b01cc248c08f1ae606ce0249248811f028c2ec8da103661f140478e1900d6002410f8434811f06cc0478d41020217646d084c50ae6158405184a7030a061c2488e7d00da002466d822d21ea398a248c08f1a820404015805b00fe1e6c88d81b30bb236840c281871b1e398c0368cda8367023c6a0802b0202176468c81791bfa06cc73e84430be2201c70c805b097e01fc25e8490900f17646d080a3030e060c0358009056603c221ac2b30f8106ce6fe81b31cc61f141c780a306fa0a3c21a47c5811e1e3e2208d40886b023c6a08101098a15cc2b080a3094e06042258a3c8367023c6a0802b020217646d084370366482471e88430f8a1e8c70c805b00fd023e2ec8da1098a15cc2b080a3094e018c403800905720acc7438e190f1e398c23d84351cfa08c421991fb0f1e398c2b0856f0082371c047850f208d14564468a16886b181c21a91e4811f01046e3878f1cc615842b7808f0a2917662ec8d41019e13142b985610146129c1c7818506fa15a40c384c300ce00243c78e6308f628ec45989cb004e010c1474a3b898a15cc2b080a3094e17646a0878f1cc611ec07b843108a639f481a8d8e939713142b985610146129c2ec8d410ad2033c3c78e6300ce002426180f70302272c4348e7c939710d451e48b3939621a421a8e7c8f1f0114226841a8bb3028c2ec878f00e6014a3c7c0cf098a15cc2b484c31ca617640158185030211043c7821f044e05a46fe8e7d0f3617c488d915703ce482453a8f610612398c7448dc7009e142c0a3478f856a1f022ecc44102d23eb404b80f700ae38644478e87116637940e8802b098a15cc2b080a3094e0e141c581690f361e6488d80df052e38f430a8a1d2362456c2ec8e7d0f06044c6e38357147637f4116878f170611ec7314a3b898a15cc2b080a3094e4824731804f21cd287619d8e52916738640158057088205a43cd87992236287486e91b1066a22ca50ec5cb0c06182473e8e8d0a06112c7b98e629167015c0c2818300e205b42938003107e394a447c2a50c0e22ca03ec43100f9037e0e8888f21ba080c0ff80df0bb2052c3bf44b98886180c25c48a5852e292a446cb6701562a7243fc5ab0361201e0c3818300c603c23f1ce351cee44d470847c180e640da344c7fb106518ee5218a1c8c6f18dc31d80f301ee34e231dcd1b01f635b231bcd1d1aa204046cc45f38302116e0c181cc8827014c209806d1a39115e14c87c1226904ce4528132882734bc02980731a5601c468d8097016a015469882971a4a0cec7cb419d8c860e141c58f7b1faa1b741ad40b5816a04540ce80f501f2346a0cec053033a01b46a8419d822a02d407f8d1d00da014a08ac06700a502d60298d6100da363407980671a5d029e2598d7e80a7014c053837d03020e140c184db100d014e0538009022a067405a808b00a506760c28187004e00241c7837d03a6179431b40b5808a115c3d34053814e014c1c7837d070a02d40e981d5050e24fc0ce825b082648dc25a82c4882707546ad83852452354414b8940833b060447c81d30be6356205ac37d071e04545538043050e02d4029819d008200a40c084131aa636ec12d91930872289c54c87e7015a455415144138ade1584020850f0086116c209843909f202345ca445b86fa06041c58b69153204b41948b60833b01040218075030215842b78b211ab236b428784f916d22a7c0558a32816b045405a8a77033902d605a8d6f00a60e3c1be81d300320a1c6fd825b0d11067605a8e5f033a35bc0298115014e12d46ce80f50ac215bc0ba850f1b8613e453f419d816a35bc0538053033a12cc1c78385059240da0cece81071e0e1470a82c5053248dc6ce80f5145102d6053811508b6471a053c115014e07540c28187111a029c05a811503aa29dc00486430ae61584251838f06fa18da071c5f1232902d608a80a703aa29dc02981850302038c31d8221033a02d46ac8d6f1aee35a46b2803d0be210d48be88752236455c20681e71ec213cc1848d530082051a05ac053022a029c0ea8a7701c618ec110819d06fa0e3c14385730ac2128c081822103aa29dc2b98185030215a40c38183004e023c51e84c301e20a4c43f80b5086a29a20cecd6d1cba39dc737800b0872067231dc0e30ae6158408a80a703aa29dc2518053071e06141be8181030e18ec51d8d6d1cde40dc013829300860a1c005919315322d9c3f180ad224528ee08a80a703aa06140c3888d00a6045405380e30c7615cc2b081d514ee128c1c7837d050e2a9c0209037052628ec08180b510ff397c6f98ccd10fe464a51dcd6f1ad210d451d463b913a18ec0ea8a770826295c21a8d6f14d3096c6fd4a5783aa29dc2098185030e009c01480411476040c12d847b1bf640d47b24a3b9ade35dc6a98a398bfe13e47a640e3822a029c114861101c6472a31dcd6d04b6002a209ca3b1ad1038e1c2838b0dae114c31d81670dd20d6a053c82906fa0e3c51c828708260454029800914ae029c91c80e30f5e096c52d91930fce45545348d8f249d29a64b48a7694b7367414b8e148f5f37ac14b8d8681c7)))) (q (q (ReplayFast.packedGroup 6 0x2a624c9050811f06140c385e5004d020e13b81f4801300240478e7302d2020c731812f1bfa00f4004843104f6020413d84971b8e04bc6fe808f1ce600242278e7d0106398c2fd803d039e0fec2188d19072615cc0c28179030215a42b781830f36446c8ab840d1eea079c05b84f30afe13d418483a1034235cc12c80af08ea02c4054878305ee12cc6d08a15034e05bc6f241a7834e06a4351427b811e09ec7394497811e39cc004844f1cfa020c731843105b209ee02b8884825f020c73180090862023c739812f008601346a08dc7089e39f4415827b08a3210c3d1808484f704bc0218d41009235cc07984971b4104be004808f1ce604bc2278e7c825f00240478e73025e05a62288d40825f020c73185ef03a6002421881850302061c018802700aa0b646e380810f36446c20691a509e625247444083811e39cc22480098012020c25e40df8bf20c6c097408380121f140418e630012004c0478e7301be05a46a0802b04f635ca06fc0831cc600240478e7301be109c6b980f30fd1037e4108009010e023c73980831cc6109c6b980970fce386400480551a82223c3cc880701bd223e004805500f5208600487e90106398c0478e73104203cc2138d7290431f9c0678e19011e39cc1c78385104228a4446c4b1059920860478e73100f0a9440344bd80da3682041c00900e6020c71e8e1902d2350425e8009071e0e140368da105860a5c07c8a488107002404187e980ce3502041c0831c321f9e03980088107002404187c580e237922fac50f0be9020e0a484bd0f8a07ec0048055070a0e2c729835706762e04041822d1cf91f1625e80091bfa17ec0188055002606140c080810f36446c8ab840d04de079c2798dc7097f0c240a344bd82d210ec6a0421d852e0cec0a98fad03fd065e116863882d3019c004c1971cfa05a47318439043a35cc0cb8e7d02d2398c00484971b42025c2f7803707f615842b984a9071e0df40c084bd1a8203cc51e8a1911aa0a3c02681f11b8e29540968127081a015c7b644bd801205a473185610ae608742548d73071e0df40c0856f0082010c2878dc7051e13e45708cc901622f92004c08f1ce612cc0b48e63043a35cc0cb8e7d011e39cc1c7818506fa061c6d08009087a35042588027113a0a3c25e400982d2398c10e80091ae606140c390eb01e63504049822b02ea394c6fe83131b8d05a610e8d73011e39cc1c7818506fa061c66d828f02d2009c24b84b1097b36840ea8e19071e06041c28e87059a0a9446588fd0156256224bc08f104105a610e8d73030e061466d8dfd032e39f40478e73030201140278d411b8e125c20a84b31b42111402b80f3012e00d40e7816911b22864535879b02521e0a24bc0451a820e3c10e837d030e061466d828f1ae6065c73e808f1ce606042598da101e6111451e421d832e39f40478e73084e398c2588e87092e00a401f80471a82371c21e821d0bfe023c73984271eaa398a24bc1971cfa023c73984b11d0e17fc2138e630bde06140c08187018622cc01384b304a638640e98da11bfa017c152803d0f89124601e82a310861fa47b344278096125c82841b3871e0df40c08187018a03240248288832f12440d98d41032e109a0d9c491036612f470c808f1ce62cfc731838f070a12cc2588da11d0e0b34152843b16e512f680781b3811e39cc2488b3f1cc600c425e8e3d097e371c0d98dfd0bf6394c01d87e722c6054c442480789623a1a3c7c1d30092009a25fc4bd071e06141be8187008e12fc9218288897f06040c380c2897b023c7398b3f1cc600c40c08183045a37f472985fb097a1f9c8aa84bf05d203846e3804720a2136c0e644bf811e39cc59f8e630bf606040c3888d018512f62fd8181030e3d9c01d82531b8e011c0614491811e39cc6b98009096612c46d08e87012e12446a080f300ae471c113888f1c311246004838f06fa065c44e8491051e13840e582f0892315cc1c7818506fa0e142b081870952336c8fa828f0c16184416682ea884f00fc0494197871e0df40c08187045e08c40298289007e030a047c08f1ae6109c262838f06fa12f42488807032e113426284bf0ad215cc2618869087e39f2248c187030a023c6b988070096065c0338027089a12fc6d08427098a0e3c1be818312521244875809305120364171897a832f023c6b98807009612fc6d084271bfa34640bc8d41005e03ec02b88b31c32394c3c7807f0f361e640cb915721ba39f453a883f239e3a243948e8c916706140c381d500e6009a446c04701c2371a403c4c50ac215cc2508e63097e36842138dfd011e35cc248905104a600fc6a080fb086e015c2ecc5fb007a3ea47b344bf884e37f40478d73098a15cc2b08187030612fc71e849104a601b42ec80f11cc6128414982b9056600f42fd90511d0e386401f86071a82016c3e2cbbb1ecd17660478d730096131425f8e3d092206140c3818300da03c401382e312a112fe213808f1ae613141c7837d059e12f614484918ae606042b081870192030c02584a0884f023c6b98185030e074c024802700aa124425e8e19011e35cc02484c50ae606042b0818700ce01b40388d411b42379407d84271cc6128401880cb04ea38f414b807f0f32437450e81fe884f01c46f2806d1b42019c6a08055092212f470c808f1ae60e3c1c28183097e) (q (ReplayFast.packedGroup 6 0x98426082c2842f15a41c2914e81cb004c02980a700ea03940fd815300b6183c0248047009600a400c800905c2085c1378dad1b7e041403f85d90f361e64129911b21ba0a8c89a846d23823722137c04b05c2016c8d4879b0f32446c86e913501c2012400485cb0bf6080c6ff829304c300641be85610c861a1c3f482378cc202fc331421785c2016c0048dbb1be6397408291a9171a1f843cc8e671cd2437432185e90d1a39ac304886709823652072c0a70c1e004c1c78569070a15bc10b80e5089e2bfc574863505be1ba40b3852881cb039400980530092011c0258261020a08da130c01300a60124072804b00520984042879b0f3e446c0dc826f1c8e45746f8426f8026014c0258047009208dc2b785610a1e09bc6f984f906fa15a41c2856107f217241f885c3195509be18a83f1230900ee2fd803a84c3039400980530092011c6d6804b1b7617ec0148181010a1e6c88d915705463d9c2368253019108de72e8dbf00160c4c725421781ca029c00980530092011c025802900ea38346d78deb0bf6054c7088105010a1e6c88d826e82a7183c00980530092113c20440e58876004c029804b1c1a004c0298049009637cc0238dbb014e10c43078029071e0e1417084b315d2391c31a8d9505be0c543818153066a47a2053c0a7088a029c10b800908621e0421d8e5e814f029c19c8e1500b6085c71c80e51cbe00c40048181030e0b64009806d046e09846ce807f1bf61e6c3cc8283223643740658bc308da432216cc0a7042e06140c382d90f1e37ea16cc2170672029c70a8e3900b6039472f803105b201fc3cd911b0bf60984023826f1b850ce605382171c72039472f88b3008e01246e18dfb0bf60b64042879b2236038216cc10501f22f14737426181ca397c2fd8031001206040c3823700fe17643cd8253223609840654237820a02a473740e58012012c24f9050814f085c03a80090302061c11b80a7005200c401788b3111e285406591c305060392053c237042e029c16c88211166012c2588e5c85b3085c11b80a705b222cc02580491cba38c446a80f90966365216cc217046e029c16c8185030e114466d91c3001639dc71a8e110be20ce2228ce0d1052016c7188d9501f201fc7189239092d0b66004888f00264142053c237042e002405382d90026015403680a91c6a114470842d9814e08dc16c88218962384402d888509621304228cd9901f2491443842d9814e17bc2008237042e11447028e3500b6208402382d91b612086054800888a320a491c845100ae125c07c807e892f1e648b190dd10f637e424b44519b12114419cc05b0f79029e11b82171166011c02483391292208407c89cb014e36fa410c075071e0e1471a84b31041272e4a480f9147211424a4c4c1096238d425cc0f91b310ce6459821700920ce411b8009010a1e6c88d9157139612e432184b1001602dc455c2530cc922162588e34897322cc0248075071e0e1425c8821859208f43e044b9819e45f4228c5730ad215842b78bb71b4908de10b8821046e012c02380490972221445584c111aa0ce48be8dc908a220aa46acdf30be2460c73348ab809622140248047001223546f98dbb1b2a17c402b807f0f36458c8ab887b03ce189c18d86010bfe39a473588ab1ccd235602588850092011c22889490672455c2f7840d09e637dc31686010e0620ac6d68dcd03ce0c2434f86ff1b9522ae321868d1fa922160048181020a03ec7188d8d098238fc2ff8df710ea446c8ab88d51156032225cc237002612e408280fb1052363225cc085042e08dc024804700960064410916310f6221450b805b0971285e8b1887b0f36446c0048e0d092e36bc3218615043237dc710860118023892442cdf31bd617bc23ec6030c4d08de4108217001206140c388b3142e11b424f8a1d046e11f403f879b0f32446c86e88d51eca37cc70681d310e2009c036888488fb06140c3805500b6009c0e98dea846f085c4108a17143a22cc03a81db046e11f450c4a1d801206040c38105018622ac88b88d49433286403f447d8012127c236879b22c6446c43d8f6508fa383250cc185030e01544618026942f414410b4821842e01d40048181030e00040148031005e00b442188b3020a285424f841f0196094c1418dad1bd6142c22b8e0110421c6c8a284c1110928566f9823b025d272e23687e7111d25263cd808491ab11b424c849f1c6a3d9471848ab8012094c14180b71bd9210e0c081871085227612980ca911f126424f8e5c904306040c38e67104237fa442c181030e36544108d86908700a4018802f1c6237b4410c49f100f0a0c06547e9990a15a41c287648fcf17bc7ba4217816a014c03a8073042e08dc51a47c588921e9a25ec607226a080c1528d8c842f014c03980750476085a24bce151c3a45f4706429f889209ea10bc053016a085c71c829f1c6a110c24b429f9ac2014c0368d8d00e6381402a8009097a0a7c2588e3e897b10c421e8e3104f71254436421780a601b403980b5042e296c13d8497884a28ba13dd239088612c470882971b31085e1c2805300da0e3c03982c316ed04be024812e83e71d4c33140838c16190c1be838b03a6020c13b804d03e6198c910832c833b184445582b500de067410b41a9889e130a0d3c051010505a60c0818704fa030a097c28303e9) (ReplayFast.packedGroup 6 0xec38487df1a4a43742818201067a3532130cd311a52183c217851904c2348418a87091a4a140c6a6833d06d23d6410042619a6234a40c2837d0716061c0278507004e352419583171335054e2198d38822b13046a2806d030e060c218844b01e234d469c8009005e15cc2b08293022a08b41718d291a6200f41898d21025e346c25192090cca20e431f8da70ce504be0178009008e05a208acd35001200bc08a8169025e0b7208acd351a7200bc00485730302158468d84a308f61454129827705b234a2041cd2b1a3a017c00485690ae6130c3218115052600bc0418d2904c234c40a981ff107e0cec6a685031a49054e68e8d3900121fb43f787ad02a634d48f0826f8c6e415468d41538866054a130c0090862112c21284211a6a09840a987ec810708b40414261830a060c0ff833502da349419d8d30822b0024321802f022a10c42258d3504c23dec0418d2902a61fb469885d1107e35243948d4c84c304542258d35086200243218d390c1e00bc2b48561045a18cc6948d310ba235240a987ed107e353434685c90bd21c942e189fc82a700f488d91570546029c23688aa822b183c00486430d0e1d64150863523421c0c37085191a62353419e883f0f721b4a017c0090ae60e3c0c28569070a061c0178115082634bc1708d1d02a634e413091e11a6a10cc19c8d2b05860a5c137840912f6009c15084c288130b8419c826102a600240c2818704de11540e9840888ab00bc08a826100120b8419c8d2f1a3a34ac14b815304de10941c2838f058608cc03f4409884a009a137c5730ad209bc2614339805e04540a98d3904c2104c00491e11a6a10cc45984b905bb011c6948d21062634c2130c02f022a054c69c8d3d087e34bc1708d1d01fa104c0048181030e09844598d2b052e3d4c7a18d350fde127c40580cb04a60b72130cd391a7a10fc20985610ade012c0238d3508ba17d4690415385c20e3c1c2914905c200bc08a84130012054c19c86110812098405444099a3a34bc6a2829b17790ce60a9802f022a104c69e84b11a8a17fc45991c3008e34d49018d2082a70ce4017811505c23474695805f1a56104c69791c3096234d46a284091a7a113c0a944098bde10e43de4153830a061c3078153004e074c2044339822a00bc2098009002602a2170c06d105212cc08a802f0826060469c88b30052012c02380491a6a3484694843309f217ec814840d04a620f4064882708da08162e184ce822b081408a42d98bf61242102c009040a02a41be81810ad20e142b08183101108760b98528840b004c01f805281cb06040c382830185029e01e85fb1ecd01fe0c281871282009a017c0e5014e00242b9838f0ad20e14459807f00a601b416182a1098603944598009014e00bc228820508763832102c0a7067200bc07288b300fe02d4029806d00120e141c782c30542114425e843b171a399a03fc0e5116601fc036882880ff00bc21880090f0201fc25882e080ff15cc2b484c300120394054402f86720394053838f070a00bc459844f09660b0c2589239186500be07288b3005e20a407288b300fe016c02b8d8880ff0e1407288b3071e0b0c19c8497030e0614017802711020874053800923c201fc6ca8e0d052e261a03fc1d3014e00248f080e511660ce4018807f0f361e6488d90dd040a0b6423682a31eea1ebc27e42d981ca22cc053800923c2074c102803100fe1e6486e8385071e0b0c307833900ea06040c380cb04a610242ec84210f5e250410181ff0c66182419a86fd1c0508160c081871bd6115c16c85d8805f0874053800923c203944598339071e06041c2818700aa01c4036849705860a8491c802f0506032c2368455006201fc3cd8799223643746d38f750b96080c1028e1c88ab37747068e671c8e181c7dd42a1803e183c32186870bd2109422a8634805f125c01782a11cba1f8c0189244805f06040c38dff1cce00bc2ec807f04a61e6c065911b0a490a860c081870542094c065846d08ae44d481587ee88af37ac706802f235e0a8a150c4571bd61764706421d81ca0ce402980b50f4e1e3c02a80a7071e0e14459807100da439c1618a3f00fe1e6c1508d5b1aae354410e8d6485430e2c1c2835703061f847068dd31b120fec23d809711b6288c1508a5c8fc3201c3f08ddd0fd2360a403ce471b221fa623d88a48fc30e141c5833b043a0d5c6ca847b14b91e9e02a8d6d116601c4036802b1c2237846cc821d1c951e3e7b78053003e02d419c80e50012029c1c783850f1e183c459806d0586292491c86430d0e17a422a91ce8f1f3dbc22580a6897b00bc0188181030e114451f8df30932201a25cc223025d125e08284b888ab15a41c28f4688a311543d3433981ca002419c8441087638d43e28e3086730ce40368d8d01ca22cc0388dd71c0a016c0e8818308a202d46b080850056025c3cd842b084a29b451088d9228d114619c838501ca22cc1c7806d0586007c702805b014e183c0048569108647840408e310f361e6488d90dd22fe12f47208e3f0c861a1c2f4868d0ec90ce607288b31c0a016c0538009030a06040c38053004e210c8f081d31c6237b42fd843b01021e6c88d915705463d9c16cc46d11390396009805300960394718843b0026014c02380e51b6201246f6804b1c620c4c715426f8c1e004c029838f070a))) (q (ReplayFast.packedGroup 6 0x17a22e8c0af04d1170e2628075021d15fe15587ff105915ce3ea845f104514962d984c28a2b0914144450787a6218a05cc051017113f621c87c880ab17b402a403b8bf200ea27ac2d50ca9135e1f291f889a713bc90b44ab876a40ba24ec4450955078601c81e082ff016c24e411782fe045a24bc2e3092d133e1d3849084c316bc13042b987720ae2150c3ab05410a062dc828084f7163413d44bf88764692209c7111fd90c8e2dd841281c70c8c07144bd80a207d225cc59d2431116622c912e894f01cc45144a380a207e224cc3df1b821b443b2449787d21a0410691008923161c91744758b0e09e4917445790da1e0414344558412425221ac5b11f4510b61cd82d707e510962c1921e83e7161c0f9441387ce03bc0df44098c32147c21742a385fe0a8a19cc16b226104360d88841021904ce261855d0b9100ce04b803302650cde1f0889a866316f41f5876485c315642b182dd8d6e426a16cc15f07c60d5a15cc6b50ea10a8e16282c901324022150c58903250a0633f86df0ec109ee23084db094d09be370872a84c3163426d85c8846f069c261421f809e44da10cc65f10b507ce056819283cb0f7c65141a780da41ea0d0c6df23b106766198ca305aa29c20bcc3eb1fcd046e1b983c502360fca0a9c3c505a209041f9837502370cdc153411580920a0c0fc40e588c215d424984c281c7046c8f740b7809e46fa054c6d70b66114c7c0912f0b26139c8a940838b26118431140558c021c14314403b8636079a01ac035085a00d430a8d450c32353430e8d2b0bfa00ec69e81e50e22015468e82a500be080c86e88731ebe2c842f8862480ab00d42fe803b1a7a12cc69c843f01c600d430a84b31a7200ec69e843f02f21774004837d0ac207ca01ac03b1a7a015401a84391a6900d602a8431007634f400480350be234a413d8abc806b015401d8d3d157a015421880090f02346c0548d490a0e3484019803b1a7a020c6a285ff030209ec24a8d29082e1c84312887522ae00d405b86690d6629ec58740a980aa10c400487811a36100401d8d3d06fa0e2c34d80a91642013c0288d2106620c6c21f8d39092a06045628c63015a2962054c055001200ec69e87c51579015601d8d3d010635142ff8009030a06040c381151a72038c0bc8d490bda189c43a887722ae209c0548d3501ca34a402a826f004e023c48889690cca11b424f8d1b0156134a02ac5ff0c4e21cc86e801300aa22cc0368d2b23663472072c03b1a7a17fc313887321ba00bc0048185030e069c66d821f1a6234ac5b280711a4902a601d8d3d0bfe17b43138875223600240a991e51a52346c05480e481c700ec69e802f01c600220bcc0091a8a00ec69e8d39030215a42b085c90e42170c0ce8cd31a0e2c1c43a887708ba455c4138035181205e43348ce30d6602c420f804b1a3505e6236849f09ae02ac68d4115807634f40418d450bfe00bc004811501c709dc01a80e31a5102a6014804d0151045600480831a8a00ec69e821922360454332863f0cd21d0c33b91570bfe345c1c98573030a05e40c08569070a15bc0c18237229e1c8413083fb0bde09cc6908aad1a52073c01e80a710de1f9c20681e707420be42bf84f309ea0c240d08d1b04b202c44538475162616ac1eb86a284c300ec69e80090106351410c911b022a19a48ab86770e8608dc3908d350892105c3598cd4846f00ec69e8d490e3600ec69e8d490bda002408a85ff04c234d411b87c504df00a402781e706363482130cd490bda06140c085610ade100427b827322fe14343538d21005212fa11bcd351a522c840fc918d061213cc3534115892a045210cc03b1a7a21d40cec7210501054e01e911b22fd02a610c8d20810700ec69e80831a9a18040048643005e15a41c287650e161a1c14982b5057234ac68e805f04061fbc86e87ad10e6054c2588431015234720a9c03b0c5a34f2041c0090c8600ec69e837d0ad21584041843102a6112469c85c90e42170c31689f910ea32148ab80350cc5054e0418425007634f469a84b11a7210c40048643005e054c3018d2b03aa0ad48a1868702d31bb42f44153807634f42f7802f001247943138d1b10ea09f488d866508da1f9c0148168825f1e8410141159a6a11b424c87e7006e346a01ac03b1a7a00bc004825304fa09dc68d8d29006a02da041c4b101060024321803b1a7a045438b89cd1802352208acd39007610fc69e40a995c61e0413740838012190c25884c1007634f40418ae3005e00241be856114e2273431b8c85046e05a2041c0090f021304321803b1a7a020c24a8d390c6e10fc538408386fa158420b880d0cc101a6034816c8077002401785730ad200ec1138435201e06740d4403b871e0e1401d84b3111a00ec2278d310c1e18d43818d2b0966347402f84b11a8a181c15282030fe2213404180710a062bfc6a68519067a1eea041cd2b007612cc68e84b11a8a0a9402f860704061fb48ab802f089e34c430781971a5218d40c08569070a0e2c2b78d2506ae0cec55c8a470106004c0148aff14ea352439485288107002422880a91a6a346c05580a6807734e4695860f005e15cc0c08561030e060c041806d098235143038115238e18d4217822d0e0614646948d3101e20a4c17182611a6a00ec690812f1a36128c0a9847b147a2b7c0558be28077) (q (ReplayFast.packedGroup 6 0x43bc3e988b1105e0fcc3448b510b561ef443f81af188e033c1228a1719260cfc5d4875d09560b8c335838105911a264fc88a3175207ac255832f07020bfc07588208cef3f54161464b857601aa2f8cacf073a229215eca6d160d0aee3b98d06855b1adc0a1832e84f319ac3ae420b876a17c419441f58c9e1d420d3c20b23820b32035c06b224e342a073c6e3220e1d4a035c06b01ce296c08dc6b50971039e0358a5b0d6a0ee40738b0d189a046c60680ab05721d4c32788d50f01046e50086b5175a0ae4255865b060217a4318873081cf296c1dc806b0d6a046c52382b90ea615642b0859901ce069c09a813f039a0fac41c90f901d5069e196838112ba1992073ca5b00d60ae432d81cd019a0cc430986d910c501ae08d8a4701ce06041db813b00d60bf419481d3034e0f8475c8395049609e42ce81a3009207d422a816302b6009a13cc2fd03020edc52383e1072a3ae468787e906b2082415e82ac834f01ac17e80e702760edc19481810236291c684859d03460704051889b2312193c141918f072a0f946868c4d181a48443fc882f0e4a10b2035cd0b224e01aa0ccc24d107901ae6238a5d0f92039c09d8a5b03820edc2ce81a301464624327806b03320bb444280d9034e3e0a035ca5b01ce462409d81c1076e16740d1827d05062974623888516a203647c1907b00d6018c1198ba883332cac591842d0d124842073c11b148e09e40738a3f1a160bf41dc81cd07c2060c0af82d9072a0aec0bc40e784f2046c5238a5b0332342c17e83b9039a0f940c1815f019a0e540bc864b01cd066608d8a4704f2296c68581cd07ca0ee417e818302be0b64066833121f20e540bc861b0c96066491084aa892f20743f0861b058909e651d8677023628ec13c8a3f10c21e6c8938c99161a303467a83c5073a0fcc878842488b704940a18191031a160c0558bfc84f328ec08d8a4714b609e45d485151a16125c32d83e908b620a213cca3b0cee09e45834677a24e32641b28d0c84f30ed408d8a471476296c10c845b224e0e74673867704f129b61ce8c9319c60f1413cc27903e5296e08d8d089477296c08d88850f923424583839d147643bc4178a5d07e528ee430888b9812109467947818b32165451d42c191160b043c04a5b94b62c1a534c0ad2199296e1da811b1a12086452d8a5d99260d946834a5b873a22143e483f3105e295e8778a5583e6338a524c383051d291e39e873b1a1d290e8938c98947f449c6874a3d87e610b41ce8ab094770e743dc81f3084a2fca51cc39d03e528be2c18192944705b40bb48778c661cc208dc11b0e8621da510c4c90806121a151c38107120a8a254c55b0ad612a250ec26503b60cba0b0c161064528662409084942f17cc75c411b8e86046c6cb49fd819e46ea4a4c74104920e521a0c17d0fa61ffc1a085d68f7b16ac3de48818c9e121a08dc88102351eee371862a8237046c1768885073e1f2450c878f188e324c5a88c09101205f41208a1d142e04ec4fe87d510021eec370894893fb0edc39987f90f12174417989fd19c528761cf87330f8e43bc3cb87ff105e054a50bcc090bea2c1a440c3e50b72467c3c748099102311a060c0c11011046e2dc87430612046c3c78281143a04ec50b86791b02119c3b0865d0dc2138490984c2942f0ed450b8862943b073450cc0cd0cfe19e41f5878f1086218a50bc3010d5a0cb250ac5b9229d27f6194859b03b647c40d147958f2a1f62446c64f0e8d03ae075888c939b1de462449cb83d608d24bdc3d3036125261e680d903560a9c1a1833b20d103b6076919a91b7061417f90e4914707c409f832e855b0bf40c083b702760ca43f481f5055a012445148d981b20f4c38248d5a42222ae3fd87cc914f033c0bc48a5959e07cc6434251957e07cc61b40e781ce0942451c559034522760af83228943164c250411b82361e3a44dc3c707922caa447c6430511220606c8b50823721dc6358d971102046a446c0e7004d222e5cb888b00d605e23ddcc4716a2324c67e80d90f75221616a8c468237440c3e480cd073e1ccc6238b5119260b540be80d9110a1b143708cfd0b5205440d887d90fae1f4c3ed8803102e20b408d834b175207ec319809102a608e40f58c08910b442c5d4488198d622046cb42c18582222c03781be910322043198ba891031cc4356872f0c2619e44314877a24e365a438c38906f60e3c3f3486f812208f2433c3010d31218e4fc85e890870c04356878a907b119c32648398b7a2082414c3b521ca43e418085e8904305bc0df4341854e0d040d5480b8fa606c2404c59b0345201e0a1879882d31bcc0b447ef85ae2daa3f0c2c50fc20b223f4c3e90e7a1bcc37687e7a1f2474c1ca47e385aa0b5c5df47c9878e1f223f0c06b23951f261e28c1e8f7b03640d847bb82a206aa3dccaf903e633723d7c39521f209242f447ada1aa0fca3d3c04b083d078e43a915703c51e862dc876089431044250479b85ae30223ccc4110a2514561da82cf05aa2ea462381eb0a291e3e3bc8d068f0316f41f58f848e2f05140d146818d0217a2385d12705d91436274850c8ba3194c2e844638492118a382c5a903611b461e481b08d4f13647a746a38492193233bc3c7078a313475c8c988cab054431fc5a9035d189e0a185128beb162490f45f187120a3a2ecc6dd0dce) (ReplayFast.packedGroup 6 0x1f4c17383f906f20dec22a83370292033c0d6887f0b52059c67f43c18782302c0e18cbb1616365c28a82d7074e05ec0358c6f0d4a325c17a8361078a35cc23a882d105e3394877921f0a9a175c120881d189535de12083c7054e1e240fd82f305b135b65e9836117b5347618184548783070c5838bc307823462275c4eb09d20c1a1e0cd6d00d60f040c18d9707d6033419886d91a3a324c1b08cb69a3b1cf487c8d1d0d02311a6b9c3c5085934763cd829305da302414980ab1e3246441ca82f31a3a324a6b6c6a51b2d355e3e387cb0bae20448e8425584aa175a6a6c7c70f9a175c3fd830a86e7010c0fc430b86e60c2c1324d498d8a0d1a5f2c23f17c90d361a682c290fb1aac43e4d4582ce1f043d24d41851a08fc3c44d3982ce16cc5794831906220da698c12d240d34be3558680906320c41f94d2b8746160c09681908cab0f3c32a4d298c1a1c02692c05103ed0c763e58811063934860a885a9069242040d74d1d84820ea42fa83cd0e662d9a68dd10d063d34660358c6a915f16241d588af0541345e1468289009207da687c09302ed343601180190189339e024804706512bae78c8aeb1f051a0633d868092bb1084270406b80d6257266ec7211e510cb6196804d0655336e788833b1df933460208232999b43e407787e717ee2fe2664c5ab07ae06ba43fc3d710fd20762de80ef06461184342881d098613642814be3878a0fca035cbe300d60b9c5d4479b8f3632da3f7c7ef172110462089138990f092c8f94c5583ae0754162421381da084a626c4670c4530de831901304c63c62615c0ed058647cc8b54bf9841a0b1a5fbc67d0d0617a25f2c0ef06462f2c03782c297c725740358ae3875a2b8a109c2c72446084c0134bcf808e01241974bcb85920b0c30b91ca978b0ee486c4bc38a2a32da5dfc59319a127364e68c4a914b43e45de48a39146229407980fb1e392ef62ce918915f2190c0664bad8b32216c32c8af8972b052445349cd939a30aa5a9c4ef0ae9287626c84a6942f130c23390248d130f8c344445b87ca467a035c45b00d6116c65b47e386ea1ef233bc7e30cee30aa22dc1c708b526fe2a18c1e86eb1f6c1ba48ab846a08f40329142904319ac8dc445b88b62c1a33bc2d505a62f6a22dc821188e116c1dc867710c21d443a9864f0b3230241d380ab05a609045de8781915609a22cfc1fb06b1116e583878102f619dc410845b197630ac5ed8733075217d405582d304821f1c3e687fb04ca076c197813f026a167c1958377137e285a2cfc2f305fa175c1e68c7888b7070c4108c47170228741ef83ad0cee2e541208bbf08b60bf45c68b5301b2167a5c6cbad16a1287662381c31719116e05583a710421f1c3fb845b14392efe05583a710420cac19681db16ea116a3f4cb23196d19de3f4895c8b6f0bf433b41bf847218cc669416b8b6e05ac0df4bb78c321be23f4c1c3176e2e546238bbf0fd224c45dd47e987be090416986b9075a03642cf87e9121e2eea3f4c7f70f8e0e9c0558bbd04d2193c42d459f87a61f4c3ff81b10556167c3f44bbf988e1ae44108b5516a22c1c68587bd0faa43bc4454bbd874e10943dc4bbb953246da5dbc1c3172a2d446238b8d1a122edc17e84d7160e2ee62fa87c70fa6236467e4bb790422e045838bad87521ccc1e980d9048217d43e3834119252e564108c088f0b1e140404b8d9042342453acc0916aa2d4458385f50f8e1f4c53a4b8185a630225bac8ab04c92dce362872e96d705bc19448af8fa222ba5b4c3df07f12d561e983d516a92d9e0bd87ce96c31f1c1ea87d30f792cae0558eec96470aec6854a998cf22a6250bca17039928be1ce8a2e964341ec0099052962b43543de4a1782de285a586c16321892be6198905901992bae0798ec2904325741da8ba905d22084571c3db07f12b860ba823295bf3df41fc4abd883e4634025828695730f6c17283f8954f40f41529064953b16e48a787650cf205a254cc67f244129ee056818e94ef0eac0f94a5b8756438a410c82107b20b7c52d4a6d89da1b6c356886694b7296c410838114da2ea253ac7bd1a1529b61da81eb046629760ba832894b70fd44104a478d0a0b3251fc3b502760302457c8af0e8d28ee0b98232942f03ac8dd4821904225763c08cb6904320841da83f8914b3aa477681011f0d228e7548e9d01ee3b1a031c06301260054078489b8cd646da44ac2a12196041a410c821175120f62dc82812296453a41cc249107920a6180832a90431e041748cb68fd319ac8a747e18c6608e21a5d08106951e3e11e823500ca41da3c0c3ef00d51c5e28a86a58dc60cc2344c6e90cef05ac1ad464b8b2e1c5a28ac78f1a110b0644a86a4856316f41f582c08547033441c866b019e0aaa0d3c6f51f0901ae0d38a5b0b3a145403541a785461e6c15182b114b60ee4035864b0cee032415d851510c20ae460489f9160e1ad42ae864f0156222c3e687fb04d2099c11f81db065e0cac09a813f070203b48b08027034e2ea233bc06b14b6166428a464b8a2a165415d82b918122c1c623864f0156235444545158772436415d42b1873a0e6c55842a385620b3c52d806b110a2ea428a89f9048a196c32f90ed05761ad445184ab20a60e04180867705450ac652d83b90e7601ac1e5864b0d6a0ac43a98b0719c615641ce81f30f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef46cb40ef87ce03bc914411f823e1a243f4411f816605ac34483e703060b8c1228d970e760e5487c8691050e07b408f46919b2e22740358690823f0f9c191811f18551a460c183e7048a1cec1ca82190d220c1c3dcc021002e0312348c6a90d2a1caa344c16b0166169e1d78abe83f71a4453a416b9752342c5838c4703f605ac05985a716aa1ef43ea90ef00d60d4467181f3074631aa2d3c16b16a10c361d18d2b0f7107ee6858d1902d602cc62381fb039a2c1c1d1830d16aa2d443de8a570fa90c3617483af07f20e0c2d38d2b19e6164c6848d2b19e62d545a887bd0faa22a41d187350b120a84871830d01460494344828d21ae1b3e327869b0e8d0c3645483a30b12438c186831911191a265aa8b510f7a1f5c40b8c9319fa0bd477545a796aa1f1c3e987fc83f707ec0e6416b9752070c0b587e888df1cec2ca84e70d9d05ae623846f02d602cc3f783bd043201ac63582bd85aa0af4649446f838632da0b5c16b1a150d461de8218844743c4695416b81661fbc1de85f1043211bc0e183e30e76060c87c880d196e057c1f1835102d61a243d2881507120c0c114822301d605dc023828688df02cc16781c30fde0ef410c85f1196e057c107835180d631ac1cc8b0719c633cc67e817b0b0e02b40f9812d0f8e1f343e587b510a211ba107c7a5102a083c1a8446f82be1cd41f185a709ca20948dd80cf021613242378cd3143b13fc34d8876916f057c8dd481d83a6075411a430d82f60e9487782a121c6028c1868d40902b1ba4397480d910a32da3f7c1c31b2d17c62ca880c869304b468d41fb875e0ba44534121807e0312059c0b3224e048405981fb159e07346068bdb00d62f1c44e8bd31ada1e6c1e5806b178e2ac41d1873b07e620b4417881321de07cc6958bf317fa060c1918083029230143668836861f0d841b28c6c85930d9c64a4121959e07340908aa1159e2e443f7806b16f602cc1f382f116162e1c1e28361085a20bc5f2830e8243048458342a386c235ca090cacf01662ee4090879b196e01ac63582a3057b0d8415e42a380d6315c2f890ef105e0d245214121959e073456780b3054607ec5dc806b224e1fa419181830e76166423085bb0aea04841f380ef245220545fb830705920dec66648158d521a4c39542a3959e073415180b3159e449c3f442a397720a8a1a4c3cb10290a8e0599127159e02cc1f38183059e07ec2cc873b00d616ec19180ef08c205840a4857509c628741518c9918e232f41b083c5085a20b4417881321de20dc21286c5181633d2151c06b18d61cd456780b305460f2c40e823f059a19ac1a48815947a1e4e1b08c9286930f2c416882f116243bc90f85490eba324c3668cfc85471cd463c8cb105ea0f4436685a7102a0d24151823f059a19ac3ae88b70f261472151c0ab02f60a8a40ac815102e0c3c45b823f17032e043ae4a1d88c20ad450e84c286e708d41b9823a98171acc3954bb9959e2c2c0e64b818cd60b32585c89d01652c260af817895af1b9c52a4acf816607ec1d98abf17512b0e2ca8752822f049c08b4abf87b6446210ac215059902ce0598c08833f0ecc3a940b3833e02cc0e6481d815605ec40e41a787ca069a52ac59910b61d4c32c91e2903b2074417842d0547222c15148a787b20fe2059c8a701662c1a453cb81188d02ce0358c6b0166311a400c60f0bd102ce0cf880107be16e48a7866b101202cc1e98b509003342c120819f16aa0c3c3ea87fd8f7a2d420cfc19f181119de35987308a031acc3a740b384820c3c05942698a021d3a0cfc1c30cee01ac176819f04d22b0c55f8ad70ffa0d9c1b08b090d4a2b3a3fecad7078e09040358ac3074238a4716842d105a20bc3ff85d705ea2b3c0af88a71aed09a60358c6b04d2311a3cbc3f30a9b0d9c1b08c490d4a307a187c0ab21de20742a6921e84d3067c0e182ed0cee09a2151c0ab074e05ec90f818d0a9a2e32134c269078e32da134c3310d8a0334335824101560e9c0bd8269243e06342a6881d1002205441782ab019e05e40a4815f171a0fcc8708c7884d309041f587c70f9a1ffc3fd82a304ca2c2c18a830f1c5a175a0cfc06b18d6070c0fd8b07188e02ac0bd82ed0cee09043fe8a550b321e5c134819f1ac6222c78c42698ffa0904055817b0742487c0c6854d103a20bc1348b8d862a0c348ef826484d31ff42168cb6833f02ac0bd83a100d61f3487787fb105e09a4132864f0e9e1fa4359819f161604b418a842d19552c2e7df8db31115067e0238f9f033d29563fe8241015605ec1d080c91ac63c6452a888b874235323fec3c707aa32f23cbc24101560e8433b859910b61d4c32782690ffa1e5c44586b30fd1124617a87cf092129d62ca86be903b0e9c0bd90ef0ff21e240c6830f04c907ee68481fb160d2046319823a8783052413ccbb9066d07ee60483c1175220740fd9127188e0b4c5c641fb94ea2d446cb8c4705ce0f6c1fc837b192607ec1e785f50f8e22c43e98d0b0b5621fc0d780cf067e09e416441fb8bea1f1c3e9865519fa16cc68c82f50f9620441d58d311a1607ec0a483cf10261f4c43f80cf19e60b0c6a48af283f70f3c40987d3068a06ac0fd80cf058520761e08b0b10392ee61c484549617150c5859127188d1eee1f287ba96172ee45a8481d8bea1f1c1e08ba914ea2d446238d9707c2) (ReplayFast.packedGroup 6 0x1aac2f445bd87d61e5a280c5950b7236043a7911f1e8a0ddc33f914e897716542804499850216e424c86591b01126652a81a106ee1d921a4c17b025a355c6954345a382462218ec5951e8a1d4a164c12d063a34aa14ec69f0691076e3e988130bae06ac14e8344820f01bc54240b385ea1ff2037cba900de0b3c0598107224e2214406406f80d6222c03781db09321bcc05985bd097246240c081070b72167489382c90e161d8433c867f0976222c4048f82897712ec7b182bc8e1716741df868d0d7e04f40d181150f1e183431a879b01222e5c0bb46f3820e16e405981810e7a0f943b2914f0de619e42de83bf0b3a43e464241db80d616f4037810709321c2c89380b309720bb40ed86bf016612e42ce8181020e16e43b084b71ec51c2e24c80b30b7a12e403781070d1a1afc38581db827a076a24cc5bd020e0f7c3158107016606048c484b90e7a0efc1ef90f90d1a16e424c47bd87be18aa2dec06f0166071c5e1430d8e4a1c847ca42bd94ae17a2037c107224e01bc035810701660af425c91890d5216f43de872f020e222c45582bd0c6227e418685b90fed27e60838f831f1e16e43b086790d9617a47b8833d135522ae52b85b905021fde8a587608b7b1aa42ce83bf0dc61b7c39488ab022a068c0ba8aad0476196c803907680df0af444588090fee1ef464989f91f063e3c19e833f1ee23d6c03785bd228527e608387f70b7213043b047f791160af408380b3110a1b8c3708c9300d61b143fb488587622da215ec107224e0af23fbc7f7110925767d2895d1f2521c621d8f98857b0af44458808861b24c406c8984857b290c43889f900d60af43de872f0c6608c465b8cd3061a3aac25884411f25290e26089f88fef2d440a88cfc80d31fdc03449f9820e21c43d0495d867a3dda438c2bd05da1ef405981070db21b7c43884b92312196c0ed90070e5209dc0ba9077047121c608386e10f7a222c6498cfd10e205445a84871857a1ef464986c500d621c20edc3bb0b3a076c8c448a587d6060439e83bf1149222e0e080b2910b324c438ccb71a120e7c65b8c6b047f0f1411f47f78042007407847bd8f76041a3cdc2350466024431a4317862e0c547e3479783061cf487c8bac8f2707bc04582328e2f1a5418345c385ea14561e78d2086e705ec0be8a90868f056c68e431f8d6e47aa0cac17b11162e340ca40c187760302138c0d90219099e1ea87bc820f041c5d4424d8766229a107c2f5069108361d985f0820f041c591879683b709f40d141bf87320c7a083cd0b0f2e01ac083830d01661454083820f0f2e06fc25c86a9077e17c48c483ef192633cc0ed879b06a2091432d8abd19c6218c318820d0476024466984e112b9076e0358c6b05ea0e644fc84b90d520f2c1f9882d0fa6204c0e08b5110fe2fdc0679065058e1d6c1a341bf89721aa434d82e3059e0efc2ce83cb00d627e46358c9318120e6417a842d105a20bc41987d3101e1ed418f81250346028c0e08b510b56195443f81af17ee33f406781490b6605dc2e18a16820f083c059851509721aa41f081810e760efc87c918900d61c5c08387f707c208241b9887123820b12083cce30c9e0f8410482cf05c6302433280af0c86093416680cf03822d4443f87d50fb21fe43da82670216041c0ed84c900ea06fa107c79700d6083c18680b30f2e22141e5806b04e231aa186c79318d5083e3cb83ef0166145410784b90d5246244fc8c47061a1fde32d88630bb216f2186c9f92312193c1df83cb00d60dcc6048a5519c602bc90887f70fa61ef40e08b5084e307041cc8c4716a22c541f9420fa31212e41df859d0e760604176827704e209f40d1817502de0c3410790cf23ad0c360b7830d0e5d27362cb8622937f0a541a2495d8992100c842483789de048c1c68574906318647bf47fd84820e843c447c9874a1d1a3cbc2bd196d1c5e1df8a5515ae16f6318872e8a9b257429240bd817a068a1b9c63104220dca28ac2bd1b2d0c36113835c857b071c05940bf83da02fa128c3bd17cd08661b087ac823f0ef41ca40b3823e449c3fe81cd1a3202cc08f87fd043232dc1de88850e2e1f241bb85bd229e1d943628397192608fc0a484c102f108fe1b0883084332c1c3fe81cd106e1ff408f80b300d60864635839d047e0c3412890ef105e15341ce888d057a16546248c3d0d3e0d2429782f5137e310a186c2d5078e08fc1ce806b111a165418690ef105e0fcc28a8a43059114561ce83c705aa43bc41783f306ce1a94683423f873a08fc12890ef105e273415ec6a50f9222143cb423f8e2e0af210ccd19188e047c41b821900d60b543e4839d192628f4416882f0ffe204c8778d2b047e33ca10cc837023e02cc35282190a290d261d1834894eb033c5844349869234aa52bc023003e03c2521c3eb0e7a060c87c83310db220f2446c3eb0e7a060c87c888d223d20de3fe8cb689d71b84579423f8b260f342de83eb03061cf406683310cd61b1441b814902f2033c155823f072a13ac8a94a3d86c20fca446c65b15f11ff65d4811f01661fd61d782e916d11fbe1e68e908d2f1bd457940bf817e0a1a344c3a31a564434698430f8d2e13bc183411f97521a2408f81cc85930b2462d830f18ad0b263f7830f05911fbe65c836318f11a462ac87f482d70b8c10483e12201047e0598689023e)) (q (ReplayFast.packedGroup 6 0x111444f400d80a20e4430f823b005a2dc430a856703a6157c3a08571072620c403885eb0bfa02e438980550c4a387c439887b0c8211146d39163001a02146ae91c31c2603ec6c581b70ec641ea05cc5eb16e217f47138e9300b611143889187025e21ec15291631b5212740068dcf1afa09d404c80b880ab1c4c8b391c480a300b41c88d331c1601547248b710c2a395c3078e5100e201440e9843710e621ec86e916302fe364c222849d1b7204640138099001a359a21bcb710c1e39442228a4c80ab1d0439f81d300aa200472840559c16074c1c88d3300aa396c304843d086e37da02ac7410ae20e4c2b3855f106100b6016805516be396a21bc05b10f6458c0aa4055872200b46998e0b00b6376c5b1822d1ca245b43f990dd22c621cc21b844500aa396455691a91b7110de5b1822d005a39441c88d3304ee395422285eb1c16376c8b690dd10e611f215fc02b0bd6195a016cb63045a00b42e782bf1c2e016c8e287f322c6128c7308031010201ec21b8e71109a0c245c6844303f12e360248d7101e612cc6cf44a3845a385c8e287f322c6110c2518309109b1c544484443845a385c02d82751ae200ac03d80f30202367c2598e70857f2d8c01685cf0e3a110c70d85eb088a0afa221c71d0e2618042e7805b238a1fcc86e916310e62dec44883090886055473244438e3a128c13a8d750056003403d844301e639d42598da2857f18043898625109a016c15f484d90f6458c43981311baa0cfc28d91728e3b1d0439d871c8b9f08b41c88d3f1a5a349c8b690dd10e61fc4426833d0e26180c31285cf17691c7613b8662805b2d8c1168391005a2d7c6a7402d8e8215c41c985670abe074c01688311c4d00b602d8b710bfa18647428de922d21fcc86e916310e611140164155887a0552016c00d01021c746be802d1d2a09d45568dce96f717ac3124b63872208ec5aac60f16e10e463a085710726159c2af81d3106208840b98b6316aa10c411580430ace15b40e980670a5246841c8843f16f50e4621880670ace15b4294842f0bfa0e442b8838d096605d4091802722c22e6c21c8e6d1bbe383c7248dbd0a361c22388c7110e4e396a5bdc391070e0b141c683591cf638dc7098e4d1cf20cf414c8c2096c708ac1178e3b0442385c5aa817316c6385c7288de308622dec2608e830c0e05d46e287090a32146c8af8e8496f7385c7288de306760e341c3835708620e441618b7b1d0605d46e28b8d0c0e1c2428c915e971b1cf4612875b1d092dee3a0873f03a62d9630a85e896c70a645b14b55845e08841158b651c762d5486e8e511c2e2dec0b98de296f7018419d913503fe2d8e5b18e8296cb2d5486e822b04422dec0b98b8d0c063d0c5c8806116ca44d46c984c11cad2e466ed8d8517222d7c6f44b91867a080414c84c11bcd2e360b982211baa382c1c6838706ae159c2b68b710c32389c294851b067e02446404b878c32149c3804b7ba1ba0e1c1c68e071c5e180c8b48dd916be0d64722833d1c5e39143898b7b1c6611346414b7b84e605c46da4b5f8e8215c41c985670abe074c4184b55845608bc4398b551c7643cc7174b5590e62d545af4b718e821cfc0e985e896bf08bc3a085710726159c2af81d316be20c47424b5f845e08841158e510e821cfc1c3838d03a61b141ac8b5f0bd12d8e14b84c11b3d2d7e70b833d07220e1c30a82c51d060a640488c1896ab1d042b883930ace157c0e9883121e6454472d4b5180ca010c1108092969f180c31441398e5204e2097c603025d076e1e4839905ea0fcc0ed882c869b0e241a64b498c1a18e24c9c3b90b1e43622fdc3df0ec907a62fd81e887170e2c1c2835685b70cec4c94069836e01a210dc21b05b52d164a2894706c2250a591d08508763b4258fc53718cd088e11183f28ac72ffc3298cde899b158c2e444c7899a29c42638a78899b13342658cca95af1db467d440f875a2b5c1fc41e983d2103a56fc3af15bd2c761d987509633162c86b4b1794b646b40d74b1585fa47aa585c3e922112c262df87aa94f70e8c0c84805877e2ef233ec58714f50aee3ba82ba87570e741d5403b807200ea074c0e9190d066633e8198871f0e3c017864f06fa0a320a9c80502a511d61d38474960f0e9c0c94af986ee0d6a1d5c3a70755288e00b801314450bfe09a82fe92f703644bd4105914603e407a80fd1d45040e08281031d2d1e9e038842e8c3b18742f4449f893e1e9a576c24f0c9922de1f188b695af0e041bb832a959f008400b80c69553074c55447578b3a1d5a55ecbcf20a50eae1d58bde8c970edc3254ab18afa224a554c1d705112a86327802e85ff13bc17f4a9184ba096c79c45798afa15ec2bc8aec951f2a3c299853916892a3e5a4852b169d2a0649f82d7128d29ce0e981d5047128a60e98a2894d7106c00c85e8937b19544de4a43963e133c547467585fa0f941ab42ff85fe19d2516c015002603c23d7c3b50f5d286650c908e945307541194a2796322c741b28b1693f3019c021809291571cf417e91749117336c78c4813815a2aa2406c4ad0c452026404880c8a7b29cc540853d14d520365b8881316c520264068808910b181c384481385a628b2404c8091451203616b82d516bd20261688a268fef156c34c47979a561e3e8d686548e170074009814683b70f4c0be81da8de7) (q (ReplayFast.packedGroup 6 0x2ea418a8dd1067637aa5d4cdaf067636aa5cbc1810e760efc87c4b91862a2f347b04b8d924603644ba4b878eea1dbc4ff4b7b86ee0d5a5b8c93f015623e248ac915015625aa2e1c3610b852d962ae864c91471bc444f420f86c2083a3b3c08b03da08ca082c6b90ecd040e451810502063ab407f8ef0956f02bc0568ab68bfb37d42fe4235846a24fa00dc01b002603125afc2bf10da0ab2441c7330b02208a402cc7b0ef61de46498c9b0bf704345688c7b0bf6324459a8a61100a236444148058faa43bc51c8261191117ee2d886e10bf631ec0868ad106622cd41ce82cb07d230841e1889f14c203640868ad104c22934644814903e646b40d5419b935a1c749108b5f193504360868805166904360e38c7b0392324c0cd89ad16ca32742ce83bf034604f464687750efa12e464f8c9b0d52449c45585b910e63084648810d0ec12d960e38c7b03921dec649419b8392324c0e38c7b03362d8e3bd8c9c8337072464980a3100a2cd40e38c7b14c216943ba8c9f03362f548938c2116c625ea0cdc1c718f60724649877d19361dd464f819b135a0a0438e48058392324c0e38c7b135a1dd43bd8c9f100a32725b1c1c718f6072464987d50ff24844327877b231232725afc36718b12d5606c814903552d3e2a58764955b1bc437585e8949b16bc29484b10ab6172251dc5a512f52346055878106e122ae37086a910e6227e2da87609107449c61048758b3a462438e86648f8b163c2eac4dd0f0d013e2c785ad0b9212ec3598b191f56013c3e2457387721d4a245c5b10b1e1d942a5914e821b14ac64985a9091604344c98c5914c2220c4bd448b8d1a14644d6861310e61c02086c519193a1a3444f85b10916453c63d83850b621cf41e985a902fa139428c858109e61ccc3468875021a05242ea8573035d227e30c8700831f1dbc64f410d83922b441e3868d10ea16c42e484c514c20b5406c897b021a1f5403a90ef031e05da441c7d521de34ac0e48ad090eb1634644859115a21a6c4d6855d0ab2068443a914f0706193432788af015a298243ac9ad10e719fc8a5484d97262ecc3b78bb08c1b183434a85e8907f0cfc19d904290173fe419e8fe8900301bc47147e38b723d2a3b4c08d0112009a3b1c7530ab215843b290f90341142604c80470a111c8e5d48b930ef62ec238ec3bd04a2447c32d85e88a97184c2a5911e8e271b8c21a47118c862d9203dc057005601ea387c6e30e5d00ce52d803305411b562dc84670cf2130a364c6fd11561bda333c5b50dc21d8214fc043053d195e02284188c830b8c04946298e5e2e2a313c28d051202645f6462587120dec1944621819e202a30ec5b10ec118061f2914e8ae30f7c2b845fd87b60b948804299a18e416c14c90828bdb05f439a83d70fc5173e131825b20e9103e35a840e8ae30ecc1fc45678f2a06c2139c2e504e513561de911e89470fac165449d94760d5a138c3d304e111f600088d088870f7c165443d877e068a21bc59917891036425848687270bd41b186c90a290e4635f84b886ab0f641ab432783d60cba0d6c0cf03590afe35b8626853f08bc0fb42758b1e3f8a139c3db1f1108062d685c883d3097405341e38bd60d941b081e316f500f601e81e8833f02b4745418f824a296a0c5c68d172e0d54893870082ff1774332407b81e601ea097ca29128d04662c7819e81731864600408599f633e43b78cac80d32ecc3b68bb080b7132c674400196e2108c000405599ae1dbc651400180aa00045cc40558862000402a89f900d101562228b5500b639842b381d30abe1d042b8839310623a1402a8e1700023494184884d1ca101a602d8b550862000469f8d371a4a135403485ed0c42352c35b8bae80d3074c02d8d3700aa34b42b3855f0e8215c41c988311a9e0004692830908622d5469f843f1a7601a444181b91a661c4c19e836880d32dc430a8d4710da11b400084bd04a60a7c3b48d4280b710e40008b55087634fc21889f880ab1d0439f861c800300043a0873f03a61872028c73f0e7a2eda016c7d1031d00065aa800116be1cba000c7410e7e074c2f4861900022d5470b8051070e0e341ac8e85067a1c3c64d400d8e821cfc400400180a200b41c88387071a003402a8d2d1a6e180c2f7805b0002017c68f8b5f06b2353c389833d0c4a0e446a785ef0c061cfc39d887510e6446c86e91c904020a4c03485190daa1a2c21c82731a96103408c8d2280b70e44301873f0e7a062c43990dd107e46c46a78335170d015605c800d0722187c11d805103a6016c707860300aa471486e887316f61c74732405b817210f48e680510172021421e85ef00b6458c43d8b4f025d016e02880b9010a016c097c4bf1c45021621e85ef00621d0439f873b010a1804314887510e621ec88d90dd22c646d47ba91c509e611b436081ef03d6199c70d82bf0102357402b90791b15021621e85ef0e8215c439f83930ace157c0e985e9106217f4314887b22c6021208cc4f3064e1b0205cc72300a10216713805b80b6055202ac7410ae20e4c2b3855f106239b2006c3910c3e01443a085710726159c1c3855f071a074c0068d2d10620d646a78713067a2dc430a8d470ace074c2af87410ae20e4c4188d4f0e7a1d6c3978ca0801b003402883910c3e08ec3a085710726159c2af81d310621c7470d800300b6) (ReplayFast.packedGroup 6 0xf6c00f802307ba03c41ec8019038e030c1b980b312be233c188890286e7006401180c312b62334480831185a6036459540b38e6a05f412d83c305ea02cc3ea826711de231c106871911bd02ce12d83d9078602cc3fe820d0939095612d83db00461cd41ec83c3003200940e98959131625d44bb88cb07420bd4188820d038e26040a388fd01861094055812d04a90c461ed89890ee2072c4c240b3936625b4059899e823326c43b889aa8197096c1ed83d907be0f741e180cb023225b4508899f126e26cc4c582410e6a0e840be82f50f121f5413388ee8233046412d83db07b20f7c1e18733062205f41b989a112e226d44c783a504820bd43c487d5147623ca1b9c76d02310c4608c825b07be0f743b6893a8233032c08c845104b60f6c1ec83df07ba0f0c4b38a01126226ac4c2899713fe090417a83a502fa1cd42eb87c70622071c48743118bea238a065c11908a21a6c12d83db07b20f7c1ee83c306ee08343a984b90b32032c4b38a01135626144cb890f06e6278c4ea873505ea09041d087cf1d1d032e34d811909720064011825b06ee1d4c2cc80cb004a08340a383db07b20f7c1ee83c3093a0c444d089b51276263c4ee891913d60e8417a817d04823a3c058812d0f8e35542eb4311804a00640a385a30622248c4ba89950a0e2332188c73507420c44495892d124a248447b8e8f05ea09045b3431187421cd40be8311121626044d389d104821242188c17d07421cd40e988bb12ee269448182411d1e02c409687c706223bca45dc17d07421cd40e982f50e3223f44be8d2b025a02c412ac7c71de6095477a471985ea05f41d0873504821ff42eb87d50f8e099c69588ba893b096c1ed83df07ba25c44ad891f12b2259447d8d2b0f8e1f4c13388c685b725ac3b88966823324a412d8a030d3604641ef837705b61d4c2ca877113421a7c4f542db8d36265c34f8ac313c5097e3b6894e84b7096c1bf83f884b700640eb801f03b2008c12d83b3172e0e5401780530c9e216c065425b84b625a211ac1d503a608d212dc25b03ae007c0ec839503021274029425b87620eb412d81d50bce07640e9849d04be254440e871905b61b043948359135a281c1d8837d0ca624444eb81c311d224cc04185f50f1e27ba38cc745140d097e2f381d30d7a0b6c12f896104ba1c6478349618c9e074c38c8c3684bf074c131825f20261c663a28719141d0b6e16d826304be407a24ec0190046030a16dcf0f04ba3c8a12dc8e9005e43e412d8a2912a1096e4a889610762006401180c3075a07540ec81d312f205cc0ba849d04b63c3478b8f2b1e060b6c77d425b83aa074c4b4825b015640448138fe50676240a4bcc5e50cc525862f286630762006401180c3075a3c845b881d303aa08cc8319041203607640ba8173093a3f147fb82db862a0b6a497c1d703b20ebc5548aa1072924a64cd8a030d3a281a32fc65f077a2aa2493c3dd076643e246ec943025a23e2344c5c5140d17ee16b896888a3072c2288a071336071449989c10b8a1ccc389912711d217ec4c381c905ea0d840ed89110d1205240a889e509d627ba46bc8e901b2261a28ac6cd0a290d560ea81d906a9234e17a868883b70b540ed45c58ede282a228c1c908a1144647d80af120d11462c781c508a2266c2f285e1003200942f385c5117609842ea88dd14d6235c288814711be04b42018fc88fc3006401180c306a234322e2c99b038a114400c80250046098406289110a22051c4eb80ad1dee04b44f245118bca17c425d83bd0cc9117e0e589c088a3266c0ea81d308a2117c1bb85f1125a072c4938361124a24743d2892f0a5a24a4247c0910fc1117e0e5892706c2249448e81d903aa0d641ab817303aa074c11c85c50e5242da228c99b08a21c4c0e5851088a3072c22f899b0e76006401281d30046123c22890b706a20ef435980c521f2051c4e083611376190446980ad1221234e0ea81d9134a27741ab878782923322320cd53062a3562228c48f039607540eb86410f0e16ac1eb88d3120a25844d183a3015611443e387d31162332443f8267067e033c5c0897891a70d844d64451803226e40c6812508a11e1e4e383611369190600c848f039607540ec835706b205bc0b984510b8a006401180c305e219045d68947127e2dc44a682d7025a3bd2320c58f0bc2175431c45c58b1e17940ea81d304721ca43a782610cc9123e0e581d50032076446988f306c20f242d588cf06ae05240b781af08a226ea22fc99b004a00641bb85f1028e163c3c381cb06ee17c42f38025136e13c42c7911f0c9e0e1439d85e50032075c00f81d3004613142e2857508be123c06284dd0cca0a1c4dd8bb50f9a1f444258bb702da05dc32089bd06c226a446788d912ed26f64de89a2976f1c4c48889e50b062edc47989dd015a12225dbc17d0e6a16ac2ab84e513dd2ed64dc871307c2244469589eb11be099c4c049bb8faa43bc4f28d2b122126de2c783770be207542d685c903961e944dc87c70fa626da4dcc9b906c2240c69589a69373241469589ba936f07543d281cb078600645da89ad06c224144e389bb0b5604b40d7833b04c213745f58fb91372100c4db47a582ce1e925dac1cb0a8614462fd8361138111462c784bb0d66144c398851108a213325d6c1d503a608e447c44eb8b6a13aa5d4c1d503a6)))) (q (q (ReplayFast.packedGroup 6 0x66c08183df039a200436384b907d204640eb85e703a60a1c07782ef02ea04f409d8a730d7e18cc39484e1025d06ee06c895c825f0754186843d12b9040e0128351077a096c0cd873b0032007c5cb90f9039a1f8405a9141100220744a5891d11f20b9436380ad0bf601fa012c019004600940618b9702060fd40594119803e008c0dd80f0820700941ee819b00de00640118291018500960cd873b0206166411a85f3023216ec230857500de04bc25482690e96109401285e7064605840b7851309e109a612d8298825f040c2cc81190b76066c11a85f30e7611842ba8019025e12541348bea825f040c2cc819b046a17cc08c85bb0e7611842ba85e1003e00942f3812f09e23d3c217412f8032020c210841c8233066c11a81cd01de04ec0b78175172e01bc08c82a3019604bc186c29907ca0432097c1d5066a0c4414c83e90ebe04bc5a28a5708be2502151c19b00de0a465cb82ed07d20a6211ac80b046a0b9c4a842358f36202c1fa8b970e760ecc87c8103059e0b640ea801905d60a8c0ba81730462024411a835506260c34381820d083a3dbc262845b05222ea44ad8901171a2ac2148ce091b6e393c1488e4688b7240c055895e861b295c48a830d087b235c499431394ae074c6b28d510c822e32151c80b05d61e6c52b83b310b6193c2cc8753006a18dc539849509b2178400c802503a618d4381820d0d6a1ca40a382a301e6361c6ca8d7f1b2210ec18942a383aa074c6b28d5b1af6190444841038e76179408182a307660fd487c85610cca4802151c43d0a0e096c1df845b07720fac24882d902060b3c0ea81d705461b1c08580cf148e0bb221ec19b087a0732283c2d905330a644e0449185e2040a21ec5e50cca462216cc19b10010a8e22d819b0f6643bc16c82a3132e256c1b8890085b3275448389630afa2c1a151c7b510661ecc877819b04aa23ec151843d121d0a8e0ea81d9039a241416c82a3120510f61d9879b157e23dc47e83918b4a141a12ac3a303e5040e065810302ea08d40598a8103a624fc4a58943015e3c1477a83151e3108d60ec81d30a2d040e06580b31502066c00c802503a6040c2ce8595039a24fc4a6823507721d340a388dd04a9040e06580b31502066c0ea81d703a6040c21e845b039a3bd4782894f128e24fc4a588f909962ac4067823506ee0ee4161894312820c5416d423584b60e42081c10304690e464a789470eea255a11ac0cb01662a040ea816f128a24fc4a580af1115040e059819b03aa076408182d90399040e065819b03aa2e5c1f083e314ae040c09d813d02de13141ae8391046a1ca425c42358166202411a894f123a25044a580af0bf50e462f3839088bf0b545538f82833707240cd845e88b71244288419b907e1d0c89381c507de066c1a8842483370fbc22d8a57107e24441ce87430fc220742c7873b0bca17840eb81d9140624cc4eb88d7147202b46a88eed21de0bb441783bd07e61d4c1ca836507ca066a431ca69147120fe4c98450903b075c0e982cf101604641de82869017075c0e983b3050e02ca3cdc1830e76249a3a1ca0b0ee6280a38cc0a30bf51b1e26589d68bf728ec06c87948b8b07640e983b5065112768fe85c886e7097c1b984510d1216b40ec81d30dc20b2c3b0837716d62932248c0ab015a258a1b9c37304bd116e1e483c7038a24821b9c6890b62244450381c507de114422d8373076a449c212c2ed07bb032c4a8437383a60764194812514b61f1c3e989ad126619544f7425982f620b441785d721de0964583425b8306096a16dc3c708e90a663ba8a0a84bf281c3bc8a0284b71cf41f590f884ab3ed477a82631f89032e2f081d503a6032c3cd40ef8b3a10f2065c81d145202cc0ba81730232032c07786e10dad032e0658729016603bc08cc9c10bf623a2077c1d506ba0c444d640cb816617942f081d50bce07640e9832f0e56114408c84b9039a0b64077870101961a1c28c899b04aa419c809831b1f7d095618b81d503a6402c7ee901d110a3ed208cc9c1170e171450840cb930e25a416889c0816707640e9825b06ee02cc19481190196096c1ed82988197096c059825506ee07640e9832b065205bc35a80cb07be07541888729103a255c4aa81cb04bd095606580b304b60f6c1ec83df06ee17842f381d903a61be412a8971131e0b6c5b581d506210b6e16988f284ab179c12d83df07b2178437c80cb01660ddc0ea81d903a60ca412a82db145205c4188c31106e6202c7f74373868620fc81e4311a0d220fc7fc42db83aa254c3639069107e05bc7fc425584b60f6c12a8299928224fc16988c284ab28a405981d304b60ddc0ec8a5c8197032c12d411982ea28a2065c3d9135902ce12d83d9135a02cc3a180cb04b60f6c1ec83df0bca17842f3868702321be435e8a0b130e075414c86c714050466059825b07be282c22885e50bc2179c3b688628167096c1ee80b307b6248448f892304820e841ec892507860bd41ef893b0e6a22fc0e581c7126223dc0bd87cf06e102ce12d83db07b20f7c1ee81d5003e074c01180b3134225c44da898f12ae28a407888f301b20b4c7b48f711f060cec7ad831502e23d22059c25b07b6007c01183dd01e205f41ec83c304aa02cc0e581c706e6046416d826711da1dc447142db85ea1cd43ea87fd05b502ce0be825504b6) (q (ReplayFast.packedGroup 6 0x28342abc0070e2215f40bd83ff07fa1cd42d1855687f70a4410689e70a3a0fec50644838b4a1a221fdc0071a561c442be817b07f60ffc1fe87350b462094423899d05722f14327859913b2120c26588ea852314743a58711052227223c5c5e10fee17ca2d0c3df0fc60dca28ec78b0e96270c22189f10f361b1428e81c31269147638885a107fe14723cdc74b0f7a270a3c5c7bb135d1d2e3a587110ef61dd43cd85370842273a3a5c74b0e2227c429589e68e971c443ba8a0d0e9617c4359837906ee1e2c1b9479b941a0b2c1bb8a090be2279a3b4c6e50db6032a3afc6b50e551a9e23086a68eab13b443345938c8a447a14ec2f506c60a720cfc4670cb6221a08ec593033d001e003811d0ea913660458347010e009a250c4d90941047608e89128dff1adc403451d82a21954278cd9b0a39047608e81c705231dd44e1411d941a1bfc3af8a09018e16742dc82910db9031e2dc859d0e76060424c84b923120a042f386a900ca17842ba84f10042005c08e80c701dd1d7e37f875f243a28223afc1c70db91d5e3ab89f30a7227823abc5330a5627a23aac06f11c91d3609e80ee8deb167434b45b787d61bd42db474b9412001c3bd89fa8e8716943ee8a3a8e3b0fac4324711800e27ea37fc1c70ef6270a379c2d700fd1b764e1877d14091b1e478876d11e91a5e2dc8290800f072c00389c28d13070c49e44158772198a0cfc4610c46139c0c381850856075c01384150a1d001e003826113b1001e00389cf0392244c47584c9033d1a061c2837d091519c61f4848a8b0b163c2e44007800e071449a44d785fa135a0cfc3fb07fa28e42c3819e800f1f14003400f8b561d72003c6710392001c00785b10e6605f41ff83fd0b0a209441187c70faa1a044758a7712f60984893897e8d0322f44bd88ff0d0a48322c2c5770b1216142e484df1211003e338800703921a243b7873302fa0ffc1fe88f51236162441287c714ee09844ef40078b5616a4003842113ed001e2d48689086216fc34b87030a8a217c3d18431001e001c13091270d02108447089d3130602b406c82d50102225234bc77914091a260e589c28ce307240e588f1122e27141ce86711426098489389db131a07cc3e387d311b210844fa467182fa0ffc1fe87350b5619c42ab87d1147209844ed46818392108448646718aee1752331c3e50915197e1d68fd681cf0ee435a80e688c72a44231433785c60cda24ac58f092a447c3a7837707721bfc1b64495892a105a320c5a30b4a2d2a31bc587112509a61ef83b30b3209a218dc38121f50b0614b805f03fd079e18d82c103cd019632280ca803300640324269803209a2148c01905210a6600c8298857f006415f450980321422313c0190ed1183600c87108be7006443945e980322ab22a5c0190a95179e00c871c8bcb006443a45e1803222aa245c0190915176600c86268173006405c400d8032003218ec0190639126600c84988a03006428045d180321bca2e7c0191061171600c8a548b7700645fb445180321a021fbc0191a5d0ec600c8a98864700641914373803220f216cc01917750af600c82d881db006407640eb803203aa0b4c01902d1097e00c8c84834300640d0425b803217620ebc0192279075600c922083a7006485f410380323d1206fc0190ea9032e00c85e8804f006401340b3a3aa1d4a011cf1b1e4211e478e401f89f600e406f4019803e00640e982bc8033074c08189510196006401180b3075e071c062865f16d2096a0e9c01f04be040c4a880cb03aa074c2288ae10b8902ce08181d703a619c4059407f873201fa12dc25b1001060e05888d5099d040e081801f0306096a081c1030307449c0c141039002007c081418383060ec400f837313810ec60c1801f057b2004503877b1381060e0c182e912a1040e0e5810284bf072c12f89c084b70af45034183803e281c0c188e904b601bc15ec76d1415096e0e582ec8307261c17683f70306179c2f285e104b60af400c80230762030c474801f12d217940e985bb11ee03646c38d5104c6198c00445bb8156354406c893286e707241b945178fa628ea1d8c1810762060a00fc01f11d111f62cb81cc80cb0ecc52a404380ca010c23e4511822601743bf445b80e6116a06fc11301bd141e36e830506b512f61df875686d710ec1b544a982260cfc0ab41978c16065a22fc5b508bd12463748d3888c7173c78e421387c2084a0c5c61b03150d361c0834c88bf059c34b445b80023de2100c58b040110f62c585d483b307643064425875e2ae220ec58b1f550f760868ad0875319742314355800237ba1a4c3a7069106561d3819486830f341a04153906a054a109cc5504250c8e2d98a16847f0e6411f430b86de0c2a189c3a90ba10c361de888c85b30f9454e42bf8b6a2ab43b242a38ee22eca14cc5b505230ecc1ef8269969e3702060c13d018108d616985fa837f0ab425e82be83370c0c0ad90948307075c0ec873d07be0e5208fc73b023d040e34489c080ff0f2410c8654804b0d8417a81be803f066c39d8019003e00941de8103172e43e40c185f3125e0b3c16c82e905ca0d4403f86c71296247447c8119815a17ea081c10307ea202c0e387e08207141c01283bd0336096c1a8810307be0fa440086c70232028c4e08933130e04be16a85fa823300941a883bd04b6) (ReplayFast.packedGroup 6 0x12e48c488a30cb607522f2c77b0eea211c2f248679116219c689488b94da128c442cd15107f10a441f45e58236345219cc77b0eea1df419c85e5110a221e674805b16ae2c3c68980ad224e04bc627488590ea33ec29b842119b121d689386e10596199c1c088750f171e2c1ff4875962231446758b5905aa04622f2c3390eea1df42f28c7316ae344c1cc83c90a86449c0868823189e0d84439c7ad1475179619c877b0eea086468a859d0852179a10cc543224e0a041658667021a0f0c33c85e518a231d45ac82d514760e6410c43398eea07040b0886718ee33ec6768b1318a60e6469584cb015a0b541e387cd21de1ed4417810b07e6033c1b08339193d219e06683310dd71bac2f94865985a28ec59c41058b2a0412424c3b521d1211e53688418dc217cc44f483f8f620ae241ec2d51581164e5498a3b1581097e2c9825e90770ef42ad84ed0d7e1d4a41acca7015a2b6a419c18516a51d561b088d288cb0adc0bb40bb88ca02ec01344bd8b3a0eec1d8867f097a1ec42a58754906314e461f482585aa2cb2411c2d5189d20763bd8cea9033132c65248178ab62062407c64d0195197632e80ca88cb1194013480b987e14e46274809a2c209ac2358768900f18bc065480189da14a23fbc6db0f61119612384648fcf059c41d416582ca057401347e395121ddc54347e196b21ddc5ab47d796b61f463b68b588f0b2a2c3b68a888d070a1c532828a881f103c34187d70049103e121802507662ae454180250e1e090c1a887d116022d34106878519e231141678ba714761f548778d2b18d207ac20747d183860092387c1c700491b7634b86839a021dc4682454f9e761d6c79f42ada14e1d6c85142518976302c32c825a804b0944130802484a332cc0128243150609448938d0519c20ab43b98d00855b449c68283cb0b1e264c63481c9160228e43e390ef0fa620bc0e28b4d10fe332406781490a9e0b3c5d382ad0bce1a0c5fc454f87320fcc1b08ba7192210561f0920f08aa08241bc83890a960b32183c3bd0be10946659802504862a0c2a78ce1188a0f1c0e48b01073a28e43e390ef0fa620bc1f982511a021dcc1b383651a0a31a420a8c9084a3264c6348361192207143898b4d04ce3412063c3bf0be2031a012ca8300de00943cd41df83ba077c2ed402584862a0c01291270a9e32cc3be8b01188a34041ce8251180e0dc412090ef11a21eec417864f192235cc15c836118d109461a8878501c70fac1b9402584862a0c01286491966126436e4025848616745418cb30efa3404012825101c5009625c86b518d21acc67881c1169a1a6c2a78c450bf628ec05187d501de203c09280250a6e32445d38ccf0c661c3a071c3e9077e060439d811b0fa212e48c486a902fe11443f3910301c60c1c56780ee8fa30efc25c85c50d521f42128c5e704a21f4622886df16150cce0ab833300211b6636c84508f63196c065479b99661dd46824785988a2c04670811916991d5e65986dd8efa3402121c2431a05186e1f091988beb186c38042ad8dba301a121c5f503960ab4541854f048517d667e8a83048617d43f086c7988a0b4c60345f599fa090c36383af059e2da42fa46c78d8e33f236ec2d71965153e62282d51965090e1218d02880f0e8c0c9411989960462121c7d10396090a1a0c72b16921cc2121c243055b449c1564313819e04ca121c243055b1ec465942438fc61f445418cb30f362c04130871319221b74622839f19c229dc3e690ef0ff620bc18983f3180e0d846348ba703d60ab46788243038a2d32121cba714ee1f2c42887c70fa602b42c489ed0e6603644bd81ab06821d5c44a854f0292052c0a78243099201d40bb8785199e04942038a1c8fc707243e844d989b248b23e8c7d100de2a0a36ec3c70db91f463bd87d115061f8403745db8f1a176a3f0d1270be91f463e88cfd038617d454181c700de2c043eb8b4d0b4a3114603897b0fbb46b41b847d78fea2e9a3e8c6c719611f265b08a768f7b1ef405780ad155d1ef65f880ab15dd14460568756855f1cfc1574007800e1442019c00700651e1600387848023001c008477f800e1dfa2edc0070bb51e36003878c8f07001c3c147b18ede34123cdc7791a011e5605687108b03160435087c886270b4c120831289bf163426f8fe28eaf4334150474b90fe210408447438f2a21fa388c0d902161ec43d987d310923d444bd46dd878a30722bfc2d5078e09042bf842c8d8f1dec659468985ca2b8a324c4cb19c117d63b68d048bbf28ec06c83d304821f64401889b0555168e3b68d028aaf193c0c1451d8faa1f5c3c48817137d120e1de848a86e716e43b286d906e50f9e1f3913a87ff0a042f343fd89da032a15fc5b506ee0df48a7922b057d0fee2da84e70b2a1cec88f837706fa0afc324914e800f120c1fd83df0a3a0ff400387110be6177c2f183ff057e1d5a28ec3fb236e120e50680070e221dc450243ff87660c721fec71107fa1ddc50443fd800e28121fdc0070dba1c42148c59502061d3a003c51d05220fec2ab8a130e66001c388857d02f60ffc1fe88f50b4625cc2fa84830f8d168e00387110afa05ec1ff83fd0386109449e87431321155e1fd87110a3a0a4400383ff07fa1db491385570faa1f44363837112de070c212893914762632241c48310490fee28e83fb0fa2))) (q (ReplayFast.packedGroup 6 0x7543a840ef985a0b4c5ee40bf88d62bb2026c4f505ae2f02024c1f9009a012407740bb8b66086c7ed409d8756064a041c083075e02741728abf114e0f6c1728245085617f45e5402f805e06cc1c7409d813a02ec51a409d813a020c8a0838507be02fc237826c817f02fc05d84210a7902fe04181c7038645041ef83830176027417483af0f0a0d44590828d0cb622343188579017d09ce5458771150d09b605d8784813b108404e40c58e82313204ec0bb013a0d443f1809d010602ec1a884430f09027604183af05d2229c05d85bf04da0314045808702e605d41fc838107060f7c902802723e60274214854d23161be43068817223e1f8a062c26d01060ebc17488a7018909b604180bb088629c43c2820d0a6e29fa11dc86d08ae0a2205dc08301760b941d7826d0476229c2fe426d8176020c17283af04e608ec4538df48477020c2d380ba83630a8c13640bb817608ec0d88351050d0a8e3b887771a2903fe77780ff1d5508ee0d8835101061fd405d842108c216cc1d782e907f20e141c38bbf114614dc14f41b18362020c11d83a88363020c11d85bf22820e040d883230a9d06c604181c7038645041e183830b2602d411d91f701762c8487680cf054617045ab85a503621f54877846f161e31cc695825519bd17063b888c28547230c3b882a28a9f020c05d8593075e229c21080c4864705cc0ba80870116481401384690a9909de1918c4e84db34443b68d1283f71cec17483af04ee09b42a792010ea20e540f881fa875346dc1d4403d890200f22a7c73b04ee09b42a781f68b27020c11d91b705d20ea22bcc6430c161a1a2a7c8bb0ea108ee11d860b0176131e210863485471db4688423b81060ebc15188a704750ea605d8296847702ec2a782970106071c151854f0b66070c05d918b21fa0ea44e5823b00ea02440b984c715e614a441d874a8753185c365914300360ea22a7c08305460ebc5b4450f8ee2314a1fac249111d0ea61d7828d070645021b5c0ad1e590c8e3bb8c5085830354068878c854702ec04182e9052e16cc04183df0dd61d9214fccf70eee33e214bc2a3175d0a1e5d78777176102d601780b50367193c0d9421b8e76165431141bb8712048c12341a7852e0cec10d82c080b7132c02d877119d9010602280410a1d05762d984b1034d031616f80c50c1e08ea062c635047502ee04183af157202ea05fc5e70aba0fd43548749101d02ee05f888b017e020c1d7815d07f20e0c2df8891038602ec1a884430c6618c427084c70bce0314590828d0cb61d243b4872a818b179c10683af114e1a448c582df0c1a1d4439480c50a6e320c61981bb167903166468c3f03762d1a05fc083017608341a8815d075e0fe41c183c31122070c22188490e5e1cc45bc866b0d8a1b9435a87b1051a108405185790b82230c3ae88b5117243bc3ed859303260e8c58f8c6081771084041815d0b7e031427088bf075e0fe41c180bf096610ac25880bb07521da426940c581060ebc0ae83f9070e0e0c1c08891038622f4214811d063e031438b87f70e622de42e88d170c860c8a062c083075e05741fc8387112222f408e84c707020c7c1c181c3114e110c0628b21145a0a34143841b1e161d9c14f88a3119e153c3a5872901fe01dc79e836b1e59153e461874b01fe153a3b3c2df098e08ec03a874b91861d2c3b68ceb015a2c42062c083075e05741fc8387112216cc45e811d098e0e0418f84290706070c4538443112a028c00d91430ece031423484c31e16106c56f87d1053e228c467874b01f221c2467d06b08763b1a3e8c4c7047601d43a5c8c30fa21db43a580d918a1230e6768c7716b6314c5898a3b235a095245ec083088622ac29b88a399ae1db466c47f7964228b481843f58ea21fdc395415d917a020c17483af07ea35140ae888b88421c5e461888a82bb1cec424872f0e62152c3b486b50ac2092438b8421002e00740ae88a31a1d23363b488cb8ba21caa463c76d19d5230e3728638917f110c03448bd8106110c174806891770c841ca48ab95ae33e2424c72f16f21b943b487b10bce09245b2465d8cba2122187c56f061d17f626085fc914706147c6489f98a21db46294895851a3c2c33085e3064522460e38082911b1da4397488b8e5e108421486388adb3d8c360430f8ada0c3c1ca4887899630e238bc7690e2e2522442ca39015a033c8664873888a10e4769478b87920b54439408381061e2c43eca6710eb1df4543478b81060864533877515160b2c1c086670dc21e2a10cca670ef62a22041c21906a2020c433c88508fb1df43bd8d108673219c0f2c7750ef63452041c21906a20ce4433873d05960e1404181e4867308641a887750ef634542a184a3242a0b2c64e8b5918a20f0c16a8a3b108e1f4c63a882d073228f210cc339043211f42f28875110911f610c833909ce16fc18388670b6a128c37082cb0cce0e041c2861510fa032c23e922a84330ce43be87750ef608646898d1110eb0ef42ca83fb0ea6196c08184bd8cfe228a10cc77b0eea0ce41838d150946086425e88748433128c10c8874910b32fc3bb8cc090cf330c3b68cc083cb0b2c433842103c9219e29b8cac86730ce465685370842328a2f2ccc30ee232fa19cc77d0eea1dec19c8867097a221c5368875110912f63bd87750efa17946888d13097a) (q (ReplayFast.packedGroup 6 0x10dc42d824105a611f430642f785a64342134c5b504d20b46221808307a616943f1857923ee25ec06c824105a62082136c0b101d60b441368b4085a32d0430b85b504d21f82136c43703ab110c3eb41938132009a058c1a901d60754058879b19661dec68184370572046c670864f1602060c4618c06816329b417c82d105ee0f4c536873b07721ad45e282b90d320c8c13784b90ac215dc327817f07da1d9c06582410c8e0e5417980b10eea09b467640b182fa32946618ad901621cd41d387cf03250bde34382f7063f2ce43bd8b5885f3210419c42f78d6a09ba168ca6d10820bda0eac1a901d607543ab41b3877236040d941d58b7e073404187d10c860aec2df839b0b3a462416881d510e90b462df839b2312167404187d10576299c0eac39105ca196425e81d483f32ce41688b24835330540fc80eb05f20cb40d483ad010616dc18f8c3e8b6f14ac1c344e18bfa221a0d4cb2d0b6e227c15c8bc50d6a10dc0bf85590aba42c452785bf0bca033c26184e103521cc22f2c57d18a62f04375887e8b6f071c560432d85f216840fc42f985f21dec61642f983f20cb42db88c305f230b2196c1f901d6179459685b70572193c1dc86b50ea6166461682f917822b0461c80e704de133c44a878f18890c8e35a83b905fa1ba43d2832d06560c8c396467f876e17c22f2c1f9023616de2d58c3083f309dc430880a83cb07e461640eb81d607940e18c2c81d703ac0f281c318b914e62658c6285f731dc3b68c7485630b4c5e440eb8386079429c80eb004a14cc0718cbe80670bec01940eb8106070c17685b705621c7417f80eb0f262e4a17bc3390b320bda29cc1e50a72070c2f245398386079466185390106009419c88610cdb14ac65645398cda013419c874b057214e4533466d838619b2337c52b0a662bf2336c1c115b1175e2cc8bc504e516f62cc8351178a1be22abc2d30bad14e6120847d8c9e0ba21d8c3b5063d0bde5e2833883eb14cc29c8af683cb07d40f281f883eb07940fa82918efa31ca0fac1e510ea0a440f281f5070e21843be852b19ed07d614881e50efa070416a83b907de0aec3e88b0f019a175c1d881f4852311f40f2c29103ca0bdc3ba83ff18ed0bde1c382f70eea21842958cfa85230a44527829103ca29640e08a1b0772290436585bd0572155c53c429183ca0a4460a83ef0cda0094430852b187d19b625182f98eea314a148c1e50cda0be40f2866d0eea0b541f7866f004a2f2463b85d7019a193c33f8679052214ac633466f894631da336c1c10eea2f1415c85990cda1944589466d978a166415c864f0eea0b542eb8c130ca3470406645d784820ba22d5c77b18a10c7e35b831f162a1cc439583011a510fae3bd8c7485f3070456241e581c6079217bc3eb0ec5051635b8145064d0a6e0678ab081b716ac39a83d304820e8426787c70fa622c42eb8cc910fe0bcc17c82f702920d6c362875d0cde19b414d80da82db056c4604017802e004c0b645db8bb621cc45c45db886610fc2208ed48ad3184c06543038ac215a4469821683bb0de45bd4137860604dc81d40db84820e842c988bd10fe19440ee80dd01b6176a1a5c1510696195246ad19d21a105a632c816891a7152c3b247878fa61e1c22a41b98aae0ae2008c1b9002123460928176826b04d409f802691870ae435a865b107f0684395475188a2482a3a4c7bb07351a66536883e89eb0b2c33385e106ee47043a843ff877a0a041b983ff07021a646c084f50ea11a662ad865b0f621d240d08698917f1e3c26741f183e2009a245c3b90915145617a85148d9b1b342e148bd81622dd426741958b0e02c40ca847491770b4403f48b9a13e10ec76f48b589660b1a3cac5870f2915262a4856691671b84526881c91331b8440e814914992076370861c8bf3207465241e78bf2079a443c88714952256610818317a91dc6639877118ed18363068b129123449c60a488f961e1ddc588488ba24e09da429cb130eda2c422d1c5a31a0900b6016885291130b54544404d809a22222b1c56319f11d8e1da873d0d6a0ae432d87628d23092c348430b86161ff2438cc67041a31ca172c2e51949219e53c921f17e921263b88ce890771b2c5334837a24e0aea3fbcad90efa2c3a3e8cbdd0efa303a3c6c4290ba11e0627688988c2f185c5ad476798261d2e3ba8bdc8e2f300c60946f998261dc460746eba35a487a365c77515150d66592865316b10d361048238835b08249078359029206b41a6469187c23f5a1e5c3cb16b91a1e59c877516b5197e1cf839d152d190e5ab877d167118de63d877d19350aee2df85e505761df4689421b84362b7230bc77116ad18363b88b0e8bfb132c527450f8a1e313a2e0cbff053a2f522d3c77719d1164e26780b10f0115e66088777181d153e0bd87cf243d14f62ce829889eb1aa4065446f9436133c520446b956e287c0588a4488b7139c41d4457830a20da207c2d70c6d03be7cd8fb6809b013407743f9830227321edc3d90cbd010e110804287531c9c5c8439b90ce2f0a1c7c3391b2d0e1e041840e866f091419b43239166116a12cc3a704b1076e1b081da83c717fc0f141538736054a099c5af02650ba61d388d085cb1df467442a3878e0f24597428d878e0f2459641d5877207543a9426d83062c4a10dc4cf17c107e63be8c4e8367) (ReplayFast.packedGroup 6 0x1f54877825506e2101c69583230e2e028c45583870a621a9c45141df90262f5a0bcc161004904f61b086dc81af09043f740d384b61cba05dc17d0482036c0e783a68143028407180bb01ae0284060c5bf018e073205dc0a101c6449c06b831f01a60e1c04180a102f21ccc3bd83a5185a0f4c375838f017616e414081df01821b143b0867911961882060c0d307760e1c06b8219069614ac14a8cad0182165c09e88190e32068a0efc0d70f5105e606b831f01a60e1c10c85bf1982314416a807f0e920a32069d127014205e435280d7051a033433583310d8a191c10c804d03be1dec61680d3038218ea0efccc118a20d8411f8b950afd05e606b831f02f20e3c89380d70c8e0864050804d03ca090c333866b02d2077a0f2c3cf05ea05f406b865500fe1f54660862f1859077e2d58c2c82f3035c3754169947603641e988d4822f19ec1fb883e81af168405040bb82fa0dd2050c0a10b7e07d41cd88a5017600942a1887d0fee0e1c066866b0fa218dc069883703c902ee89381f50b7e0e6c05080bb061a16542eb40bb83ea16fc1cd80a1114a1fdc066866b10fa01343e883710f8e1ffc2998c4f197e034c12083c70c6e29d415540a1a24e16fc0fa839b01ae12e42ce81810312190c43e80a1004a0e1c2a180bb197e313c1ee83990de102ee321887d0b7e0e6c184877d0fa230b41c880bb05c9028606b81f50c8621f42df839b01420d4417284cb0a6632fc627812f01461d342eb40a1814207d40268643197e01fc15e8636814316fc0fa839b01ae4624321887d0efa0e4c3e88865185a31ec1c887d901b20f4c172880302d20bdc33580a081af07d43d440d3879a0bd41d1817b06e202ac12082d30f8e1f343f787ff0ff6155439b873905ee0aa413280cf01a6035c0e881fd02f2077c0a4811683eb070c1ef81f522822c6c15e83df03ea45041c3827703f2326a13bc393171107d6893829d04ee07d437a8a9283eb07d414e829f04ee0a6437a8b0e85330f741c982990a7a1c3a14ccac116022acc14c83910b322bc20fac543053a09dc37a86970b2a07d214ed127053e09dc2fd86970b2a16642088b3516ae0a745a344118afa062420884e10af6101c3e387d31476310429b8421186913862e083710b4e1f1c28b84e08b4f02ac11a88308823104436385a68bf7150c14f82770766229c16786970b2a166454785a7831210443de86490bf63112208c5a50e3a14ac2998c40853f09dc14f86f514350a7e13b86970b2a0a7c5418543150e0ba653f829d14c10a7e543852f14fd09de3f187e10e960e1c893827714761cb43ea90ef0fc60c242be82551a5614c4299829f05d210442d38cee8e971f842bcc57911161f8c51d80d907a61f64401889b05ed1cb60e3888e8e3b25ec8d683a303e612846958bee86970bd41e7834a8de30d843c546eb8b7e1d2236ec39917c51b2e41b80b089eb126427a46bd89ce108452944f587fe13d234ccb130eea2b62148c29118b90b861f4884305c21d421f5c3eb18b91a46656877d19ed0a365b18c7a844732b43bd8cf883f30e4c5d741b98d220a340dc81f904460ae4327852b17fe060c66f422398c6316445f8bc883f3088c3e387d30caa14ac64641b983f22d040dc8b248d2314ac57d467f87ba2a4c2e18ac4851b2cb461081a90f2e30fa111cd2b191a22ec5ff41f9873a0a3459a8b4703f22cc41b082228cdf21dc651465386f22be2108c35b06ba0de410885c48c8f2f743bd8c10871f16fc1c78805193918ee56c877b162118be39987fc89d319540a8817d073201fc1b082f509d11886656852b19650b261d182c8874f0e9c45e42bb85761fa202dc51900b50c0e1be83028a3b1b6c3c040b1861202c2274c3cd0a39097e2ae825e81671cfc05941e78072079a208ca7b024a1e6420884e90d79118e231800a8bfb03b418d45e58766006442d86590c5e22322f1c6531981175e295853319ed02ee23080ba890318cc437415ba15e427c2408f36826f056c09b437585ea0dd432a45bd82c605da2c9c209102107e60fc8b2c8af72ad431d455988d629f2267c11b03990f6e5e285610ab210dc15c86b50e761cac8e08dc102fe19942f1864707b61c02250c7dd11b10e5633f839488fb32d40a88c7c872b08340e641f58cde07d4581413585fa2c3409a832d830e1a4210dc21b19510ba666a877719ad0b4625882c684db11842504269877217c20f7c2d716d907560f78cd10c4906ce1d68abe823332743b68c9e820b18cc11e40b1870e06a4075805b169a02c46038391150502c6058805b0486338421b85990db9016e058826903520754041805b05a21e141c8871680b704642368105038e15ec136805b0ebe0ae45e286b50dca157485881b317fe14dc5f4887716d906ce1e985a508da16fc26787c70c42153208cc1c707be16d42b88765059e020c378826d0232290412083a70366193c2c9426d94360e4455941d5816206a4075826d03aa1f82136c1c704da185c15c8699144a193c5498557164909b60e383df0b6a15c43b28a25059e020c3788b2504822a4c174864f036509a613680b104d206a2191c8c719d90be64248cec80b709cc37c80d900b60b4c449426984d2020c0e382f90f8e1f4c51d8a7885f32bc42be886684d3020c2d281c704d20be43c2897b0e2e1f54877837110a50be61d685bd0bae))))) (q (q (q (ReplayFast.packedGroup 6 0x28602d8019103210dc62e408380d2012426584c5034a016c00c85bf07d617e40e683b7147e166c09d8647034616e48938461035208dc3358082809304340d2805b0b7e0864267804880d304340d2805b0b7e03042678069022a030402d80a10c76449c02d8019035202c4097852b0146192c11140a18232016c2fc8069022a00640504069818204340d2805b0b7e133c08a80c10232043402d85f900d2051490a82e10c41051602d80190b7e06a405883910c8e14ac65681450e45028605680a08183016c00c83eb021a06940604115821a016c10c804904d21ad4137811500490466086805b0032046421b821902be01a41db859b0276068c05180a1825e02820afc11900b6043421b8219003205a41db8a3f0b3604ec32381a30146057a0b4c11900b6043421b863b02d2191c1c3805b0a5614c465686ff194505a608c805b021a10dc10c80190156057e11a80a08233043402d801909320faa086c05b0b7e0e6c00c829110c21a4429586ca81070b4c0b440699612016e0418069021a016c0e186b510c22d1c29b8b3d10ee2c6a086c05b021a046202dc08300d2057c15c843700b61a240bf81b30d6a0f6c39884210c71016e041806902be0ae400c805b07b6196c05886b510c214ac3af873103b212ac5d1415f821a01a4041886102be1be42eb838682bf04340348273038e183400c83710f8e1f4c51d81a903660a5a086c08300d20eb41ef83030ae204341ef876308860f6a086c10d03f646dc16c88290be5043603480830d2e46dc16c85990cf2199458e4083821a020c0e187d6810701a408681b102be020c1c383b10381057e034810d03621c5c0af81b3037e22ac29b88a3023a01a408681b10e2e057c0d981bf038314ac455415f80d204343c28019016206a425081c710a5043608681c30b421f82086c5a1021a0f7c8a08286822b14ac53f410d8b4215e2034c0690032070c59840d796620336066868501d501a608683870a56035c0348703003221c2086c10d01ae00641d98abf16f904360e38049003206a451d87d521de00645628371179101a600c8771224e035c00c8069070e14ac299887080d3012400c81a914761f54877877101ae01a41b886f51589035e00c82fb01ae1fd45be40d780320bec050801905f601a402482b10bbd028689381a880d300645e4404994b2006600c80a100921d9c041879b067216fc15d83070a56035a024c0a100320124343810d03ca01a4050801900921a1c1d085bf05760ce42be81c10e6a1dd408a8c7b05ea0f442a78241185a05843cd86210a621acc337411583821dd403481e501420064024868704a6057c1f181151032227445b804d05350706034837121de20bc0f280a1003201243438cc305ae04f464f815f07c6045467684cb13fa103a08ac0a10b7e006415d833904a2084406b86e9017504360e08698817714ac3cd40658c220d72024c253014216fc00c82bb06720c2403480bb077e12e48c480490be21aa406b81e500ca1dd40868ca50a6e0e446518c2d012218cc247872f069a10842fa410d814216fc00c82bb067217c432c85c50c6219b40fa4065814216fc00c82bb03ca0ce405d83bf0be2035c8c484b90d520c24129804900d2169466182d7079204341a2817f19da019426580af0a6e0e442b38cd918a6033c0488633091e1534397834d0be904368c483bf0cb217143188115021a1bcc0fac88d00490796050801917661dd45c940d780320284656877519f502ee0d285bf00320732034c019014220ea00cc1c7003201a41d98abf017614ac5d3853708422e6205dc0bb00d208341d98abf174502ee03483b3157e028414b4019817601a405080190c1a08340e18afb01ae2b045498af1072214ac1c38ab281af01a405080190c1a070c05d83b306a2216c32c80d715822a4c51d87d910062acc06c83d507420b4c12085ed05e60bd41ee82a707b2096c2cf40d781422c4a00cc0bb00d2035c10681c3003207d40f281f90b6e2c920fccd2b0f8e1f4c51d85b7178107960508641187e337c12a87c70fa607920fac1f503f214ac29b8b3d08422d320fcc3710f8e1f4c51d85370a5630cc2108c4483eb0dc43e387d30142190461f81e592f62d1a00cc06901ae08341d983510032216c32c81e517fe14ac60387690c1e1cba0f2c0690766216c32780d7041a02ec2ab8c3f0a5614dc61985e51889035e05d80690766028428780d705f209543e387d3147604660e1861681af028442d83510c9e155c37c40bb838e01a41d980bb157e28d205dc0a100d209cc50d820d14fe02ec2db8a40817702ec050806904e6070c512820d14fe34ac3e383a302fa2a2c39a8a4f01ae298205dc253014201a413981c3144a0f6412682cf05d6046453c8a8b0176293a08cc0190bba045631880d280d3071c05088530f0a06c40e187d703ca109438b83710f8e1f4c08a8669019201a408c86550486066421488cd115614dc21088a280d3028403481f4823b10841214069814206c40e181e501d204dc24885a30a62228c313806905ce164a08ac0a10f0a0794212871706e21f1c3e987d7022a046432a82430842228c29b88ab00d204741bf8abe822b02840f2811503eb22ac29b88a3084214ac2d14115814206c418484910b4614c445186a704da045403482e70901079605087d70b4a15f43c2889f12f6) (ReplayFast.packedGroup 6 0x163c2b94033802205f4075899315120864533839f0392286c2c4876f15161c4c53082370faa43bc1508235150616a4131872b0e621b7c01980e30c7100ce0758011043207244c98a89143605f4533839f0b121dbc545871314c208dc3ea90ef054208d454185a904c6064409287db07921ccc47381a5149e0c9c43b8a4114e209040a9852d0f1203740194263915203ac4c98a890d361adc3a38a7f09ca220c23b824d84c229e211ac0eb13262a2410c8a670ede08d4545423f81d61dbc3b98a8913262a1a11bc21914ce195454180eb0ef22a1c11aca6d044317cc40e4219839603aa10ac1cb194908461f787550ef21dbc64f8c9b09462012106c2d5187e31446108755158107960f2820d038a2c92106c20d17ba0f240638ab3073a301c2d481e5148208645ea8713042a304c17882ed04220f84104876f002230442c782210f8e1f4c38281af0447033c0a4920f06ae0de42a5831a844307cc695822084330e740f286550faa43bc0f9826117e908565208bdd079207943898c13042a30444c9801116da08643ea90ef1a560954110cbff04a22fd210cc5a90e0a099c0d780cf07822f0210ac76f17b908460f2899318221dbc0d28c12841b072c0f241fb821e432c0c641ed8e4e07c20eac46b01562bd20e1c359168107065598f4115e100061c68001065106fe06285b321ae05bc57941b983aa093c0134181a37a18e2068c4ad0ae902c63938018807b098c01e4079887220ac88881fa802300440dc8b308023070462e81ed002231a403c8c7301a231d40588c67037e035e273858f0e7616b434083fb0aea191415f85e9063a185430e40b183da034463a858f00f231cc0088c690b5a29640c08ac5038231741ce83c90b06035c63b854318b20d942e484c50386305416a80d907e6224c4178bc921de0d4405841c3838201e406b912718ed035e639877318b9034603c8c7303821de462e407983da29640c08ac50382317403c87d521de28e4108407983da004463481c118ba01e45e480d118ee10a40d8820c81a3070462e8a59002231a41e481ed242a22cc5aa8c1480f329640e08c5d03022b140f6801118d209846318a390f8e1ffc1e4807918ee485440e8c150cd6070a03cca59038231740c08ac503da0044634826118c628e416b87cb10a21f3442587b5015a161c2d68cc90ede052463a858f009e16142ea8c67098a31842018a21021e121432780750aa61d3c0bb869b01ad004652c81c118ba0f240c08ac503da26642d4821918ee088413387050caa06bc60a80cf01a2035462c8149029a16bc1f0826118c628e405687cd21de1ed4417877318e6141c10a8bc905ae10b43b78c750b1e16142ea84c518c2043c03c801106d1085660a83e103da09143b78c75036216ec10a42218382317452c8181158a1f548778a3918c609840f642198b5229640e08c5d03022b140f685b104321f548778a3918c645e40c08ac50faa43bc51c8c6309b607b210cca5912f62242108c26118c508363b78c748033006427e41fd803213420fdc0190a7d07e600c854083eb00642a241f18032151a0f6c01918d5079600c8c0883b300645d541cd8032338a0e3c01914dd070e06c82f6838300640e58c6a837f1dcc63b41b980320714635418180320724635411982320cdc1a380ec823305ac08c82e303da3c2c145411982320f841dd824503020abc2dd816a83672c443bc8b0e82330cdc0d9827f05c6082404c8232822b0464086c1150219026604c812083670b8c0b58337048a006c3dc8f0b0bb1058639f87410195038e07186331469038e3e280e3036606940b081b90b422ca20dcc161037206cc0d284df0baa0dcc2c883df08422aec6148c2718621e3c53b4161837206cc26f83cd037e03642ea83730b220f7c2108ca5198232cc56c816114ed06fe2d08b38837306cc38985a118f506ce26e8633034a2ddc26f8b9f07de3f8c13a859117622a8c53b87c70fa610840e2802511b22c6a0d2c1a5035106c62c785e683530fa41b641a58db248320d1c221058905fe1bb881e82f308bc31c41698d66294a0b1c76f162505868d68704818b03143c6406f80320724037415f87d21a140769222828b051420990970e2a43020a2c69b0e0e104c38f909882770b3c13c804c820f041c65f413584d63d8a097c71b0e3e418208dc88914a104666888cbf0ede344a08ac7790ed6330a086cd150ee63302083c2d7181d01ae00c806b150903ae00c8a84810310c404040e78ede2d6a06bc12509fd033616a83c70f5a2362063c1c90183006408340bb803201ba058ca3918c502863f591b08107058c90d406987f21c3a02dc68507d2125a024c3b5065a04d417e91db161a07c200cc0190092016c034868701d60ce4041877510aa218467d81610175020e02d806900320ce462e8861195a012434380eb0a5605e2034c049003201a404180a1114a046c5984069821a028405884370572230c328805b0142043405886b500d209bc01288c301ce218421b9127037102c6024801901ad0286024805b0032033418f40838092016c2df839b114a190a034c04900b600640668b388093016c00c85bf034a012419c82bb00d2133c42a40698032012402d8c5d0b7e0aec19c811b0f550126893810d00d2012404180a1034a016c00c85bf018e12643dd83ff09ea14e41ca81b90049)) (q (ReplayFast.packedGroup 6 0x8862c7916f223e1aa41bd880e83533a9c28d8e9880df034c66c806f132600445728a390f8e43bc3e9882f04ce30cc5cc858f07de06a46418655027a009487b8429036108660e48ae4835707140e4826115ca0f1c0698b3d006628e406c87c70fa623640d588990485071e05d81c68257459c8b4405b848a016a093c12b024e0cca0bdc1eb02f5085669588ad0b01084600882111a221a8467b42118d3a1a7c67c41d584a607542ac41538e76054a107c6072365077e89281df01562b52105cad916261dbc58841db8b16188a0e6c2d50ee6314a0d2c4c901a502ce3a980b30d7d02f61dd80bc80f313e403c4197824211920cac045232d06465828419008a05da0c6c1c5018105f621881970bb505ee1da83010d5a0caa0a9c73d022904ee1bb8a48822f421c847847b1e55039e0738b5881d72d5c06ec77916b1034e0ca80d30022329406e8ce1022e03ac0d28c8881d7073401980dd19c2045c65280eb039a034c00881c915e22e7c1e2899319d616241ce86550b5205443ea8b1721de22a4092921f05422fd405181eb064e1b3c1054117994a33a43b98ced03b60734069801107ca122c09d40dd8066329408b8ce9041e33a40e680d3002207245788ca509ae054c66f85830ef233ac2c783b904ea03740e28671223e13143588b411872036416a8893046a2fd208bc1cd01a600445368117044233b208bc1cd01a6064400840d38612034c10a81cc81a700440e6803303922bc408b8ce1042207145a083c9043233a40698b9f02f6337c69587c70fa623643828c39019e05f419b818c82f707343898ced044630e416a817a844705f4183818c82f71cd41e4817b0ede099c67587d5060e1fe45fa80ab0615086608b8ce1039a07145a0803307320d9c3b980cd19da449c61c4211822e33841f78c8906c2034c67481db82a614bc66f4117839a03ac0ed811719d20d9c0e683ef03922bc41cc83c907e620bc8778d2b19be054c22f820f8ee633b20edc11719d2073401982d705aa2fd461c81db19da0fa4241813a83b71dcc674411781a60d8408b8c88831b2fd41ce81cd031202ac16b80c9038a2d045cf81cd0b1e1c4c67680d303521f548778d2b031a337c18c83150cee1acc791822d1e1d06a610483e11992088c43f417d839a1c4c0be8cec834b07343898ced0323264c0bec76f19d5045e0e681a5039a1c4c67681170022264c0ca8ceb0ede329208bc167039a16b43748af319be1e940e28b410e2633b469587c70fa621fc0e681c516822e7c1048c3901b7036401940d3839a036c008817d19d6163c0e28b41032a32941e48117009e072466f8af1006634ac0c890ef191220bc0b3842d01a5045e08b81a91911045e0e681c915e233840ca81c51682036c00881170f2e337a0d4c195194a036c0088399039a05f467581c51682338401980cd1872072457883c90b1e1c4c67681a919be34ac3e390ef0fa620bc664842d0292034e0698bf4835307343898ced079217c4183837917ea10b44168787173d05f60e681cb01b600440e68ca502fa1c4c0e48c8915e2045c0c88cde834b0724578417d82fa329206dc1cd03922bc40ca80db194906560e581cc82fb1dbc67640db839a0e740e28b41079205f41f9882d0fa607340e28b41132633ac3b78ced0e26211c06d8c88832307343aa8d2b041e33ac877869b105e42dc5fa8d73006505f60e6899319d600cc16a8c390ede06946764117994a2bc40ed8195039a06a4008817d168206440198ce105aa1b3461c8ced022e48320edc361002206a65cf8b5f0d6e21da0cac3c5073a0fcc416819519c205f40c88b40832b1f4c0e6865501d506460e680330b16139c16e8011009e33ac399876f19da48542758c390292076a0bec1c50399054e6528c8919d2054c008877919d607340e28b410ee60e4c67680d719c1054e6528ce910c204ee3bc8cea81d707145a040db8caa3382019c033144a0714075403381d6072c5338153151600cc3b98a868067064454480c71436054c545873514ce0f2401980eb01b629841b085151506013c53f820f0d3604ec85b8a4082770d8417a82c90b060d2412c813c81b7064454480c71436054c545803302fa239c09d8a7f0be20c1c128837906ee290453c846f01b61f1c51a8787149d04ee07581911512163c0638a1b02a62a2c0198d2b0f8e1f4c664887f0292033c0698a41146a04ec0ca8415149d06560638a1b02a62a2c39a8a67079200cc0758241032a0932069c5e70bba1b9c03280d28323054c545876f14cd054e533803301d61cf42d88153150606a45438713242a1b840e482cb14c2286c1c2836103220864544821114fe162c5798ae70401086607582cb06ee0e042c7851d046a447a0d4c1531506299c01980eb018e286c3bc8a890a86035c174415381d616c45338033018e286c0a98a870ef20d9c1c98a8914c2074c21a86010dda11440c8ca4114ce0f2411b80ea82a7031c50d80eb0b6200cc3898a610b861e5c3628a7f0eca06a41bb8a4f0be213a43998a88806706440198a8b047e0042019c033150e03ac0e58a67043203ac00881cb14ce0f240e48a1b02a600cc543858f077219c488f86b90d62198c53f8a610a5e0d945418235148208de0268475049908d625e87b084331de4544415382a6064610c8a6682a703ac00880dd151200cc3bc8a8681bb) (q (ReplayFast.packedGroup 6 0x9a483941f1a0d607b483641d98a0a102a0dec48d043d06de11882290589067613080d28327072c0604171865e08420afcae70f4d01ee1bd8377058a12d403d4155a10a09bc7684117822e4292098c3771ef904ae1a180a080af015c019411784de3b8a088c1b315b10286369860901422282082c187004d04060808ed704d23b92080c26f041a42a207ed18d089608e207dc1170432067207ac54301de0a3406040ef8dd2059c40b40bb9fea07b47f9408180de421203dc3770379016e2d687d3062621fa025c04b059e01ec02d803080f701ec04080ba81cb13e45d140e19d46083479b40c381fa03d403940b984de0834797407b80d60b3c02584b300f502062d785c90b1e213203ec06f090d01ee6fa82d080e73cb41348f3680d7072c05d4059849609140614057904632fa025c791172500c60f78b92805709ec0604005800a1c94809400581523adc0359019041a012c7ee805900ae00140548eb7202601ac80c823d00963f7401580311e0a4054039815f09e6127c80d85eb0256402c6fa87c1033202e45d786e304d901ce106885d01dd00160548eb7202601ac80c820d00963f7402c902122660cfc0fa885710be04c43d18157000a0202035d01301523adc0258fdd00b201ac8109133067e01ec0fa844b089e215c42f90150016437409887a300624714254815700fa402c7da8111020203ec0398f051ed2011c0c9407b81523adc111826f0016405459f84b31e0a3da4079803280d7012c7ee806b169202a475b80590896113c80a80310536020480f879f0e523e2c15381d880d702a475b823301c23ed4035807b052d01ae0548105089e02a475b804b1fba0164225901500620a6c040901f0f3e3e2c0f882a709e601aa070c0a90096234203dc0a91d6e0d546f6822304de002c80a8493091a148c25340578102458c077404b81523adc02b901504de012c3cf8f8b02e207c2025c0a91d6e015c80a826f00e2012c80c844f001601ec782860501f63da40db84c10a1241ec80e8fb5052613e40f8885910ae446c6d380e10b9a172c339407b84de11ec08086050f3a209c0fe4057809640640548eb706aa37b402b822300162e6c25980711e0a3da425784b115fe146429080e500f6105c3cf84f31f1607e202bc04b08964062025c057009621ea02bc0a91d6e09e4106404b909e015c025846d01523adc10684490409015e025846d01523adc1069015053200c42f78f5f220a09fa025c0a90c3e012c80a823f05323d7c43d916301523adc0aa805709663da214cc61f015208fc2ff829881df21ec13c404b81523adc106901304f202a475b820d0892002c43c887b1f16458c0af860509e6040420f804b1e0902a6054844d01dd05c627c829c81df40540548453203205d47da80b1202502a6054800b0962407406084db09663da4897901504d2406436b860f0a3218d431c87030452402c16382a5038e1fc47c587a503f213dc27c806f203e3ed460d872902e203ba054c3551bda09dc0f6901501524062102c20500150a9e346872903ea07c428c84f3219e09d435d429f89ba030214ec16f1f6901ae346806a853713dc25f911103e101ae03586be81a312bc06842998962407214bc26f118a4052024c3e100910a568878fe285231a342b4428d8b1e04520c2c187030a189a143c277215507f621881fc83eb10c40fa427f88623dd20f8c43103e109e6218862c840b10c41024055888e0152137c43b00a909a621c805480ef01dc02a426189920152120c53b00a908ee20280548447110402a421d8a6a0152107c52d00a90836222805483db10fc02a41d588d60752095c6030255057e22281ec802b00540af41c98b2a09020e3c05f041d00061bf8000837f264c03541ad87c206b20d2c1610f5d037e01280df048505f606081c902fa4854221804d07fe0304130844302fa485402681c7037e0b3c165838306ee08ec0d241c785960e1442385b50dc20874137855b0ad6139c2b641bf81821b84071872e834b071c22180c102fa0b2c1c29215103a1c4c42385b50dc206942e381bf096e08d20d2d1a7044605bc0088033041a06941338cad025a09fa0bec0c105960e1440e88470b6a1b8439e88b304c212dc13781db0bc208d42e3842100aa05bc0b9841702fa09e4467417d82fa09a413c827f9fa210ec758426984d209e60d2803284d3002c1348b2284ef10cc02a4273804a4804121426d818245bc0e5884c84d71b6c4004269862a0042133c83d15b109962ae856504c7172406042598b1a0302128c575049b16bc06041d583aa2fea120c6af0a1908fe2ed845d00a9086623f8a18838f108402a41ab89623b9a0cec1171e4a11e4793406f88060152024c8db0091015602a8ca30396071a02ac0c104c2030410c80330356320c069805500de33543bc8cd680ab0154060819d03a633620cec05519b201bc66a823f01820fbc1f2848b002206746198be906ce0b6a0d5c39d078a01bc66a836503560b541f9882f21de28e406941ab847e30ca037c237018e2b9411f80c100de1c4c64183ef033a30cc53880d3147243bc417813d18c2264c0d5423fa24e01be66c805580de0fbc02a406f818201bc11bc261018101be037823682072c642148102846f1dcc66a42358ada1caa0e2c0ad01a501be3ac81c5167a01bc019422d8ab61332111c5ad0939) (ReplayFast.packedGroup 6 0xa1c069809108da195c045805b018e09840108231045e002c0e78039047601bc03582530516029c3dc81210132026c3ef87e5012a051c7c580731f263f2c0b980071ff901ce28c872503f101ae04880c700b6022c236865704c20084118822f007201bc005802f0a32032423180fb014e2f4403587e517b23e2c1b281f8807311b484280391e5a0a2c8924039a142002c835825d039e1ee40908099013602547cc81471fa200e40f081730fbe001c800402181220984236865700421304039809f04d23e6405780c3044a07c204fc09108da195c1308073018e016c04587b90242027c057822516a2421404d800b028e004418a8fd0815f024413085192096180c842817502e63f443849000813f02441344073818e016c048846d0cae098401084c10116056c060909f1f421ee409080c9047601bc04a818d168e01cc826822516a207c404d800b03d2051c0e787df1fa605cc003900480e7036406a8091213e094c01780c70a320744039800b014e1f7c86e877f03fe080c0a58609200a149c85a407383a2427c04581eb211a051c7e98173200a40fc19d812715990086048846d0cae00bc043808b00b6031c11e8021012209840178087011611b402d80c7004e059409084ef00e6056c1349125015a02bc85190a1031a027c7cc8175018606ec0f8822b01dd027e236812101e23d5c17180ef02fe068a010c26108da008423484c3013e03b404c807302b609a489280ad015e428c85080ef0456176483583af04cd03be005828f075e2b6407d81e307b900b62c1802d09fd020611e828704f205bc0a1813915e501f60ba823e80b708f415c8033047a0a9403e808100b6031c33480ef0842105c0ce823f02ea034c83f8137161e02b4039828302e103be8de84c6810308e435e407d80b608f411b8201054a460202dc18d032608f4152817d026a05f411e82a500fa345403e823d054a064c660823d054a00cc040826304b2034c51c87c71e16016a040c07d047a0a940638b1080fb020403e80ef0402193c019876f032608dc65680d3042a1f2453b8011185a1f1c53685bb00b503be063807d0ede064c56c407d80fa00cc0be823d054a031c131825901de034c5898f0b084204cc102888481df064c0be8cc2810305f411e82a5031a064c09a407d810201f43b7803300fa0b5c0be8c1305aa314c1228081018e2c4c5d982cf0c9e08f4100826319f6096410a81c5002222bc53690ed0d3616ec55e813280fb0204019817d047a0a940c681930c9e031c09a8ad90402098c12c80ef038a012c45782a10d361f1c3e6887710960814785805b195e01f46544081847a0a94040819319810206019823d054a0fc4100826319f20964069842104c2105c04042af86c60d84662428789ce0aba09bc13703da0a1a0aac15504ee088c76742b984b2098a04dc0c90136434a060d0a904ee42ba059c0b301810ac689080c0852b0a5406042afa2b2030202dc05b01810aae3e280c08207040c06042a9a15a030206fc0df018108b611680c083b7076c060422184420302153d1a70181013e02780c081af035c06040e381c60302152c585018106c60d880c0853b1a04060429b8cc6030214cc67101810a5e24a80c0851b45bc06042018402030213fc43d018109ee52680c0826704cc0604279883a030213ac275018109b658c80c084bf42dc06041d383a60302125d10f018108f62d680c08473162c06042338b62030210fc4db018108662e380c083fb164406041cb8b1e03020b3c20d04d23b120aec4b1116904d60738b3881ff175406040f59556030203cc8970026106a023c421008d019603a8aeb01f203fa024c2e317f10106845909700f23f3a017c1670182072c020842901ea05740238065005e012408a81cb0b8e136c06385b3082e014c059c3bd215a447c3d8868d1001014e0a980c905da10ac25680530a4618f42bd8f1f04d23c6a024c167018203d402381cb02a6171c2148219009202cc178920f04120e2c0ee81fc816703d406380c109b6012406485c7008208641f080470396054c21584ad15d2014c291837b0fce11cc8564049843203040e580f5008e054c2e38167085216cc02483bd08b6447c29486ef0f6100be0b380c101ea011c03281cb02a6171c26d815d00820b3c09a80b3005e0452059c2cf018e032401880e909b100be1f0802f1d7209141de80b2826b0b3c06080f50b8e136c0b38429039616cc026802f04320ef4856911f0f621a3409a4219818203d402381cb02ba04520c8c8af043d011e06080f50b8e136c0b3815d098a10a402081cb018e06342d987a50dd2134c1358815032210ac25884ad096614a4395856f0d36032c31c920f0452089c0bb8047004e051c05f824f037e193c8f980a30431046e08d82d518a1087e1338032843300cc0ea80d302c63144588879516b1058e457816315b1075609f82d518a61dbc628413f95b222bc6604047827e011c2b681b1009a08641378ecd1d96075474e4219a0e23c6c83781d58eb60752102c19d006502a6054907d1f8e0ea48334137a16609a485240f58182072c2d980f50b91010606082011a72059c06084e7085612442c58137039612b40a98523030e009c0eb804102ed00c60188032822f081408b4065a1fe019431a4205844609dc76d41fd84be148a0faca3100de28ca0f8c1f104ee)))) (q (q (ReplayFast.packedGroup 6 0x8dc0138005010e01cc2628423049a001c0c9886b00b202a404487bb054a2132044c073098a174c13a827f0d85005611b802700e613140c2817302ea37d43e08353069e00540748627045a048a02cc087025e17da00ac0c702421ee40648059002a047c0314027884602240b980c7011637d43e0865307c20d6c0b68389060a009c10980e901920a243d88f0a811705cc1ae8311171101ce0438175011601cc14f806a81171134035c007010e457c253817306ba01aa043c0070dad00668308721003101ce835907320be02c47e140718326001c012818d00ea01c426280728033417483080191f7d01ce019819317262e2458d807f0b52004413881bf16ee449c03140718326001c012818d02ea2e4c5c48b1b00fe054400880bb1fde3ebc7fa81bf011a02c403182951fe101ae397863d0622326a00ec409003a479a033c1930415018e0c9884c806f1bec1f09095033600dc2fe4051a1fe01443d0406185aa314a02fc3c9079501760c98024807701c444b403984c201bc1b540378df6184c37b869506ad00be12f91c10519004e176804d00710036006820d04de397a006cd3d04d234d2004c1bd1189000e0018401020200cc01d860f095a12c431a82210326183c01d805f031a031c0098009095a12c403084b31d5e350c0af8eb500ba06ac0018401001a04d406c802f094e225c1398ec1003605340a881d10c0e3a94103803705821fca017c013001200ec25684b10c1e18d402f8d43049a15d421584e70a4620cc276802f019618e40cc86a30c9a0b7c17681b90469018612687a11b02173a02fc2190077000c00982771dc1004e1378002801b096410f9176800708dc0018013001a39fa009c00300120184256801300c6002400f886d096612c4253841700f2019c01d401380c212cc258824d0026000c8548f9d0c1e18d402f803301e63cc406380c9003620e444b826b0195017e004805e80c3004c030822321410186009800300120994030806383b6105a030c079044642ba01dd0391f4e42ec82b90bd1fb2071c86f803a8027000c0048ed71dca350c11b8417083608e40098897047a018431140038012083476b8d4303da3b840018ee9043e007e20b824d095a2b2a001c1ed1dc2350c0048063000612bc2818eb5043e21b475d84ad082e42e400f8eb280c707b4770868b043e1c6c0f68ee11a8600244368ebb00c613cc0f38eb300cf093425690b880c721b475d871b160a3acc27d81e680c312b4131405f8432057a029c053209609bc75f405384ee088c75e40518c1618d2022c1cb223d00f612682628073059c836826f1d91002e8de8669030205e41188682800f002c0038029808a019c8ff400b800e05cc0ba8067084200bc4fc80931bea00a401f800b007a3c947e48ffb2046411408981cf00c201447c880970f061fb40e39089096200e4842405180ce001c2108093007e002c01e80f509660814842403d8016019c0038421012600fc014802f1bea27e40ba8173018e063428c8051007a40347f08f0903a20184089833b02ae1efc3e187830fe6025c7b5806309820a4c8168607040d00f60c9818d018e05d40b98007050e108401789f91bea019c049803f00160144014831500a6289c01e8241154a2dfc51b8b8b02520cbc312805f06760cf477f9003015602b430c868d16de19745d0405f839e3fac789814f014a02ac3bf87df03c1014e6fa8067012600fc028817d062a21340df801080a33ec47dc8ef906762a6c51580ad01ea2e0a005c067000e1084049803f005e37d44fc817302ea031c134805100a6002c10c84ad00be370c6e28fb31f7a148c19d87250c51017e0ba8287000e039201ecb8f170a0d945d2400b84d209dc017828700b61294005803d1fa5014e2108007238d00f613b84f9062a014c78a803d209d014e0fa8b9d170a2a7c056833b1e0101462108007238e10841348277000e00bc6fa8175050e05cc84690491c9e39447e68fff043212b427c85230e5e42643868343191d00e607b8032800f000410f800104b208f41314001800e000401c872f0dca0584039403982e608f4000826b02fa1c0c00382190122022c0ba841b005e021c063818d03261464118822f045218c40b080cb08ce023c4198575004e093c25984b100e60574404864d0e560fb405180c9050a193c34d82530f620c3c1848039062200140209065207a3fbc8348f8300be1d6c095404186d2206c8ab80a703c23f0201cc191023604fa000c0910936024400380010432022c20d808702e6031c0c9823d00a610a401380b30071000600081750122022c20d8287005e031c0c985190d8601ac32780510422010464d8cf718e60abc1b0821515b501ce10c80870116014c25681050a4501ae00382190116021c0c9823d0962014c0138187017e12b4214815307fa15d2029c21902e605d411e84ad08ad01460ba80910116106c14380010d86001c10c802f010e064c11e814500a201ac01384ad1065000600381750122022c04380c703260bfc000805280d7061c25884690a461e8408a405388360ac424d8027007207ac1da8329070212c450a81148003021c04582ff004e061c0ba8001000e0864048841b050e031c0c9823d093611a42ba84ed007207ac19786bb08521ec201cc219019203a4026805280431c9466e4007806605d4048808b0836) (q (ReplayFast.packedGroup 6 0x1cbc11b819306ee00cc02d864f0016060413e822900c3031c0518099000a0b1c091405b8e5e183c31c8179046204c2019c60b0065012e397823707fe0a0431587a1006705e41bb83831e1621a414440038006001c8af4003846e000c46282568007031c11b81930c3206c4069806100ce02c4036851f0006012c11c8085043200ca025c23701a6064c01e84ad010202140378d691ad60942001c06d0a3e018430c81b10a06031c11b8003007a12b40cb818702c20942001c193046e140c089851f026a034c102855d0abe08e402580850e5201bc0bb821922e2149408b805b1f3216ec00180db0e8a30c2036c193018e18640d8806100ce08dc05880d30a060094253842f003605dc09280eb0f9a1ed4425850300c608dc30c81b101a608141298193041e021411c8015096212b4036826f01aa031474f81a71d3501b66b4848701de193c41c40639d3209bc77f40618c3206c436281930e7a05f400e80250472005425884ad06e6085c12883c309c62ce42d4806109e206ba030c19302fa00943dd847d02a2201200fc18d018e01841ff8281003e018c3d0806d0e5e18e42f9807d82f605f43d3842f06be01c6385817680db038c397406380c20ffc00f801d850205f439e801d002e10bc036837303420e1436a846704320942025c23f001a086406840178f7605f411b829f01c6012c22e873100c6005c0bb404b81c6449c3dd819302e6024402582ef00e1018e05b807c803b156c07f801c803f05f439e8237047209fc00a8063003e1cbc398915f095a140c0bb800d0149007e11b827f0326018c5af817d004a449c3dd80bb0e5606846c0864f0a26049413f872b0d8a08dc5af820501a603cc00f80fb152602b407881090f9a212c137848681e7032c3ea90ef01e219fa065c0e90caa308205dc6ab027217cc3d040638f7605f405d88c508b2018a05dc7bb02fa1cc4285912f00c7288c20d4061846e018c183827f01ce034c03382050792161c05680f10f8e1f343e987b51096018420084850aa206bc0a48195083501861e48307032602ec04080250caa046c13f83070102032c11b820501a6005407983410e56046412d806101aa12c441c826f110103ce86784a706b9032e13f801504721cbc39886e7095a129c217915f02c20e2c2de80a5814a0942040c27f046e001c0578081001a02a205dc14902de18fc143802480c7018c0d8860f0c321cba031c063046e08140c980e701a6019c04283c90b0e02b4078806f0f8e1f343e987b51096121c242864f0aa2154c07981af029202ec0cc820f004a10a408980ca8177018406a807502ee0494016874518a1018e11b8193053e022c07380d300ce03c43e387d3025e04ec09b829f01160ed41e480ff0ac208dc0c987050caa033c08d813305fa108c8c58f0b034a02ec673824b00c6024488a413b81fe15842af829f0116064c75c842102361954012412f846e0a7c04580d301e21f1c3e980e70792064c0978421004a1c1432a80cf02360cdc426412f853e022c0738193025e04de2108024825f0a7c045823701a603c43e387d30792064c38280cf0266462c42686c110ed046e0c78c9c80c301843b7811a8257034c2f18bdc81b303640f24013839609d407f801281af0acc15a80d6825300f412c8015032a107a01cc5270e5d005e00b841e806700e401940b3849a02ca093c8630065048e0ea803280cb019401940b1816200ca090c1ef0065047e288803282270934135407780ee00ca087d1250065042e0e68032821307ec01940cd819a00ca083c107006504163e48032820320d401940b5816a00ca07ec567006503ee412803281f309340cf40f78e8600ca07ac255006503ce4bd803281e328e401940ef849a173a076ca77006503ae33e803281d3236401940e583e600ca06cc2d7006502b6056803281af093426140d5821e00ca062c1090065030e0858032818303e401940bf85aa00ca05ec033185e02f406c83d30a9102f601980570e2230ba030c061006502ee0bf813b03d60bba058c1c500cd02be11c8a5e8157113407e401f873a007a047c44b011d02a611c80c4803b147c00e400f87ae003a03cc44b00f1029e0e584d4814b1a3c0ec409f83fa02f204dc1cb02d101460ef8032803f0e6432f81bf1519004e12681cb0e760a7406b817d224e12f40288007052e004c57380b28013064c89382ed009a031c06480051d3a3584119873d053e02541068f1b1e3e002400f841704da023a04bc4c515a6308c02b8b370f2a298a04ac0c9009a0bb4002809384de3a72025c04b006502260448032811f08dc03c408d84722032045c1cb0079022660982d71985021e0d98ada80e7064c6614059846e034a021c60f02bd01060c981148053054463d402796ae2ce43b98b5a803303ac59c4015849a0a9a002c06b012201cc0148005011a00fc07a8204800b232404381750032108c0c28193000e00940ba8005002a144c0438ba30a5e1cc45d74015800e05cc0c981f706420c9402187b701161a340d283830d9206fc00a8675109900560b9808700e1001611b80870846001c0b98027002a001434680710df900160028175065e0c5c0084015802a08dc0138005049a05cc03984c5018e021c0ba833503ba01640908099019211a4261825307ea0a4418b80a9025e010202cc17502e600540ee91db066a) (ReplayFast.packedGroup 6 0x2c3e387d301d2313a005c0ad000a000467b8a2f01da3312003c4210002126c00380c70016086411b800b0962003c0068011019200540008017095a148c3d08040802f064c0a9401588520052008c23701a6003c00280010022005c0378cf6802f02e47504011815a004200ac1cb0e762b9c059401180022c3a007c237000a105a005c237040a0014000803d03fa034c003823f23ba03840568b0e800b064c0028201096209fc00282010002139c24d823702a6002c28c8239095a10ac0ed8069030e0df410b81d7000e0454081804501f2193c2bd8035041a35ba005c4ad03b6061c21382b7050d001611b8193000200940029127022a218400582cf020e0ef415486af0b760f9c0138cbf1a2600443668baf02d6326a005c0010016031c587400b8002001413f8025224e32fc069818d00be009c10280f100161f1c03a87d30caa18fc64d814902ee05045d78209006e483a005c0ad01e2432c06a4005804a09fc102800100ae031c0c6800501a6021c00c8cbf024e036c6274005800209fc102818d000a031c11c803d00ae2184280864f0016003c5978b4316662a540c180f1164e43bc0e9882f027a025a007c00100160a8c00280c700ae16a40078c3b18ca036c03f80fd1916074c2bd400f8002002c00280c700ae003c2bd80ad03a62b1c03f8ad2801f16a4000800b054600140638057001203f40e980db012e01fc60b400b818e015c59d80d3020202f2002c0c700ae009c65f8b0f189e000e06d812701a500060018001000a09fc11b81930016013c0578429016a19a42e8819905d900160c680c7002a08dc0c98025000a034c0288009001e0b3c0268031002e19a403381350332161c04e85a90f8e1f4c00d825b0359006e01281350caa006c6648c7e802f09fc00a82370be21acc605809b06f601ec01786930c3617d2007c237002a031c0c9800500a2002406980c9031a09fc102800f019e12c425380170dae023c01d860f003e018c31c831b08aa006c60581c90e01006e00d8134802f08dc00a80c703260144004818d0e621cbc33b86190cd204d42e880db033230b2007c05101861ecc8778a4301ee086a002c23701a603640c98025046e031c064827f021e0014014806b1d3a083403c8f1e800b08dc00a80c7021e00240c982ed05e2001433486770be24704113837706f612cc1664005831a031c25d819900ce039c07883c90f8e1f4c31f86550292046c12d920e8003000c11b8193001e031c0648001053e03fc045855d0aee063433480d30842043c06c8005002e007417682f101ae02aa00ec193004a043c045866901923c747908d5f1ac607942b184710386070458384e50b52459200bc193222a0bc4011400581220bc40024001800608dc06380c9001e081420b8059021e00b400b800101aa00cc03780071d41000606380c907e204840008e9e802f000c0078237040a031c02c810f002e00b420b80c9003a12cc01c806507e200a201cc00303260bc425684b100ee01d428c826f1e663c946b48d6b0172086402182270a46018c7898f35067e1d6c050402d846e08140638059021e105c064800f002e00740c9802501b2083c04281cb0e7606fc01980d500ea09bc6b4802d017100ce3d990ef01e22bea016c04300e22bfa014c06b01263c6a00fc0c701920bb404a8f1a802f08dc06380c9032605f4893800901b20bb478e400f832608dc01480ff03fa014414f808b0cd215dc00f8025031a005c0338135013a1f1c3e988b101d230b40cc8073199221fc0a4801b019e0f8409985070cd6201c5b9800e802f00a40c680168053064c00f8025041e32b200fc19302fa10846568237082e031c00f80c900a2072c39d808b000e12b4023823701a6031c0c9806f1ad23c94573852304a205dc77f872b1e6a138c092833f0d3600b4564401f818e014406480d30cd20214037812b1e6100760c9808b1e5a01bc042400b846e02a40574003831a064c001829f0116002c07186331099006e01480248017006c14f808b032609fc11f872f0122002a00dc193053e022c13f823708961cbc09480390e62062c055800b803a2132001c01f046e064c001872f0e56002c20b912f118a106c18386b7013e034c05d813500ce05dc661814919921f5487780f501da317a005c01f018e000c39780330c621cac00587a10cf217cc2e8807c8017007c06380030e5e00cc31881b1001608dc0c98135016200fc012842f0076006c041802900c500fe00f872f0c6206c401f8077032608dc063806701a60814040808500de012c26084b104f605547cc90a702de03047e8906b025a089c7ae8052809708dc39786310362034c0c9808500de1cac6618205009612cc156404b81a61a6c03380b1198633040b18105185a193c171913f058e0564098403f832608dc06380b100ce034c397861f040a00fc040808500de3b4c02a8edd0962211476c90ef0eb603b4663403f804a10bc01d801b035100ce00191c70e5d002e001872f0016183c0d8400b80061cbc8f680030096064c42680030096064c09a8033001608dc069872f045e08a4145803f018e019c00d87b90132091c1618c2d19860414660400b8006012c0c9872b0d361cbc11b864f0cc23c2c0c08249046206dc00583bb0162048c035400b846e060411482311e16193c0c98061001500ce025872b0d36))) (q (ReplayFast.packedGroup 4 0xf24392912701a6013423a812701b62f02006c20503120324028800d224e0bb40048f1c801b449c026400b80160014000818900a2032424d8020801700041e4800b001a1c940698475182500363b98000801700043b98088800f000c1558189000e08dc06440078842001412181930756001c01580d301ca1f1c3e980e9022a002c0078c2c800f08dc33440038326003411b8007000600440698cc1185a03b43e387d301d20472008c237000e002a006c005000208dc0038003040a064c0a9821d0482090c00580d3198232b4616820101b6047c16780b50119002e00291270229001e0c982ab00060004053865b077a0874120805d195a10a418e40038006001c1de829903a6002c1f780cb0026037a001c007224e0044102800d017e000a008c0070016003e8938421048603a4006c0010ef23142005c7d521de03c4069400780020fbc0868001073a0f241de80070016034c3b980a7055209fc2c380ad01e2193c32d86af040a1f1c3e690ef063a1f4c425882f09120fcc2a8810b17661b442dd80cf0091002e3928000800f00040e580d30ee6029c01e80ff015a03c467d864f098a1f34037840c800b1c0c000c00700ba001414f820f00010016045800a800300140008cf68017001c00082430326031c0438115046e449c069818d0032) (q (ReplayFast.packedGroup 2 0x2cd40018001000a037400381d30011002e0008003073a00141e2836507e6449c07d40058006064c0028026800f064c001800501160062001c001018e1c94001819300162b643b98b130026449c02e8ac101b603341b78397036a001a005c0050221001e14d83dc8007000c003823703260814005800d0002) (ReplayFast.packedGroup 1 0x63400181931672000c00080c715250006000821f000d000600180d3015a03c4877882f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38682 : (runProg 6 (evenMask 217) (s38682,get4 s38682 0) p38682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h92 h99 h103 h108 h114 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,Z7354,(R u1 Z3 1)⟩,⟨(R Z958 u20 20),Z4706,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6390,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3813,Z7680,(R (R Z165 u12 12) u20 20)⟩,⟨Z1139,(R Z4886 u72 72),Z1139,Z1139⟩,⟨Z1943,Z5666,Z1943,Z1943⟩,⟨Z2831,Z6658,Z2831,Z2831⟩⟩,⟨⟨Z366,Z4138,Z366,Z366⟩,⟨(R u93 Z1287 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,(R (R Z5857 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3051,Z6924,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4394,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5353 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z6104,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,Z7105,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,Z7510,(R u65 Z28 65)⟩,⟨Z1018,(R Z4774 u72 72),Z1018,Z1018⟩,⟨(R u103 (R u99 Z1796 99) 103),(R (R Z5528 u56 56) u120 120),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2642,Z6438,Z2642,Z2642⟩⟩,⟨⟨Z244,Z3857,Z7743,Z244⟩,⟨Z1165,(R Z5083 u20 20),Z1165,Z1165⟩,⟨Z1971,Z5706,Z1971,Z1971⟩,⟨Z2965,Z6721,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z447 65),Z4198,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1342,Z5213,Z1342,Z1342⟩,⟨(R u99 Z2230 99),Z5962,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u64 (R u44 Z3069 44) 64),Z6977,(R u64 (R u44 Z3069 44) 64),(R u64 (R u44 Z3069 44) 64)⟩⟩,⟨⟨Z715,Z4466,Z715,Z715⟩,⟨(R u29 Z1505 29),(R Z5387 u20 20),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7573,(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4809 u56 56) u72 72) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),Z5569,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2682 49),Z6482,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z293,(R (R Z3985 u20 20) u72 72),Z7840,Z293⟩,⟨Z1193,(R (R Z5111 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5748 u56 56) u120 120),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨(R Z2997 u114 114),Z6813,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4258 u20 20),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1374,(R (R Z5281 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6010,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7029,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4538 u56 56) u120 120),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1552,(R (R Z5427 u56 56) u120 120),Z1552,Z1552⟩,⟨(R u64 (R u44 Z2441 44) 64),Z6204,(R u64 (R u44 Z2441 44) 64),(R u64 (R u44 Z2441 44) 64)⟩,⟨Z3427,Z7228,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7637 u92 92),(R u1 Z102 1)⟩,⟨Z1112,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1112,Z1112⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5613 u56 56) u120 120),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2781 u114 114) u120 120),Z6548,(R (R Z2781 u114 114) u120 120),(R (R Z2781 u114 114) u120 120)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4027 u72 72),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5150,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5803 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z3031,Z6858,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z545 76),Z4326,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1414,(R Z5314 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6054,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3258 u128 128),Z7060,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z904 u20 20),Z4651,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1590 93),Z5463,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2514 113),Z6262,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z7310,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3546,Z7390,(R u1 Z8 1)⟩,⟨Z967,(R (R Z4715 u56 56) u120 120),Z967,Z967⟩,⟨Z1734,(R (R Z5499 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2590 49),(R Z6406 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3821,(R Z7693 u92 92),(R u76 Z176 76)⟩,⟨Z1143,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1143,Z1143⟩,⟨Z1948,(R (R Z5676 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2893,Z6678,Z2893,Z2893⟩⟩,⟨⟨(R Z375 u16 16),Z4155,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨Z2180,(R (R Z5864 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3056,Z6949,Z3056,Z3056⟩⟩,⟨⟨Z671,Z4410,Z671,Z671⟩,⟨(R u93 Z1493 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),Z6118,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3323,Z7112,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R Z7520 u92 92),Z35⟩,⟨Z1025,(R (R Z4785 u20 20) u72 72),Z1025,Z1025⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5536,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R Z2652 u20 20),(R Z6449 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z257,Z3874,Z7754,Z257⟩,⟨Z1170,Z5091,Z1170,Z1170⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨Z2973,Z6736,Z2973,Z2973⟩⟩,⟨⟨Z466,Z4214,Z466,Z466⟩,⟨(R Z1354 u92 92),Z5224,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2238 u108 108),Z5974,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3080,(R Z6986 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z742,Z4490,Z742,Z742⟩,⟨(R u29 Z1509 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6164,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z7161,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7582 u92 92),(R u65 Z67 65)⟩,⟨(R u93 Z1077 93),(R Z4816 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1845 99),Z5578,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2719 113),(R Z6496 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z297 u72 72),(R Z3991 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1198,Z5127,Z1198,Z1198⟩,⟨Z2043,Z5754,Z2043,Z2043⟩,⟨Z3009,Z6823,Z3009,Z3009⟩⟩,⟨⟨Z512,(R Z4274 u20 20),Z512,Z512⟩,⟨Z1383,Z5295,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3201,Z7041,Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4551,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6218,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3452,(R Z7238 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7641 u92 92),(R u65 Z125 65)⟩,⟨Z1119,(R Z4859 u72 72),Z1119,Z1119⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5639 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2786 u114 114) u120 120),Z6558,(R (R Z2786 u114 114) u120 120),(R (R Z2786 u114 114) u120 120)⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4034 u56 56) u72 72) u120 120),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1238,Z5155,Z1238,Z1238⟩,⟨(R u109 Z2115 109),(R (R Z5811 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3035,Z6875,Z3035,Z3035⟩⟩,⟨⟨Z550,(R (R Z4354 u56 56) u120 120),Z550,Z550⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5320 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2321 109),Z6062,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,Z7083,Z3263,Z3263⟩⟩,⟨⟨Z908,Z4663,Z908,Z908⟩,⟨(R u93 Z1594 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6288,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3496,Z7320,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7496,(R u1 Z18 1)⟩,⟨Z971,Z4730,Z971,Z971⟩,⟨Z1749,(R (R Z5504 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u113 Z2605 113),Z6418,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3830,(R Z7708 u92 92),(R u76 Z187 76)⟩,⟨Z1147,Z5068,Z1147,Z1147⟩,⟨Z1957,(R (R Z5694 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u113 Z2928 113),Z6684,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,(R (R Z4174 u56 56) u120 120),Z406,Z406⟩,⟨Z1316,(R (R Z5188 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2185 u108 108),(R (R Z5869 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u44 Z3060 44),Z6959,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z694 u16 16),Z4419,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5368 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),(R Z6126 u92 92),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,(R Z7118 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,Z7541,(R u1 Z39 1)⟩,⟨Z1034,(R (R Z4790 u20 20) u72 72),Z1034,Z1034⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2663,Z6454,Z2663,Z2663⟩⟩,⟨⟨Z267,Z3880,Z7804,Z267⟩,⟨Z1179,Z5097,Z1179,Z1179⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5738,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2979,Z6756,Z2979,Z2979⟩⟩,⟨⟨(R Z481 u12 12),Z4234,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1358,(R (R Z5243 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2247 44),(R Z5986 u92 92),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z6996,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4502,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),Z6186,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3392,Z7178,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7608,(R u65 Z71 65)⟩,⟨Z1091,(R Z4824 u72 72),Z1091,Z1091⟩,⟨(R u99 Z1851 99),(R (R Z5582 u56 56) u120 120),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2753,(R Z6512 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z302,(R Z4003 u72 72),Z302,Z302⟩,⟨Z1203,(R (R Z5134 u56 56) u120 120),Z1203,Z1203⟩,⟨(R Z2052 u39 39),Z5776,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3021,(R Z6831 u92 92),Z3021,Z3021⟩⟩,⟨⟨Z531,(R (R (R Z4298 u20 20) u56 56) u120 120),Z531,Z531⟩,⟨Z1403,(R (R Z5303 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u45 Z2303 45),Z6030,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3206 u128 128),Z7049,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4594,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5447,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2493 49),Z6238,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3458,Z7249,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3773,Z7650,(R u99 (R u65 Z129 65) 99)⟩,⟨Z1125,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1125,Z1125⟩,⟨Z1927,Z5646,Z1927,Z1927⟩,⟨(R Z2809 u56 56),Z6608,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4043 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5161 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2133 u97 97),(R (R Z5839 u56 56) u120 120),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3042,Z6893,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z593 76),Z4366,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1470 29),(R Z5329 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2325 109),Z6080,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3270 64),Z7095,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z926,(R (R Z4679 u56 56) u120 120),Z926,Z926⟩,⟨(R u64 Z1624 64),Z5475,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2526 49),(R Z6358 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3503,Z7333,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,Z7506,(R u65 Z22 65)⟩,⟨Z985,(R Z4758 u72 72),Z985,Z985⟩,⟨(R Z1760 u97 97),Z5522,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6430,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R Z7721 u92 92),(R u65 Z221 65)⟩,⟨Z1155,(R Z5073 u20 20),Z1155,Z1155⟩,⟨Z1966,Z5701,Z1966,Z1966⟩,⟨Z2942,Z6715,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),Z4186,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5197 u20 20),Z1323,Z1323⟩,⟨Z2189,Z5935,Z2189,Z2189⟩,⟨(R u64 Z3065 64),(R Z6971 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4453 u56 56) u120 120),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2363 109),Z6138,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7552,(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),(R Z4799 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u44 Z1832 44),(R (R Z5555 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2677 u114 114) u120 120),Z6470,(R (R Z2677 u114 114) u120 120),(R (R Z2677 u114 114) u120 120)⟩⟩,⟨⟨Z282,Z3885,Z7813,Z282⟩,⟨Z1184,Z5103,Z1184,Z1184⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5744,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2991,Z6798,Z2991,Z2991⟩⟩,⟨⟨Z491,Z4247,Z491,Z491⟩,⟨Z1367,(R (R Z5264 u56 56) u120 120),Z1367,Z1367⟩,⟨(R u44 Z2254 44),Z5998,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7011,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z756 80),Z4518,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1533 93),Z5421,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6192 u92 92),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3413,Z7217,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7625,(R u1 Z90 1)⟩,⟨Z1101,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1101,Z1101⟩,⟨Z1860,(R (R Z5594 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2768,(R Z6524 u92 92),Z2768,Z2768⟩⟩,⟨⟨Z308,(R Z4011 u72 72),Z308,Z308⟩,⟨(R Z1222 u20 20),(R (R Z5144 u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2057 103),(R (R Z5785 u56 56) u120 120),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z3026,Z6844,Z3026,Z3026⟩⟩,⟨⟨(R u76 Z539 76),Z4314,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1408 u92 92),(R (R Z5308 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z6046,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4607 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),Z5457,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),Z6248,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,Z7278,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z154,Z3797,Z7664,Z154⟩,⟨Z1135,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1135,Z1135⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z6616,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z359,(R Z4126 u20 20),Z359,Z359⟩,⟨(R u29 Z1261 29),Z5173,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u44 Z2151 44),(R (R Z5848 u56 56) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3047,Z6907,Z3047,Z3047⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨(R u93 Z1485 93),(R Z5345 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z6090,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3277 64),Z7101,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R Z934 u114 114),(R (R Z4694 u56 56) u120 120),(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5479,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),Z6372,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3528,Z7341,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z7360,(R u1 Z4 1)⟩,⟨(R Z959 u20 20),(R (R Z4710 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1723,Z5493,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6394,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3814,Z7685,(R (R Z166 u12 12) u20 20)⟩,⟨Z1140,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1140,Z1140⟩,⟨Z1945,(R (R Z5668 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u103 Z2832 103),Z6660,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z369,Z4142,Z369,Z369⟩,⟨(R u93 Z1292 93),Z5180,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2171,(R (R Z5858 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3052,Z6927,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4399,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R Z5354 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),Z6106,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,(R Z7107 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7512 u92 92),(R u65 Z29 65)⟩,⟨Z1019,(R Z4775 u72 72),Z1019,Z1019⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5529,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R Z2649 u56 56),Z6440,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z247,Z3861,Z7744,Z247⟩,⟨Z1166,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1166,Z1166⟩,⟨Z1972,(R (R Z5713 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2967,Z6723,Z2967,Z2967⟩⟩,⟨⟨Z455,Z4202,Z455,Z455⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨(R u99 Z2232 99),Z5964,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u64 Z3070 64),Z6979,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z722,Z4470,Z722,Z722⟩,⟨(R u29 Z1506 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2385 45),Z6152,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7576,(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R Z4810 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1837,Z5572,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6486,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z3986 u20 20) u72 72),Z7844,(R Z294 u72 72)⟩,⟨Z1195,Z5122,Z1195,Z1195⟩,⟨(R u103 Z2027 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2998 u114 114),(R Z6818 u92 92),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4262 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1380,Z5282,Z1380,Z1380⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6012,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3158,Z7037,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4539 u56 56) u120 120),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6210,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩,⟨Z3428,Z7230,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R Z7638 u92 92),(R u65 Z115 65)⟩,⟨Z1114,(R Z4846 u72 72),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R Z5621 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2782 u114 114) u120 120),Z6550,(R (R Z2782 u114 114) u120 120),(R (R Z2782 u114 114) u120 120)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4030 u72 72),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1228,Z5152,Z1228,Z1228⟩,⟨Z2083,(R (R Z5807 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3032,Z6860,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z546 76),Z4334,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1417,(R Z5316 u20 20),Z1417,Z1417⟩,⟨(R u109 Z2318 109),Z6055,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3259 u128 128),Z7062,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z905 u20 20),Z4654,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),Z5464,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,Z7312,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z7489,(R u1 Z9 1)⟩,⟨Z968,(R (R Z4718 u56 56) u120 120),Z968,Z968⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6408 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3823,(R Z7694 u92 92),(R u76 Z181 76)⟩,⟨Z1144,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1144,Z1144⟩,⟨Z1950,Z5677,Z1950,Z1950⟩,⟨(R u49 Z2895 49),Z6681,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4162,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1309,Z5185,Z1309,Z1309⟩,⟨Z2182,(R (R Z5865 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u64 Z3057 64),Z6951,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z688,Z4414,Z688,Z688⟩,⟨(R u93 Z1494 93),(R Z5360 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6120,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3324,Z7113,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7523,(R u1 Z36 1)⟩,⟨Z1027,(R (R Z4787 u20 20) u72 72),Z1027,Z1027⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5537,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6450 u92 92),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z261,Z3875,Z7756,Z261⟩,⟨Z1172,Z5092,Z1172,Z1172⟩,⟨Z1976,Z5733,Z1976,Z1976⟩,⟨Z2975,(R Z6737 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z476,Z4218,Z476,Z476⟩,⟨(R Z1355 u92 92),Z5230,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2243 44),Z5978,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z6987 u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4494,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5409 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2398 45),Z6170,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3382,Z7165,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3675,Z7589,(R u65 Z68 65)⟩,⟨(R u93 Z1082 93),(R Z4817 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1847 99),Z5579,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2720 113),(R Z6502 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,(R Z3994 u72 72),Z298,Z298⟩,⟨Z1199,Z5128,Z1199,Z1199⟩,⟨Z2045,(R (R Z5757 u56 56) u120 120),Z2045,Z2045⟩,⟨Z3012,Z6825,Z3012,Z3012⟩⟩,⟨⟨Z524,(R Z4278 u20 20),Z524,Z524⟩,⟨Z1386,Z5297,Z1386,Z1386⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3202,Z7043,Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4554,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1557 29),Z5442,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),Z6222,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3454,(R Z7240 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,Z7644,(R u65 Z126 65)⟩,⟨Z1121,(R Z4861 u72 72),Z1121,Z1121⟩,⟨(R u109 Z1917 109),(R (R Z5643 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4035 u56 56) u72 72) u120 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5156,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2116 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3037,Z6876,Z3037,Z3037⟩⟩,⟨⟨Z557,Z4358,Z557,Z557⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5322 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2322 109),Z6064,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3265 64),Z7085,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z920,Z4670,Z920,Z920⟩,⟨(R u93 Z1595 93),Z5470,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,Z7322,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z7501 u92 92),(R u65 Z19 65)⟩,⟨Z979,Z4731,Z979,Z979⟩,⟨Z1751,(R (R Z5505 u56 56) u120 120),Z1751,Z1751⟩,⟨(R u113 Z2612 113),Z6420,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3843,(R Z7709 u92 92),(R Z190 u72 72)⟩,⟨Z1148,(R (R Z5069 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1961,(R (R Z5698 u56 56) u120 120),Z1961,Z1961⟩,⟨(R u113 Z2933 113),Z6696,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4175 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1319,(R (R Z5189 u56 56) u120 120),Z1319,Z1319⟩,⟨(R Z2186 u108 108),(R (R Z5870 u56 56) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3061,Z6961,Z3061,Z3061⟩⟩,⟨⟨(R Z695 u16 16),Z4422,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1498 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),(R Z6128 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R Z7120 u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7542,(R u1 Z40 1)⟩,⟨(R Z1036 u92 92),(R (R Z4792 u20 20) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u44 Z1829 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2674,Z6456,Z2674,Z2674⟩⟩,⟨⟨Z268,Z3881,Z7805,Z268⟩,⟨Z1180,(R (R Z5098 u56 56) u120 120),Z1180,Z1180⟩,⟨(R u103 (R u99 Z2010 99) 103),(R (R Z5739 u56 56) u120 120),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2984,Z6759,Z2984,Z2984⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4238 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1359 u92 92),Z5244,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2248 44),(R Z5988 u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6997,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4506,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 Z1530 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6187,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3393,Z7182,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3715,Z7609,Z87⟩,⟨Z1095,(R Z4827 u72 72),Z1095,Z1095⟩,⟨(R u99 Z1854 99),(R (R Z5583 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2754,(R Z6514 u92 92),Z2754,Z2754⟩⟩,⟨⟨Z303,(R Z4006 u72 72),Z303,Z303⟩,⟨Z1204,Z5135,Z1204,Z1204⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z5779 u56 56) u120 120),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3022,Z6840,Z3022,Z3022⟩⟩,⟨⟨(R Z533 u12 12),(R Z4302 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1404,Z5305,Z1404,Z1404⟩,⟨(R u45 Z2306 45),Z6034,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3207 u128 128),Z7050,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5449,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),Z6242,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3460,Z7266,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3793,Z7661,(R u99 (R u65 Z130 65) 99)⟩,⟨Z1132,(R Z4865 u72 72),Z1132,Z1132⟩,⟨Z1928,(R (R Z5647 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2810 u39 39) u56 56),Z6610,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z354,(R Z4046 u72 72),Z354,Z354⟩,⟨Z1254,Z5162,Z1254,Z1254⟩,⟨Z2136,(R (R Z5843 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3043,Z6903,Z3043,Z3043⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4367,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1477 29),(R Z5330 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2326 109),Z6082,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3271 64),(R Z7096 u92 92),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z931 u114 114),Z4683,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R Z1627 u16 16),Z5476,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),Z6362,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3505,Z7335,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3582,Z7507,(R u65 Z24 65)⟩,⟨Z986,(R (R (R Z4764 u56 56) u72 72) u120 120),Z986,Z986⟩,⟨(R (R Z1761 u97 97) u114 114),Z5523,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3853,(R Z7725 u92 92),(R u65 Z226 65)⟩,⟨Z1158,(R Z5076 u20 20),Z1158,Z1158⟩,⟨Z1967,(R (R Z5702 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2946,Z6718,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4187,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1327,Z1327⟩,⟨(R u44 Z2199 44),Z5954,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u44 Z3066 44),Z6972,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4454 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R Z5379 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2364 109),Z6140,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7559,(R u1 Z44 1)⟩,⟨(R Z1040 u92 92),(R Z4800 u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u44 Z1833 44),Z5556,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2678 u114 114),Z6472,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z283,(R Z3978 u72 72),Z7833,Z283⟩,⟨Z1186,Z5104,Z1186,Z1186⟩,⟨(R u103 Z2019 103),Z5745,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2993 u114 114),Z6801,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u76 Z497 76),Z4250,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1368,Z5265,Z1368,Z1368⟩,⟨(R u44 Z2256 44),Z6000,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7012,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),Z4526,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),Z5422,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6194,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3417,Z7219,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,Z7630,(R u1 Z91 1)⟩,⟨Z1107,(R Z4839 u72 72),Z1107,Z1107⟩,⟨Z1863,Z5603,Z1863,Z1863⟩,⟨Z2769,(R Z6528 u92 92),Z2769,Z2769⟩⟩,⟨⟨Z314,(R Z4013 u72 72),Z314,Z314⟩,⟨(R (R Z1223 u20 20) u56 56),Z5145,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2058 103),Z5787,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3028,Z6845,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z541 76),Z4318,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1409 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3216 64),Z7056,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z883,Z4615,Z883,Z883⟩,⟨(R u93 Z1581 93),Z5459,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z6252 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,Z7285,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3799,Z7665,(R (R Z162 u12 12) u20 20)⟩,⟨Z1136,(R Z4873 u72 72),Z1136,Z1136⟩,⟨Z1937,(R (R Z5659 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2828,Z6624,Z2828,Z2828⟩⟩,⟨⟨Z360,Z4130,Z360,Z360⟩,⟨(R u29 Z1266 29),(R (R Z5174 u56 56) u120 120),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u44 Z2152 44),(R (R Z5849 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3048,Z6912,Z3048,Z3048⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4382,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5347 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z6094,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3280 64),Z7102,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z936,(R (R Z4695 u56 56) u120 120),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5480,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z6378,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R Z7343 u92 92),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,Z7371,(R u1 Z5 1)⟩,⟨(R Z960 u20 20),(R (R Z4711 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1725,Z5494,Z1725,Z1725⟩,⟨(R u49 Z2586 49),Z6402,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3816,(R Z7689 u92 92),(R (R Z167 u12 12) u20 20)⟩,⟨Z1141,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1141,Z1141⟩,⟨Z1946,Z5671,Z1946,Z1946⟩,⟨(R u103 Z2833 103),Z6668,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,⟨(R u93 Z1293 93),Z5182,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2172,(R (R Z5859 u56 56) u120 120),Z2172,Z2172⟩,⟨Z3054,Z6947,Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5356 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2337 45),Z6108,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7108,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,(R Z7514 u92 92),(R u65 Z31 65)⟩,⟨Z1021,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1021,Z1021⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5531,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R (R Z2650 u20 20) u56 56),Z6442,(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z249,Z3866,Z7745,Z249⟩,⟨Z1167,(R Z5085 u20 20),Z1167,Z1167⟩,⟨Z1973,(R (R Z5721 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2970,Z6726,Z2970,Z2970⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨Z1351,(R (R Z5218 u56 56) u120 120),Z1351,Z1351⟩,⟨(R u99 Z2233 99),Z5966,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u64 (R u44 Z3071 44) 64),(R Z6982 u92 92),(R u64 (R u44 Z3071 44) 64),(R u64 (R u44 Z3071 44) 64)⟩⟩,⟨⟨Z724,Z4478,Z724,Z724⟩,⟨(R u29 Z1507 29),(R Z5400 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,Z7150,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3653,(R Z7578 u92 92),(R u65 Z65 65)⟩,⟨(R u93 Z1070 93),(R Z4812 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1838 44),(R (R Z5573 u56 56) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2713 113),Z6488,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3987 u20 20) u72 72),Z7846,(R Z295 u72 72)⟩,⟨Z1196,(R (R Z5123 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2030,Z5750,Z2030,Z2030⟩,⟨Z2999,Z6819,Z2999,Z2999⟩⟩,⟨⟨Z504,(R Z4266 u20 20),Z504,Z504⟩,⟨Z1381,Z5292,Z1381,Z1381⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6014,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u64 Z3169 64),Z7039,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4547,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1554 29),Z5434,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2470 80),Z6212,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3430,Z7233,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,(R Z7639 u92 92),(R u65 Z117 65)⟩,⟨Z1116,(R Z4849 u72 72),Z1116,Z1116⟩,⟨(R u109 Z1906 109),Z5622,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2783 u114 114) u120 120),Z6552,(R (R Z2783 u114 114) u120 120),(R (R Z2783 u114 114) u120 120)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4031 u72 72),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1229,(R (R Z5153 u56 56) u120 120),Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z5809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3033,Z6869,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z547 76),Z4342,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1420,(R Z5317 u20 20),Z1420,Z1420⟩,⟨(R u109 Z2319 109),(R Z6058 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3260 u128 128),Z7064,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4658 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),Z5466,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7315,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7491,(R u1 Z10 1)⟩,⟨Z969,(R (R Z4719 u56 56) u120 120),Z969,Z969⟩,⟨Z1736,Z5502,Z1736,Z1736⟩,⟨(R u113 Z2603 113),Z6410,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3824,(R Z7706 u92 92),(R u76 Z182 76)⟩,⟨Z1145,Z5060,Z1145,Z1145⟩,⟨Z1951,(R (R Z5689 u56 56) u120 120),Z1951,Z1951⟩,⟨(R u113 Z2921 113),Z6682,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4167,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1310,Z5186,Z1310,Z1310⟩,⟨(R Z2183 u108 108),Z5867,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 (R u44 Z3058 44) 64),Z6954,(R u64 (R u44 Z3058 44) 64),(R u64 (R u44 Z3058 44) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4415,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5362 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6122,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3325,Z7114,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,Z7527,(R u1 Z37 1)⟩,⟨Z1028,(R (R Z4788 u20 20) u72 72),Z1028,Z1028⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5538 u56 56) u120 120),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6451 u92 92),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z262,Z3878,Z7761,Z262⟩,⟨Z1175,Z5093,Z1175,Z1175⟩,⟨(R u103 (R u99 Z2004 99) 103),(R (R Z5734 u56 56) u120 120),(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2976,Z6740,Z2976,Z2976⟩⟩,⟨⟨Z478,Z4226,Z478,Z478⟩,⟨(R Z1356 u92 92),(R (R Z5231 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u44 Z2244 44),Z5980,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6993,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4498 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R Z5411 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),Z6178,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z7168,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,Z7606,(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z4819 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1848 99),Z5580,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2731,(R Z6504 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z299 u72 72),(R Z3998 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1200,Z5131,Z1200,Z1200⟩,⟨Z2048,(R (R Z5770 u56 56) u120 120),Z2048,Z2048⟩,⟨Z3018,Z6827,Z3018,Z3018⟩⟩,⟨⟨Z525,(R Z4286 u20 20),Z525,Z525⟩,⟨Z1400,(R (R Z5299 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2300 45),Z6022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3204,Z7045,Z3204,Z3204⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4574 u56 56) u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1564 29),Z5444,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z6226,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3455,(R Z7242 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3765,Z7646,(R u99 (R u65 Z127 65) 99)⟩,⟨Z1122,(R Z4862 u72 72),Z1122,Z1122⟩,⟨Z1924,Z5644,Z1924,Z1924⟩,⟨Z2802,Z6564,Z2802,Z2802⟩⟩,⟨⟨(R u103 Z345 103),(R Z4038 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5158,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2121 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3038,Z6889,Z3038,Z3038⟩⟩,⟨⟨Z564,Z4362,Z564,Z564⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R (R Z5323 u20 20) u56 56) u120 120),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2323 109),Z6070,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3267 64),Z7087,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z921,(R (R Z4677 u56 56) u120 120),Z921,Z921⟩,⟨Z1604,Z5472,Z1604,Z1604⟩,⟨(R u49 Z2524 49),Z6354,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3500,Z7324,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z7502,(R u65 Z20 65)⟩,⟨Z980,(R Z4751 u72 72),Z980,Z980⟩,⟨Z1756,(R (R Z5517 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6426,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z194,Z3847,(R Z7710 u92 92),Z194⟩,⟨Z1149,Z5070,Z1149,Z1149⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,⟨(R u113 Z2934 113),Z6704,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1321,(R Z5194 u20 20),Z1321,Z1321⟩,⟨Z2187,(R (R Z5871 u56 56) u120 120),Z2187,Z2187⟩,⟨(R u44 Z3062 44),Z6963,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z696,Z4434,Z696,Z696⟩,⟨(R u93 Z1499 93),(R Z5375 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6130,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,(R Z7122 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7543,(R u1 Z41 1)⟩,⟨(R Z1037 u92 92),(R (R (R (R Z4795 u20 20) u56 56) u72 72) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1830,Z5548,Z1830,Z1830⟩,⟨(R (R Z2675 u114 114) u120 120),Z6462,(R (R Z2675 u114 114) u120 120),(R (R Z2675 u114 114) u120 120)⟩⟩,⟨⟨Z270,Z3882,Z7806,Z270⟩,⟨Z1181,Z5099,Z1181,Z1181⟩,⟨(R u103 Z2013 103),Z5741,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2985,Z6774,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4239 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1360,(R (R Z5254 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u44 Z2250 44),Z5990,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6999,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z750,Z4510,Z750,Z750⟩,⟨(R u93 Z1531 93),(R Z5416 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2420 109),Z6188,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3395,Z7203,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7610,Z88⟩,⟨Z1096,(R Z4828 u72 72),Z1096,Z1096⟩,⟨Z1856,Z5591,Z1856,Z1856⟩,⟨(R Z2757 u56 56),(R Z6516 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z305,(R Z4009 u72 72),Z305,Z305⟩,⟨Z1209,Z5139,Z1209,Z1209⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z5783 u56 56) u120 120),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3023,Z6842,Z3023,Z3023⟩⟩,⟨⟨(R Z534 u12 12),(R Z4306 u20 20),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1406,Z5306,Z1406,Z1406⟩,⟨(R u45 Z2307 45),Z6035,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3208 u128 128),Z7051,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z6244,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,Z7267,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7662,Z141⟩,⟨Z1133,(R Z4866 u72 72),Z1133,Z1133⟩,⟨Z1931,(R (R Z5648 u56 56) u120 120),Z1931,Z1931⟩,⟨(R (R Z2811 u39 39) u56 56),Z6612,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩,⟨⟨Z356,(R Z4047 u72 72),Z356,Z356⟩,⟨(R u29 Z1255 29),Z5164,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2138 44),Z5846,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3044,Z6905,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4370,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1483 29),(R Z5334 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2328 109),Z6084,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3274 64),Z7097,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z932 u114 114),Z4687,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u80 Z1640 80),(R (R Z5477 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2529 49),Z6369,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,Z7337,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3585,Z7508,(R u65 Z25 65)⟩,⟨Z988,(R Z4765 u72 72),Z988,Z988⟩,⟨(R (R Z1762 u97 97) u114 114),Z5526,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6434,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7730 u92 92),(R u65 Z227 65)⟩,⟨Z1160,(R Z5079 u20 20),Z1160,Z1160⟩,⟨Z1968,(R (R Z5703 u56 56) u120 120),Z1968,Z1968⟩,⟨Z2959,Z6719,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z441 65),(R Z4190 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1328,(R Z5205 u20 20),Z1328,Z1328⟩,⟨(R Z2215 u35 35),Z5958,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3067,Z6974,Z3067,Z3067⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4455 u56 56) u120 120),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1503 29),(R Z5383 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2365 109),Z6146,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3353,Z7132,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7567 u92 92),(R u1 Z45 1)⟩,⟨(R Z1041 u92 92),(R Z4803 u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1834,Z5567,Z1834,Z1834⟩,⟨(R (R Z2680 u114 114) u120 120),Z6474,(R (R Z2680 u114 114) u120 120),(R (R Z2680 u114 114) u120 120)⟩⟩,⟨⟨Z290,(R Z3979 u72 72),Z7834,Z290⟩,⟨Z1187,Z5108,Z1187,Z1187⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5746,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨(R Z2994 u114 114),Z6808,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u76 Z498 76),Z4251,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1369,(R (R Z5273 u56 56) u120 120),Z1369,Z1369⟩,⟨(R u44 Z2259 44),Z6006,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7013,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z759 80),Z4530,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),Z5424,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2424 109),Z6196,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3730,(R Z7633 u92 92),(R u1 Z99 1)⟩,⟨Z1108,(R Z4840 u72 72),Z1108,Z1108⟩,⟨(R Z1870 u108 108),(R (R Z5604 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2770,Z6538,Z2770,Z2770⟩⟩,⟨⟨Z317,(R Z4014 u72 72),Z317,Z317⟩,⟨(R (R Z1224 u20 20) u56 56),Z5147,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2061 103),Z5797,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3029,Z6846,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z542 76),Z4319,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1410 u92 92),Z5311,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6052,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7057 u92 92),Z3237,Z3237⟩⟩,⟨⟨Z900,Z4618,Z900,Z900⟩,⟨(R u93 Z1582 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z6254,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z7308,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3800,Z7675,(R Z163 u12 12)⟩,⟨Z1137,(R Z4875 u72 72),Z1137,Z1137⟩,⟨Z1939,Z5661,Z1939,Z1939⟩,⟨(R u103 Z2829 103),Z6654,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z363,Z4134,Z363,Z363⟩,⟨(R u93 Z1281 93),Z5175,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z5853 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3049,Z6920,Z3049,Z3049⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4386,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6096,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3283 64),Z7103,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z954,Z4698,Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,Z6382,Z2575,Z2575⟩,⟨Z3533,(R Z7345 u92 92),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7373,(R u1 Z7 1)⟩,⟨Z962,(R (R Z4714 u56 56) u120 120),Z962,Z962⟩,⟨Z1730,(R (R Z5495 u56 56) u120 120),Z1730,Z1730⟩,⟨(R u49 Z2588 49),Z6404,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3818,(R Z7692 u92 92),(R u76 Z175 76)⟩,⟨Z1142,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1142,Z1142⟩,⟨Z1947,Z5675,Z1947,Z1947⟩,⟨(R Z2835 u120 120),Z6674,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4154,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1304,(R (R Z5183 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2179,(R (R Z5863 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u44 Z3055 44),(R Z6948 u92 92),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5358 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2338 45),Z6114,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3322,Z7110,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3595,(R Z7517 u92 92),(R (R u65 Z34 65) u97 97)⟩,⟨Z1022,(R (R Z4784 u20 20) u72 72),Z1022,Z1022⟩,⟨(R u99 Z1800 99),Z5533,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6444,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z255,Z3868,Z7746,Z255⟩,⟨Z1169,(R Z5087 u20 20),Z1169,Z1169⟩,⟨Z1974,Z5722,Z1974,Z1974⟩,⟨Z2972,Z6729,Z2972,Z2972⟩⟩,⟨⟨Z465,Z4210,Z465,Z465⟩,⟨Z1353,Z5219,Z1353,Z1353⟩,⟨(R u99 Z2235 99),Z5968,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u44 Z3072 44),(R Z6984 u92 92),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z741,Z4486,Z741,Z741⟩,⟨(R u29 Z1508 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6156,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,(R Z7580 u92 92),(R u65 Z66 65)⟩,⟨(R u93 Z1076 93),(R Z4814 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1841 u35 35),(R (R Z5577 u56 56) u120 120),(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u113 Z2714 113),(R Z6494 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3990 u72 72),Z7849,(R Z296 u72 72)⟩,⟨Z1197,Z5124,Z1197,Z1197⟩,⟨Z2041,Z5752,Z2041,Z2041⟩,⟨Z3006,Z6821,Z3006,Z3006⟩⟩,⟨⟨Z510,(R Z4270 u20 20),Z510,Z510⟩,⟨Z1382,(R (R Z5294 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6016,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3183,Z7040,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4550,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1555 29),Z5438,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2476 80),Z6214,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3451,Z7235,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3741,(R Z7640 u92 92),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1118,(R (R (R Z4855 u56 56) u72 72) u120 120),Z1118,Z1118⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5634 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2785 u114 114),Z6554,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4033 u56 56) u72 72) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1232,Z5154,Z1232,Z1232⟩,⟨(R u109 Z2110 109),Z5810,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3034,Z6874,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z548 76),Z4350,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1426,(R Z5318 u20 20),Z1426,Z1426⟩,⟨(R u109 Z2320 109),(R Z6060 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3261 u128 128),Z7082,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4659 u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),Z5468,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2519 113),Z6280,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7318,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7493,(R u1 Z11 1)⟩,⟨Z970,Z4722,Z970,Z970⟩,⟨Z1737,(R (R Z5503 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6412,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨Z183,Z3825,(R Z7707 u92 92),Z183⟩,⟨Z1146,Z5062,Z1146,Z1146⟩,⟨Z1953,Z5690,Z1953,Z1953⟩,⟨(R u113 Z2927 113),Z6683,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4170,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1315,(R (R Z5187 u56 56) u120 120),Z1315,Z1315⟩,⟨(R Z2184 u108 108),Z5868,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u64 Z3059 64),Z6956,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4418,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5366 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),Z6124,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3326,Z7116,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7540,(R u1 Z38 1)⟩,⟨Z1031,(R (R Z4789 u20 20) u72 72),Z1031,Z1031⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5539,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2662,(R Z6452 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z263,Z3879,Z7803,Z263⟩,⟨Z1177,Z5096,Z1177,Z1177⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5737,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2978,Z6743,Z2978,Z2978⟩⟩,⟨⟨(R Z480 u12 12),Z4230,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1357 u92 92),Z5232,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u44 Z2245 44),Z5982,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z6995,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4499 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6182,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,Z7607,(R u65 Z70 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4822 u56 56) u72 72) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1850 99),(R (R Z5581 u56 56) u120 120),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2734,(R Z6510 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4002 u72 72),Z300,Z300⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R (R Z2051 u39 39) u56 56),(R (R Z5775 u56 56) u120 120),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z3020,(R Z6829 u92 92),Z3020,Z3020⟩⟩,⟨⟨Z529,(R Z4294 u20 20),Z529,Z529⟩,⟨Z1401,Z5300,Z1401,Z1401⟩,⟨(R u45 Z2302 45),Z6024,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3205 u128 128),Z7048,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4575 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5445,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),Z6228,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3456,(R Z7245 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7648,(R u65 Z128 65)⟩,⟨Z1124,(R Z4863 u72 72),Z1124,Z1124⟩,⟨Z1925,Z5645,Z1925,Z1925⟩,⟨Z2805,Z6606,Z2805,Z2805⟩⟩,⟨⟨(R u103 Z346 103),(R Z4042 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5159,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),Z5814,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3041,(R Z6890 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4363,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1469 29),(R Z5324 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2324 109),Z6078,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3268 64),Z7093,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z923,(R (R Z4678 u56 56) u120 120),Z923,Z923⟩,⟨Z1606,Z5474,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6356,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3501,(R Z7332 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7504,(R u65 Z21 65)⟩,⟨Z984,(R (R Z4752 u20 20) u72 72),Z984,Z984⟩,⟨(R (R Z1759 u97 97) u114 114),Z5518,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u113 Z2614 113),Z6428,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R Z7720 u92 92),(R u1 Z195 1)⟩,⟨Z1154,Z5071,Z1154,Z1154⟩,⟨Z1963,Z5700,Z1963,Z1963⟩,⟨(R u113 Z2939 113),Z6713,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z429,Z4183,Z429,Z429⟩,⟨Z1322,(R Z5196 u20 20),Z1322,Z1322⟩,⟨(R Z2188 u108 108),Z5875,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u64 Z3063 64),Z6966,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4450,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1500,(R Z5376 u20 20),Z1500,Z1500⟩,⟨(R u109 Z2362 109),Z6132,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,(R Z7126 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7544,(R u1 Z42 1)⟩,⟨Z1038,(R (R Z4796 u20 20) u72 72),Z1038,Z1038⟩,⟨Z1831,Z5554,Z1831,Z1831⟩,⟨(R (R Z2676 u114 114) u120 120),Z6464,(R (R Z2676 u114 114) u120 120),(R (R Z2676 u114 114) u120 120)⟩⟩,⟨⟨Z272,Z3883,Z7810,Z272⟩,⟨Z1182,Z5101,Z1182,Z1182⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5743 u56 56) u120 120),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2988,Z6794,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z489 76),Z4246,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1362,Z5255,Z1362,Z1362⟩,⟨(R u44 Z2253 44),Z5992,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7010,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 Z755 80),Z4514,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),Z5418,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2421 109),(R Z6190 u92 92),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3401,Z7207,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7618,(R u1 Z89 1)⟩,⟨Z1098,(R Z4829 u72 72),Z1098,Z1098⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨Z2759,(R Z6520 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z306,(R Z4010 u72 72),Z306,Z306⟩,⟨Z1215,Z5143,Z1215,Z1215⟩,⟨(R Z2056 u56 56),(R (R Z5784 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3024,Z6843,Z3024,Z3024⟩⟩,⟨⟨(R Z536 u12 12),(R Z4310 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1407 u92 92),(R (R Z5307 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),Z6038,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z7054,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4606 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5455,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z6246,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,Z7268,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z148,Z3795,Z7663,Z148⟩,⟨Z1134,(R Z4867 u72 72),Z1134,Z1134⟩,⟨Z1934,(R (R Z5649 u56 56) u120 120),Z1934,Z1934⟩,⟨(R Z2813 u39 39),Z6614,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z357,Z4122,Z357,Z357⟩,⟨(R u29 Z1260 29),Z5172,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u44 Z2150 44),(R (R Z5847 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3046,(R Z6906 u92 92),Z3046,Z3046⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4374,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1484 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6086,Z2329,Z2329⟩,⟨(R u64 Z3276 64),Z7099,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z933 u114 114),Z4691,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u80 Z1646 80),Z5478,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2530 49),Z6370,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3527,Z7338,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3586,Z7509,(R u65 Z26 65)⟩,⟨Z1016,(R Z4767 u72 72),Z1016,Z1016⟩,⟨(R (R Z1763 u97 97) u114 114),Z5527,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2628,Z6436,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3855,Z7742,(R u65 Z232 65)⟩,⟨Z1161,(R Z5081 u20 20),Z1161,Z1161⟩,⟨Z1969,(R (R Z5704 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2962,(R Z6720 u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5211,Z1330,Z1330⟩,⟨(R u99 Z2229 99),Z5960,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u44 Z3068 44),Z6976,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z714,Z4462,Z714,Z714⟩,⟨(R u29 Z1504 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨Z3355,Z7133,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,Z7570,(R u65 Z62 65)⟩,⟨Z1042,(R Z4804 u72 72),Z1042,Z1042⟩,⟨(R u44 Z1835 44),(R (R Z5568 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2681,Z6478,Z2681,Z2681⟩⟩,⟨⟨Z292,(R Z3982 u72 72),Z7835,Z292⟩,⟨Z1191,Z5110,Z1191,Z1191⟩,⟨(R u103 (R u99 Z2021 99) 103),(R (R Z5747 u56 56) u120 120),(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2996 u114 114),Z6810,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4254 u20 20),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1370,Z5274,Z1370,Z1370⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6008,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7014,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z776,Z4534,Z776,Z776⟩,⟨(R u93 Z1536 93),Z5426,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z6202,Z2435,Z2435⟩,⟨Z3424,(R Z7227 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3732,(R Z7635 u92 92),(R u1 Z100 1)⟩,⟨Z1111,(R Z4844 u72 72),Z1111,Z1111⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨Z2780,Z6546,Z2780,Z2780⟩⟩,⟨⟨Z321,(R Z4022 u72 72),Z321,Z321⟩,⟨(R (R Z1226 u20 20) u56 56),Z5148,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2067,(R (R Z5798 u56 56) u120 120),Z2067,Z2067⟩,⟨Z3030,Z6857,Z3030,Z3030⟩⟩,⟨⟨(R u76 Z544 76),Z4322,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1411 u92 92),(R Z5313 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z6053,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3255,Z7058,Z3255,Z3255⟩⟩,⟨⟨Z901,Z4619,Z901,Z901⟩,⟨(R u93 Z1583 93),Z5462,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6256,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,(R Z7309 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3811,Z7676,(R Z164 u20 20)⟩,⟨Z1138,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1138,Z1138⟩,⟨Z1940,Z5662,Z1940,Z1940⟩,⟨(R u103 Z2830 103),Z6656,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z365,Z4135,Z365,Z365⟩,⟨(R u93 Z1286 93),Z5177,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2161,Z5856,Z2161,Z2161⟩,⟨Z3050,Z6922,Z3050,Z3050⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4387,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),(R Z5349 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z6102,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,Z7104,Z3317,Z3317⟩⟩,⟨⟨(R Z957 u20 20),Z4702,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3536,(R Z7347 u92 92),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38682 ok38682)
