import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s25708 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 6510092313) (lf 7896017197248293535772) (lf 6510092313) (lf 6510092313)) (node (lf 114912455614601) (lf 13422690376) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1153029266679037972) (lf 6778560549) (lf 6778560549))) (node (node (lf 1188989885655097350) (lf 86865915248670) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 61026049777679) (lf 918821190502973470) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 1130531059751780372) (lf 5839167571) (lf 5839167571)) (node (lf 1958118) (lf 8707836081472738623544) (lf 1958118) (lf 1958118))) (node (node (lf 29138736029715) (lf 917571) (lf 29138736029715) (lf 29138736029715)) (node (lf 1515577) (lf 117655261069356) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 1062963871671484496) (lf 6510288983) (lf 6510288983)) (node (lf 1711436585663037500) (lf 9076861048134287851600) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825410071) (lf 810731503327019032) (lf 3825410071) (lf 3825410071)) (node (lf 12819292319) (lf 963869283820683316) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 7674737322161552801800) (lf 14832804045) (lf 14832804045)) (lf 3260711))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8265042150715703230492) (lf 12148056197) (lf 12148056197)) (node (lf 8560262138234951729288) (lf 9298113888429124780108) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 8781478923887937257494) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 1335340) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 123155906297886) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 936838892849070116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9224480056519836713138) (lf 7674737355146901635140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 702645107706527768) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 524334) (lf 516157) (lf 516157)) (node (lf 123709622509721) (lf 1099008061853302892) (lf 123709622509721) (lf 123709622509721)) (node (lf 1720439936224313406) (lf 1153052360986968152) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 101715094462601) (lf 83570400428056) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 9298077847537477845046) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1153040260990173192) (lf 1843297) (lf 1843297)) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 963856089681149980) (lf 1368201) (lf 1368201)) (node (lf 59928551661581) (lf 1135023662652325972) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584161865) (lf 7969930278730879074340) (lf 7584161865) (lf 7584161865))) (node (node (lf 13758472325) (lf 112155286855744) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 1008905279020367916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 1130512370469748792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 1153049061109858372) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327059) (lf 86871619387416) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564827) (lf 963886874261880878) (lf 1564827) (lf 1564827)) (node (lf 680011) (lf 140754334695542) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 9076897093423981297774) (lf 3178761) (lf 3178761))) (node (node (lf 1286299) (lf 954846691403137048) (lf 1286299) (lf 1286299)) (node (lf 118210990497927) (lf 1008916274136809536) (lf 118210990497927) (lf 118210990497927)) (node (lf 1153045214564909264) (lf 9076626823570268815372) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293509))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 3020251147) (lf 10603577374) (lf 3020251147) (lf 3020251147)) (node (lf 8707854109071898132620) (lf 1107960283042897928) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 8781713119864653971494) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155209) (lf 1135017070347386952) (lf 1155209) (lf 1155209)) (node (lf 101717107957911) (lf 13422362668) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1130537660042870852) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986815065) (lf 8707908146763358076998) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488019) (lf 1134990677302935576) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107757) (lf 954862082686713908) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 7969741112153366380552) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391773)) (node (node (lf 4228112399) (lf 711654510547943452) (lf 4228112399) (lf 4228112399)) (node (lf 57729259986953) (lf 116555749425216) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 7969876223440722624526) (lf 1990891) (lf 1990891)) (lf 3424597)))) (node (node (node (node (lf 1106053) (lf 3228009) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7896026204447548293148) (lf 303139) (lf 303139)) (node (lf 119311039013061) (lf 9298113886230101524552) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 8781623037976501747732) (lf 15638241445) (lf 15638241445))) (node (node (lf 13490004103) (lf 107212987432990) (lf 13490004103) (lf 13490004103)) (node (lf 3557187603) (lf 1008893184392560670) (lf 3557187603) (lf 3557187603)) (node (lf 16309215443) (lf 140747891441684) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 1153040264211398712) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 16913031292) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 138546787516460) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332425) (lf 1062968269717995608) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304224719085) (lf 1153055658985029712) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410069) (lf 7527091320773662916632) (lf 3825410069) (lf 3825410069)) (node (lf 1441187619047702584) (lf 918834384642506806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832738461) (lf 8781541966586139164680) (lf 14832738461) (lf 14832738461)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 56628540203047) (lf 8265060165114212745244) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 14227996756) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 8781587010278994346006) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 1335342) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 8265096195010743402526) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 140754334023716) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8781541999571487998020) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136348821) (lf 85772107743256) (lf 117110136348821) (lf 117110136348821)) (node (lf 516147) (lf 13422362670) (lf 516147) (lf 516147)) (node (lf 119311307448473) (lf 1130538762238869612) (lf 119311307448473) (lf 119311307448473)) (node (lf 17249042656) (lf 9003074085033454960744) (lf 17249042656) (lf 17249042656))) (node (node (lf 119307280490633) (lf 900803495874592792) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 138550679928886) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 9076842994153359736840) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 878287699444989976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515685) (lf 1134992876326748188) (lf 1515685) (lf 1515685)) (node (lf 100344827939107644646129676) (lf 1130484879457419272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108541542600) (lf 9002947946860493013028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1171471) (lf 116553870237760) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 918834384642424876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1062950677531951160) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1153051260133146692) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517438318590189256710) (lf 711652311524687896) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 2056371) (lf 1135024762163740718) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 8559928836122088685576) (lf 1810635) (lf 1810635)) (lf 3293449)) (node (node (lf 1286173) (lf 9298122867041077215256) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 954875276826345536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 827427) (lf 8781587004781436207116) (lf 827427) (lf 827427)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 1135014318682636312) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 98966650126366) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 738675560435449868) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 7674728341350577111096) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114358739894408) (lf 954875276826345539) (lf 114358739894408) (lf 114358739894408)) (node (lf 100617327796375) (lf 109958679560236) (lf 100617327796375) (lf 100617327796375)) (node (lf 122609976533143) (lf 140750642962500) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852597305) (lf 9076861042636729712710) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782210711) (lf 918817891967942680) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 1135006070465888308) (lf 16980091037) (lf 16980091037)) (node (lf 8389402717) (lf 8560117987306438590472) (lf 8389402717) (lf 8389402717)) (lf 3490079)) (node (node (lf 999886538786652302) (lf 918820090991181852) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57730333745221) (lf 1135024762163740736) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 8707908115977032499214) (lf 1990819) (lf 1990819)) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 918820090991345692) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 1008916275210747976) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 8781713109969049321492) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122437) (lf 13087522846) (lf 1122437) (lf 1122437)) (node (lf 16308936883) (lf 112160789856286) (lf 16308936883) (lf 16308936883)) (node (lf 48933972369477) (lf 1130511268676403222) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662138960) (lf 8781713129760258621496) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 99516071190675) (lf 116555749425219) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1008905279020367918) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 140754334449752) (lf 5973385241) (lf 5973385241)) (node (lf 9445872513900345000124) (lf 9003056061838852423768) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48932092846101) (lf 8264961083723387158552) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 1008906378532094006) (lf 680003) (lf 680003)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (lf 3408175))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 117658213859356) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162635) (lf 138552827412566) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577847527) (lf 9076861016248450646038) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217674763) (lf 13087703092) (lf 42334217674763) (lf 42334217674763)) (node (lf 93091568025198314593337364) (lf 9298122870339612098590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307415701) (lf 1130522264866586662) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 8560226106682844512324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7822230220957885309074) (lf 9297861658262689251352) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11584834534455200006170) (lf 109958679560238) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 977398781112287384) (lf 1108016360619688046) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195139) (lf 1153052362060709992) (lf 3195139) (lf 3195139))) (node (node (lf 972861642219094152) (lf 918817894384107544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8412634141899923931268) (lf 8265105215404137693238) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890961617) (lf 9076861008551869251592) (lf 123709890961617) (lf 123709890961617)) (lf 3375425))) (node (node (node (lf 2617319431) (lf 83567380529176) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 918821190502809630) (lf 15637880997) (lf 15637880997)) (node (lf 121510062301381) (lf 1130511267736879112) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726091) (lf 8781695104366632828964) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997189164187654) (lf 7516741696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 31339772698647) (lf 1135007169977434156) (lf 31339772698647) (lf 31339772698647)) (node (lf 103366625961301253300994070) (lf 1130538758749208632) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805928259766) (lf 8560226107782356140102) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 100615582834835) (lf 83567179038744) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1153002877594271752) (lf 1827019) (lf 1827019)) (lf 3244303)) (node (node (lf 121506572181645) (lf 711654506118758428) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933166964805) (lf 1135019264605519936) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 9076842996352382992396) (lf 1925349) (lf 1925349)) (lf 3391821))) (node (node (node (lf 13355901063) (lf 900827138327379996) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 9297969747952281223198) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1513262256791060552) (lf 1130537656284774412) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 138554371817676) (lf 9002902921859335503928) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 82814444134824463330082835) (lf 14227767363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802505322647) (lf 963882476215304236) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1062958374113345606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338862694456) (lf 8560262142076933308496) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 7896026202252887867526) (lf 1008889885857529880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362592287) (lf 900818889037381684) (lf 4362592287) (lf 4362592287)) (node (lf 6241820701) (lf 7305793433487435923464) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 4362330141) (lf 85769423519772) (lf 4362330141) (lf 4362330141)) (node (lf 48933703852041) (lf 112163608428616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852597349) (lf 9076870019049658892302) (lf 7852597349) (lf 7852597349)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 1008892084880932892) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906121) (lf 13691125836) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449944167) (lf 7674584207470803320854) (lf 7449944167) (lf 7449944167))) (node (node (lf 1646729) (lf 1008913529518686238) (lf 1646729) (lf 1646729)) (node (lf 1482805) (lf 918821192918990878) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1071941933532561430) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 1153052358839484472) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 1135024766928781398) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107974297) (lf 963870381587218478) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509781) (lf 140753058881640) (lf 123709622509781) (lf 123709622509781)) (node (lf 210014640652382) (lf 9076861052532334362712) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48932092846089) (lf 10201071640) (lf 48932092846089) (lf 48932092846089)) (node (lf 1728707) (lf 7896107283534492270646) (lf 1728707) (lf 1728707)) (node (lf 778271) (lf 1153035862943596552) (lf 778271) (lf 778271)) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3539325) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 7896161312436369653788) (lf 1368229) (lf 1368229)) (node (lf 59928820162629) (lf 963886876006727764) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 7674674287159932289060) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537246859) (lf 100060054945846) (lf 10537246859) (lf 10537246859)) (node (lf 134702591025301) (lf 123151745138732) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 1130537658029604902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513849524) (lf 8781623064364780814404) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1237015) (lf 6715326495137909162008) (lf 1237015) (lf 1237015)) (node (lf 1548443) (lf 14227767342) (lf 1548443) (lf 1548443)) (node (lf 761883) (lf 1130538762775740532) (lf 761883) (lf 761883)) (node (lf 3449251) (lf 9076870070726705397868) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (node (lf 12027664485213765386246) (lf 918844280247222336) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9445746397716005191888) (lf 1153052355618258952) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 10939990040) (lf 4764852231) (lf 4764852231)) (node (lf 1908873) (lf 86868935147550) (lf 1908873) (lf 1908873)) (node (lf 130305886822541) (lf 1062934733338279944) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129722712141) (lf 1153052357497307172) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171597) (lf 13423370312) (lf 1171597) (lf 1171597)) (node (lf 65424633159703) (lf 117653516058668) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 1130522266879852612) (lf 119311441748119) (lf 119311441748119)) (node (lf 1112522164304265398) (lf 8560262136579375169606) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118208171548823) (lf 954846689523761176) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094074925) (lf 9297978767246163886132) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 8781325793804024987656) (lf 2056403) (lf 2056403)) (lf 3162391)) (node (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57729796874311) (lf 917568) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 1153052355886694412) (lf 1925351) (lf 1925351)) (lf 3178833))) (node (node (node (lf 1188963496369373188) (lf 954870333855924252) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11068532865973856010252) (lf 7896026205547059920926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14027432137) (lf 1130494775867523092) (lf 14027432137) (lf 14027432137)) (node (lf 16040935654) (lf 9002947957855609290808) (lf 16040935654) (lf 16040935654))) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 15033172012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1130537660177088582) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 8781695128555888640080) (lf 2056435) (lf 2056435))) (node (node (lf 13745439023113) (lf 810731500105793560) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 9298077846437966217268) (lf 516151) (lf 516151)) (node (lf 15101305045) (lf 8707745983091911983112) (lf 15101305045) (lf 15101305045)) (lf 3326245)) (node (node (lf 6510092319) (lf 963856087935991836) (lf 6510092319) (lf 6510092319)) (node (lf 119310502125765) (lf 9298077857433082495048) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 7674674278363839266836) (lf 7315693637) (lf 7315693637)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3309923) (lf 155653) (lf 155653)) (node (lf 1297071879068287000) (lf 7379517370382741323804) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 128107668906183) (lf 7896161336625625464904) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 8560181044298291658772) (lf 15906709733) (lf 15906709733))) (node (node (lf 1188989885655097348) (lf 810734798842003486) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 11142328850567594852390) (lf 10603724830) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5839151123) (lf 1062934734143586324) (lf 5839151123) (lf 5839151123)) (node (lf 16040935654) (lf 8781623057767711047736) (lf 16040935654) (lf 16040935654))) (node (node (lf 46732801122323) (lf 1597552) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737953558581) (lf 1135024762163740716) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348761) (lf 1130537660848177232) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436585662906428) (lf 1153051260938453072) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 31337759301641) (lf 9297969744653746339864) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819284126) (lf 9298167918430513791028) (lf 12819284126) (lf 12819284126)) (node (lf 16980353237) (lf 7969885227341442498568) (lf 16980353237) (lf 16980353237)) (lf 3309863))) (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 112160655638556) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769480) (lf 9298122895628379537484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798663) (lf 9076626829067826954262) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 548908) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 10604118046) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974708232082422267924) (lf 1130517866685792292) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 7969885260326791331908) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 702645109048705048) (lf 117110136316053) (lf 117110136316053)) (node (lf 499763) (lf 116553870213166) (lf 499763) (lf 499763)) (node (lf 119311441666201) (lf 1130537662727225452) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249042656) (lf 9076897081329353392216) (lf 17249042656) (lf 17249042656))) (node (node (lf 119307280507017) (lf 1134990677303099416) (lf 119307280507017) (lf 119307280507017)) (node (lf 97926681115941660810297348) (lf 117659958689846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338137) (lf 8707908112678497615880) (lf 6510338137) (lf 6510338137)) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 1908903) (lf 9298122869240100470812) (lf 1908903) (lf 1908903)) (node (lf 100344827939109294114947140) (lf 9298167937122211463254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040712) (lf 8560226089090658467876) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758603405) (lf 1335360) (lf 13758603405) (lf 13758603405)) (node (lf 9002857885867424759972) (lf 98963563118636) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1130517868027969592) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986896951) (lf 8781713136357328388164) (lf 7986896951) (lf 7986896951))) (node (node (lf 47832446984211) (lf 7822131139562495524888) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056383) (lf 1008922871206674478) (lf 2056383) (lf 2056383)) (node (lf 12765570287955020955674) (lf 8781280757807751200776) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 1153056760509939822) (lf 3211529) (lf 3211529))) (node (node (lf 1302683) (lf 9298113859841822457880) (lf 1302683) (lf 1302683)) (node (lf 1035945575462789314) (lf 109958679560256) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1153045214430691536) (lf 7969876222341210996748) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3342661))) (node (node (node (lf 10134560903) (lf 963853888912908312) (lf 10134560903) (lf 10134560903)) (node (lf 7181017131) (lf 1008893184392413214) (lf 7181017131) (lf 7181017131)) (node (lf 8707854107422429315212) (lf 1130538755527983112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 9076861025044543668262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026907785) (lf 13691543628) (lf 14026907785) (lf 14026907785)) (node (lf 101717107859607) (lf 954873077803057196) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1107993268392067099) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986815033) (lf 8781695123058330501190) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532435) (lf 819738698689396760) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 963869282075672628) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (lf 3440925)) (node (node (lf 86441664369572064459407374) (lf 9297870667660967264284) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933703852101) (lf 1135023662652096576) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 8560172033800502018062) (lf 1925315) (lf 1925315)) (lf 3539285)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 8264961085922410414108) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 8265105225299742343240) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1153040261795479572) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268778631) (lf 918821190502998046) (lf 10268778631) (lf 10268778631)) (node (lf 92487031301390908245950482) (lf 86868935311390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134419) (lf 140754333892628) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 9003056044246666379320) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46732801187861) (lf 963886874261880899) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 98960341893166) (lf 4362543159) (lf 4362543159)) (node (lf 6510288981) (lf 1130537661385048152) (lf 6510288981) (lf 6510288981)) (node (lf 141304224653501) (lf 1153056758496673872) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5972893717) (lf 100065759117336) (lf 5972893717) (lf 5972893717)) (node (lf 565315) (lf 12214337590) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 9002902895471056437256) (lf 16980353181) (lf 16980353181)) (lf 3440941))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 918820093407363100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053954476615417994) (lf 138552693194836) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16577798375) (lf 8707908120375079010326) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 548910) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 954849989938020382) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319253) (lf 1130504672680280102) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852433461) (lf 9002902928456405270596) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283269) (lf 7895909108658213191704) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 954873077803057198) (lf 516139) (lf 516139)) (node (lf 123709622395033) (lf 140753326931995) (lf 123709622395033) (lf 123709622395033)) (node (lf 2105568) (lf 9076861061328427384936) (lf 2105568) (lf 2105568))) (node (node (lf 119309428007061) (lf 112160387203096) (lf 119309428007061) (lf 119309428007061)) (node (lf 117111747289221) (lf 7896161326730020814902) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025179345) (lf 1153049057083326472) (lf 123710025179345) (lf 123710025179345)) (lf 3506491))) (node (node (node (lf 1105927) (lf 711652308504789016) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 810734797835304990) (lf 1351817) (lf 1351817)) (node (lf 114912724082885) (lf 1130485978969063432) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 9076734923155465437220) (lf 1925227) (lf 1925227))) (node (node (lf 25840603750411) (lf 116561319460928) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424645268) (lf 12214255660) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130533261190987832) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986667575) (lf 9076870048736472842308) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 9297870665461944008728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056347) (lf 1135030259721961518) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 6789068426640514777096) (lf 2056413) (lf 2056413)) (lf 3326217)) (node (node (lf 1946329101) (lf 1008889886931681304) (lf 1946329101) (lf 1946329101)) (node (lf 1035945575395639430) (lf 963882476215304256) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 843843) (lf 8560262104693537964044) (lf 843843) (lf 843843)) (lf 3293511))) (node (node (node (lf 11208351879) (lf 878288799225069596) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 7822230222052832739358) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418185) (lf 882790748511567884) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135037413930598604) (lf 7674737348549831868472) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1204243) (lf 954875284275494988) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 1135017065582231596) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852466233) (lf 1153051260267364422) (lf 7852466233) (lf 7852466233))) (node (node (lf 118209782145159) (lf 10200924184) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 109963242962996) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 8781478916191355863048) (lf 6510321693) (lf 6510321693)) (lf 3211553)) (node (node (lf 999903581552459926) (lf 10469343260) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933166948361) (lf 123152819290176) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 8781695092272004923406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 10469507100) (lf 1400995) (lf 1400995)) (node (lf 128107668971721) (lf 9298167929425630068808) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 9076861015148939018260) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370117) (lf 954849988058832926) (lf 110511187370117) (lf 110511187370117)) (node (lf 12282388627) (lf 7822338308443889827870) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1130512368188047382) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792527921232) (lf 9076861034940148318264) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 117108257235091) (lf 1135023667417153620) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825639449) (lf 100059853537326) (lf 3825639449) (lf 3825639449)) (node (lf 6510288969) (lf 1062977065811017832) (lf 6510288969) (lf 6510288969)) (node (lf 9445872513899808129212) (lf 9076843038133824847960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3825410057) (lf 9297978751853001097240) (lf 3825410057) (lf 3825410057)) (node (lf 1614019) (lf 100063074844726) (lf 1614019) (lf 1614019)) (node (lf 6510338079) (lf 8781587002582412951560) (lf 6510338079) (lf 6510338079)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3441021) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 123155772080156) (lf 15503646887) (lf 15503646887)) (node (lf 59928551710789) (lf 15033303136) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911047) (lf 1153051257046138902) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888517) (lf 954870335466537012) (lf 24740957888517) (lf 24740957888517)) (node (lf 99517816152213) (lf 1008893185466564638) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 1130531060959739942) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 9076734940747651481668) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7822230218758660702340) (lf 711652306961285144) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564861) (lf 1135017065582231598) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 1130538762373087342) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 9076897090125446414440) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850667668) (lf 9298077831044803428376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412670170696942895236) (lf 963870383332311094) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345474265) (lf 1153051256106614792) (lf 141302345474265) (lf 141302345474265)) (lf 3408193))) (node (node (node (lf 4764803079) (lf 107212584779800) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 10603560990) (lf 15637717129) (lf 15637717129)) (node (lf 130306155323589) (lf 1130512367248523272) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 8781713118765142343716) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480971) (lf 138546787147840) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508519) (lf 112155286831148) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 140754334187576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928128694) (lf 8781587036667273412678) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118207768879251) (lf 900803493190008856) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 7896026217641687826484) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 6124994647185017716744) (lf 2056415) (lf 2056415)) (lf 3391763)) (node (node (lf 846763051944411276) (lf 711654507326717980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259987013) (lf 14227767360) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 9076861010750892507148) (lf 1990885) (lf 1990885)) (lf 3440973))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 7527091324072197799966) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1513271052884082760) (lf 140754333827084) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1135037413930598604) (lf 9076689898154307928120) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 14228676692) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1008918473160097836) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076770979996205891734) (lf 1130533262130511942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693418338057388088) (lf 8781623070961850581072) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7896026205551489900678) (lf 83570400280600) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 532543) (lf 112162266251316) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 7674728314962298044424) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 6509813789) (lf 1134992876326191132) (lf 6509813789) (lf 6509813789)) (node (lf 57729796874249) (lf 7822338331533634011208) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 8559964871516177481748) (lf 7047258181) (lf 7047258181)) (lf 3440987)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 85769423683612) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 138552156323916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274567) (lf 7305658333195195957270) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490135177) (lf 1134993975838007326) (lf 13490135177) (lf 13490135177)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130537656955863062) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 9076897063737167347768) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 1135030264486920288) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416639129) (lf 1008906378532012078) (lf 12416639129) (lf 12416639129)) (node (lf 119311441764553) (lf 140754334580840) (lf 119311441764553) (lf 119311441764553)) (node (lf 210014640652350) (lf 1153051261475323992) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84628054252196339615170568) (lf 954846689523925016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 15101321431) (lf 8560262102494514708488) (lf 15101321431) (lf 15101321431)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 12416508069) (lf 8265096193911231774748) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 9298122900026426048596) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266164902) (lf 7674728330355460833316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 12215148598) (lf 13758472331) (lf 13758472331)) (node (lf 103915996881045) (lf 98960341893164) (lf 103915996881045) (lf 103915996881045)) (node (lf 8117540287063797563540) (lf 1130538757541249062) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1103514964915290292) (lf 1153040265016705092) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830433718291) (lf 711652308303462424) (lf 47830433718291) (lf 47830433718291)) (node (lf 2056381) (lf 14362001454) (lf 2056381) (lf 2056381)) (node (lf 778323) (lf 140753864188020) (lf 778323) (lf 778323)) (node (lf 3482023) (lf 1153052362329145452) (lf 3482023) (lf 3482023))) (node (node (lf 237595) (lf 10201464856) (lf 237595) (lf 237595)) (node (lf 12027736542807803314182) (lf 13422362688) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1013431976714764496) (lf 7674584201973245181964) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (node (lf 15637880969) (lf 1134993975837818910) (lf 15637880969) (lf 15637880969)) (node (lf 8707854109071898132676) (lf 1130533257969762312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722712109) (lf 7969876236634862157862) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 14026924173) (lf 963880282359513160) (lf 14026924173) (lf 14026924173)) (node (lf 93696104730989123407855654) (lf 123151745286188) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1130531062973005892) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986913385) (lf 8707836089169320017990) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 963853888912719896) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094074909) (lf 900818886352961588) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 7674584199774221926408) (lf 1728667) (lf 1728667)) (lf 3277079)) (node (node (lf 8117414155484147122316) (lf 7822131141761518780444) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535120453641) (lf 16912449600) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 7674584203072756809742) (lf 1990887) (lf 1990887)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 963877533110681628) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 25841409253391) (lf 8264961087021922041886) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 1130504671472320532) (lf 15101206733) (lf 15101206733)) (node (lf 16040935654) (lf 9076734934150581715000) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161207443) (lf 15033172035) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 16912449580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 1130538759688732742) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 9076843033735778336848) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301653) (lf 7379508360984463310872) (lf 31337759301653) (lf 31337759301653)) (node (lf 4228243487) (lf 123157382692916) (lf 4228243487) (lf 4228243487)) (node (lf 15101305037) (lf 8781532959386884407304) (lf 15101305037) (lf 15101305037)) (lf 3162407)) (node (node (lf 4362313753) (lf 1008892084880785436) (lf 4362313753) (lf 4362313753)) (node (lf 128106595147973) (lf 116561655005256) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 7969822183543728963604) (lf 7315693605) (lf 7315693605)) (lf 3408225))))) (node (node (node (node (node (lf 155659) (lf 3178857) (lf 155659) (lf 155659)) (node (lf 1297089471254331416) (lf 7527091322972686172188) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 119310502125705) (lf 8265096218100487585864) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 8560226080294565445652) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268778631) (lf 878300893987373086) (lf 10268778631) (lf 10268778631)) (node (lf 11142328850567594852366) (lf 954849988058808350) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430150867) (lf 1071941933398343700) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9002983986652628320312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004497941) (lf 16912769148) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 123152819290156) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973401673) (lf 140754334384208) (lf 5973401673) (lf 5973401673)) (node (lf 1711436585126035516) (lf 9076870055333542608976) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 48929945346057) (lf 819738699360550936) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592313) (lf 1135006070466281524) (lf 4362592313) (lf 4362592313)) (node (lf 14832803997) (lf 8560181037701221892104) (lf 14832803997) (lf 14832803997)) (lf 3326247))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 1026919682161262724) (lf 7822338307344378200092) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443753096) (lf 1008918474234003532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 8560172038198548529174) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 13087146028) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726246480931749908) (lf 1062939682415673380) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852679221) (lf 8560181070686570725444) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626117) (lf 7379400274593406222360) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 117653516058670) (lf 499755) (lf 499755)) (node (lf 123709622493385) (lf 1108015258624950299) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105596) (lf 1153056759033544792) (lf 2105596) (lf 2105596))) (node (node (lf 119309428007063) (lf 109961363914776) (lf 119309428007063) (lf 119309428007063)) (node (lf 117111747322053) (lf 123157516910646) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338129) (lf 8781695088973470040072) (lf 6510338129) (lf 6510338129)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 1008892085954936860) (lf 12416508041) (lf 12416508041)) (node (lf 100344237589254090412032012) (lf 1135024762163953750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257865) (lf 8707800041680603316260) (lf 15638257865) (lf 15638257865))) (node (node (lf 112710479093893) (lf 548928) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759956) (lf 1135006070465789996) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 1130522266074546232) (lf 1761367) (lf 1761367)) (node (lf 974935) (lf 9003074065242245660740) (lf 974935) (lf 974935))) (node (node (lf 47832447049751) (lf 7895918115857467949080) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 1008923970718318638) (lf 1466539) (lf 1466539)) (node (lf 1827037) (lf 7305550239107557474312) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 1153056760912593012) (lf 3227913) (lf 3227913))) (node (node (lf 1269907) (lf 8265105198911463276568) (lf 1269907) (lf 1269907)) (node (lf 963880284776317062) (lf 1135017065582231616) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 86868935163934) (lf 15771984011) (lf 15771984011)) (node (lf 8707854109071898083468) (lf 140747891343368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 1153051258119880742) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1712269) (lf 13690830915) (lf 1712269) (lf 1712269)) (node (lf 135802102669479) (lf 963880277192015916) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986683961) (lf 9076843028238220197958) (lf 7986683961) (lf 7986683961))) (node (node (lf 100615985488007) (lf 83567179055128) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 1008905279020466228) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 7674674271766769500168) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 105014031999119) (lf 85766202294300) (lf 105014031999119) (lf 105014031999119)) (node (lf 57729796874309) (lf 1008923970718318656) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 8560262105793049591822) (lf 1925283) (lf 1925283)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 9297978754052024352796) (lf 417827) (lf 417827)) (node (lf 114912455598217) (lf 963880278936961096) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 8781695095570539806740) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370119) (lf 10940039198) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282405043) (lf 1134993975837982750) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 1130494776001740822) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 9076843020541638803512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 83418980840614172431630340) (lf 963886881576763476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 12080021550) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332377) (lf 1130538760896692312) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104664527037) (lf 8707908156658962727000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31337759285257) (lf 7822239225953552613400) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 954863182198341686) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 1153030365385375752) (lf 1826911) (lf 1826911)) (lf 3457325))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9298077833243826683932) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1153049058022850582) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 98960543318068) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9298113863140357341214) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237829) (lf 1130511269750145062) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727329169461) (lf 1153030369411907652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641530511650192507012) (lf 8264843990133075312664) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516123) (lf 963880277192015918) (lf 516123) (lf 516123)) (node (lf 1008925627905638600) (lf 140754334613612) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 17249042656) (lf 1153051262549065832) (lf 17249042656) (lf 17249042656))) (node (node (lf 119309428007049) (lf 7822338305145354944536) (lf 119309428007049) (lf 119309428007049)) (node (lf 8412670172896167502018) (lf 8265096208204882935862) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345490649) (lf 8781713103371979554824) (lf 141302345490649) (lf 141302345490649)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 878288798956634136) (lf 1006706695) (lf 1006706695)) (node (lf 1908901) (lf 819741997224263710) (lf 1908901) (lf 1908901)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448981879698046982) (lf 117653516083264) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 1008906378532012076) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1130534360702631992) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805189939383) (lf 1153052359644790852) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 84023517546408279848181766) (lf 83565971079192) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224227824150015983770) (lf 138546787516462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 7969660047360073564168) (lf 1810587) (lf 1810587)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 1134990677303492632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1646665) (lf 1008918473160097856) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 8781623033578455236620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 85766403784732) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 8264952079822667284510) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192781) (lf 1062934733606715404) (lf 62128917192781) (lf 62128917192781)) (node (lf 138554371817700) (lf 7969885253729721565240) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1543675923) (lf 112157702848579) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 13690830892) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571270) (lf 1130522267014070342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7047159865) (lf 9076870049835984470086) (lf 7047159865) (lf 7047159865))) (node (node (lf 6715326495144419672198) (lf 954846689523777560) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592311) (lf 7822320306140008218676) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 9002839845076273135624) (lf 6241820749) (lf 6241820749)) (lf 3244321)) (node (node (lf 999903581552459918) (lf 963856087935975452) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259970569) (lf 1135030259721961536) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 9076861011850404134926) (lf 1876069) (lf 1876069)) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 954848888547180572) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 117661435084876) (lf 119311039013001) (lf 119311039013001)) (node (lf 15369543845) (lf 9076870022348193775636) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253513) (lf 954870333990141982) (lf 1253513) (lf 1253513)) (node (lf 16308953267) (lf 7896125284738862252062) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1130531059885998102) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 1153051259327840312) (lf 1990771) (lf 1990771))) (node (node (lf 99516339626131) (lf 117655261069379) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543129) (lf 900819985864507438) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 1130537662458789992) (lf 6510288921) (lf 6510288921)) (node (lf 9335178535360133824700) (lf 1153049062452035672) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5972893705) (lf 900803493190172696) (lf 5972893705) (lf 5972893705)) (node (lf 1630403) (lf 1135007169977516086) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 9002947931467330224136) (lf 778327) (lf 778327)) (lf 3506479))) (node (node (node (lf 4630814725) (lf 3473789) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 10469900316) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 138553498501216) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781959) (lf 9076870023447705403414) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 963877534721294388) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573461) (lf 9298167906335885885470) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 1062940781927301158) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 8560262135479863541828) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7822230220957683957892) (lf 711652307095502872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548467) (lf 13690830894) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 140753461534830) (lf 761939) (lf 761939)) (node (lf 3293443) (lf 1153055660595642472) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 116558433779736) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8412670172895966150788) (lf 9298122883533751631926) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345474257) (lf 9003083039456151584776) (lf 141302345474257) (lf 141302345474257)) (lf 3440961))) (node (node (node (lf 1543626759) (lf 900803493189935128) (lf 1543626759) (lf 1543626759)) (node (lf 1515657) (lf 954849988058644510) (lf 1515657) (lf 1515657)) (node (lf 114912724033677) (lf 1130522262853320712) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 9076861023945032040484) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 138551552344128) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508503) (lf 524332) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215052822) (lf 1130512371275055172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1112522164304265398) (lf 9076734941847163109446) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87421443301511) (lf 918817891967926296) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 7305586267904576503816) (lf 1826971) (lf 1826971)) (lf 3195157)) (node (node (lf 990878240020267148) (lf 7379409283991684235292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 40136939708425) (lf 14362001472) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 1153051256375050252) (lf 1876163) (lf 1876163)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 100066161770526) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1513271053890756680) (lf 1062934733740933134) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 138554371768524) (lf 8560226100085774745656) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12013707411) (lf 14362001475) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1135019264605519916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 1071965573368102982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693417238545760312) (lf 1153040265822011472) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7896026205551422750854) (lf 1134990677302951960) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309039) (lf 7822338320538517733428) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 7969876220142187741192) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 4362330137) (lf 819740897712652316) (lf 4362330137) (lf 4362330137)) (node (lf 57730333745161) (lf 8265060189303468556360) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 7674584206371291693076) (lf 7047258149) (lf 7047258149)) (lf 3490139)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1134992876326354972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7969930299079227113608) (lf 8265096220299510841420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 7674674279463350894614) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 4496818220) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579221) (lf 116558836432926) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 1130538756467507222) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1153055657374416952) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 138546787516483) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 109955995140142) (lf 12416622745) (lf 12416622745)) (node (lf 119311441764505) (lf 1071986461069115419) (lf 119311441764505) (lf 119311441764505)) (node (lf 210014640521278) (lf 9003083083436616695896) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462613) (lf 963853888912883736) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 9298059833138968330294) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 8707836055084459556872) (lf 15101321375) (lf 15101321375)) (lf 3424565))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 15637733541) (lf 954848890426392604) (lf 15637733541) (lf 15637733541)) (node (lf 59929625501773) (lf 1008922872280514644) (lf 59929625501773) (lf 59929625501773)) (node (lf 1908841) (lf 1153029267752779812) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 12214362166) (lf 112710479093899) (lf 112710479093899)) (node (lf 134702859460757) (lf 918833285130780716) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 140754334040102) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9298262528114529304756) (lf 8707908145663846449220) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47830836387863) (lf 7379409281792660979736) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564851) (lf 15033172014) (lf 1564851) (lf 1564851)) (node (lf 778315) (lf 140754334679156) (lf 778315) (lf 778315)) (node (lf 3514795) (lf 9076897092324469669996) (lf 3514795) (lf 3514795))) (node (node (lf 253979) (lf 138548666662936) (lf 253979) (lf 253979)) (node (lf 98531217821732469624815622) (lf 954873077803057216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942040) (lf 8560117989505461846028) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279761125512) (lf 86865713938462) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478765) (lf 8560172046994641551398) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1171593) (lf 963880284506996808) (lf 1171593) (lf 1171593)) (node (lf 93696104730989123407855638) (lf 7516717100) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881943) (lf 1062957274601717828) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913369) (lf 8781623065464292442182) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 1008889885857513496) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107765) (lf 918833285130879028) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 8781388844198808289288) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 1302559) (lf 7895918118056491204636) (lf 1302559) (lf 1302559)) (node (lf 57730333745223) (lf 963886874261880896) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 8560117990604973473806) (lf 1892547) (lf 1892547)) (lf 3375445))) (node (node (node (lf 1188989884648439812) (lf 1008913529384468508) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049810471) (lf 819742001116659742) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101206729) (lf 1130512368053829652) (lf 15101206729) (lf 15101206729)) (node (lf 16040935654) (lf 1153035866164822072) (lf 16040935654) (lf 16040935654))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 1008922871206674476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 140750777180230) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8781713142954398154832) (lf 2072701) (lf 2072701))) (node (node (lf 48929945346069) (lf 7527082313574408159256) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 12080513076) (lf 516143) (lf 516143)) (node (lf 16980386013) (lf 9002893888271801679880) (lf 16980386013) (lf 16980386013)) (lf 3211559)) (node (node (lf 6509797401) (lf 7379508363183486566428) (lf 6509797401) (lf 6509797401)) (node (lf 119311039013063) (lf 117661166649416) (lf 119311039013063) (lf 119311039013063)) (node (lf 7852564549) (lf 8560117993903508357140) (lf 7852564549) (lf 7852564549)) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297089473536049176) (lf 100066027552796) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 128106595147913) (lf 954873079682203720) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 8781587009179482718228) (lf 15638241477) (lf 15638241477))) (node (node (lf 1122439) (lf 86865915412510) (lf 1122439) (lf 1122439)) (node (lf 3691421747) (lf 963857187447767070) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 1130538756333289492) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946257) (lf 9076770962947600744504) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190542357) (lf 16912449603) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655861) (lf 1135030259721961516) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 1130531064315183192) (lf 5973401625) (lf 5973401625)) (node (lf 14020088509751603462204) (lf 1153052360450097232) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1677893641) (lf 7379517368183718068248) (lf 1677893641) (lf 1677893641)) (node (lf 4362575929) (lf 900819985864589366) (lf 4362575929) (lf 4362575929)) (node (lf 16980353229) (lf 8707754990291166740488) (lf 16980353229) (lf 16980353229)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 7896125283639350624284) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 9298167931624653324364) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 8560226081394077073430) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 4496818222) (lf 11476787339) (lf 11476787339)) (node (lf 64325524332597) (lf 7896161313535881281566) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 1107975676205760539) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389566549) (lf 8707755023276515573828) (lf 8389566549) (lf 8389566549))) (node (node (lf 117108525670533) (lf 7526974227183351070744) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 123151745286190) (lf 499739) (lf 499739)) (node (lf 123709622493337) (lf 1108015261108060268) (lf 123709622493337) (lf 123709622493337)) (node (lf 17249042656) (lf 8781713156148537688168) (lf 17249042656) (lf 17249042656))) (node (node (lf 101715094446217) (lf 8265042148516679974936) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 12214730806) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510288977) (lf 9003056017858387312648) (lf 6510288977) (lf 6510288977)) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 9298167905236374257692) (lf 15637880999) (lf 15637880999)) (node (lf 100344827939109294114947084) (lf 1135030259722092640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 8781587017975575740452) (lf 15638241481) (lf 15638241481))) (node (node (lf 918820095354028164) (lf 1597504) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9002839869819446395028) (lf 100059853537324) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130531062167699512) (lf 65426915254343) (lf 65426915254343)) (node (lf 974903) (lf 9076861041537218084932) (lf 974903) (lf 974903))) (node (node (lf 84022336846697872777953286) (lf 8264852997332330070040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466523) (lf 117655261069358) (lf 1466523) (lf 1466523)) (node (lf 1810643) (lf 7969633025762309292040) (lf 1810643) (lf 1810643)) (lf 3260681)) (node (node (lf 1269899) (lf 963853890657894424) (lf 1269899) (lf 1269899)) (node (lf 1035937878814244998) (lf 13690830912) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827459) (lf 8560226075896518934540) (lf 827459) (lf 827459)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 1134990677303123992) (lf 13355786375) (lf 13355786375)) (node (lf 128654337392778) (lf 810734798640676894) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 140754333794312) (lf 1712209) (lf 1712209)) (node (lf 110016382146554406048989228) (lf 9076870032243798425638) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1712265) (lf 13691805772) (lf 1712265) (lf 1712265)) (node (lf 135802102669463) (lf 1008916274136809516) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 140750642249755) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852597337) (lf 1153049061244076102) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171532423) (lf 900803493190025240) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 98963563216948) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 7969822176946659196936) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 855771350710796430) (lf 900805692213264412) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120437257) (lf 117655261069376) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 8781623034677966864398) (lf 1990851) (lf 1990851)) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 900805692213428252) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 9298122893429356281928) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1153049057888632852) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 10603749406) (lf 10268778629) (lf 10268778629)) (node (lf 12148170899) (lf 109961766567966) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130504671606538262) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 1153049060304551992) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 86321931657363) (lf 1008922877850550356) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 963869282075574318) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 140751985139800) (lf 5973385289) (lf 5973385289)) (node (lf 9445872513900345131228) (lf 8781695132953935151192) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48929945329673) (lf 7896026202248525037592) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 963870381587300406) (lf 614467) (lf 614467)) (node (lf 6510338135) (lf 7969930263337716285448) (lf 6510338135) (lf 6510338135)) (lf 3359023))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 116558702215196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921925) (lf 14362214486) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257831) (lf 8781713111068560949270) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 900827139937992756) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 963857189192777758) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1130512369261789222) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 7969930296323065118788) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7822122132367603810436) (lf 702645112269930520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417835) (lf 1008916274136809518) (lf 417835) (lf 417835)) (node (lf 1008925627905638552) (lf 1130537662861443182) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162371) (lf 9076870068527682142312) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 7896125281440327368728) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7822338331541218279556) (lf 954863184077553718) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345490641) (lf 9003074032256896827400) (lf 141302345490641) (lf 141302345490641)) (lf 3350935))) (node (node (node (lf 1543577607) (lf 819744752580083736) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 86865713922078) (lf 12416491657) (lf 12416491657)) (node (lf 130305886871693) (lf 1130504670667014152) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 8781623046772594769956) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215988393071165446) (lf 123158389325888) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 31339772796967) (lf 100063074762796) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 1130537659237564472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805928259798) (lf 7969930297422576746566) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 87421443301523) (lf 819738698689380376) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 819754092523339828) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 8781316786604770230280) (lf 1827027) (lf 1827027)) (lf 3162383)) (node (node (lf 103914386137229) (lf 711654505984540700) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 112157702848576) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 8781695091172493295628) (lf 1892581) (lf 1892581)) (lf 3375437))) (node (node (node (lf 11208417415) (lf 107212853215260) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 810734801861902366) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192777) (lf 1071941932861472780) (lf 62128917192777) (lf 62128917192777)) (node (lf 130307833233612) (lf 8781541992974418231352) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3422740499) (lf 112163273179212) (lf 3422740499) (lf 3422740499)) (node (lf 135802505322663) (lf 954875276826345516) (lf 135802505322663) (lf 135802505322663)) (node (lf 8191327264458147414166) (lf 1130531063107223622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1693418338862825560) (lf 1153052359779008582) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7896026205551489900690) (lf 963853888912736280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362592303) (lf 8265042163909842763828) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 9076626821371245559816) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 2080612377) (lf 1008892084880769052) (lf 2080612377) (lf 2080612377)) (node (lf 57730333810761) (lf 138546787516480) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 1153051256509267982) (lf 7315726437) (lf 7315726437)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 963856087936139292) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 123158993305676) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1153052356423565332) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 963877533244899358) (lf 13490135177) (lf 13490135177)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1062934734277804054) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896947) (lf 9076870042139403075640) (lf 7986896947) (lf 7986896947))) (node (node (lf 117108525670547) (lf 1135024762163740739) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639157) (lf 12214255662) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 1130538761970434152) (lf 5973286937) (lf 5973286937)) (node (lf 7449862207) (lf 8781713147352444665944) (lf 7449862207) (lf 7449862207))) (node (node (lf 5973155865) (lf 918817891968090136) (lf 5973155865) (lf 5973155865)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 9076734907762302648328) (lf 6376054815) (lf 6376054815)) (lf 3195187))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 138548935098396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 16912449648) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577781927) (lf 7674593222366639472676) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887797112474035109892) (lf 1135014320561684532) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973625493) (lf 1134993975838375966) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1071947981182058534) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980596) (lf 8707836088069808390212) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822230220957885309060) (lf 6641539518842936737816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548459) (lf 1008918473160097838) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 140754334629998) (lf 761931) (lf 761931)) (node (lf 3350935) (lf 1153056760107286632) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850651272) (lf 117657945423896) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1630279) (lf 9298167919530025418806) (lf 1630279) (lf 1630279)) (node (lf 141302345441489) (lf 9076870015751124008968) (lf 141302345441489) (lf 141302345441489)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 1908921) (lf 1008893184392396830) (lf 1908921) (lf 1908921)) (node (lf 121509793800333) (lf 1130531058946473992) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941613) (lf 9076870031144286797860) (lf 1941613) (lf 1941613))) (node (node (lf 86871016292486) (lf 13422362691) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633258023) (lf 116553870213164) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 972885277557686299) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805122822326) (lf 1153035867104346182) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 100615985504407) (lf 10200907800) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389140541) (lf 819754095744565300) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 7674521149379438624776) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 990895282651873428) (lf 7526983236581629083676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 48933703852103) (lf 15033172032) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 9076870017950147264524) (lf 1876131) (lf 1876131)) (lf 3490125))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 7822239229252087496734) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 123709085556937) (lf 140754333843470) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584210991) (lf 8781587028970692018232) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 14362894422) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 14362001452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 8707908152260916215888) (lf 2072827) (lf 2072827))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 4228309023) (lf 918833287546896436) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 8560172030501967134728) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 6509813785) (lf 10469359644) (lf 6509813785) (lf 6509813785)) (node (lf 114912455614661) (lf 918844282663174216) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 7231952420594004721684) (lf 7852630117) (lf 7852630117)) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (node (lf 10773348927598900822020) (lf 109961632350236) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560226109437932765320) (lf 954875278705459276) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927751) (lf 8560117995003019984918) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885804043) (lf 112163272884268) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 117658348077086) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762089264516544363790356) (lf 140754333909014) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880275) (lf 1153056756886061112) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 5829873772398985314328) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717040857240) (lf 112155286831150) (lf 101717040857240) (lf 101717040857240)) (node (lf 123709622509769) (lf 1071986464089030764) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014103650366) (lf 9076870059731589120088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119307280507029) (lf 1008889885857677336) (lf 119307280507029) (lf 119307280507029)) (node (lf 97926090784102505085681668) (lf 112162400469046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 8781623031379431981064) (lf 14967038111) (lf 14967038111)) (lf 3522869))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 1515687) (lf 8265105201110486532124) (lf 1515687) (lf 1515687)) (node (lf 51132458639373) (lf 9298167936022699835476) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161895) (lf 7674737337554715590692) (lf 7584161895) (lf 7584161895))) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 134702322458773) (lf 12080021548) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 1130511270958104632) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041811574325428) (lf 8781695121958818873412) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447000599) (lf 7526983234382605828120) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564843) (lf 16912449582) (lf 1564843) (lf 1564843)) (node (lf 778267) (lf 140753998405750) (lf 778267) (lf 778267)) (node (lf 3547567) (lf 1153055660864077932) (lf 3547567) (lf 3547567))) (node (node (lf 221203) (lf 7896161310237346398232) (lf 221203) (lf 221203)) (node (lf 12027736550504384708614) (lf 963880277192015936) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1153045214564942032) (lf 8781478918390379118604) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 954846689523949592) (lf 4765048839) (lf 4765048839)) (node (lf 3154485291) (lf 918821190502826014) (lf 3154485291) (lf 3154485291)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 8560262118987189125158) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1712271) (lf 1008916280780783688) (lf 1712271) (lf 1712271)) (node (lf 93696104730988573316399126) (lf 138546787123244) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 1130533261996294212) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986913337) (lf 1153040265150922822) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 83570400264216) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094009373) (lf 12080119860) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 7305658325498614562824) (lf 1663131) (lf 1663131)) (lf 3375389)) (node (node (lf 2080563215) (lf 8264852999531353325596) (lf 2080563215) (lf 2080563215)) (node (lf 48933166964745) (lf 1008922871206674496) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 9076626824669780443150) (lf 1892515) (lf 1892515)) (lf 3391829))) (node (node (node (lf 9740205143286557491204) (lf 1135014318951071772) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 900806791725056030) (lf 34637770711055) (lf 34637770711055)) (node (lf 123159329734856) (lf 1130522263658627092) (lf 123159329734856) (lf 123159329734856)) (node (lf 1958122) (lf 8560262128882793775160) (lf 1958122) (lf 1958122))) (node (node (lf 1220629) (lf 1335408) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 116555749425196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 140754334302278) (lf 48934106603545) (lf 48934106603545)) (node (lf 1711436585663037532) (lf 9003074071839315427408) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 516127) (lf 8265105214304626065460) (lf 516127) (lf 516127)) (node (lf 15101304989) (lf 1153029265873731592) (lf 15101304989) (lf 15101304989)) (lf 3227943)) (node (node (lf 6510092317) (lf 98966515908636) (lf 6510092317) (lf 6510092317)) (node (lf 128107132035271) (lf 123158724870216) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 8781478922788425629716) (lf 7852564517) (lf 7852564517)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p25708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b542f086950cfa17343268e46898f0e3431184c7077942b68458e490dd24282855c4c50da542a60048019214f184425783b2a14b12c40974f9f8c3a061403f874b0e921ebc3fb880d0f06190c3428f9f1c8d428e7d987c6a143095471c44dd89ba1e1284fc4b3057204ca84ec7f70f05426e10583d30716190c3428e471f3e1df43c2882b0f5e20043df87cd07420ef48408659098a392c2e686310d2a1b3a7cfc20b045e421c1668e4b0c623e7c7cd50998c4e0f7c0ca903c89bb1ebc3e6903289b3137426c8560a12f40144025095832a0202849c66d2123178435a44f5871617f424a83a289e713cc2a784f4a11f01cc7e2508d892e0e8a845c611095e405a7b4c3931ed1000e027814b000601fa844c17f00fd421e16c9076a10b1bb43738e3905723922841c029004a36ea840c623099a0ef283fc7f70e910bf631a806707910bee17d833d05f9015602a81df02913ff61048ffca0ef082c83b507d8efe1d4640d8750a0f713841e45079841608b4815807ea0ef187402d822ea0eb0e541e15073841603b40bd82d1045e052c3c0907190221d6a165c06d078d0b1e1658335058d41be2bc906d8b3616ea835c1590b3e13c2834c11d0b0a12f2833c4df07851afe20586070c9105ce1ab835106a62b120b7c173002a05ba35cc5790a4a16ea33ac6bf0ba61ae205ec01b017a3dda338c6750ba219c2832c8350f1b20643c650638d521aac5f150618e4a170282fc25f0509417630a8224895312a42b0467b8c9e19ea82dc6990d6d416634c90578c221ada0f6c339066616740f650558afa1c92829c38d0c86414640288290f8a0eea821c7af10191dc610590330f8e1f2c41587f70ee21e0c10f8307045d1e268218788843b0824016826f0439413e0798132a09b1bdc39346d78d321aea369c6d30bb61b5a821c831107d3e360e18f8d0ac11c4e08b90428b8719dc38945c18b8615142e0504b908e1eb619887bb0f59412616e904790821e9641187a4a08b0e4c30883b50b0a12dc7a350438b0a3d1a820c6d10d9e0bcc27741d98382076281fc59d0b7540f6819903ba042020281cc053204540de169822e802f005c2f550358c4e40ce1c683ba9e470e4c1d8800b08553a6e74d86e90dce3a1a74dce9b0dda3c8a73fc38d00be0ef236ec6df0dba39fa818c045025d40be105817f05b201e4816c22f20571a043a0502980fa409e3b8902590561d0a80fd015203e01f23ecd0050fb1408e1c683bb00fa40863e2901f90521d0280ec49d107720ec41e87dca037127480cc8330fc3208c3f050178726104401d83b28d3f17ac37c869f0ac140561c6820b0ef61f1411786c90779404e2078648a0230dbc1c4500f9066208637887398e722082806c3570e01402e2b486fea0130e2c1d050078ede401641487c4a007082410e49d5941e27540fa8924a00318a4324469b8df21a6a7ffc38b0be60f941d0469b8d3615827fec2a90bea00c410f4ffb8d661c427fcc0f3025d3db61c08f6c8e331b1438c4ff786c2199438241eb838607aa7a7c5650a1216a2389c5730cbe3d3a09bc6f70e221c4c34c860b0bd504c6098800d026d3fd602283ae8e67001c3998730879701c41e54ff39e961fe23aec8230eb90f2e1ca84eb0c6a0f2a7f8c60707593fbe2fa821c9f9f0e547e74fed896614ba7f5c4df07913fa631a869905ce1b5214ac29506993f9e14682f69fcb01140994fe381e605c27eac3951fa93f861c9820f008e00827efc4850ac13f7641587549fb7185402383b08f831fdc3e04fd990561dc27ebc6990da93f5627083fd07893f4e1ff8fd18c5a3f227e7c4e107fa0f223bcc4df0da91cde39b87789f9b0084056c1c701593f2e1ca83c49f930e541e34fc5872a3f127e3c01b02e93f1631c83c6846f084411b447788ee16ea7e1c127022e00827e0c113024200827dfc5e10d6d075e2c281d69f7b0e541e54fbb872a18e41e54fb9842218e411b475790221d5a407c81b101d1e7e2bd845c8e7f1cfc3cf4fb78afa0d9c7dac6f70e253ece41587be8fcb20f43f24fb190621e223f5c7ff0fd51fa639c87e89f5b07047d64faf8f821fdc3bb4fad8b163eaa403c7bf1056201a7d5c36903b13ea6354835d0e053e9e40b868e9f4b18ac3244fa38c0a1adc2ed86489f43173c3684f9f8bc219e27cec5cf0ba219e27cdc6310da1205e41d883d10251cee39d88169eff0d7c7bf4f999e9620b27cac35b1f293e5e109821506993e562bb86a90e053e4e1b68f748ec320c43b04f919ef60e227c7c35706a62baa7c6c0fb03d53e2e3d9879b90621e6a7c4c397073215827c3c4fd090212827c2c48109a53e0e1ab83710cc23df27c0c66104ed3dfe2bb86610e093df618886a907121c047bdc82f0f653de61b2811b1e8d3dde0ec81d506ca04ca7bac28705b93dce18d81b49ee315dc3814f6f824606da7b6c1c302ae07aa7b5c6050c913da630883b29ecf1dbc340c8290ef519fe33f85d90d013d964238f6387121ee639f87b89ec319dc363871a81170c6c045815b03693d7e38f8f5d850a210c3c9c8190f253d6e33b8f598b321c7a3c7c83d0f1d3d5e07980209eab070c0f64f53890a12f27a8c22104b93d3e3478705102a20be418882e9e9b21143b4c7ff0ed13d2e41e883a9e9320ec41e87b08e7b1cf43b241d7838204740eb4f478382075a04dc09b036d) (q (ReplayFast.packedGroup 6 0x1cc43038e3b005641e47258625205d41e60418e430c0e38ec1f58e410e8e18b41ca83cd20cd1cc63a38e430c5a1cc404148558e8e020c1e68fd11c851d1e42a87468e9f20a43a7485584ae390a3d3c01b01ad1d1e71f80831c861d1c72083df0f4d1d1e72187470f4f09646ad47479c7e172471b805f1c72020c1e68e4307aa42c471d86070b8a37d40c687470c911d6625785308b8b181c2e247478c56392c314864e8e630f3432446298ef620a43a080788b93090c72145c58962425227ac83d0f4e0cc20a4c75b10221d1a041ce430106052412b807100ce01cc6ad804b1c6e38e470c818305a20ee471d802b00fe1d243fb8783216d0ee631685c8873f0e7c80b8e3a8293390c041825702910ab617286d28293096471f8d5b09ea05241218e371c7e39046ad804b2131052671c804b029201bc0348e371bb642c40c98627071a41e403f82810e961d2472387af0fee18a43e68783077a193c86184c51c960b3433e85e10da905268588e390096386415681491c6d0ab60c190ae829338e470c818321620e340258009002a01ac6ed81df00f61d0c3a281491056206c3df876d055a04bc0e482050b421cac72642ad873e42fa0a4c62f071a012c3a1874b0e8220ac3d788290f7e1cc43e687592102392c0a4840f1c760ab426290b5091e0e8c2e29032855b1d2c3d787cd071a0ee20a4cdf501da01ac6ed862f0096215415680070d3208c436a8967098a032c0a444f59c7e012c84e806f1c6e356c0bb84f50001427684e8e3ea16b37d485a8e490bfa126c1d150b58c0a1a6435d86b50daa0a341b382c0a15f01fc815901ea13b06d470c81771ab638e402590b100fe1d243fb87832182407e16890c289871a6436844bf897e151c26142ad9bea38e472482c7055a25ea041c0831ab60964721501387260eca7f5c58503a9328e41487588e1b0b44117439f896212cc1cf8e3a8c9f082c32746238c5a0e54201907a8bf317742ef80208bef0e3416c90812186115e84e87ca889b115c22685608b93181c86e45c780fe009c6fa44e9872a18ac2018fea85d7187c81940839c860bac04144c7814e099a1cfc5fd1c910bbe02984c685d717242e285f9217239041758e4b05de38dc02884e90e921fdc3c1822f05a64352177c2eb1c9617e485c8e41048e1b9471c42eb8b8a17e485c8e410b920bac71b805109d21d0c3a4882b0fee1efc3c1822f059a095c8688e3909d640b470c42eba1a617e485c8e41033200043a1882b0f7e08442f685f70bf218b41ca8ca3194219241fd8e3b005617f472486990bd6194c1cf86d105d60bbc1a6439f8bda171c38686b5091e19c4216839e8bf338fc86a85f9216a39022fcc5c5219117de72285f91c760e4c2fb862d219917de2e28e3f00a617dc317862b1c6e392c85790b1203d17de0298e450bf238ec2fb8e490bda404c72090b30e961ebc3e684c71c961a6431150b3832a0002311c5c70b8a1d2c3a487af0fee1f343c183bd2166131426486231c6d433e41588010b99424625b82b90d7540de15c86d7830e37d227ac74b0f5e1f3481a40839c8613d4848808321a9193e3129036810742e472086d70dca392a040c64f0cdd0006040800101051b5e85c8e410c5a0e5486d8e3700a213a43a1882b0f7e436471c86d7219d43761fd8648a1b7434c85c8e410332436c000804f010638643a184eb05e620ac3df90d0a1b742e472084e90e8620ac3df90d98c5a180c3758e4d1c9236ec324848f07f638ec86bc38b00560e8a7f1c19d1fc542468488e42a12b0e4c84a50919c7e424486ac2571c71424602990b51c8242c403e874b0f5e1f3412190351c6d420e848866a9b771a6438486b48c471b541798e1889eb390c7228623217239041218e3700a2435471c84e90e8620ac3df90d71fa20fec71d838b00560e8c1d084f5092e1b5c24784411c9237d47258dbb05720b6401e8e19033a413a36bc38b0dad13a6316839519463284040807d030a063c011802b210638646fa8e3b07f6181c1d983b10792121425a844d09d2158286bc05104161d0c3a4882b0fee1efc3c1822f0b9618947258fd107f638ec36bc02b074613d424b86d71c920ae46fa50d5a1723904028819901021d0c41587bf0e921fdc3c180510dca392c85b82cd05a243442758e18a16f082c1178621216d434e1238e38a1a318b41ca83c90daa0fec34c8e3b21963922867ce3b219b0fec1e35025a04a1efa865c02b09e91b5e01583a309ea123c72486050dad42e6316839508060f1a311ce431c7e188c85c8e43219342c481c50c79c92431634c86cea12b011484a50c38416189c11750c1848638da85fc48f09620e8c71d50bd871a42ac1de50bb89c61b4a858c0230056009c6fa8e3b09620e4c3039095881e0eca816c20b03060b4481680808c4738fc7228e41216a38e431182471c6d188e7208e3f00a60e3431390af216242d471c805305ce42543158622a16b014c1c681990dca1bac0408e4b1c921d2c3a4862b0d321ebc3fb87cd0f0642cc71b90b505e6386426483bd2173187c85bc67f1c8d42d61c686d51f361314723861f077942ce1c6820b0c4e08bc1de82cd098a1b52858ce190992061481dd03b0779188e313820b071a1d0c3a5882b0f5e20043e683bd098a188a857ce3f1c82014c72584c70f8a20a43a090948d2b1f2c84e822c8c47) (ReplayFast.packedGroup 6 0x38e4041805b045e052417e90948cb31d9432c47ab80661d223b2c14904aa1d923c2c6331f911dee0338fc48ecb020c0a4822f05fa392c3718e3885fb10141ca84df05f9137626e90c2873f1d9419887ff0f550ab614c8132845f020c1178e410dda17dc71c422f9c7e0524041822f07a642b471d422f855a052471f83a31c6e42841cf80830c360e3437486e31c92392c72684b30d3242e4722822f1c321c343c287af0f9a20341de8643098a1a143aa8e46845f0e7c0a481a90106186c03180f309c608bc3aa88291c8e2014650422f84160e343bd87c5045e0ef416684c502e11d6e0798ff90042030c2c4842908c10e7e0a480830bda17cc1cf42ad8bee0ab23aac6310d9d1a6e16690aa8bef09540a443b38c360eca156c2ad0cb10f0e3768e40855b38e40418e3f02920ab41e98e3b211642d2156ce39010638fc30d82ad1c320e8c71b820b0dc6392c26e822f059a42ea1d9c38d20a10e8e1208148855b37d471c8e3f02920ab41208e368743425c32142ad8106186c1c681490bee1c343748e4b0efa1e14724882b0f5e422c3df880d1c7617cc019909b0746391424790b91c99052e6518804817b162405e41499ab6020c0a483cd07da0f841fa8e3b1c7e39041c9814b009601440278e371c3218e483d414b9ab6020c0a483ed1c760e4c1fa8e4107c238fc1e6814b096201141d985cf0c2239241e184df215d052e6ad808302920fb471d83f51c820f8471f83cd029613841c990b68297356c6fa8027055a020c0a483f51c820f8471f83cd1c3203b40bc869b098a137c72583a102961d6c408878120ee423c71b469b8106356c0a483f51c820f8471f83ed1c760f3434d8e4b0eaa01cc71b8629210d1d560418d5b02920f8471f83cd07da38ec1c983c48d370e4c34ac63520cd0ab671c8d5b02920f3404183ed1c760f8471f83f5055a39021ddc8310fbd0ab61c980830dd21b8c7248e4b2152137c31a83c88293356c3aa8e3700a21d5471b86950d360eec1568e411ab6131404186e10dce392c7248e4d09d61a6470c81491bea42148488e3b0be600ac7cf8e450c161c2435b4755847e1a6a0a4c1850d32020c01390c1029203b43a1874b059a20ac3d78f9b0f7e1d544068e470c321d2471d88551c8a17bc650c6850c8521563088dbb0e12123c82c829902191d261c585f321191a5634d83bb098a0ab47208d5b010638fc1c6861b00a60ef43e387c5105620a43df87410dce39248608df501061b8472590911c7617cc015807f0a220e8a1ddc69b055a39046ad80830dc21b9c7258e490d321b5c71b861d00a21d2470c82e71fae3e6c31a8e471c7e1a541c68ddb00d23f8c6fa83bb21811d2604186e11c961b9c72486d71c6e01440c28749218201fc6fa802b212238ea3a4c0830dae38dc30e874b0e921ebc3fb87cd0f0641dc1668fd70c6a38fc400c38d217d1b5e31b82e51fad1a6e156865990aa39022e3c0711f7503ee34d856101f6123225ac0731f7512a625a84a887430b6484c42ad8106356c1d084c5055a137c72584e11c321b8c71c823f1c6e421c16c877b0f0220a440887410eb605fc00143a19ab6171c1d080512131192e105828104590e861d090791c32171c6ad80831942192c72586db1c9a392483981a501e612cc15c852f026604c433a85b3007a3eaa325c3a1055a41e470c80710b8e356c17386d721910e8615690791c3201c42e381a51ab6020c3a1874b0e9240ec41587af0fee38dc40087bf101a1e0c105861d045e0b347f181711bea003401390c71c960e5404186c30db6393472483a11c760fe485343a181060e2c2f983a10b9a190c216864b0cb239143059042a18f01c47f18df5010618d43a38fd707f2392471d85f1093642761c583a2a0f3356c83c817f219141e604187490fee1e0c81d8e37210e427483b503b847e171e2e38e38a06f082c11745c78b8e0ab2386c20b0c3a1c322e3c0830dc6392c31a90c6855b356c71f805320f2020c30d838d055a13141de87c510521d042e387cb0fee1e0c81d84e32192392c36d8e49047e38dc105822f059a40dc18f503b9c32356c71f82ad098a05fc81d44c78ca6131a81dc0830c360e346ad80532075171e0bb81ab0b8d40561b3834c855b38fc83c90cd1c3206941568e4b1ab6014c041861b0c7a1b6c724823f1c6e405441487412192061c6fa82b901e612cc2988fe5083d43361568e4b1c7e41e46ad80530bee426611f8e36855b38fc83c82ad05ce1b4a36bcfe30dad1a5610582eb05021a52156ce3f20f20ab471b8e191ab605fc70c90c901061d243fb8783213241da864c0011ab50eee3a587af0f9a0eea83cce391ab6014c041861b071a41e426283bd0f8a20a43a08193000141e6041863d04ba41e471c50c781061ba486350b98c1636ea42ad0b90105052602790c102922152860c027031e01fa85fc4c9077942e63768e38a16f01c41e250b58dd23922858c0a50ac142be36d8e4aa13b426472550918d3218448485099859a1b4a84ac6e31c9541e637486e31c92392c34c86370d9d41ce6fa8027030e01fa821c7090cd540be3a590430c85390e812807e90ab03b40be814a8c4701c43114747872a01c427583c88e63016c83945c98c5a0f1e1ca83c681071d1c721862d01060f341ca85c9078f019c1e345c98b9238dc6ad80510e8e390c42a80711c32))) (q (q (ReplayFast.packedGroup 6 0x374c01290011c323c044c38ded12f6405c77450238c02402280bcf390c4200cc8118db092f718b44bd49878c4200944c34e199e72090c7318621049a39540198db10c52374c01290411c32407c80b50518bfe087a821c19500fd41061e680331b6218a46e9802520023ce403e87431f6639048208ec69c831804720504187f63ba481dc61f203f009481c50179dd237b431682caa00300cc6d880510486398a3abc75702193ff60ca8f188c53095c7498ffd1e72090c7318621006636c4028824d1caa18a411682811fff03646f64629806636c401486289ffb00cc0c98db09c6f41fc03e4e198c4201444c3c28100fa40ac116497b87fe0b2a492c61f00a600948198807a04201ea3c2d009100e190a3bac05b05a240da3b8c7e10a851d6e2a284f08e6f054c07e470d9ffe3c622e4c54f0b75125e3e18737043d106624b909c882313241eb83bc880b412c38d4033a08200cc8008f18806700cc2e48411080a105420c8ec71dd23c0479587c50f8e3ecc01780e11ba5172680f875b1c2603846e981cb0066062412580951caa249415481d306ca25ea019c0dd1bda015c3ad8e130b923c043b882551d261dd476380330496395430082a9043e1dbc34082591e56187438683d3045a38c477482810d4218cc79c47758ee20954749903b20851dc61e680dd1bda015c3ad8e131e32096479583dd0c3a3ba4033825504963a4c72a8ffd0ede1a0411682810f0a3ce22e4c3cd0ee23c641f783d71e561724774477184b209547958e9307ca40ec763475b81ba37b401b90011e3206a43b88ee9072a019c20280e701c20964120825504963c046e98f2b1cc63a4c72a80570bea00b44c383e51d8e39342588f3d202e0ebc15585d70eb6087c3ba8e30930f1dc4774806720023c6420282551d26090473182591e56039c78080dd1bda386479c8e3709c238c40c089868ee3410431380dd1bda039c78080e11ba6016412c825504963cac7498e5507b217d40168770a003096412a90011e55261e09c824104aa025404c8e6305f63a4c16889869ecf1cc471847759ece1c323abc7570ee9410e12c8f2aa0830904731503ba1161ba479e503582360d942c48f46a03f095474950018dda3a4a156c035213a087c24782ac9fff1b9c79e4fcd879a0fe41fe8ec71e021a2471c47a38c3a08b2232c7430e823f64340821f200608b481b83590542097c1ba83310f460b7222fc45f0a92119271fc61b07b240cc3e490050f5220147e6417b9c7e00ba0a3c0ed02f6051a400c05d10013fee1a6865301453f960798fe49feb0a341604ff18d8a26da3ecc7d920653fbe25b83b48147028c1094feb891e14ba7f4d0050f893f8e19b81d885c30b840b84ddb80b61c321d0d0330d120e82017c02f1bb53f6e34c87549fab12c48094fcd88e6190c2168fcc9f9f00ec30383b09f9b17b41d84fbb851e03f27dccb3b028a2c5a7d5c62b21893e7e85183bc9f27155c22e4f818aa216ea723c1e90a9e391a7bbc1f117753dc62ce81e89c9b12dc7b44e4b80ce3f2a724c0671005391e0f381e9067a0cfc2a880fd1f99391621480ac9c8310ec8044e3f900e38e271dc61b206538e62f986429c6f18cc14b4e198d120a045984df58fb211d222bc4570fbd376e21d8ffe9b7718341d8494786660bda41ec0b9004120c67ce9000905716747aa48298afe0d940ec48238afe0752068c0d120fa08b240dc99f128e07c449648198c720a5a401c62d052d032e065873281f73e2407d47ff8c6e41023fec1c11eed1fde1b08f80845f0e4c11747f58356427a3f9c38d21011fc602f901e8dbb1b6c36e47ef84123fba3edc6f71ff51c662ca8718843f082410f41cd837607323ddc3031f25078e0de81e28457082c11543bd871a0ef2116c20b04590efe1c683be8f570fa43d547678f761d9a3a9c7ff0ea51f5e3ff87fc8f5f1ffc3eb474b8f5e1d2a39ac7f70e691f2e3fb87ca8fab20643ea479d90461e72397c8310e5d0cc6418833081e320c407847d190621f423cbc83d0f2d1e8641e87a08f53206c3ed476d90361db2145c82b05151d36415874c800f20a400345cd900617322a1c7f30a851e5e3f785428ea71fd42a1472f8fe2150a198c7a906610a2e3cb828a81e31d4c07840078e5e001a39ac735000d356e384860b212532860e08fea90ab18cc83a42eb80b20baa408c57f207d203628c906e8fbf017c86142ef87be0bba165c395059517ee107905c843b17ec10e47c580be40d23b2c3931fe91d1e0388fd48e230e4c7f846a180e23f3a07ec1c501f9099e37c86a08427084c133442b872e10aa0e9c1c103a507560e081d483b707040ed4225841e08921d7c393075d0ed61c983b48e1f1bdc38843c98dee1c3a14bc3950791085610a8296891b0e6424641e9838607a20f3c1c303cd1c5637b87148cb30d8c7b843b187260ec21d6c393075917de31a8746898f084c26343c580e63ee21d1c3931fb508be22a83b08107020c71f822f00be0e8c71b4245890a13b20a4c14f0041020e0a4824500c60e540418e41080a13841e24083848a020c37686e10dce38e47258e4909d63fa21e1c2b5069909160a485f700ca386432c805d1c7e18e47e48083048a38e40a48e190cb2017471f84050785196632c8245829209142fbc5f70ec91d261f487488f7f18d47e44765810638e41e18e191c6e) (ReplayFast.packedGroup 6 0x14c70d47a780a20f7c313807f20420ef2203c4071c911e8e81380008957151c25580fa83a300f409a81c103a215823abc0691ead1d26313822c8e2f1aec35a828d20291c3630987c8842b03d410a46a1856e089234ec0690f4e05d226ec5f500521d0c3a08fd90d021fbc10f87a306b2097c26e461980a201f22f6c1990001137630e80510f4640dc143837506621e4414244db804e4304812874889af0b3426e44ad8532087a248c5e10d7509fe2fa80290c3a01343a187411fb21a043f7821f0f4640dc143835904f609fc23ac4f50f0e09da065c74119461a043a1820b0eea0b4407685cb0456032c0a344738c2a1242228d027043d0ab630082ac88971a7410a443f80820eba175c3f91fa905ee30a8047076903be30d83e1005217d407740d1805601fa019c67f006502c62f085d10d7500ce2568e63006637b417580b0806703447958f390896114472a85f50c3200cc3218689202d02c611f8e92806702c4718844b08e6374c79c80d11e5618640198db1101641fc23a8ded00d205ec0198db108e6374c225843e895b00cc6d88f3900a2112c2398dd3130e37b40688f2b08a239542fa826d202d0bae0688f2b08a239542fa80b11c62112c2398dd31e7200cc6d8804d08ea09b43a08f01200a0bac77486ed0c721a8478c4475804a013403e445188a208e473144519e72034479584510d123c0422584731ba600cc6d88051130e11d2228c4ad1e32114483f880b089611cc6e98f3901a23cac30c80331b6238e43218ec70bda17c40238f3d203e12bc7748fcd202511460588e31089611cc6e98f3901a23cac30c80331b621144025817b80a2014c73180011dd2135c780868902f63b1c7fe84e107f2206226bc639006636c43508ffc88a3112c0198db108e6374c012807c8163112c0198db108e6374c012804f211202c472a80331b62013c22584731ba63ce40688f2b0c321d0c83f8fb310161144780901f04da00bc77485ed0be23b1c79e804709ae3a4c3768f191f9a12bc80944d78162092472a4451816239542288f19095b034479586ed1c7d1246023901288a31d048028681006636c4027844b08e6374c79c80df1bda0bac4c38ee91cc6135c1fe8fc4816300cc6d8804f089611cc6e98f3901a23cac2fa826d1e0202c477484510e824014175847581be37b2228c44b006636c42398dd3009e0094844443f804a10d671b880a84db009430c868901df40bc03e40b181a23cac2fa8209006636c4027844b08e6374c0128f391a4a11d478c818500fe1d0c3a08fb31fb21fbc10f826904da1bb437380b11d8e0fdc22840b187161064804909d086a10fc0588491000e03bc15887990f2e1c5c27a4451806636c422584731ba60094228807e88eb0ff40198db1009e112c2398dd3004a01f4228c7410d02135c22584731ba63ce40198db11f9218e406f8e63130e37b2225c0d11e56136c718844b1caa17d4256444b806636c426d8e31009e11cc6e983cd01a23cac1f98f0107c23ba41fa8f1907da3b1c0128d291a4e18541d180470896114480984750962384c0bc80791f961d0434084d689b7034479580331b620fcc78083e11dd20fd43a38f18895b11cc6e980331b62009402784ad02fe01e2256c0331b62034479583ed1d8e0fd478c83e11dd20fcc78083cd08e6374c0128d291a4e1d0c3a08fd90d02087c26b84db095a11d42258fc90b9e176479144ad88a212b41d687650c22384c1578f3c89af03447958f3900e601b426b44db806636c40688f2b07c23ba41e68fca89af398c3d48dec88eb136c26b856088e7034479580331b6211cc1e683f307c20fd41f68f011dd23c64763804108aa11d41d183af0bda173c3088e55091e12c43508f3d0052384c71882af02f203b42e3c757043d11ce0198db108e601347ff44738b8e034479588091caa17d42398f390c3200cc6d8870d00fd171e0688f2b101239542fa8f390c32171c4bd870da0fe202c321868901ca3c022e3c70d1dd200cc6d8804f00a238c473181951e3213842e3497b88e600cc03e8db0901311cc0198db112f6384c06c8ded009a202403f818d1c7f0924749480981b220246f6497b807e083c239870d1dd20e5479c80d11e5618640198db112f637b4050806d004203cc718804f00fa41fc40580db1e021a2471c86431d8e17c471f8f3c92f700cc6d8804d08e601f4404c0331b6201340688f2b1e721d0434082391cc61ea614087a288e71c3477480331b6200ac76380291caa185423a84731e0111d61fb897a88e703447958023006636c40148e5500563b1c0138e131c7e3cf42f8870d1dd23ce430c86890c8620243d4847308ea10b41d183f90b4e3c6271fc6150f930afc112470d9e7203447958619006636c41db8053206640e43e48023005200ac01387a91caa3b1c709870d0c2a3c0434483a108e638fc2f8842d08463cf425983b49fa305e403f470d81a23cac0198db1005200ac0138e551d8e384c30a845512f60ed420484b70e190e8630c83a09c9b181c205897a9c330114726497b808208ba314c2ab20a1034679c90010c52374c12b82431d26398c3108e1912f637b404e828101a13d9e0388fd092f70f340198db120823ba4036880312f6131478083e707e23b1c78c85c50c463d9c7095041806636c41ed901781be3c0270ccf390486398c0198db10c52)) (q (ReplayFast.packedGroup 6 0x31ae1078039004131a60e281c718d23f8463542b7838a070402182b7035604b2878c40921e131ae012802b18d543ce56d89e503e6293a7dfcfbf0cd9187e30f90389e47180c791866e98d300a40128c688e1b010c38650f1895e0eb2077c05301dd439e02983bca18b0afc09a50ab87260e5421042e585ca1b42403c8070fe54226306840920ef114c1d8506780a6066403f45f9838a071c2fc47a38f460872810c1c309e54006027817900f11f6e2c183670fb502a62c280a90142158419d81d89fef3eb401e8ae69f1f058c0b380209f0716440dd856b0e5d3dde35786b10bd505a61c0859f02d207aa608c5db0b9e1aea607c425083a18b47de4c098702055c0f34c038b3e05640f44bfb8b3e05640f54279870205940f3427584f20c9413a46598a3a19625faceb11b220f547684bf383f22132547c365015e1f22279ca8f177607d427989a494430da438744f3951e13cc5104b2f8b1642aa573c58b218928865dd81f915ce28845978bf318223eb47c18c12965f2b9c60880af01862fd43318b2f1826162c1b490c521fa075c07f8b6f180a0ca61888328965f2b9c60880c317ea198c05783530ae61c1441a878d165e2fde1a990c697e72b945b74bc58e523cfa35ec60b0cda178435e4bc38b1643f25dcc541085e127a5b6c11d19412b961b290e6941f159c7e28ff689e72a3c7bb84f291b7165c84444f3977613cc50f477ba0ce1c1232cc11d097513ce547859906e2283c5dc84f309fa1b144f344f3951e0dc42cc84f30e3a196442346c182ba06d232cca0f06a20c447b144f391b6196436086c717fa2e5c0af84f3036a1dec17d48db97722a3c1b88599141e13e429089e70d821b143638b9915ca2a3c290848f06a20c441b890ff0afe196446d8c0f16da2fda46dc8db11ba3eb48628119021e067c05c82fb046200824f3c71d1c92279a5dcca8f06e21664507835106222ee429385211eca2f0a5dcc57f177211ec06185bb1046154408c811d20ed2ee65dc836903ae2fea5dcca8f06e2166450783510afe43dc2cd8bb9023a30245f98ae3178643c48794bb98cb202540db4a0fa1fe2daa4f3c311200124f636290b48cb32a3c60190ff13ce0c6414c8599127a07c45e28b871c3620fc420882f0fd219648108bb8927b2a3c2cc837f0602283c49e8e1b1f1e3d9287fc57f1ef1279e601829906022a3c2be90fd06fe16647bb8a0f13ce24f41a99024a1fb046c8624c0398062a3a87dc0c31f59300e6018bbaa18b0da47a34c0396d60d441b883010b320e243d88f4b0e3a1b1c18d8b9697ef2ba4547837107122dc43d9882f1e0215fc35490c5180e43ec5fb4bc39786300a5b6c66107121ecc4178b6d0e0143ee08e90f98186075287bc7250b7943d62cd85210b7543ce7cc90c4a1e31aa43558c08a1df1e843cc50ed8ad23ea2715c25f0cc602d413b4de99c56077c6f450a7a14e20ca7acc37f1eb143ae14d84f4a1d302540744f5b86f63d6a873c11b03a5265623689948923182c248866ea1cb15cc38250e384be11d2870c6c7050e412c38e50df8d8a43763788e490e39411e8238720a1a702bc86950db89ea1e1c13950d988fe3c0a3cac7690f29374e2bc8dd2a1ab111c29e85a8a1a703fc0e950d18aca142c2d450cd8c26183c38a50c98a161282863c25f04ed431633285730e0d42ae1b48fb48f1715cc7fb432b86d2075a194c6ab06a642ac3d9838906560ca413b82b10f3a1e2a855cfb10f3642aa861c389217f0ca415850b981fe127a85bc095063a06da85ac48109fa134a857c3530cca3df2856c59b0b7d42ae13b832f056102063058080904f12cc298473f8e7e209a853c7e10941428e1b98388a1430dcc84fc5951785426e362909986e61c7284bcd5509a542567a590938b22386a848c6c70de1423624084fd0d8a128441d871ca1130dfc5e1508580e206d2840c47b0af616ea83ec6770e3d41ee2a88460a0f310bc24e507788c241ce22e906f8c1a404a833c753106d1eee36487baa0bb1ecc1c450518e7e1f8a7c8c3571f221c0a820c287205f1ab45014db18ade1bc46d88702a04f0e247bd8704a04b3d9470d4d299a52110a5dcd0250d461a9c2bb83630e0a2ef409184bd0a9e16ec23d8bb8a04b15e42be8bbd0d4e2f12810c4f90a42149c5df8bbd0b2e05143648f84a02b0a1c501c35d202927f630883b0927b24f4501831913f9121e24380fca03f3e444ea4bc38d8a1c72510cbc3141e07e45105017905a3ea280ac2b10f3a20cc38150018d561bc27ffc59b0a4216f27fecf8108c13f5609182c49f9b19dc4ca4b6d8d4e1aa45b64fc5906e3e9e3eb85a893ab15bc7d449959f4e1c7a49ec9d5132a07ec0f8893c932b26540f78a7e9eaf16747b64bc383e607c45e04bb99786197c5dc4f3da0ca09ca79cc79305053cae31a90749e4717643244f19907e20bc7d44f018ade1a9c3814ee98d4e1962763c1291e8d3a4e3328a489cc73e643814e558de2392639c88409c7f1d4c4224e378fc21272718c6cb0e39386e1bc86c70e39374e2cd8dd29c270d642b680b51bdb042c0e64dd38a3216f26d8c739106535563f588449aa718d41e34d298f5e20da692c42b0ac1261e25e84b9008a36ea4bdc4b30ce9202652c80b513c11f262bf81d88f5301c47e5405b8f52016c02f805d1aa5016e3d48d5f00b635523d4c04f00a2) (ReplayFast.packedGroup 6 0x1d0c7d9909d2196123c8628d2080d7186c035408981be31d2035c06119ba001c1e6802b207101860178d0100c203946364061805e3404003840d18b21024684806b1906063c0308ca5038e07147f0802507ee33c4029840b1a26186c1e681c300fe1d04340900521ce20042628c9700de32d43ef82cd049206dc0b7406b80c23294023802f1a02001c2048d090816344c0e281c10dce348425b90c480c300bc6808007081a31640128061190601140178d01000e103462c80250816344c2048d0900d61b9c690406b80c2320c0178d01000e102c68984091a1207140e084b7026a0ae4032c6ed199101860178d01000e103462c840b1a2617d41fb8cf100a6186c2048d09079a06e486087410dce1bb437090051a42332469390e71002131423286d71969001e0178d01011200240358cdd2042001c63a806d00c201a46788c59192e0f841ef8d131a12393430385c5215231b48098c831a420934012848f01da05e465280558bfe0abc2e3400780ca32d4810806b19ba0224025802f1a02001c64b806300e2316467883e107be344c6848e4d0c0e17146368025049a095c065400780d633740448009005e3404003805518b200a40128ca518da18541174055805e039c6804007805e340407280890096021c62c817f00f21d0465181df00ca04e40648075196a40840358cdd001231b404e80070502347c31990750cfa13142e88055029a03b41688c8319920bac12b8d0907ea344a032d021011201cc0328cf118b20f841218d1280d7070c2798089001200641a0834700d631641f683d507d6344c6788d090c5a027c03882571ed6332417a8d210dbe192469385d30ef101ae044806719e20f4c0354089820631b40448d13005e34040e281c70386039c06f8c5918ea31a4279809d009a0f841f683f519e233746848fe1194a17d42fc80451906061c0e580790e861d347ec80b7043e10b41578d2103c318448784103805e03946804089805e34040e18fd304b233c462c8089048632d40178d011fa633c40e1810309e5050e1ea90328207040c12c8c588207017c0e281c718d20f7c1ea8d0919ba171412b8fe10c0e032e6528c8306720d1c66482c1031a01e43a187411fb21a04314864f1a42349c34c84af0d7502267268cdd07aa13ca035c2591a2500be035802f01c231b2035c02f18da02240208393044e31d40358ca503723164014804d0196027c65a840f00fa09fc1dc8d128197316467883db00d6329401490390c36189c2e58d12813f07140e3821100e60082044c06b194a337430080350716119c2a6855f08b6089c63a8209005e31b40dc81c1038e038462c83e7009a01f404487430e8a3ecc7ec876d018e408c84e821f007a10dc21783591906124c15081090216040c399809f08ea09dc0f08787040a16943cb40898c0200d4814900280d700bc63684670abe07140e0854d038e00fc03580cb011232d40a18cf10456325c0318c590f8a1f343a582490002064c664422b828602240178c6d0272089c0708074844f00bc06c8c6c828701c40338c590096325c0658089196a0934689861d205a092466440cb811232d40a1804b044e31641ed83f307ce0fc41168cf11a2633746848c9700da171463a8c83004e094480080cb1991089e0a1806719e20f641298d12828700bc636803f041e07140e38fe1044e0082044c1c5038e02240a18c5900ca08ac7f08227872a33741e78cf0828702240e281c707b60f9c6788cdd00e63f82044c08900960194039806f18b233c464b823b047a332468981830c3640f2044c02f18da071c01f81c108ce15342af81c500d73f8422d80c6805f022463a8411005e01ac65a402f84da00bc086c24d1a2500be21d8c59004a014403e8741200a1a043a18fdd1f66089c136808918ea119c2af854d015e11840e28339038e070c31e861d005e40dc66e8fe1074605ec0368069091e33c42118c970f4e0ef415b84af0a52051409f81431906348438a894b0d520432136c43b18b2009404481b9194a0fec68983f30bea186465a805104da137403e4619811201ac63a43fb87f6172e1218cb487f7329430c8cdd07f6104621d840f8b9631621fdc43b18b20144012808918ea070c03e87410d02401427981c307f6103c6788d090c4e1f7c20883bd059a325c262869c8c3310ec62c802507ce39043e182430e96186465a443b8112037463a422b838a071c635408984563164233855f0a9a02bc230874f00ce33c421d8cdd00ce33c40e1808909e63f3c1ec8d12887710ec1e7808917e11d3e1158c5908ce157c2a680af08c207140e081c721fa337421d88e30e9d43f60e090fd10e6238c05a88a08e9f239c5118021006e072c64145cb87b60fcc1f38cf11a260ee466e422d87b60fcc1f88cf11a26188c684422b80ee050606480cd815e119c074400784161d3c340822d045603342e58141000d17e62fc8fc8a21f07040e1910d142627640fa8928a21b443454181ef133144360fd81f11281442e00480d6a21307cc54051078bde190a035c1c7038601ac06b51058aee0d8c38251038f1a1eda852c1c50382429281dc3db20751e9e65a8c9719e23324680862707b640b234dc681200a1f7c34d83bc8993061426487a6a0ef183401d840d20ed44062f185d508f219ba87ec1c5038e0e4c01d802090cb219443e81ef1131)))) (q (q (ReplayFast.packedGroup 6 0x1aa43804b0595ce3fdc09942a39f620cc415182728abf157c6138b070cc6311a2afcb050cbe157a582cc2516093f3636484fd0de12d567e68b5516c93f36188830717210b7e1bc904705bd19e62ef85e50cf1280e356856f0212280a390c5950e4109f6143827c9f7f05a45f24fb9967a19dc6194faf827e3d327cfc61d206d09f6363827c9f0b042c35582b09efb18b42f54f5d8902127a5aac30b16a92086419831310413d361bc86cb20920a823d6c7ad10721c02763c60b1f7d3a6e7ca8e859f32427a726c577021640ba0bec287107e21043cd87a50e720ac416e817d0de139062e786b69c63181435b4db1807e00f416048cf8d8e233a693c35304e505b60b682c89a4317d410f4d1f801204ba689c045058134263698e9e8daf088436b47ed86ce1acc2c187148ecf1d9c3f64d01974a2f5c18489b8984b199461244d38a6a134a36ac5e10bb21b52678c73b0d19337683287009993183c33647218d961c8239ec73d0e3d32d6242851b0b020e9425c416582ca05840104ca58b023f7a651c6991f421ad264bcd55099d320e245856098eb1a9c3834c6d8582184c162472380e205c2383c36104ee41943834493851a124a33ec37d0f1e19f21bac11f0e4509f61ba8f4b0f4209f427a4c6b8cee0df47ae82e0850b0df433b828498d318d43684c598c6e1b4239ec73d108912ee2ac854b09752fc629d83bb09412ee6028903694430dd47b049258bba178c33c48cf8d8a2ec244cc3d31b0121f614682f4859f406437f427b859e09ea40cc83f0541202631586d0900312342b0440586fa427a159c2b3069909ee1ba82d304f610123f9c06302e11fbe7a68f588f9b165417047ab89fe3e120b3c16703d11e9e14780f305811d3e1ab87028e9b1b1c566474986aa0d4c4f7427d84fa1c6a399c65704ed04de7c481368e47088416342178cae1c24139821705851b5e08f82c08d2b151483d467d84da0a0a0a4c15502911966330825f04e518660a7848685b71474242906884fb0cbc13e82da8bff1a9c2888db08bf70c2c50545f98d6a0b12254c581095117461b7837114c5172e0578bf68b8f0d1419b82c28b4b044401042678522099a2afc66115e515362b98577145114de1b8836d14f513761b7836d1635136e2e985cf0da912b602083b48957006c0b844a9874a116a053c0a704250ade2c282b689270e041a644758f1a2fda205c3650815119632f90e488970d947a3443b86fa3f3221bc557095508b61e9822c82df0f640b744198c3a441a054c1c10151105e29b8bb8882b0f7c83344118aca43221d0c3d9074102f600580bc85c30df483e42518b1e09420c7c5ff031d0a2e2428658837f0f6c49240f981f20b82078c1bf01e10836106828a855b166415642a186f20a82207c05f0e9110361f590ca8817161476342eb808a0baa200c3950d290ffe02e87f287fb0d5c7be42b59d361b6c37186e11d0903d615a80f4844f184411343fb8b1628821fbc07310310ce602385fa85af167429385bc856f3d1c0ec80a11f850ab61bf871c85431654718427f81862db2136cf4b0e3e1c6c29f82d709e9094e1b281d684a313ec7c2424f86e63f3211ec3571e0108ee02284a920dd08be2c481d8845b00ac2f9861b045a01fc3a187411f66401484e84fd21cd08b630d802b0be614442838f9f213903d607a844a84573ecc7ec82ac844f01147f741d18c16420a0dcc5b70e45063e157821e82df017c1d0416d84920b120a6c06901ad050e0f88bcc821b180401a810c802f006400b410da0123ebc801410383fe07e448f40ed83e6248a065c0d701d102de02290a4813f00f4074408990122a62035c89103e221da032c06503e207e443e406590de07cc4674061911221ac0ff889880730a047dc8a60805f180c3374007800e00bc680806b18b2100467884171a26186c20a8d09079a07140e180390f7a401440086e1192e349c376806319920b9c0d0816c8073001c0178d0100d6316420b8d13082a34240308cdd007232943008035079a07140e0909d0832123c6418037025e069c032406b80c2337401c8ca5006a001c1e6802f1a0201ac67880890826344c30d90388113018466e8039194a180401a8007079a02243a18fb3213a123c3a090051fb201ac67880771a12108486582ef1a42349c3028699095a1aea044c06b19e2014c0308cdd0072329401a80b7000d01ae0308cdd0072329401a8007079a00bc68083fd1a120224821806b190600e4652802f1a02001c1ff8d1307fa34240308cdd0c0200d41e6834b0abe07142aa855b0e863ecc7ec909d2012087c3f786e1091e0a6469381d118da02d406f8c75000e00bc68083fd1a1207040e1847d0796325c0ef850b13bd02260178d01009a0222035c039194a00bc680800707fa34240308cdd0c0200d41e6818f0196106201cc06119ba001c1e6802f1a0201ac01c804318b2320c04f8cf107fa0ffc6848d13031e1eac065c7c30e96000204fc06b007231640308cdd000e00bc6808053013e34242098d130c36032c3a090050285032e003806b007231640298023016f0f3403e409f80d6001c01c83b700c213e4126842080d70434003802f1a0201ac62c84151a12093c032406b80c233742f9820f000e0f340178d01038a07040e3802b00d633c41ca83fd00423424025807109b6325c641818500fe) (q (ReplayFast.packedGroup 6 0x1bec2ae86f90696154c2a5820f00b632cc6468cbb009e060c31a869f1f261b643098cad09be32e40688cb105a21d0a02dc05100b618d468b8c9d1bb6060c3c1907f01a2339439883cd07ea11cc68684af228103461f680d080b701441ca86fb0df2083c7c985eb0c26016c8a086d909be1be42a985590da213c202dc05b0df2325468b8cdb1a2a060c36c802b00fe137c3a18d0705a33ecc206405b8df2016c68b8cdb0db20fac26f8d0680b71be41fa83ed19ca1de466c4003849a0d241a182f504961be431d8f93000645248a38da1228a1b6476b84c500b60f841f68cd480b7092c6248c528007016c37c80030da2318a001c2d10006312a168c6f90da23272001c2d10306000c3f88ddb19dd000e37c87810f0641c483f800300fe131401586d919c9312e37c91388c77092c02d824d06920d0c17a86170c7632cc6268c8d195e32ec1f08c4b0e82401485e4c4b83060f8403f802718f21c3477a463b8496016c126863b0c62345c6318c9d19f60f846ed81830f0641fc398c07f0dd2009c69c870d190d18ee125805b049a0d241a182f50c761cc41688c4b192a1b4c64983e10b9e185c37c85530dee156426284ef077a1f1c7d986e919361ad4257848f192217cc86b47318c2e093412585530ab240dc3c0878320e241fc3e586d3098a13bc62b8cef1926314c398818318fa000c1e683ed229a335262bc24b077a0f3462483e1192a3684398847309623202624c3cd0496315c62583d30e623144624914d896211ca8a5cceb07aa319a8a4cc6319f60f546725147989a32bc1ea8cac917f1b1445f5145a28a315467683d519b145168a28c5107be33528a2c3d107d6314a404c6f91011450e25986b4a2831ba469c513f8c2a0baa40dc0ed103644fc0fa81ef143144fe54481fb13bd44f666986e31a8144ee27087a8a2731b4465d51378dc633ea341c6330d0544d637186e1198944ce2e786cea26318c43414f938df61be410783930c2a17aa77ac6e919713b5e30d861d195d3ab637686e119a1382e36d8cce9b4333bc66d83d518ad33862f985f119c136667c984c09b1b07ac2794d7f9afe3ab46c64d519aa2366476f83db1de936661ef83f11dad35466d08d9907ae36320c8ce0b1b4206446a84e0b833206347054ead9d5a0fac76f4d7f9afe36841ea8eba9aff0f441ef8d7ea1a3030c22f500f805201f273fc6271cfd307e57f8665183d3f564d8895f016a24ba041c0831e120aac73e4d1f802a347a7a9c5790a323d4a7d7c2871f5d1d3e14683191fa91bfe807874e864f142c35385730902163c86887f90ff60eec417849d0e061bfc19384330f2d209618183888fd71fac412512f8c5a41d2896c35106223d92825c25f20960b82853c9d50d5a429a0f1c37f03c5135636284d4845b014c11644158052105205ec1c101790d8e1aa83629f9f0ddc7e74375863a0dd230cc1130c3115362b4854c85af15e416b418f8062063a136c37904d91dee1ab877aa11b165484650e186f243824f3c37313cd44ae1bc8b12a25344a443581fd109944a60f981f710910a5e2708296a24f07dc44451259aea0f946cd512385863864160436386be0d8a890c0130012031a39bc1110e6d21fe43c86a710fd447e25782c4a23b13ec5df429780e20a5a88dc6390bd512b622c84aca1cb432c6ba90e51b3544661b38714a22f164484c5115867a3d52889c33d06660b0a888c58b0e294426294842286c70d8c56f510787da3aba249c1c3092543f61cc85e70bba1b4427650f18732179c2ee86d109ed432e8658eb507aa3b62877d0cb1aea43961e98d82a1970f841f68ea2a193159c2b28bc88e6f122c39b42c787460eb43b28611058d43163028609058543062b4856517c51436286899b0a062f72286c50d09f626724e1d0c11386140c61d50c18a1a13ec4e448eb8ad6159c2b28a2490031b1c50442918ace1594475428f851e0d2414888008093088402450a59b62031a289c513177d030606080208e6f0a3c39b45a5807a16924ebcecf1de20f846c749d393a6442450849d383f207fc4eb4103844e0b0a076c10301da040c49d81fd13a5040e100810281db07dc07650838c1a0eb2256c60d095927ce1aa835306ae27ca4dfc5150a02142c4df507d8a02142c5ee507b88d2283a833c5690ace2f42117c0c3045d1a6628a869898db144c2858bbc984315a42b3856518411a66285899a8bf30b1434c8c6d0bf141262b48357047a1c144ac8665135912ae00984aa9f9f165c0a281e29ecb0dcc7b2909e9f53179c2ea86ba8f13431c3c482e09bfb0dbc2cc835104be0b8441f88471f623f3c3dc8d2705360e22158d0ef056136f66de81cb1bf9134e2698fa899e333c4421408187f60204597504785c23e642325043850e3f3a81ec1d70d7540e630986b69faf1a6435b85cf1fad0a2e2c2828aa067183c11250178ce23c0a22dc339044a183c22d4ded86b615c46f64fdd9fba405a062c58902320312817cf65054140b61ab830313aa40a67bd9010a04739243794f4d8dc61a323d6c1451e991c861bc872084d30d6413482ab05361eb2810c0af1f5930963308c24a0130d4415850018cc20ff27f7cb7b06062e92062c0c503a93f86588830316353f7e1ab87049fbb0d7413ecf4b04fa14fc70d4fd39d3e3a7426186991c811a7e31a869e9f9f097c1ac8330984b) (ReplayFast.packedGroup 6 0x7ec42e460983861a0a20dc3950726182423e841a8d3f242434f88ef0cca229234fc65f0cc2227a304c60911b119361438e4c8c870a1c3d646138b3613ba304c6430d3e182430982590c991a7e30983e307d20f44304839504b2039c768469b8b3a15fc2de464d872a0e4c3268ea507de3a82326c3dd07ae3ac2309c60904b20e4c32686130c111a0e2ce85608ccf44a4432464d872a0e4c75183cd0bba17543218ecf07ca192476c464381ce1822309c0e70c263abc1e98ef08c270f641e78eb48c130e4c1ca86130c1218ee86583df07ea0fac752463787a20f746bb463392261aac45b461387260e541e685dd0baa184c87786491b35187624d82af1165184e2ea85dd079a0e5430e83d10c2518762ea85dd079a0e4c6ba83951ae20f743248d768c2b0fa46c2461387d219246c24609879a17742ea86488bf30fb444c45f18aee34a488245ef8b6616b47c445ed8a0224322a5c8e708da240a26bc51510c113262e785d90cdd12de02784b6897717d432144b78052060c03f44af809e201a22cc6b30e9d115e1b086610ad21c12032c5790b7501860328060886b00d484e441999a61bb468d405980b238ea204c0e303b10b9637c863705c90fe62628fea8767346c1d0c6db1a790d2e33b8c0085a319343428666857f1bec37c8395223508e6258911e800708e4124800283731be40dc422d8df231a20dcc63509be1b3a0c6c5f307da435a068c6fb0d05011e37c86cf0da2131416680468007000c126873080bf1b146a0405b8d8a011e22b8e7e800708b4001824b008e03446268c510496016c62986ed18aa138421a86f90991016e30e824b07a61b8c631805f0dda38e43748c5500b6317c2718fdb18b9017e1e9805f076505b6079819f02e10346023822d00061be437b820f0dda1b8c374816d0c261ad481c848f057e12ec16881b906960fb486b87bd0f861a043a580d109c61b4c36782cd0c2e18d45dc8cae81a332ec6438051031a03421a5c6fb0aba0d2c2a9854b19ca33541ca869e85a317cc2f782d119bd06e61f080530006011c11686ed0dc61ba40b686f90dee40e415f86130d6a123c0dc8c79195a009c0c68e4321ad06e61f080530976066430d913d09c6135c36941998dee1c920b6c6f90dee33846858d391a7a32e4271875500a21b3c697863519f20e840dc8d02808f08b41fc84af008e05b437686e91a1505b60b684b7033105b60b686ed196105b60b683e100a63e4c30b86ed0dc631fc686802700fe1a6c3a041998c2a1be437b86b482db06640c68c7e808f08b402386150bda3bd2023c4af07f23e4c30a822d0df21bdc2f886310c760cec1a4804702da0ce2023c615008e12c41da8473081210643748d0288330f847f488050dd234bc344903b083231c422c8d228be308b437191410c2a17b637c86f70c7512be30a822d0df21bdc257863b04961ba462f44af84961bb462a43f98c2a0e4c125822d0df615741a585530a96083c1fc8c530d3e10d63718c6287f30fe421a82d119e510d61fc822d0c2a0e4c37d855d0696154c2a5820f0d3e0b44371803287f308b4001843500e20fe42a98615041e0e4c2a586fb0aba0d2c34f86e31d5a343221ac22d086a3e4c30b8003195e01443718cfb095e2014405868120fe40dc16690bb19da0fd42f644af88320f341fa86e908e633b42578cf8886b3e4c168843519e61a1467b8631226d10d67c9861507261bec2ae834b0aa6152c107869f0c661b8c6998685006508b6001824b189e32ac1168cbf1f2610d466085f10c5a18cc6688cc7199a1fc47c9862d198e17e4405907f0c1233141fa90b28c1301c41fcc4e107f23f2a2fccf930c5a331c3c085f8886b10d41268cc6886b08b465f8f930496313c65583e1086a17e47f488048bf310643bc443585a2332c342868b199a334c661863119a21bdc0dc9134845b32ac21a8cc1049a331c2f9824b189e0f54313805120a6092c627822d198a1bdc1688ccb0d16334c0dc8cc2886b1bec37c820f072a10d466386091ef910d665580030496313c2f88cd10c4a0e541f685f90c66333421a8e390fe31a143bcc2d1199510d61f6802b00a210d22fcc6fb0df2083c2f582230fe117c637c84eb099318d4367400384961be41a1834905ea09340018c4f1956331c64780510c3a31246688c4b099232fc2fc880b0be241fc66080d10c6a061436c84df198917e637c8e3905a23e6c3bc8cca8be31874028880510161a04802907f0fbe0ef409f80d08993092c627824d198e312c02886fb0aba0d2c2a9854b041e0e4c30a869f19820ecc7c98631199a154c10783930a961bec2ae834b0c2a1a7c66080470496313c1268cc7189617c42648cce8be318742f886e702de190c6628cc30d0a422466544c98672154c10783930a961bec2ae834b0c2a1a7c660833b0dee0d243868c7b004e132466284af0bf1312e1f683e1197e330431a8f929893092c0018c4f19560144647824d198e0cec1a490870f0641fc62483cd07ea0fb41f08cc5197e330489f8339223e11ca624c6db199e1c3463d80271fa11fc637c86f70db640e46674781879a0fd42398cc5095e382a3bcc6851999000e12680030e631bdc3928d1a8c7712bc35a40038dc6000a168c6fb0dee332202dc6fb0dee1a146648c5a800709341a4834305ea092c37c800300b631a4631405b872a))) (q (q (ReplayFast.packedGroup 6 0x32a40968c67005232f4025864f0f0641fc64f818300f10aa663382ef229642a4688429180061be419d86f7069218141ff8e3082df416c25982c08287000c65486f705320aac1548d3d12f6322a096c0e719a604b412c8d1b227a34140a182411979050e0a186ed1a21050e0018ca90bea0bf467f816f1a6e18c4023412d9a0a096468d83d907de33fc68882fd227903de07b8f8d06663d1a060c4850a3212e203ec345066e0b0200cc01921e627bc0f88a5680d7004405d80c080c3004405f883c80bf14345ef8be509fe267a017c9d3152e050c514402b93de198c5224019803207cc0fc89e48033273c0ff8a4e802300442ee85e70056070400c802f083614842bf90ff1f521b3c02f8f570b3a18243aa8f8900c234e202fc02b003223cc01780110836148447b805f0b32231c017841b09f200ac00890ff0d8a279c458405f805e106c27c802b002243fc2908019118e225444b84951109014e36289e6805f23f401788c703f22242017c011098223dc01785912136231a017c01109821644015801908c60a4442287d70bda152c2d4402b805623f420d80110a4223dc01588fd10ee231c1b9841b0022149c84f883f105e01ac47986091dd22422015c8c703fe21da013d0b915cd007e3f087d28033102c00885d50bce075c21a8398802300bc47e841b0022006437b8609003e070409685ef0b56009a00cc0110baa00bc47e87250836179c01585310d6a166c00c857f00a500ae01788fd00221c9402f859d0055017e20d807d0af217542f380191f12135c35b878106920cec001805f0581014e3418876804f106c2be86090b7e007c2cd8ae7104e0fea008c05308fa106c28f80110726009c0154393883616b43928609025a1cc2008c01100a723f4017c85d0402231a008c41b0022182401785ad025a007a017c47d00220e541c9841f0bc60ef41cb802f165d004620d85250022014a1dec41b0a3e009c00f407d8386070400f40538baa179c35a841b118e21744798909062a1a9c8878ccf0bde3a72015c8c710ba07d444840278a4a167430485bf0afe1a0c3d640118c3a004439586090e49004642483cd072a214c47e884d08f2104c008851b22022cbc34f8eea802323f402985e30baa004428d80e51f5a19ac34f8db28023175400883930c3e00ac01380291c021a8471e4053924a0e541c98f311b723bbc766861b00a600ac03e87430e823ecc802818d07f20ef2426c39507262132429c3950726214a30ec3950726187447e885388fa213612b841e9093095c855451b8a3621bc0fe8852900f1644170480581ca3eb207cc0f9069917b628585ec8fe30df482547c38cc210ea3dec3d907e635c23d6c5d50bce1ad42ee86cf10f621fc3628f448f03106c2ea85e722851de67cc878a892b1b142ca89e6803300643bc43ffa2860b021ccc393073204741ff4397872e0e4c24a46338c661e0479b86df1d1d1e0636d86e91d3d18ce74e8f450dc63cd2030c0610c651d2e1fd84b315cd007e3a5801f10d51d5636388be892b162424a466786ae119230ec61d17e6214a30ec201224d118e0618fad08c517f61f08d728a3708040ff884889af17542f386b708161ad2204c22f081113061ca859f02b205a4878449b8ae2125e3558f86892b030c22e44638bc617541cb83930b12030c3368462886b0da435b44098cde2cba0edc36903b50ffe2c284c085c702540d742c98b1243e2157c35d203d04b637b81c10b163e22030c6a70259007e3a5888903f6213200cc0191f120abc030839319d20e5467e81c1038617742ea8667003e149427983d30c92346200fc39319d207040e1801f002204bc644849b112a21e40f78860855f0e4c67481c103860e6420d84b91a1e125444a887903e6243a030c39300323e24674839519fa07040e182af035231941ea80610a5613ca157c39319d207040e183991912130424d8879119607c444a412d8d5222ca00cc3490676000c26b8019025a0abc0018ca9072633ac1cc8c8b09821872157c00319520e5467f8343072606a40cf81ab2296334c1558d8d0a460b8a096c2c903560b0a00cc6f70bba179c00c812d0d9e350435386c5123104b600c84d7025a147c37b86a7123621a410088d4825b123c00f8011072633ac24d8c8b025e1bdc20486a711c1006626b839319d617f4001833b0692007c0088019055e22cc164812f08120e4c6758003195200d40964019872633ac0018ca9006a17f419d83490732130400c8299058604a402f83cd025b125c21a405f8bba179c1ff812d0a321b3c02f88dc87ff0e5467f839319d60f4c8a5825b1a3504b642b887103fa237a00cc01f002204b400c82e30a36102445742e38bba179c367805f116900660018ca9072633ac2fe839519fe177400f80190bce0aac6698755079a146c21a86cf0f7a350480283ff193e05c417187c519791d5637b84090d522382204c39519fe0e4c675833b079e452c2048d04855f000c654801f00220a6415781331915135e1c98ceb0732106c25c8d11092a243c26b8d110836243c1ca83990eaa17b23bcc397073234ec69e85608eab13bc0af90fc8e9f3fcc2d447318e62025c3a5c74b10a607bc437474b83ea07c44244731911221ac0fd80971099106e20d85dd0baa0e541c987310c9118262be86f7072e0e64304473188fa026420e4683918e) (ReplayFast.packedGroup 6 0x9ee140827a826f1bdc09b4347837a37f2147c347051d10261ac8c24880f0d8432c43ff8ab610da1fcc31d0dad0f1e2ef85d70422083c04a83bd0c92097418083890f623d2c4548f6111750ef623e852b207d0ece2f285d708110e861858f64873f0c0c143900887330ae418f43978bae17a487f903c872b123469243938b2a10ea1bbccf11eb10d2e84a87b0869311ac279434581ce170219dc47b05a90bfe2ce81ea85fb0d547b242d78e4a0b5a17bc56f0d4e13f437f42f5850e280a179c82f21d90bbe2cd85190b710bae2c8871e85cf097c33b867c83b7162c0ed42e5873e384a16cc47d0d71065e1f28784831306240c58195032e352a0c4c2d91ace06246a642d98326061c6fd42d58af63ff2168c1c10dee0da47cb42bf937611b44d542b78c6e35c207cc4c701f10aae0a283070d920ddc7ba42358026002411a42a9888a150424f42978b3a0662148c31504b70d4c7b242358b3a052406a81e8845b0d9c38740938d520c4437f408d81260234010421f9eaa078619981d8802315f42ce83691e8e1f247fb882b03d6028400841b980da3f2a03cc04d004a01e20ccc57b08f616fa0c7c15102b601aa020c041095a0ed40c6c6110e29061632880a5085500460088756830700442d24165802205920a4c011029105e600882b682df00447c7414380223f02096c0111eed04360088fc281a30044723407f802217aa010c011004101661ec8df500b101ce258819f1fc9019e2b790a680b7016c0338abd0cbe2b0a033c6650cc22dda02dcb79158a198c5c240518c0619b2027c051201d005e0cc8016808f2cec33b8c2e806b0d2c5944017802e04b468d4017802e05bc633401780e600d41728cbd002e33fc30d855306860f8402385cf0c6234dc02790e7098a1b4c1738d8c809f000c65486fb0dee1f2c40584bb0d0a19b46964035802e33fc0b78c6707c2350401a8cbd009e0b3402d404f802e33fc1f08003195200a430d85f5009e016c364806721ce401c80140678c7a0ecc1f08003195200a430d85f5071a082437b86c90d86439c3e38fd9219e087c32e82991d8e34b2027c6f70d8e2e7201ac23f00e5005e008804f1a8201cc37d86f906860d240338d11006a01fc68d862d0c46181c2e28c9f048e005c2f58c8b04b632f417f8803001e319c16c901302f21474427407f806a019c688804f1a8218f4086807f1a0a0fcc633908b076501fe0338d11006a000c65485f500fe322c0a18773101e013c6a080d11a6e061422a818318e5061631e81e10765060e0018ca90bea10b42298d2d04de0b4203fc003195217d401a80671a220bac258860d0eca34b4216807f18e609bc10e8773101e0b440c1407f806a019c68884b10eca0bac2e7810d08aa34141f9807e821b154c1a1810d1b19050e0018ca900621be437b821f031e0a6482b8d3c821b019c688810d006a013c6a084e10eb20e82086c0730aa60d0c0d28d8c806b019c6888143006a04343a38c9e821b154c1a181391b1900d66828143000632a46758601006a013c6a08073047e095c65e8d1b0c4a043421687850d12060e0688d36821b013c6a08073047e32f431282571a36050c67586fb0dee043421c8d2d0ce6182c1d9410d800632a430080350dee04345fc87850cc219c4696416f84aa01ca0a1cceb00e604b468d83ed04aa319a096c25700e5019e0278d410aa60d0c1a4855909f2019c675812d193e13c426583f7197a0bfc16c8b9907d20fac68d840718cd04b60278d410dc23d9c68d4067809e019c316812d1a81019e0278d4100ce04b63708d1a80cf1bec37c8607002e3f22027c553068617dc6c6804f1a3606e468886350f7e1bec37c8067002e319c30383eb19d5013e31a804f00ff0f1c633404f8bee327c03981b91a22000c6548029009e06141fa807f0e821a04172822d197a0b347cf407380e6334c09688091a821b7c3728d3d05223442096ccd300061be419d86f70692346c20c86e9227a344469e86d11946173c0b740738306050c67f83f700e6346c20c913d09be3442039c1830422050c67f82bf0c7201cc6698003195204b4633802906860d2430286071a7a33ac31487770f82103468884e9052e0be20a1c1830286090c68d4143876e060c6698003195204b463380290df2154c1a183490ab20f842fa818d193e0be425b87431fb21ffc0a1821e831b060c179913c83070b346698003195204b4633802906860d2465e82f705ea17dc67f87df0efa1e0c7ec907f0c52105469e8d110286138c10f8fab0bea346a039ccd3000632a40968c6700520d0c1a48073059a060c0c68cbd05ea05ac0388cff0fbe1df43c18fd920fe18a420a8d3d1a223eac0a18d211a350636118807283070d0c1a482f700de0be2039ccd3025a319c37d86f90aa615640c1807300de33fc64f818d1a8213dc16a84cd173208d48a583e1002e181c68d418d8df231620c1c1831a8206341168cfe831b060c6a08cbd19a61bec313818d0f06103c3ba8c9f00d231dc14091311a6d063665e8627030635046698003195204b463380290df241fc3e084151a22063469e86290ede1a042078775193e01a42718c770db20a043188d36831b1bdc65190a91012123c675818d1a35060e65e804b19a6000c654812d18ce00a4327877d0f063f643e586291a7a060c0388cff05521f120c1ccd30006)) (q (ReplayFast.packedGroup 6 0x1e2a0b1c48b02c604547dd40278ace0e2c1c7802720421112013c38b07221f4c3f080268c4f05440ad80608c331864300814903cd078630081e088930e2c1c784488c3b0e2c1c788810892222a2f5c1d9066618040f3821f02aa17ac0a4460181aa1802306cc0904f2180606980208bcf15bc2f345dd87160e441c785650bb9152e13c83810b0a079c7aa81610aa201842a585ee84f3035413c45f78bee23121dcc6c5077117be0868ca08bd715442a5453581aa18b2020c3690b1601040ed8045044e0ed43068436869308f447d432d86920cb42f544a58a0a13ca1dcc3130de10e3623d903e86930e441c6838f0b2a14d200fc445003e127a11ec8c5094a0ee411e857d069221d40fd885b0c4e43d211ec4a50bde08f448345ef8e4a12941dc8dd311e10ee61b9861d11e90d261a488e5094a0ee411e90fb120d0ee630088f10c6e1294320832b0a4e1c946e985ef0771180642d88f10c0223d4313880c8c6f129431b823d0dfa0dcc30e87251222374c48a46378c6e43ec48e4637869223b211ec50f047918c623d880c8c5b034c08682c887730e2c1c68f151dbe0ee475d43b3818a0eca313c34908f62392311c3330f91187e1d880c08c3b14142f545f18f16228a2f7c50511e90b2e277863505950d261a489008bcf0e2c1c889d50d5a406a252c4a511ad17961d690830c220f222eec771093d0d262f381bd0b32179448383490aea15b40fa85ef0bba2b9a1a4c5e7037a16642f2890707160e441c787970f9e0d2422280af1f5a17ba1a4c5e703ba12941a445e587220e3c2f245e78bce21d42f88fad015e223c0088381115622f4451825f0cee198c1a990c70c1319f43c345f1920e12941c5838f0cbe15cc1ab8465106a1f542f884428bcf223c0fd85750376179c2be859d10b63db445e860911ea300c06f90f48c130e441c786088bcf129446b85e7120d18262ca8e3f0541181621c83ae8be311ac46b45e78cbe179a2f7c1f110e9179e1c5838f08d617c2252c47d08aa23d423e84a50bce1c942e084f90bed179e23e85ef0b3a1ae425284550afa0ef42f385f688ab147c22a90550b81180628385f68bbb177442d45f984ae095421245f786e617ae1c8838d0d8a427c2ca8c968bcf141c2f345df86164042268c72f0bd511263c58665106a1f5422444a589a20e2c1c8888708fa167435c88c9094a21b42bf881108aa13e444e85df11a615bc1b086a720363c022efc8cd0afe229c1c580111f5a0da487d838111a2010436286d30cee19fc76544a588fa1344443859d0d7223244538391071e06ec2b884a511a615f422a88d1119a165471f87cc894b11f426888870b3a1ae4464857107160e442fb88510a56025c3538ee910661f8425280ff093a06c427e85de8bef11f426888870b3a1ae446481070ae20e2c1c885111dd2406424f45ef89a2223a2f6c59d0afe16fa2efc1591199134646285df09a207c443a90fb11c9177e2f684d10afa11f422a8599037a23d4462885b11b607c441f88750bbe0da40eb856d11e117b60fa88c48bd720fc84f45e98afe16ea2f3c86309fa217a268c72509a211f42e045e58ae6197c3bd44778af611da2f1c09703611776478811d10e908f61c583910d4e15bc80d823c8a6b1cbc29a44d189f2147c29584d10bba218a2a1c56f0a8517762cb8391071a1b142ee84ce89a3147c47a84f90b2e13442eec7e91082236a2a1c38b07220e3c3538e370a8513461c8838d027a134229ac7e70bb9128e2518535094d177e1c783910e5d177636284ce8baf1a4440b8f588bab0c2c186830712f116962be87148a9701847f180ac8a83043c030451b8b3a05940f5450d88a6420a27bc353071113a62b48f192125137e0ab8c09035e034c06a814281ef070407b8560892b06546b543c787e6000211ac60b0ca201fa007c00f04690236007808c831f003c0c74061801e0182035c00f00d5060e007818282cb003c0b24149801e052209bc00f026d05e6007817882df003c0b74143801e050a096c00f02590436007810c81a3003c068407f801e01fa010c00f00410ece2bd85bb0aa209fc061833ba0e60cea1cbc1d303aa0ccc2a281ea84570df47af42118afe43d2107c3670d75013e1b2822e801f003c47f401d86163d8a007c00f0cee22a2007c8c30cf212541d9872b0afa22842f285d70422003c00e820f078e21cc7d6836915ce43ec07080e50cde238c21b8663072e411477e8e531cc236b4761846b04561d0c02743c791420d4c1b981fb03e221644468f57078d0ece45085e50bae13a433784df076621ca274cb2f1e7621cc33188e309bf07fc0f888f9052e223224ac8a10cf217942eb87250cda125448244d78d8e3cba26ac25f05090ece1b483b289970d843c586651e7913062b48fc513a912ee11e882d1e96428225bce6311b5126e41988390f3a1ee486144958cc23cea231c3111f2111662c3871488ab147c83642ed8d8a427c283902285d30bb4174834c83a31c240e8444f8bc219ba21cc0091f9510de1b49110886b181430183c883c307a40f3854503c105c6006800902e1106e2ca84d48833164484d44158216126a209c3df0c6d0f961f285f887ff0c147d742ef8a9e0ffa168c57905dd00461688010818315e4060440f86ce1162206c59903c50616227818485470d64151426984de09a20bec30702f9) (ReplayFast.packedGroup 6 0x198c5f7462d8c5a1f3c4a0462d83f218b2368c6d116091f7e52c8665156d1f4e1a98a4a8f9f08040c247c788da283a3d7c5670fae1ebc86a47c58a1213023e0c6631d251efe1be90428f5b2adc3c58a588ab31564215479d92be1e2c4e647858cbe198c4b047358cbe198c52d45f38cbe198c56845598caa0d3228dc35306ae2bd215dc0450e69000e15d800285df0e0428d41978ab20bba02ac5f3032d00c601880548f030c943bdc0c904551d661b7837114c916163bd8585040207e44a045858ef61d642c281ff040205a4493898902c625f427489b28eb31dec2c281ff040225ac3ac89288b0b1dec0ff82010b0a24a23bdc62d0ef605a44cc81fd17b62e2c50984e902c62d7a3bdc62d133216140fe8a12825b0d9c096870e8eef2f642368bc68eeb197c7ef4773972a1e2c56347718ace15944d642e584be0b923b7c10716c1093e331824e8eb70c2c8498f490d851d664de816302d21d644c5830312fd1d660f089568d870d4c80840a98b3e12140ed80a901aa036c2f745858b421b0c07b444584020e5e0ff892883c30d5c22241db8b0a167c1cb80bf043d058e2cf816303b602fc05c860102de07a20edc59f02c604940f0816f0c02076a172c35f03760a1c172462d933206160fb8a82824b0d9409281d281ef167c37b8b2f0b163eb47fb818501ee18b2361c59f03821c9c826858b06d23eb45738ff70c5a045438980f70d6a1ade0c286c2867f19dc5ec41db9eaa0cfc35b821e807f0894021803f03b51d5e15a8f108eab1aac556474f8ba63e823a0c63509851cd66dd8e190e291cc61e080748e5f15a42b389b28df70fd41f48d728df32e345c4839d170d1bd61858ba6847b15945174137847a04da36fc5690ad6287236cc56b0aca2852165c1590b3e0b2c83546d79e1239f436f8f0a8da30714641403b807601140d846cf808a04d2361c0b1086d175636785d50d851b3e2ea8315062225da361c98506262d3a360d06316d21a9c5b042db85b60a2a250c5470eb50b6e4fe82da8477117411d846085671a9c250400380060aca2fecbf507ca17f475046bb86e60df489546b78a9202b235ac01b09163492223c15d088d052e0a58e388d4315942b38a928823142c208469f88d23d3a223c1530041104623685670d4e197c8058833106a20dc3f087d50fae16a429e853b088e434c208408d8a46008404686c0860b201c4dd42f5860a0bd2227c80708da1d3a10ac0f5042a10dc2e9844e8267005400481328d1326fc61642198a1e1aac37a40278432086c01346838d8e2e3a340c6c7176519e63638bb088ef14ac23b40658a4e0192339c3a708bd17761b785dc8cd73dfc83287f68cbb3e644ea461d89d22e8a013c61d004d196632f866115e1193e2b78fde852b1be414a45cd81fa0082013c0270b9918de01390ce8c3b009c39a4619819204e47b845f18c821bca2f3c43f0eca208a29cc82f1fbe403429c82a28bbb0db458c45438d8e29e2231c6a908c5028e051834c87233dfc7bd84f6871f02d45fb403d8afe1f247a3803d01430e0428d80a110550d267808f9921250cb61d38c0e84cf099c03f4027804e0d241c8838f0a863e0c196883f0702424c45e432d8a860cb42ee8bfb11e90cb601383490ad614041964543804e0d240ff81f3110d127e2948097074a11e42124489816a431a133c48904cd08f63288fb4804f08f401388fa889305940f341279f160e7a013c8750892009c2f8850b0bce127c093451580c23eb2224c543004e13e430c84490a2a219c46982db05161214205905920d607e444d44498656112230cc6190a2a140419588628c33140448b41278a2a049a2f8c50b1191179e28085e68a87009c2a185f08bef075c5b68335066602fc05c86188be3140447a45eb8592030c2c480c5021e17aa2f3c50b1215150e22485910ad20e441c7854303ae0b6c199834f0d462fec381882d0f2e06f44474543804e142c22488c9093f07e431c88928893009c28a885a872f167c2428585038207a47aa821f02de0d0c858438b8192075612f822a824f142c42f40278bee21d41a4802711ea1124093885b059215a42c88391071e0e2c0ea81bd03f21e5c4168397069e1c1444e866511810e5e1c581d50ad20e3c1c88591037a1e5c41682c903ae17c42a188e883ab0b242b481d50c3a074a0eac2c906ca075444185e711250e2e0ac8bfb18060e5c19e83330c9d049e2c880ff024e01141c586590bce127c0de885b0236043c31b88828717161408b811d0cb9049e07f838b0cb216141458117024e197642881f9109618b62cf860103d218b410f438b8dfa08f41c5849f0e4e339a32cc8c910be07e408c810f112618de3008c02889307dc47a86590bce080444388ad0b3e0d940b1822f118211240ec81d30a92049431b44498ad202bc224889c8cb3196410088c88cb307dc47a82010816221c456816909d222e2013c0270bbb0d24462820110b5009e1a488750bee23d40138659023a03fc2c881bd0bba23c232ccae7120d009e2c8838b0c72226c573832b21f603fc44980411116177466b802708d2148c279463982b22fec601833d066618e41cb864f9e8e02fc2a380fd0c0118e608c810f0c0118de30081e11eaa05bc19f80ac893f0e441c7856f0ee20e2c1c8856f093d18b605c816e83ab16142b481d50c3b02bc30e4445a052))))) (q (q (q (ReplayFast.packedGroup 6 0x135458845e186221782305d0a30f621e3c7b284d5168905060a08aa0882b1054828883a8be314142f845e18f9a2c4226fc45f08c20eac2148020828303dc0a044c39f9e1e5482f40f786d208bc60b842d000203dc1ccc1fb146503de395842d0002178426f8b2f07f6132426183fb02ee340455080f715ce3fb41cc8e9f1d12141c33c45e189be10b4000872b0c161784559858b03f62912305c72b09be10b40008a570b1607ec4f7458b8b16043413c88490cf91786331872b09be10b4000831503f628cc37b81c1165e0fec7d6860b015e19bc38385e10ca6298c1c0810d0e2d1c1e1a9870689bf10b40fa8000807f0da42c590cd007d0b2e1658c0288cb1e643a943cd8d8a3954202432f8f360cba1c7c0d3070f02543ac81ae865f1ecc3614329812a0c6c26f42058cfe3cea015c357060614e482e4001982e2f5c619832f00561ca401686710abe02546d9800113e60ca410285730eea20b47a5874d174a28cc57c838f167908164f98a4716962c1c05a838f0f122edc2c68f6c8003157c33881c9040a1db43a28001079a11ac86c432f805600b461987290ce2157c19781f1037a11943c2877a865f16640f8832f012a0c6c74a8387109e0c4439090471621213e572811b0c4e06ba390cb4b160e2e0c3ce8788865f291c4fd8357208d0b7e2cc837d028a1b2c39082df10860cbc79c402b80562f5a3a6cf6d0b1a0b8459e460986e640ba015c02b005905060f88a32805700ac427814118650e3e33b838e828305043a6830b17490e3e12f8609071d1d363a4837307122cf43d98fb10f623d2c1b986770e3628cc3a6838f8cc60e3a0a0c329012a0c6c0a08367051a0fe40ab860d022206ba194c74906e6298c52b89df0cee198c05a90c70f0e3ec47a587b3102a1c6c7a684f682830dcc0a08f6d02ae302426f8a330b1a06bc06480ff10a22ae45a18b110cc602d419448518cee08ac12f8af882831d245318a5713be29b433180b50ed6440c863402b83e200ac4278a44805707c42cc81dd012a213c3a489fb003200ac33b825f049e1e240a0822a909f0cac5e1884d8e5619f241dc35b1f091eae2b990268f4b0214010479d815e2b923c2c31d1d2a1e143c8c30b16351e161858a0b176e2b3457282530ae6097c0578c7517591dee5c18ac116aa0784588446589ba0a645aa8465157221345a5446586a240443d9882f08ca2c1c8218bb68ef3037c783475382161d4a3b5c31109ed1d66088811f00411d4e355839e8e03162c7bc832b0cfb2cbc24883fa848b1474122462995b602d450c4619860e3f722e5c595136d0ace24082b288eb1de484f44078cca0c8c3c543259fe24262191c47510690b76875882c850b0c2c51088470f72210c3c988410f4a1b1c808832506460a1430c82dc868f427c41d87aa83b306f42cb84fd09021d4a0b2d10d125100b64dc834702ca00b44d0897313621bf43ce836f1362257c3328573106a1e345fb85cb1fa900b64cc89b9068e05940ee835703b225544b4866104be19dc3ac89890cfa1e1c3d8882d17ee101c3618f7f0e0200b410286291fb21daa0ecc9b9068e059437e867112ae1dec1ab8465106a1e3432f857f0cfe25ac1b781e10cee34740ec477b92d60d5c23288350f1a197c3c28bf682cb26ec0b2899712aa25a41a9836f04be19dc3ac89890cfa1ec418584f68eb325a40b48381135e20ac2ca877a82cb26640b2866312ad05964de895706a625ac1b786770eb21e4482f80c910560e043c281648f23097c3c88fb104ee1e1605a89288eb325ac1b780111f5a0e04057816586a625ac8638fb10f66059427b470790a2431a244c0c701d10d1e1a389b9091226c44cb8955127e19840f88371124e0ff44be836508161f244d680af0ade1a9c383825f12d112261a389b912d615cc24489a112be252442787590cca172e2318fdf130220d41b2878d0b961f22244c9990dfa1e142b9836f06ae1dd441a88390f1a1ee480884890dfa1e142bf88531281122624481f1125112264998489123d214e0de895703b3431c20380af04d207641b2897e868f26e44b589ab10a627344d1896112961e140f883530b320d1c4988789151e260a429c94110a6255c33189ba90a7255c4dd8f5b107e3ec44cc910d17ee40844944851a2061b0a427c9a103e224ba426c371215d212e4b186cb12dd21261b2844b022a01840ec44d18902134241ec27d0f61203e1ad90e08f5713f47ae479788fa11523bbceb11de20fac6c842b7a1ca18ec15b43ff9246266c085897882cb262c18589988253202c2c285910f2e059410081fd17962e24508850307fe1d8c5738b5d090204a45e4416590161e5c2c88585040207f40fb8bcb179e284454085031f5a3fdc1c0810d01721ddc56990c902ca16a40f387f901922c7c3c784d48f2f202c2c282011796419c2818bcf0b221ddc2d487f91e96201c58f4763854204fc40745ef90821fa43d5454b8b0a30520bcc13f0d961eaa086c2790a96034c0bc85ef021a0cd405f806102ca121a20bc75f0ec6105c3cb48098eea2022413c0d91f59205e18b887c8ea741e43a9480b8402202a399c733086d105e3f08416901f1b2c84b480b8b22159c2c2877717b22f5428185a90ff23d2c4038b2090131e2c58047ff854210144fa47e79fee1f9a3fbcbdb0f162b523f3d04f15cd0d261b083488f9f) (q (ReplayFast.packedGroup 6 0x31a0f9c74d09e5046e0f9840b009e0d1c0fc81f7023625444cb89a3133616141b087850d4e12da08dc1f3068e0b8c205804f03f219c408d86830da609440198be115ae19845f142518ce20dfc2c986830da61c74019883f105e1c5c1288be90cb22f9a128c14504a10d1e0fc81f70b2606f40f9804f15ce2f0c2058fad01fe265c2c2899b0d3202bc3c2837f09a2236c1a38845085e10cc3d7450b8f5a2a62209cb010cb22c0a171c31905c50fee3538a148787142c5c642bd857a0f0a193c94309f6251215bd0e5056e18ec209861485bb0f6c76c42539f32445a10bc6450c8e01fa0c1c2530e9202040c141d988da0b720c1c7990b4203b40c1840b042e1cbc3ed81f9132e266c4d188db0d4e0c9c41f81d91089085e0768ae701fe131420589bf0b42060c2c78217037a0dec0fc90c9132e266c46d834709a221142178fa6842f24ec350894312660df484f908d04be0d4c3ad883f0d463d9449c8fb107f610dc180828d042d1f6e49d89430976252a3ccc20103ee16840c1880b15011e56555845714a91c7e38f89968693294c53a834915391e4604787a48f0f19dc5514785901626723bdc82f0fed07ce0f981f914251dce0ff89d88e6f11b454844118ad2159455643778cee0dda129c0810ee608040fc81ff0e6e2abc4a289dd04a640d41b28bc3154e2a542088ab08e6f1dcc0fc81ff0e6e27623b9c77315162f9c0f9873714351dce3b98a8703ee07cc4ce8a1704a640d41b28bc317ba2f2c2088be88eeb2a0c0f98a128ee72a0c0f98a130e6f0d94117858502371cdc08d8ae5017e02e40308447010a0c740d747538a121d32171c11b15ca189c171474d8ad2115c2378fc48e93020459081f914c107661dd81d88307013c40d40818102060c590466f8da63c922e3c4730b8d14d62ed8e40822f043429a811703ce1fcc0744183830602045af41838102060c33745138a02144a0c1c5a10e56055c33f81830da61cfe341833f1e851a0e36286828e43201c1508b928e2f1dcc5c4466f810219bc38b89988e3f25441be853913411c5e094804f14251bc618690908ce7201c51a466f810219760fe89988b1705a45ea408181022c34040865d0b162dca32ec1ff0cba020433742f786160bda337c5eb13fd1976040820112fd162e1b78abf16fa14e62c886770cc62652040c08103fe14e407e89f68a7314e4094896a8a73013c0ff89f6810307fc2d0872b0102055c07e818307f31b4c33f83f9088b19fc3698801008e3d0a1fcc6c51e8619dc51a418383062fec19e833307f10c9636386c5174502062d083250e561f6c22285850a5e26fc09481ff0a72162c04086d31e423c9433b84758d8a1a02222c32521f61112192c47502520c9223ac04f08890c961b7858503fe11d420585850bc226f4192883f105e412223ac9271262248423a892a8c1711e406a860100d619ca2f0c58f136d173627c851a8a7316444938921125e11b412740fd9ef22b9405f80b901f9146e0c1811f0306056404781b089a73d2c18242f78d920bda1c2c35313d508f62b5823c861f1cac3ed42518d960a846aa825085bb3f143ba429b8d521bc440e881f0fca20bc2694273811e069c2e6400197ae2dec39082dd00020a6c181830f070a30cc28d82730bd626e228dc95d159a0ca47b68fb915fa163432e871e84e70e14187830306a2146c13981bb14161784496451b9fc217844b8429b86a230cc59e836f20221ecc14d8af884e7097c33082728537198412f853884e709cc14d826921c50b7657c8c330ba240020edc53503b509ce86d829f19ba09ca000cb7b01661ca400086710abe34ac28d830f15b62f345938bed0c160d643c5825f06fa0b7228dc0b30abe19bc5798c27179a146c59b83732146097c29c87b28cdf02cc3378bed160e05cc38b466f816600042af866f06ba15cc3a48705105a20e43dc90a315b62c9c5f582e7172119be39f866e8e930d742b98705105a20e47a587b921462c9c5f587cd1f7d1cfe1ae85730e0a20b441c8f4b0f72428c5938beb1eb62a22390c0b318691c5e85187b3105e02cc3c58c348c172b6c3058bcc8cfb0f8c33e46fb801a00240ba43e387c61bec3bb43e387c60fbc1f88d768d1336444eb83dd1b0119f68928d8e8cf301141d8466f97da07d455a460b964e2fb412f84ca8017002c88545fb81e640c2095c1770255121e0a885de871f20ec39f82188307300c39b860081fb05242a3854503d607a419e80d50c02060c07e41798b2a05e2149c31d1d3d055e604815704f20c641c7421786ce085a089c2930226121a2fac359107a1b0a26fc06b09bd10ee04b8529036d060621d81930302356221dcd6b02fe3882066c25f0456032421d80cd0f11177e04a8f728b0f303c038841c88a30d7c71544498d5e08d21e3c38108910e6633b8b3c816702cc5eb412b8a0e1a22059cc3301662be207bc5870d6604ac1d58d98816702cc07b83988283025c23c80e8816703dc0a087490cde3fbc3c883670532177c337867f0cee182c3c3881304be00042c3872b0bf63ed404a86571b722fdc693868d0d1e0f1c05985f508a119be85187b1167a182e1738ba48bbf25c44c8838785ce1ec42ef414181ee1d244dc8141181209e40ab80d30bc20c641c345e19eda163460480c902d2182c1c2866f0bc20b845a2466f9086211c3c987b90ed6) (ReplayFast.packedGroup 6 0x46c1018137047a06cc33a832903ae199404182f2847b046c0148203026e0ca406d823d03ae1e2c41c87b90cca0d4c041815302be05740308b6d0cea0bcc1288a7685e7168435382a98ce22f120ebc23d01b6080c1948137010600a408d85a105e60aa40d9c11d0a3a12140eb8ca1036606c419a80b9010a09ca179c02901b608f41018329026e020c08d85a102a605740308b6d05532ab433a86ab05e5091e2348567073a1a7c29e844281b707e41018083026e00a4194832b1f5a2b9c04680af01fe13cc00f8a9c811b2b9c7d68541010a3fdc05c8447021e0cac0208523011a0f0420e842101b6091c398401f8ace11a41ce850905521fec2d4853d0a76007a154c7d107760aa2194c1f9010600a45484127824e0942179c671156e1cb43318f3e84a30db441241f38cca311209bc1f9040600a42c880830b4204dc08e832b19421ca4338825105e620b47a581f308322aba0f9c32909f214a40f943298cc23c6c07285a71e050bce22b850a84a30d1c54d413783f200a404182510d420bcc41b87d7026d0bce350835305e62a92128c083096e080a09bcaa3153a164439b85a909f62a7a041c20321f609fc1ad90c100521644164810f01fe0314061858902360ca45ed8bd3026e2d7c35689d510661f8404185a7094e0e6c868845d0852109c010866d010a01b4301841f04a22f62041c20304fe0d6c5e989d5106e1f5c01490fb0b2204dc86082c901fe1f1426084f301060c0418d9041078504de233847909e61f1409b432986b600a41018591045e0cdc164810f018a43ec061827f02820ca42798467026e2f6c3e28bd286b707e40148a53040600a413f90fb03f21044117834f059203fc08d835b05e62a7453486ad0622126a041c203018a030c04b90fb04fe1624014811b0b4216a427c81b5029a10a4230845b0d7a1cb4041435b83f22a92194ce450f4a03a2179c11b08ae1c0c3ca86ad14dd0a960798134853b3bdc75884411b8d044e0a88112847b00a411e4299a13e2f52128c46f177508f608d8a68845700a4529420380521dd40fc8250826f046c5b08b6916ce1d4c55d404b860e1b242f840298052050c09b804b0406162c5c74203805217dc0a1804b03fe28c2025c137009600a420b8203065202042b58b9f0a020d6c0dd86bb158e2c4c84f80b504be20fc1988761039a0a9414e83cc8407105c01485f7142504de01481430bee04dc2c88203037602044078af704be2cea101c22b142d050e60180d501a6050c101422b887627e2101c1590a3a178c1014137873e04dc0dd8081098a0b3414c8b20826f00a42fb8081059a08f2025c02901020ca409b82f30c3a00a41948137010208ac0258404845713a458b4137805202042f58137167e08ac179859108da290a179c59f02b2147424284ef20d6080c3a08cb4845717ac0408137167e13142d0822b0cfe0fe209bc13705e510ee0ff875b13d9105e8968080873f01ec04041378052168433f839f0e5604dc1fcc6d30e561cfa1cfc0290bd61684395839f026e07fc22241378dee16040e18136873f168439584c503fe0fe2179c02916421bdc040858103861684395912d167604de2cf8bfb02b2147424284ef20d632941998635026d08ae08d81730b2210ec42387b920220c0c0ff8a0c84071214165407b86a20b92025c2f3107d00a61cf8bd3073e08ac31c8bd504560e7c0148b21010217ac02584050ef620fa025c37d18363a144ea40298aca0e7c11580810c7216442f581c903ba05dc08d8ae71fee3eb4020803f021e02e42a0860d0c02052402580850da6079c1b5907d16422e2c56a86830e3a080c41f88450eda1efc3eb874518c2329c67185a907ce00a403d439f8456020431c85eb073e2ce42b18c2106de44b42318c3a873f105c1b785650456020431c85910ac60e7c2318c308ac708ac2f584b78236168442644178456020431c859116760e7e27d8052865f097c1a88303065e1b0c1cf87b30d463ec4399434b8d5612da115c34b03fe08ac5e9434b845628ba172c3030c1108ae11588eb069607fc20b80810b162f1c56a86bb17160b94590441782362d7c085848109f6163c0dd8563178e2b5420b8e128ac716a43fd8bc715aa1d84709423d8ffe211c3dc89eb06b2284c4fb8a0706064042115c23d045512de1838fcc88db06ec5da8b0304be203a21dc2e1186d0a6614c8ad48697284c040834b02d244b4518430f89f61302115c30f03fe08aa20ac287060e105214ccb8b17aa1efc40c422b8b220a6460480c904562c8214cc59101022c8414c8c03019208ae19f822b04be2b5214ccb210b2206ec21d883f108621143b087930fae11b46f680af0532032456a87bf09aa2e4a14cc14121d2119c14c446d95ae1efc5c6443b8b221c841708c2e861f10ec60480c9061e210c3c989f7146a13544f5443b94260d2e1b98a0701020d44181834b07110c3e33989f6853316a47a7911c8237060c14c80810236158c7bc85650ad615a421d846d0b420c3a236c11b0ac63de436c443b8b4207e421d430f861e1b7a21dc9e3061e276a08dc11b03070a640c1439782520e5c4cc44338cba284a1a4cbe908ae2f9a08dc11b053202021a3cab70866198c0728f0282370d1c171840b1786046c552811b069110ce55b846d153510be091843a868f046c128c773150507de37d91211f8e))) (q (q (ReplayFast.packedGroup 6 0x4de1a48001803e0004046d12d07523d5c15a8137011a15f41de8396811b02343928296826f0ad41d481371eae15e41de835c826f3d5c1a983a116ad02361b98353026e3a1404643a9a25a27fc0f88a68874b007c000439f96822d243268b1886bb0dcc362909f10821ce41ae439b96a62e041428b0e872f0dcc362909f10821ce45be835d96d62d441a5c30b0be10d2654f81f114610d1e1a88bb314822d1c61c818508c90c16182832786e62e8c1428b3a860f0dcc5cc828516590c163698681181a3c7c77683df05d702546db42b5856a2afa172c3a509521c2425c42b5a25a2bda158c2b114d61a9c53842b18d521d52154c2a90eae0ad474586e51e650aa635186dd056a3c4c3758e8c84fb198c54042038cfa080c13e877707ce3ad213ec3f3220d093e00f8bfe8403166c29090f6824f0d4409341ff86a21aac09341fd803e2a8209bc1371ec907e625a825c83c30a1c18382b10555076e362837f21b9076627e9019055107161ab86088377307c330865f15dd0616183827c8307007c5d24129803e30d2029c59500a503b600f88ce8103198432f8ad280cf120427e806680bf13f4154402b97ae007e04081ff0402007c494801f010208040fc839b005604a4076805f003e0204100896b136e076c0b489b5205a262a094c01f0c5903b60e2801f010208044de405f8056007c040820103f216840f089491036013c0e28373126e04a4800805e810302040fe801f01da07840c181c9037625941d9837d060a05a441f824f130903b60e480ec8103284c0ec8185003e060c1938b21005619fc2d086fd0e5208bc19982c9018602041ae856906fa0cfc175883f105e1c1432b82e508ce0d1c868869500e607aa172c08106fa0cfc175883f105e275442287d70cfe168437e87290b2215a478385a9069202a428182e4830b06140ec434995ae2f843e18b22865f0ee440e881f1e961e6c85f871c864f0c9c00f8432864f07145ed430f8dee1b42172c34915b1045e0ed811684d31b2485a87eb0695029605280fa84a71b1440041e7a1f61c02084c37b098504161ff81050edd01b67e587a900da079a082c10502122852127c96512f2410c4a841e1810244b40ecc01f1331045e11783330592030c08b41c5a1f600aa0d9d0fb137904a64d181f91295017e49981f912a100ae01581f9003e0f02015c01f02520e6c1cb8585005606cc02f893f064e24d42c883c280bf007c2c2812900be07644d789ad1366163c27d81c50981076600f83c106a2161409481d903c2169c2d189c30b860c3c4e341e1803e04a42c285e1038a0cbc4de41d992da25bc4b9897509f6163c0ec405f803e0f0409481b30b0a3eb45738ff7104e02bc05c80ff078e0b942f081c512d607842d4805f049e271a0f0c4d30ff100ae00f812907360e5c1e0802b127e24cc49a894906e614e2015c01f078204a42d0810d075200ac12983cd07c60e7c1b987290ce2097c33281e1080e34ac13484ca87c7254403d894e879b265c03d8988861f16144e1835d02520c3c27d89c1208e25b21e1c44f12910c3e09489ad061e26ca197c4c1141e2562127c24f12b50b964b4899713120cbc4aa405f8b0a04a42d0805f09f60d44172898c84a704a412989688753007c1e0810d0b0a04a47d68ae7015e03fc1d4896f12b60cbc4c743a9803e04340c185850b420ea21e0c1290e3e25921d9c99d03fe24aa1cbc01f072d0ea6395831f0baa1b14684439f92c2264c4d1835305c9094e2c2812912ca25d44a6884b04a61e2a015c585025225bc4ce895b1392152c1b9898f04be1994015439b8306020449b43479e0e169c7904329867e2c82179c1490299014e27e805283b315cc0ec42db8b02137a15fc36f05050ace18885f4855315bc159428b8b2a1d8a128c56f2081091e1a882508457165449e420389f20f8a0e2c2bf005906ce3b8802c825305dc094411b838a1ad206dc47b076503363c38a60817f1bec0d7408d86c21e2c7808b74810719dc066402981e605d200fc0db15aa036c04182030052046c2d0801f0dfa02fc332822b011a06cc33a86c1055102362798247011a31b2123c78b106a1f5441b87d70cca091c2348a0f0f5e164c0578b6d150908ae01480db003e02fc115809705161e2c41687a10dfa020c101811b0ce20b6c27c907d023a32840d8862717162a0c5af82ab17a90b6e37e85a10e5a19943e38f1b16ce14a435486751e7d08ae14584f30a2641ea05fc08301b62f1a00fc0db003e2f6a046c11d194202fc16d401f85e608ac06d8083040600a41958ae71f5a023407f80af09e6007c5e942f381b6020c101832917a108ae115811b0052080c04180db05e616841a38be90ce21cb411e85011e3614a41adc6750d823cfa1a3c08304060ca608d85a106562132115c11b0052080c04180db05e6159c14584f30a2611a42d487f91e9608ac54688db17d108ae14585670a2611a42d487f91e960cac5738fad01fe02bc00f822b11b62f72179c5a115022d745e88bcb007e0cac5738fad21922f2407f8541092e02143ee87a105562e24313831b0462177c413825d00ea100c296428b8b1e164c543423d8cca1f3a115ca85003e29fa06dc1f901b506ce08e828b036632841d480b9088d036e06d822a83af057c7b940db83f2036a09bc30b16b1036e1018137005208f40d98a9d01b6) (ReplayFast.packedGroup 6 0x8642f584dd0ce211fc09b8f02850b00940598729006a0c74175828501ce06dc7b781b501e6047c0aa87a9029218040358d7f1c8a38642e34285804a02cc3948035050a392c1cc867f1e0e3c841eb8eee85d700940598729063a00d423f8095050b35443d481b4826f11ac24d4025826e14847ab8035050a012c369800f0cfe00947e58677064e1f34421873b0d221b1477683db05d504de01a82850096009433b800f06923f2c2ce82f50cfe3d5c09b82370c5e12ba09bc00f06923f2c2ce82f50cfe04dc19f8f0f1dba096406f80e51b3e07b43e4825707aa00040db834b02460b1a19fc00f06923f2c2ce82f50cfe0e3c04a800f1f96037c0728257049a20ac0f6833f0f9206dc19e837500023864161438f871e3b8a257cee31e1e0e3e07383df1b490dd675483df1af50d2e72d8eb90502378219fc3eb07a236246af82811a890a161a4834b001e3d5c0258035067e19fc0128fcb050a149c36986831e5e3bb438880951d960f546db434b801e3d5c02580350af611ec87a833f0cfe3f2c369809506961b4c1928eed07b636da1a5c6831e090d26290828a850b19fc025833f1eae00d43698bd50d8a141478f4035977600d4127804b06de0a1201ac035049e0e0441580c902d2012c5fe859503aa2b82142c285172d0bd62e090550b750a2e60182cb0a8e037c81f42698cc20d841b68309204d081e007859d0afe150408c8601043d02961b78284804b02543208035001e3d5c33f859d03ba070c0128f71105607b46018139029e0cf41a186d305161c942be8515040e019481f80e9034a067c03580a500022d6c5df8bbd04d22e1a145cf430dc21b8c79081a51d31081e072809502ee1c942db828b1b6e3c7c6eb8df100f21bb43a28e970eda0c74000820685171b8436d86e31b3e373478e8e830e12092478b87a31c9d009633f8641006a0a2c2be80d3012a003c7ab859d104e036406f85bf21ea40fc3698fcb004a1a2c17a8759063a06bc0a483750e1200cc3718e9085eb00045dd402582ee3b4c7828d931b921b8c0128e77095e0694714428b8e4a0a5c3388f3b0d161de2025c28b1672012c59082d905ea25ac1b98315167614e459442d98b3a0b62187c47d0a610bd6025828b061e05a417a8b230af2203428c847d163a145c1a442f580960a2c17a830f805a18c44b642f585ea07ec59c80a913ed0bd64068b388517012c4b5828b06962c82145c28b167605a4247804b02c6046c58b8b3f05ea2c3208dc1630afe167437b90fb160a0c3c7d686b702350a2e59084bb16420a2c025896b166a2cfc87d834b83f627da145cb21009610b401684ff09020a2c59f8b17070207ec00889f686932c4c363859d0b7619fc194847d1e3e2c741a486411e1d0a86240828a84d3165413440a5a14a0294162404b9eae1674025857b08f611dc87a8b1716522cec15086cb10821ce42f8830b1641012e59a8f57162e012c590834b1676148431c851b13ee2c3418182871c9a2cfc2be83bd165219041c7434b96423d5c3658185107e210441787390cce2cfc2be83bd06962ca2025c55f16723d5c2938143162e2cec36380950a7617c402583011ede2c322afcb290b3a11f435c8b3885ef2c7417b8b148a9707ec016453d8b2a1b14283829a8a77392415045398c820bb229bc6a70ade1bfa294c5950bde4262053c1c30926158432a80a68a3b3554115451399e21c62285c9e90cc228b2284c73514a2198454d45038fbe2a62253c9f10f8228aa051c0f50162028a237cdb703263a5a21dc39708530c5401542678446099a1c6c38d087607c4253427386fa115c214846f05ee11b20d0c1a104e5140600f849986ae409a018c499006113ee21b83691ff63eb2277c6f722321fb407d42db88f60b6a00fc01f0ba113a600f8fb88733007c1cc40b3803e02ca016c01f0059137e00f862880b3007c02c44dd803e157a269c01f0a6d132e00f84dc8987007c4ae44c1803e2ae225ec01f14c512e600f8970896f007c5a54471803e11c2254c01f188d129e00f8a468937007c60b4497803e2c6a23cc01f141511be00f8b9a88db007c6024469803e3072232c01f1551118e00f8bde88c3007c5a1445d803e30fa22bc01f1815081e00f8206889f007c4ef444b803e2a5a222c01f14f5110e00f8a888877007c5f64433803e2f32214c01f1781108600f89c48833007c4e54417803e24b2208c01f134d101600f8acc8807007c52b43ff803e2be21fcc01f15e50f8e00f8ada879b007c57e43c7803e28621e1c01f14750f0600f8c328773007c51943b3803e27ea1d4c01f164d0e7e00f8a448737007c61e4397803e26e21c6c01f15690df600f8c1286bb007c5b7411396da047408985270172189c3c881b086931d3c7d2434782461acc25e406380e2018c20f4307883e16dc2104305943607d44f0414d829a03a215ac57f0895086600f800117ca007c0598b6514322c9c1be801f1d362fb20c2c7cd05422c5a09bc57b0719000600f82b5000204dc0598b7f147e310c1888f9510721ee43618b44826f000409b8f57056a0d240c2835d062215f41de85dd060a13e429383470ed60c1c3da86410e72086437986c717550c167ab83bd001e19fc0238fcb060906167ab839705ae0c442ee8353073e1b0c3d88185176a0abc5d543979eae0d762ee839a8693280450482b313f1)) (q (ReplayFast.packedGroup 6 0x50c59640938076058c049810b96660acc57540a981522032049c3510d8e0c2c1b986a902fa386c29980930316405201dc6c706160b34279872706fa0d5c085841103f617fc50f846d08160c7c01d8fd282170df418582cd05260d74188846d04e6094431c810a8623050c2fb800085271c9c363830b059a0c440a186d305250c461be846d04e6173429b416382c613cc4d282d70589058e279803503f6287c188840b02c60712188c03516f90c3e01a8b7115d20acc5984305861a1b1c37890dd103e14cc5f842f7900a1c92165cb3316560bdc59642c5806a0d240e242899f96004c00a839482170d74236810b143d09a62a885bc835311cc891413b804a206a080c3a508160ea41e083b3004a06a2078c13b0512040424180f0825709a45be411f89be10ca076c6fd0392058c205811f025614bc39380ed0cdd0abe1ab836107c5059e055834c81ab167c06a816683430c4c5be4085810a0682150c2a1058a0abc1658d8285fb174c89942698d521aac62042058afa02ca022c0450c3d0306310864a808b03040228f52837736cc3428db8831b0eb4841818c830716c426c403b86ba1aa41be402580560bac01d82fd004a060c7bf81fb105a3d2c0dd87cd084106ee1d2803b0375060e012803b074a07ec0dd84c2804b0bac1d282fd06de0094102818305f211e20c1c3a505d6013c20581830ade15cc2344183874a03f408f82eb05fa0dbc012820504d2060a102c357016627ac20280fd009e047c26e83f906121eaa012c3a5016600944f5804f09ba081208fc11f082d0096182853305d6198417e8357004a0264041430585d619841d2815705fa0dbc1ab830485fb0bac1d280b30982198417e83b3009e0816338872909d2081217ec4c105d60e9417e81fb072212e40ab830b092d0bf61d284cb02ae07ec25c403b85fa0e940b1803a85fb0bac1ff8661074a0bf40b18357082e12e42bb836f060b10ec81342fd801a148c28d42f986a60e1a175c0b302510b761bb8a8485970b141ec8d9a853701343ec829a858b0a8415783ef07ae3612157c3f307e20b72150c68913ae0fd41ef8ed085370f6c238428b83f60ca20f7ca2303de07ec5404285a21a27640fa8a1284ff151c2e4425b8e4a0662116c4b10bf507860f085fd07ca1ef2110c221143508ae182822183f607bc545421986ee2a1a0fec6110b4907a60f889f682b311cc689815883c317f40f083e7079e36120f0cd7707b63a920e2c053181906ee059872d02ae1b4c274867f01da3d0a0d4c1f10979068e0fe81f10771056683783af1ed211620aaca7f14ba11ac1c9414f80021b020a5c57b03321a542a89072829315247c041178a42044e50d8059148102360fa8bd880bb14843cb828a80b3014c068805908320174016847b21f6045c033894880b301640298a350bee2a8a02cc0d100a613140ee8067078215f41958527011a103c09183470fda1acc2a784bf00ca052484090771b761bec0d8405380a628d40f8805880bb03444974059822601645518f5700ba2ebc185805305fa28f20a4c47d028f14ac17a405d80a628d4551811300b20dcc02984c5011a017409c81458a3a427a02ec59d001e0bfc0f4833d0666034c3ac857100ba1a8c18e82c480bb0dcc84f88410fd208ac27e859509021b14267805d0e7220fc1dd908d21ba1274377830b028e186c1e9814a80b3014c02c894903f6278202cc9bb03f60162089c0b302260e6a09fd0fb0e49014e61480530166044e25d84a880a70724068813700a62df2033cc37146a0f042cb837103ba04dc5be8311027e019c0898527174e41840a286c908fa129414d406786ae2df4188806706e20abc1b881bb07f9019e5be86a908f608bc13f82c920c20cd4199867501fe06a429581ab033e019c0f08d6d180e39e45d383db05f21004738413f826e2df4016847b0592418407f8067138212c4868865707f904de87f811f809e00b2068c059062a07d412d8a5880b3034408f80590702004451a405981a2047c09b8ba7146a04fc18481770a0e016457f83530c11016636483691fee1314369840b0e262df418f86010f763a1c7118ddf0f421d2c2db8723103a39ec73980590de5047e09b814918822d34524810d08162c2408f8ba682931c9418a80d102ee05240e28ba68293131451a869b0bda043418740d1826e05dc262839f073602cc214872d081604342548b7d174e0c7c35480d0826f13fc25d86c50a520a8409c8ba707020bfc05984a8823f0acc5be40d18d923a7c7eb8e9c80fb0c4c29e406b8afa08b2012c3a5073202cc00680350e5219fc012804f00560e5c01dc1fb0771009623f81371e0d003633f815901fa00940598729001a035406980d90eb20e640a7400d804a02cc394803b01a2056407e803500fa0034004811f00d603a423f80b30e5205220a7ce171bb2072c1dc41498732385c6ec80490442072c2298e5913d609bc79d407d804a02cc394815918060c7401d80d1006a068c0aa814f0f52067c0a4806b01d211fc722839900fa36e4777824d07c23cc2035c0b301ca01ac09b84dd202d068e012815918060c7401d80d1035e048c29640d1810a023c0d181a901c203740684159804a0e9201dc035004a02cc10c815918060b2c39483990cfe0354069848b1e421e440108db900760fac7664219806a00940598729050a) (ReplayFast.packedGroup 6 0x3e42638493026204146ff81931a9d0a7634186d31b6e05fc0c38e351c2a347c0b640f9803216740e1838104f220ac07c81ea852f36b40c9817f030e3a447178e111a3e04c418b816c847300642ce82970b7e15f433880811e75056619480a1142600642ce8159052e16fc2be80fd97b6020407e41598142284c33f8329001a021c0ac8257047200ac1498da506a23b8a11cc15904ae19fc19480190b3a0bd4200913b05fe0e040f2cb8b0526135a0acc7250142284c33f8329001a021c00c859d05ea0a7419e833307020794126815922760aba0acc091038a175411c8158853b0284509867f0652003404380190b3a0bd4025882b03d6032489d809113320c345c5816915aa07542ca8bd483cb0a740f282af8302266214ec38106660cf400c8f7101d244ec04885d522260b043598db11ff102466b58e7706a239ba043c0190b3a037412a824b01223dc40f68f55067a0e0404384ab101a3fe416081050baa37fa043c091010e05bc3d386830da6175474b40fda20a20d439d80fc84ef09cc5e340a18032045440885ed0afe1c945738ff71f5a209c87d8369040e038405080b91ee200b40b780f30d061b4c391823d05b2010418382570cfe0ca4237423d8a620aec25981c51e46169210fc0dd00e607120eec4a713d6198c285408197b6020456e8661047a30620ecc3550709057e00c81690af6057c0ec82850059057e00c852102be0c641c981b483b315fc00c40a98a2202a20e9c2930d21016601683c1125e43ec4d0847b0af61c9402c90ad138d068e12f866a82af00d41978dc4828f35ec1c78da4825f16dc6d541299d663b541a48d96824b362c19f8d94823f136c7d24003800604d208ac0190afe167407280df043d040600c859d028e003207ec2930d1903b63318376816709cc14e402fa24203a2015cd931df20dd47694025876e078200fc6c5210213e423b82930a26195c10486a30ddd006605981290056007c1d2801902ae0b8c1ff8101005e0ee40f880b5080e12f200cc0b30056006408083c1004a13742b7843b0a01007e08083a5003e0bac157811508660f8c22186650f1620d41d4878d04be09dc08f80fd01d9045600f82eb02020e9408a81250896100c222878b061220d401683c1097a1e3422884070f3a113a092c02507810456080801f05d600642b783c105d602cc012850909a6126200fc1010032123c1d280b303ba0ffc00f837b09ba045409284f70e0e1ecc057882f025e0e3457281f5005904961d2801902020ffc00f8115016604a41a980b309ba15bc0f881a303ea02bc0168ae5061611e208ac0b30ce213741e08bdb086615bc1b08705106a1e3422890c7078e02bc572802d08520d9409281d3022a1a9c288872d1e7e3c6c3fa8e94803f0ffc0ee801901660f0425b83a9003e125c2b7836106160c12080c1010781068e19187048277076478041018056040402783a480330e941e08025003204ec231804f072d04ee01583c1074a102c080c025034500661e08025074a02cc26e83990816040400c802501660e3401283610a9a1c1441a878d0e76431c08f801f093204ec0178301085e09cc149869287330094059845d079a1184231846508d20e5c20381f5015e2b940164397878607c42324321942a058c50e83fb0ade13e4240849d0fba1f847a58833213e0c8438143958a4200021c9c5470942354c309426997ce2df454586431725069e2a4826881c70de41c38aa6810b069c2bf8f47066a208c0d680e3017209fc042403587d600d21c8c3ed00690e3e1f48034870f143c01a437d87ce00d21bcc50500690dd61f0803486bb0f7c01a435787ba00d21a8c3db00690d261ea8034868f0f4401a433f879e00d2197c3f500690cb61f9803485370f6c14d415986ce0562082c1c9020905161b98144840f043c103422d8b060d1a060c057018108160cf822c825b0814096406b80d602ca025c04b004908261029118804f082401343278b2a1342188c57310110026004832c806f15fc41180370ff90c3e3038678860b1984813412f8782199c26e864f08d1002e005801b025d0b5e3d382c11fea44540ba420f9f6a083c1e4421188fa09fc04b821120d204641da8586859b360c0c98e6c859715642b042c58a12140a043c091010e00820dbcfcb0f5206d468f4189836e062401642b7806a13b47d282b6856700d43249075056d062e0c3818b1b3d0a8633f83290d063c7a149c641006900ee01d81070225006e00d801501ad080e1018425006909ce235803480772f8401d8c3884a31a0c0298680849f364c0c38e0683fb36ec0fe83b083c3108c150803483b70dcc0a141c5883e078401a417d856e00d2085c4370d46042a0b1c39d0069050e2ca86c50a0e4372091c59703b5046e28b8035806a2eea085c3130a0e1b142ca832e81530de4182409388121aa4410403d8b363eb407285e8807707ec0684035849e13cc01a803b06920b140008527024642da01ac03b143e07ec2798035135100ee04984f3049e00ec1b4803d172e00d4187840b0389024e279824f0c7202a408d803b89e600ec5cb810d09e600ec5cb816901263d5c29887250d35024e1be8457097611b201dc30b059a13cc1b9803b02c6024c0858143143e05f4159861912a615bc16b8ae282fb259c16b86390595050e14385771d36393430c8b2b12ce)))) (q (q (q (ReplayFast.packedGroup 6 0x166c29081b50312057405a80d301aa15f487a8fff070611f407e8043048a1d3c33c80108087054c0ae8765002213b4050855b09920744791823704ba010c8198003088e099413340fd878a3d9c7e4825d0b9e1324021870d0412089206ac02d012a02d400c8521036a062433887251ba6170423e876501423d9c06a8db281f309742e7822481ef03546ce8d79071e368a06ac0d51d6e0cbc75e40d5872200d478640a18eca0282069c15302ba034c00c40b5803214840da815302ba02d4069c57f0a2a0802068c0cf185607fc5d440cf8cc2197c57640b5803202d42be80a6816b0064290800d21ea119c23e80e50cfe02d4063cbd9017f2f1c3318ad48173293c13e8a8a816b1aec05480cd01120c2c058ca7d14e6198c526408983b20e246b58dbf1d061edc197873b0d220222054c1f103b2281c2cc8072814f003401140a582ce1582050c0a11b0e36741a38d788143027475b835d1d4d027601a83491db5003e338800f0065021e60a83a1173d01fe0008671029e19d4032c0811e5101762ed85cf0992083a02ccec51b5e0df477f405788723f2c0dc9075002603a42ed85d9018e07041444055875e1d9405f403b80763aac1a88d7c80770df409240238102003e00782c480231d3c27384eb056d003e0f881dc801b008c006805500590036006805d003100360088023003200347ab803b0059003600c800f08fa008c008859d001a0bd4295854a801b00340118c190032003c16c847d0022167456e8b9317ce2f841af80b5183215d417a852b00b200b2007c00d17b2003c00680190b3a037c7aa838108ea1b4c0118c1901ca00440e481d903f626ec000831d00ae02d437a8dc080af2c041d08ace801f008c008800d001e00b40fd8bd8801f015c0118011001a00642ce8f6d012a003c03280e900da034c18e8759058e012417981ae80af008c00881c9001a00642ce80d901c244847b881ed1eaa0bd41c0816d00ae01940d2843f00da0b5c12687a9038901b60e4800116fa2e4c5f3841517c1016608381790ece0732011c00d0032167484080230a4226ec02ac011007707ec0068bd8804700642ce9081001a008c4dd8527185e014c5ec40238046006423d86d3001a11d401d867f0d7600440e4817703f62e4c1948be7010e0c346db8f05065a0bb201dc00d003215ec1de89bb01320b64011859d210200440e4867f03f60ca4082402380321674840819908f610b400881c9001a070c0b483811eae016441589bb098e037406c80d305de008c03682d9074e1e7c392803b0aba109c334870b092603e414a81310342085c03f8df71b7a37e430b805480db26ec036853107561e7c0e284271062095c02880f703420a2c04840738616409202cc0b10141004600c859d0386004402c857b08f6420400b809d014e0b2402780c321f644ec039823b01fa4344213805081431674840838104f23d5c0f5853102c20b6a04ec00d14690166008800d146a029c00c8115102217b42bf872500b23fdc1b48fad15ce038405c820701e605bc391823c80b305a47ab810d0a61015e2558171018d012e73d8d6f06a239ca008c09900320b6423e800d0b3a0bd422a852b022601642bf85ed014e1c9487d80110fce01041c0884904a21b4c03182570cfe11bc19480d1008d00161a9825f0cee0dbc27b87b10f663d2c3c782e71f621c6c17084d5057e189429f8057041640dc198877d0efe1a5c3a880cf000a0274106870704e2086c32d8636801b003402580a1003219fc06a80a902020d4c12f859d05ea0dbc18a80a509ee3d943d88f4b0f1e1c6c26a82bf0c4a032402b90371ee23d543c183810f960c941df845509c239bc14982571dc50406050804b00320c540528acb02d20e0457b882b0b2a1e047b240a981aa02a4050804b0032255c052898b02d20e042e5838b105503f60538019045e0b24027821f03d9035633b804a8153003408040a780323dc417f80d90c45003602586770032167406f8f55070211ec23e800d03da3dc433f811501ce028402580a701aa00b40ec8467015203f40c990110f6e1cec0e940fd9b7236242da85b70e4a062c6cf8d4f068e0aec6bd40a9805a44ec7b38fc9031a062c2e784c90152367c6a78679028d02a60ca81931e423824741872505720822053c02d03f61b4c1298db71e8606542db8f1e814300642ce80a11426029c23e847b01ce037c006867f06523dc40f68f55070202a43d4817100321a0c36980fd1b6e3bb40fe83491d9502a600c859d014e037c7aa838106d60d0c23d847d001a00b40f68f71065219fc07280e708ce0284509804b038603f42be81830b6e056432b85a50d46063435887ed075a046c0548eb91b3e08fc84783490599063618f85d5092a3a0a054c11b031a37346cf834b030e110437c80a91791060e2be8fb50e1e374c2de84c9092211240c141598d1e204c40a878f1f622b5412f835f08a20a0c1368b88814f028450980190b3a19fc19482f502b20b6404c84550a5608e439280a7020a02c41578998820b0a744cc40b18b3a0e0441581eb02c2182a053c0190b3a0bd433f8329047216cc39281590a56115404c82d90142284c016829d070220ac0f580d3055e0a5c0538367026204141278d4f0d16064c70682571bfd029e37b859d0386169407d85570856029c05842af80320e0441586f70e16) (ReplayFast.packedGroup 6 0x4c5be4029852609cc74785b71ce900765e48b5d00271aac86f4007950e2a0454580b902a9000e00c802d00060c04003852b0a4e14840d680130052007412b831d003215f400686d30d0600bc1d6843f210618142f28f9d006616dc134802b1b5237447728f2f20763bea015c68b0d0a00aa017c0190afa00bc2db803900e900be00c857d0dee07140258038803b0064290801c8053004c0168003000e006429085270a5600740148a1706422842014c257063a01fc149806c803b0c740004013805a000c00381ab035a0064293852b001a04dc4118ae701ca19d412b8671002600741588eff1e520cb46d7401d8026001c01680190a56148400181ab15ce04dc0d6882301ca149c2f38257005219c42bf8f47069e03640e481a506020dc46f483890f6620bc1498c1900ce0c446224013800e00b400c852b0a42000c0d58ae7026e06b441180e50a4e179c014857f1e8e0d3c0e48301001a034c162805b002a0db41c487b10f42004a00acc1900ce07cc58040138556104c32c86631845001e0018019005a001c09b8085002611f407288231f5a2db407f87650ce2095c07b808100b6034400a4013805a000c00380190b82021412b82030e4a0cac0204007800e004c3cb8018802700640038003005a003400e857d21ea3ffc07380e501be095c124823f0d7619fc0178035008a00b46e78da51ca237ac787807906ba1d0c7718fd90026087402a8f26806b00b402b80351c9e379c6cf8dcd06ea01e476e874300263f6402a821d1e2d015e01a8357065e36246ae8d43002601546d6826f13d6072c6a786e7044e36d202ac50d0e12261a01ac6bb008900be35d8035005e0cbc0a38045865202a4066402f805e35846cf80451a8d00be1c88eb91bc2370c0178e5a806b015401a8de51b963c3c0178e5e80ab35246d28d63008b0a0419481e9019900d60ab80351d7e39746f1802f818240ac03c401d8032001c2cd82f50032001c001802d01ce19c412b831d014e03dc0088013003a05747e485cf0a6a01141d6401d8b3606c4278874f0cf1004e24284e50eca06c2008c01100260d5c1ba8d9c8027361c1978eda8023368c786835d1dc1003e7e581b9005d001e0018301005a0c74000800d17aa2d7c5c586431505000e00c802d001a0254008800308fa14ac04d81b5000e03cc37d841d03c205d43038227002601a410884888007004401680950032003400e83f7000e000c09b800f225e03e483a40298cea19c404086c100b100565d3812b024e2df2007c6fb023206ba003c00d036a062403880288007006404a805500ae01cc00086710a4e0fdc006912f1f961ea442a8f2b20ea09747a88013002a06bc00785d90706084c0018251000e34643428d3480e719c40408f2b0d0600ca02bc019012a149c00b85b70b5a16cc02b40558032025429380170afa00e42db804b8b5a015a01cc05d20e90076008802d012a0064006807b0a4e015401c80730afa007402e804b00e9021e21a864880eb1b4c33f868306523bb476583491b6d012e00c857d002e149c006800106ce01ac7db812d0d5e3dac33d82350ca61b540e280e50b560e0c147834d1a7e094c02581f1033e033464281cb18dd012e12981f10a86033464c84cd19e9007600c857d001a02542938055002e16dc2d681c507061b4c791801d000e00cc341800106ce08243578f6b0bb2012c0d7811101ea0af424680a50425012e0068074803b00642db800d0a4e01540258001003200342938055038a3c8c10486a3003a03fc0d7807583ee1a74074404b8da61aec05c8683037a04a4025807518322c7c5e58ad317122844343810905be0d7c13d407584e610c421e8be7064e2f8200ec6bb0032149c27c800d03b201d404381f101622a740b184a3003a1f8a043c019022e198c4f5407583b21b4c03a81f104a62814185804a80eb02c41d08a9480e700e4006802d0032004404a807b0a4e015439280238ce20034011803b9b663bac1a48ec8807300b400c801100f6149c09b803b01ca16dc4118fad033e19d43698039048618ca01cc67f0ce2037c00680d51cca37bc79d80391c6500ee016801900f6004404a800d0a4e01540e2811f026e15fc0398ae71e8e1c947d1834f0dae00ec09586c104e6021a039c02d003201ec04a800d0022149c02a81c51e46090c0cf810f011201cc06c80750a8101ce00c802d0afe1c942df858d0cfe1aec04a87c9069e01cc6d98dd51e763bac0df8f0280e7034c039808081131454413807480f700440168095003200340da818901e605d40098089029a44840e78017038204dc08e838300f6085405184fa80f719fc33880a101a6020402d830300f6011c0484089811200640168095036a0044006818901e605d403780fd02023dbc16380b501423edc0534101800219fc02140fd81ca00b404a80190312004409b811d1f5a19c406a80a0811300b4008808881ab19fc35d80e5001a0204162805b02e606f4069830300f6091c143804708261ec427a826b1b7d034e5d385f3174219845644089803219fc00683830d76005c2da85af01ca119c04a81b5031203cc0ba806f00261b4c3928fad008600047b782c706ce02d438a80a1032e03d405482cb019a02c40448d3105a632da05ac4c91e460acc307825c80871b4c1948683054236dc1ae8eec802300b404a8019001a)) (q (ReplayFast.packedGroup 6 0x15ec23d90f509f200541bf801b17aa2f4c5af82930d5600a200dc0030032001c00085ad04b615ec23d90f517aa0ca414c8e49003d00560f889eb000200640038527000615ec23d90f513ee28c4517825f0b2e31ac0ef8144802311ec06280c30295002600380950032000c2bd847b0cfe000429590f50012011c1498f071b723cc41a8912f1ddd00260088019000615ec23d80070cfe0dc400085270a5643d427c8293225a1b1401486a3001219dc59c8b0d097604dc03581f1146d004600c80030af611ec00380010a5643d433f832917aa0a4c36280099e623d0c17e8fa4800f266400480070366000a004c9bb12ae00440f88019001204dc494400980220dc4800897e80030064000800900050046006894080030004003c00d02c9000600c8003000204dc00c847b002a02ec06c85c104fe007401080110af643d4216867f216e0c740038759036a022c03786d3003607c419486831be23c147338eed1b6e2c845c582290535006e4f58113140e27dc17c8a12802b006423d85c104fe0074010857b21ea0b5407484c7063a00540da828d003211ec2e090810aaa154c00d4021803211ec0a4857b01c2025c047833a803b08b43924011803242042aa85530af611ec87a801105aa03a4263831d002a06d414685c1003741846ad836705860d3412682f105510056006831d0d3a06d2008c019015e02ec007857b08f643d4840858d03b2003485b831d019a0dcc07f8759036a056c00a8011153d00564f0873d005500460ec801100562762008c75f1e960612007c00d1505001e85b831d210a1d62000c019000615ec23d90f5001e0004003400f8032002623d813f0b81001e00c8003065219fc00380970af611ec87a8009001a003c0da81b10bbe095c2fc8bd90d061b4c24f8f2f1e0a04d4345801b006612b40a0400f8032000c194867f0af611ec0a48007012e43d4004845b001a003c24f81e1096a01c41e5825d1f7a0c6c0ce8c1102ea1a0c15080eb1cae38540188f40801f052413f85c10af6095c830809b05ca0a92003c01908f615ec87a80db0002001c897809504ae19fc0da8139001e063c021400f80320ca423d90810b1a003407480c9001e1fbc0f1400f94ba07545274007812a00642bd847b21ea036c00081e10f5206d442a8f2b06360ca40f28bd88007000c00c802d012a0c6c0088007026e0a3400a852b0a4e0b1c007801d038a090c1268f2300421c941b3820905823eac0cf82fa804300647db8022803b003c18d80190a4e14ac163809501ca037c2db85b1004200740098022804300642d885b70b560394007831b0a4e14ac16380950022056c0cf8151005e01240e38020805f005c00c80231f6e01ac02e812d0ca203ea00ec31b058e006404a81af003a08cc118875900463edc09686510ca602b200ec25d0e1a01ac011400f803214ac04a801106360fdc007874708020bea00ac003000e0a3400c8137005a0254008831b0116007400c80950022177c85b87a906363dbc00a876502fa3c8c05040158032025418d8011216e3dbc04587590bbe005401a8657002e1d940e3800d0032029c2be836709de082405586a30e1a06dc174825d0c7a00bc0718379070e07c451c402f801a0dcc33f803903e203340178d9f06923b7201cc9eb0226198c0148a26806b1d9400680190a8a19fc0db837302fa18f479180a1014e004c10485af0d4600d40f889eb0226198c5128a27070e00a201ac0e3019a367c75c837d1de500ae0e681f10ae22a7200ac019012a0c6c7b790b701160a340088015003b025400c8f6f216e11f48308c0f06ce05ec08140158eca06dc015817c802314840eb4007805a000c18d80950032001c008852b0a4e14841ca85e7003a00542db8725038a00fc1fb825c802b007400c802d0006004400383950a4e14ac2f38521012a079c3388039002a36cc1c88ec8802b00b40018007003200442938521003a0e540f38671007219fc0e4852b0bce025400682c500b6005401a81bb07223b3201cc67f1e623cb401a805a803b006401680030022001c1ca81c90a4e14ac2f3852106360254006863d04863c8c00e87250cfe44bc01d82c500b6005401a8eef0bae0cfc7664035a25a011a008c0070636025400c808b090e075c0c480010a2a018408c87c900420cdc83080df015a1c940d340078636025400c80070116121c0eb801108fa00d46078bd906520ce405f80450c7a00e4346404583f2442201cc8131e961c645ea4035803211f42e0809503121c9428a86cf181d004604a831b000e06240eb85df006a00443b287a902f900462ef8095063606240eb812117b21ea40be8dbb017e004201ac007012a0c6c0c481d701160c3c4018bd90cfe0ca40178f23017e02746d6402f9d723aa41ae8d7a8057200c04a8f23018e0282003c31b003214ac2938521000e090c791801d01021c941ad401d805618ac608801c805719247b582fd003b169419a8946802701740434007801a00642958521000e149c27c801306fe06f400e802b005e165c01a86ab054e0a7c56b8be10fe22c8a01acb7d16162aec0768b5c805f2d8c3558bdc805700ac0148ad917962c94331821880572f9c014c6c5213e3924377401d85261ba460c8be117ce427c240856d02c64072009c00d000e00641bf8013179600a45f340138b2e13e400e802917c2) (ReplayFast.packedGroup 5 0x5dc0068329030205ac89d8009038a09341608ff90016027a00ac0190b360bd40008315003211f408d867f0652064c6cf4011851a000418081770032004440b8fe702d6139c27186cd09d6002400d8725003a00540c8801f08fa11ec35f8022803f166c16885b90bf610740af401d868a006200dc4e30032166c2be801b01ce16ea00dc36709d6138c273800102ee006400a824d218a0b0c1608fa50d6617ec23e841c802b166c12e81e1044611f423d83a3056d00461208231048619fc000831500320024008819306523692008c001062a003400c86ed0022005428f8293044100561948d9e8023064c00040098afe2122001c001001a000a003c001001a000c0008507001204f4008800706260d6400d80151f5a2b9c05780ff06fe427c176810b107e210432b8fb10eba1fa413a819b01de106a00dc0070012004400a8ae701fe3eb405790fb00020c4c0fa813d037a141c1bf801b163e427c0a182ed0cc620fc42088450d4a18fc7d880f105461d743b4827504c2098c0cd840d009a009a00dcae701fe3eb407083590002165c0418657021500560038001001207d409e807d17b5001e000800903ea001c5af40118012001c000801103ea2aea008c009000207d456e800100120c4c0fa813d0b2e0064283801115be3eb407280e10d8a0dfc15690dd05da2104355863d05261fa456b8525004a106a008c001027a01f2004c007000200340048315225a1f4c7b24009801a1b140038a67149e2a2c00085070012024c05c90fb17b500260068a4f06b2000428385950d8a024c5ed8fad015e1e2452e4007801a001c541800d000e294c1488000800f001c00c82b501fe102c00081f500122f6c5e986a700be15bc1674009800200640fa800710520384072840b009e010404686c5000204f42cb8507001a236c42087e9216a106c1db81c5164618f416e4007803220a407080e50afe2124205804f0002195c00381f5011a020402084370d4604f4283837f024600a40c9863d05261a2c0318d56800f195c0278001001a0b1405c8437062a1a8c0ed400382ee0a12000c0070022002400c80010a4e014c0048019000e000c2bd847b21ea30ba008cbd90013005400880090002006400380030af611ec87a800d003616b45418a9f072a42844208739019a007a00dc0150022002400c8001000e14ac001857b08f643d427c800d05262a0c54f839506e600a4351806a802b00240068aa5001a000400c80070012149c54e8011000627641b1857b08f643d45298a9f14c204ec0e581a28023006400080070a56149c00190fb0e4a0042004c003001204fc00480190002001c293852b0006))) (q (q (ReplayFast.packedGroup 4 0x364400e802102fe1d9471380170409001600c851f00160024000800d04e6003c00b8aed03ea001452f40178032002c28f8293001214640008177001a013c87d80c3059202f4099867501ae03a412a81f505623a2a007c00b0012000400681f503f6274400289ea8017007c00c851f0a32003c00d80770526005c2cd800102ee00740109031016e002c245844d0ec9002e0008177001a002c0744021830e05fc7028df306a21384701401f8032147c28c800f003601dc149800102ee003400e85e7009e030c16480bd0266032a00ec077038a13840bf8e2706fa389200dc293003211ec072800310523eb436086750ce20192007c0190a3e0a4c00a80190a3e0a4c0048519000205dc006801b1ad20a1406e8ddd01c200040bb8019001e00dc41181df01e6387a00dc0190a3e0a4c28c82551b22000c13b804f21f61b0433a8da6802b0064073812e8013000418a831316be000418a80090023001c5ea40098012000418683151715002600c80010602003414680110666002407080e70132092c12c880d1052057c8899123215a356c22f822b03de0a4c059400980220d0c1a08333051a00642cd8001062a0c0400a851f0a3206a4004847b01ca16dc414867f065206040c1913b0045002633f80190a3e0044199828d060214640d48001062a) (ReplayFast.packedGroup 3 0xc002803d0031003e08d82931d02095c786400b8002003411580050032166c2bf85e905ee16f2002c00500020034005808d1515002e006800103ea2a8a002c0190a32147c000800d0012001412c82570016003c388801304e609dc0fa8a9080273594734817f069238742708e6a801f006428f85190012001412b800b001e000c00c90fb018643443cf865100a1003e0008177001a1714164828480170004006801908f616dc2d88f230026002c0408e94801707d41628e94800b006428f82930a320004002847b0b6e00540c3817f1c1e38b43b284e11d820d2477340058032147c14980090a3200040028e7504aa)) (q (ReplayFast.packedGroup 1 0x5dc0068019000615fc14240038006002c00280190b36420400480cf1836198c57d40098032166c00285bb08fa000c840867100160004004800e8007) (ReplayFast.packedGroup 0 0x28003000e000400681f5153d001600880038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25708 : (runProg 6 (evenMask 217) (s25708,get4 s25708 0) p25708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h60 h63 h64 h72 h80 h84 h88 h103 h124 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u120 := (R u88 (R u84 (R u72 Z1246 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s25708 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 Z796 16),Z5121,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1851,(R (R (R Z5764 u39 39) u103 103) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2532 49),(R Z7256 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4195 u86 86),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1167,(R Z5259 u96 96),Z1167,Z1167⟩,⟨(R u45 Z2084 45),Z6212,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z7713,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z462,(R (R (R Z4635 u39 39) u103 103) u120 120),Z462,Z462⟩,⟨Z1413,(R (R Z5495 u86 86) u120 120),Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6610,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7810,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4987 u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1591 93),(R Z5639 u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6848,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z923 84),Z5152,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1868,Z5800,Z1868,Z1868⟩,⟨(R u49 Z2588 49),Z7349,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4338 u39 39) u86 86) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R (R Z5287 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2159,Z6370,Z2159,Z2159⟩,⟨Z2942,Z7733,Z2942,Z2942⟩⟩,⟨⟨Z500,(R Z4906 u86 86),Z500,Z500⟩,⟨(R u29 Z1468 29),(R (R (R (R Z5534 u39 39) u87 87) u96 96) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7829 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z599,(R (R Z5008 u96 96) u120 120),Z599,Z599⟩,⟨Z1735,Z5678,Z1735,Z1735⟩,⟨Z2435,(R Z6868 u64 64),Z2435,Z2435⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),(R Z5179 u120 120),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1943,(R Z5848 u120 120),Z1943,Z1943⟩,⟨(R u60 Z2645 60),Z7539,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4519 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1354,(R Z5438 u86 86),Z1354,Z1354⟩,⟨Z2187,Z6500,Z2187,Z2187⟩,⟨Z2999,(R Z7758 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z524,(R (R Z4929 u39 39) u103 103),Z524,Z524⟩,⟨(R u93 Z1491 93),(R Z5566 u87 87),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2306 45),(R Z6712 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z7849,Z3351,Z3351⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5038 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1800,(R Z5712 u96 96),Z1800,Z1800⟩,⟨(R Z2486 u80 80),Z6990,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1050 29),(R (R (R Z5227 u39 39) u87 87) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1974,Z6021,Z1974,Z1974⟩,⟨Z2749,Z7623,Z2749,Z2749⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4584,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1389,(R (R (R Z5465 u39 39) u86 86) u103 103),Z1389,Z1389⟩,⟨Z2224,Z6560,Z2224,Z2224⟩,⟨(R u60 Z3060 60),Z7782,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z550,(R Z4964 u86 86),Z550,Z550⟩,⟨(R u29 Z1509 29),(R Z5601 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6811,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3452⟩,⟨⟨(R u16 Z732 16),(R Z5069 u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1828,(R (R Z5734 u96 96) u120 120),Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z7130,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3795,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5132,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1855,Z5772,Z1855,Z1855⟩,⟨(R u113 Z2552 113),Z7274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4212 u96 96),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 Z1260 29),(R Z5263 u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2121 109),(R Z6230 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R Z7717 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z475,(R (R Z4644 u39 39) u103 103),Z475,Z475⟩,⟨Z1419,(R (R Z5504 u86 86) u120 120),Z1419,Z1419⟩,⟨Z2253,Z6634,Z2253,Z2253⟩,⟨Z3195,(R Z7816 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z577 16),Z4993,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5654 u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u109 Z2364 109),Z6852,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z954,Z5160,Z954,Z954⟩,⟨(R u109 Z1906 109),(R (R (R Z5819 u39 39) u103 103) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2602 113),Z7373,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4390 u39 39) u87 87) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,Z5293,Z1321,Z1321⟩,⟨Z2171,(R Z6400 u64 64),Z2171,Z2171⟩,⟨(R u60 Z2959 60),Z7737,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z504,(R (R Z4913 u39 39) u103 103),Z504,Z504⟩,⟨(R u29 Z1473 29),(R (R (R Z5543 u39 39) u87 87) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2283,Z6684,Z2283,Z2283⟩,⟨(R (R (R Z3314 u96 96) u120 120) u127 127),Z7834,(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z606,(R Z5017 u120 120),Z606,Z606⟩,⟨Z1753,(R (R Z5685 u39 39) u103 103),Z1753,Z1753⟩,⟨(R Z2456 u64 64),Z6872,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3591⟩⟩,⟨⟨⟨Z87,Z4052,Z87,Z87⟩,⟨(R u88 (R u84 Z1026 84) 88),(R Z5188 u120 120),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1949,Z5964,Z1949,Z1949⟩,⟨(R (R Z2675 u120 120) u124 124),Z7543,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z300,(R Z4527 u96 96),Z300,Z300⟩,⟨Z1358,(R Z5445 u86 86),Z1358,Z1358⟩,⟨Z2198,Z6514,Z2198,Z2198⟩,⟨(R u60 Z3009 60),(R Z7762 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z534,(R Z4933 u120 120),Z534,Z534⟩,⟨(R u93 Z1495 93),(R Z5575 u87 87),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),Z6742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3357⟩,⟨⟨Z671,Z5045,Z671,Z671⟩,⟨Z1815,(R Z5718 u96 96),Z1815,Z1815⟩,⟨(R u49 Z2494 49),Z7012,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z5239 u39 39) u103 103),Z1101,Z1101⟩,⟨Z2041,Z6046,Z2041,Z2041⟩,⟨Z2777,Z7689,Z2777,Z2777⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4595,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1400,(R (R Z5469 u86 86) u120 120),Z1400,Z1400⟩,⟨Z2233,(R Z6566 u64 64),Z2233,Z2233⟩,⟨(R u60 Z3067 60),Z7789,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z557,(R Z4970 u87 87),Z557,Z557⟩,⟨(R u93 Z1536 93),(R Z5606 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2332 45),Z6833,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3465⟩,⟨⟨(R Z772 u80 80),(R Z5093 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1832,(R Z5741 u96 96),Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z7158,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5139 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z5779 u120 120),Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z7283,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z4224 u39 39) u103 103),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u93 Z1287 93),(R (R Z5277 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2138,Z6256,Z2138,Z2138⟩,⟨(R (R Z2865 u24 24) u64 64),Z7723,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z488,(R Z4659 u120 120),Z488,Z488⟩,⟨(R u60 Z1426 60),(R Z5516 u87 87),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2258 60),(R Z6652 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3207,Z7820,Z3207,Z3207⟩⟩,⟨⟨Z581,Z4997,Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5658 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6857,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z970 84),(R (R Z5166 u39 39) u103 103),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1927,(R (R Z5826 u39 39) u103 103),Z1927,Z1927⟩,⟨(R u113 Z2612 113),Z7390,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z257,(R (R Z4440 u39 39) u103 103),Z257,Z257⟩,⟨Z1330,Z5301,Z1330,Z1330⟩,⟨Z2177,Z6424,Z2177,Z2177⟩,⟨Z2990,Z7742,Z2990,Z2990⟩⟩,⟨⟨Z508,Z4919,Z508,Z508⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5547 u87 87) u120 120),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2292 u124 124),Z6694,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3319,(R Z7839 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z613 u80 80),(R Z5025 u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨Z2472,Z6876,Z2472,Z2472⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4079 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),(R Z5213 u86 86),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1961,Z5992,Z1961,Z1961⟩,⟨(R u113 Z2713 113),Z7553,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4539 u96 96) u120 120),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1368,(R Z5452 u86 86),Z1368,Z1368⟩,⟨Z2211,Z6528,Z2211,Z2211⟩,⟨(R (R Z3047 u124 124) u127 127),Z7770,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z541,(R (R Z4955 u86 86) u96 96),Z541,Z541⟩,⟨(R u29 Z1501 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),(R Z6763 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩,⟨⟨Z715,(R Z5059 u87 87),Z715,Z715⟩,⟨Z1820,(R Z5723 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z7025,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z5245,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z2052 u8 8) u39 39),Z6092,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2784 u86 86) u120 120),Z7702,(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z429,(R (R Z4623 u39 39) u103 103),Z429,Z429⟩,⟨Z1405,(R Z5475 u86 86),Z1405,Z1405⟩,⟨Z2238,Z6582,Z2238,Z2238⟩,⟨(R (R u60 Z3075 60) u64 64),Z7797,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z562,(R Z4974 u87 87),Z562,Z562⟩,⟨(R u29 Z1556 29),(R Z5613 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2336 45),Z6839,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨(R u16 Z780 16),(R (R Z5098 u86 86) u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1836,(R (R Z5753 u39 39) u103 103),Z1836,Z1836⟩,⟨(R u49 Z2524 49),Z7168,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,(R Z5143 u96 96),Z900,Z900⟩,⟨Z1864,(R (R (R Z5792 u39 39) u103 103) u120 120),Z1864,Z1864⟩,⟨(R u49 Z2576 49),Z7312,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4236,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1307,(R Z5281 u120 120),Z1307,Z1307⟩,⟨Z2152,Z6278,Z2152,Z2152⟩,⟨(R u113 Z2921 113),(R Z7729 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z4688,Z496,Z496⟩,⟨Z1442,(R Z5526 u87 87),Z1442,Z1442⟩,⟨Z2269,(R Z6670 u64 64),Z2269,Z2269⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7825,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z585,(R (R (R Z5004 u39 39) u96 96) u103 103),Z585,Z585⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6862 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z5172,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1936,(R Z5839 u120 120),Z1936,Z1936⟩,⟨(R u113 Z2617 113),Z7514,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4471 u96 96),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1349,(R (R Z5426 u86 86) u87 87),Z1349,Z1349⟩,⟨Z2183,Z6440,Z2183,Z2183⟩,⟨(R Z2995 u124 124),Z7750,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨(R u93 Z1487 93),(R (R (R Z5559 u39 39) u87 87) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2301 45),Z6704,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3333,Z7844,Z3333,Z3333⟩⟩,⟨⟨Z618,(R (R Z5031 u39 39) u103 103),Z618,Z618⟩,⟨(R Z1787 u39 39),(R Z5708 u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2482,(R Z6880 u64 64),Z2482,Z2482⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4090 u39 39) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5218 u86 86) u120 120),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨Z2737,(R Z7563 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4560 u39 39) u103 103),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1380,(R (R Z5458 u86 86) u96 96),Z1380,Z1380⟩,⟨Z2219,Z6544,Z2219,Z2219⟩,⟨(R Z3051 u127 127),Z7776,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z545,(R Z4959 u86 86),Z545,Z545⟩,⟨(R u29 Z1505 29),Z5596,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6775,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3422⟩,⟨⟨(R Z721 u80 80),(R (R Z5065 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1824,(R (R (R (R Z5728 u39 39) u96 96) u103 103) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2511 113),(R Z7033 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4164,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1121 u24 24),Z5252,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u72 Z2069 72),Z6184,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z7709,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4630 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R (R Z5483 u39 39) u86 86) u103 103),Z1409,Z1409⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7804,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z567,(R Z4980 u96 96),Z567,Z567⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5623,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2356 109),Z6843,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3496⟩,⟨⟨(R u16 Z787 16),(R Z5109 u87 87),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1846,Z5759,Z1846,Z1846⟩,⟨(R u49 Z2528 49),Z7240,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3773,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u16 (R Z798 u8 8) 16),Z5128,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1852,Z5768,Z1852,Z1852⟩,⟨(R u113 Z2549 113),Z7259,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4203,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R Z1170 u24 24),(R (R (R Z5260 u39 39) u96 96) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2096 45),Z6214,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),Z7714,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z469,(R (R (R Z4636 u39 39) u103 103) u120 120),Z469,Z469⟩,⟨Z1414,(R Z5497 u86 86),Z1414,Z1414⟩,⟨Z2249,Z6620,Z2249,Z2249⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7811 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4989,Z573,Z573⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5645,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨(R u109 Z2361 109),Z6849,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3505⟩⟩,⟨⟨⟨Z35,Z3861,Z35,Z35⟩,⟨(R u84 Z924 84),(R (R Z5157 u39 39) u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1869,Z5805,Z1869,Z1869⟩,⟨(R u49 Z2589 49),Z7351,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4339 u39 39) u86 86) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,(R (R (R Z5288 u39 39) u103 103) u120 120),Z1316,Z1316⟩,⟨Z2160,Z6372,Z2160,Z2160⟩,⟨Z2946,Z7734,Z2946,Z2946⟩⟩,⟨⟨Z501,(R Z4910 u96 96),Z501,Z501⟩,⟨(R u29 Z1469 29),(R (R Z5535 u87 87) u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2277,Z6680,Z2277,Z2277⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7830,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z600,(R Z5010 u96 96),Z600,Z600⟩,⟨Z1736,(R (R Z5681 u39 39) u103 103),Z1736,Z1736⟩,⟨(R u16 Z2442 16),Z6869,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z5181,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1945,Z5855,Z1945,Z1945⟩,⟨(R Z2651 u20 20),Z7540,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u72 Z288 72),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1355,(R (R Z5439 u86 86) u120 120),Z1355,Z1355⟩,⟨Z2188,Z6504,Z2188,Z2188⟩,⟨(R u60 Z3003 60),Z7759,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z528,Z4930,Z528,Z528⟩,⟨(R u93 Z1492 93),(R Z5567 u87 87),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6727,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,(R Z7851 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5040,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1812 u103 103),(R (R Z5713 u96 96) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2487 u80 80),Z6994,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4099,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1051 29),(R Z5230 u87 87),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1975,Z6024,Z1975,Z1975⟩,⟨Z2750,Z7625,Z2750,Z2750⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4590 u39 39) u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1394,(R Z5466 u86 86),Z1394,Z1394⟩,⟨Z2225,Z6561,Z2225,Z2225⟩,⟨(R u60 Z3061 60),Z7783,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z551,(R Z4967 u87 87),Z551,Z551⟩,⟨(R u29 Z1510 29),(R Z5602 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6812,Z2329,Z2329⟩,Z3454⟩,⟨⟨Z750,Z5071,Z750,Z750⟩,⟨Z1829,(R Z5736 u96 96),Z1829,Z1829⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5133,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5774,Z1856,Z1856⟩,⟨(R u113 Z2553 113),(R Z7277 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4219,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1278,(R (R Z5264 u96 96) u120 120),Z1278,Z1278⟩,⟨(R u109 Z2122 109),(R Z6232 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2852,Z7720,Z2852,Z2852⟩⟩,⟨⟨Z478,Z4651,Z478,Z478⟩,⟨(R u60 Z1420 60),(R (R Z5510 u87 87) u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2254 60),Z6644,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3199,(R Z7817 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4994 u39 39) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5655 u39 39) u96 96) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2365 109),Z6853,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z957 u20 20),(R Z5161 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1920 u103 103),(R (R Z5821 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2603 113),Z7383,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4391 u39 39) u87 87) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,(R Z5294 u120 120),Z1322,Z1322⟩,⟨Z2172,Z6408,Z2172,Z2172⟩,⟨(R u60 Z2962 60),Z7738,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z505,Z4915,Z505,Z505⟩,⟨(R u29 Z1474 29),(R Z5544 u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2286,(R Z6685 u64 64),Z2286,Z2286⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7835,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z607,(R (R Z5021 u39 39) u103 103),Z607,Z607⟩,⟨Z1756,Z5687,Z1756,Z1756⟩,⟨Z2466,(R Z6873 u64 64),Z2466,Z2466⟩,Z3595⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R u88 (R u84 Z1027 84) 88),(R Z5209 u86 86),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1951,Z5968,Z1951,Z1951⟩,⟨Z2681,Z7544,Z2681,Z2681⟩⟩,⟨⟨Z314,(R Z4528 u96 96),Z314,Z314⟩,⟨Z1359,(R (R (R Z5446 u39 39) u86 86) u103 103),Z1359,Z1359⟩,⟨Z2199,Z6516,Z2199,Z2199⟩,⟨(R u63 Z3018 63),Z7764,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z536,Z4935,Z536,Z536⟩,⟨(R u93 Z1498 93),(R Z5579 u87 87),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),Z6753,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3359⟩,⟨⟨(R u16 Z682 16),(R Z5047 u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1817 u103 103),(R Z5719 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2497 49),Z7016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1105,Z5240,Z1105,Z1105⟩,⟨Z2042,Z6062,Z2042,Z2042⟩,⟨(R Z2781 u120 120),Z7697,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z406,Z4596,Z406,Z406⟩,⟨Z1401,(R Z5471 u86 86),Z1401,Z1401⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨(R u60 Z3068 60),(R Z7790 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z558,(R (R (R Z4971 u39 39) u87 87) u103 103),Z558,Z558⟩,⟨Z1553,(R (R Z5609 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2333 45),Z6835,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3470⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5094 u39 39) u86 86) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,(R (R Z5743 u96 96) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z7159,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5140 u39 39) u96 96) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,Z5781,Z1861,Z1861⟩,⟨(R u113 Z2557 113),Z7285,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z182,Z4227,Z182,Z182⟩,⟨(R u93 Z1292 93),Z5278,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,Z6260,Z2145,Z2145⟩,⟨(R (R Z2866 u24 24) u64 64),Z7725,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z489,Z4668,Z489,Z489⟩,⟨(R u60 Z1429 60),(R (R Z5521 u87 87) u96 96),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2259 60),Z6654,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3208,Z7821,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z582 16),Z5000,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5659 u96 96) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2386 45),Z6859,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R (R Z5167 u39 39) u103 103),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1930,(R (R (R Z5828 u39 39) u103 103) u120 120),Z1930,Z1930⟩,⟨(R u113 Z2613 113),(R Z7391 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z264,Z4444,Z264,Z264⟩,⟨Z1341,(R Z5303 u120 120),Z1341,Z1341⟩,⟨Z2178,Z6428,Z2178,Z2178⟩,⟨Z2991,Z7746,Z2991,Z2991⟩⟩,⟨⟨Z509,(R Z4922 u86 86),Z509,Z509⟩,⟨(R u93 Z1484 93),(R Z5549 u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),Z6696,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,Z7840,Z3320,Z3320⟩⟩,⟨⟨(R Z614 u80 80),Z5027,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1762,(R Z5694 u120 120),Z1762,Z1762⟩,⟨Z2473,(R Z6877 u64 64),Z2473,Z2473⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4080 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),(R (R (R Z5214 u39 39) u86 86) u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1962,Z5996,Z1962,Z1962⟩,⟨(R u113 Z2714 113),Z7557,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4547 u96 96),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1369,(R (R Z5455 u86 86) u96 96),Z1369,Z1369⟩,⟨Z2212,(R Z6532 u64 64),Z2212,Z2212⟩,⟨(R (R Z3048 u124 124) u127 127),Z7772,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z542,(R Z4956 u86 86),Z542,Z542⟩,⟨(R u29 Z1502 29),Z5592,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6766,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3403⟩,⟨⟨(R Z718 u80 80),(R Z5062 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1821,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z7029,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4158 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z5249,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6100 u64 64),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2785 u86 86),Z7703,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4624 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R Z5476 u86 86),Z1406,Z1406⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨(R (R u60 Z3077 60) u64 64),Z7799,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z563,(R (R Z4975 u87 87) u120 120),Z563,Z563⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5617 u39 39) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2337 45),Z6840,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3491⟩,⟨⟨(R u16 Z781 16),(R Z5100 u86 86),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1837,Z5754,Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z7182,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,(R (R Z5144 u96 96) u120 120),Z901,Z901⟩,⟨Z1865,(R (R Z5794 u39 39) u103 103),Z1865,Z1865⟩,⟨(R u49 Z2578 49),Z7323,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u84 Z187 84),Z4247,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨Z2156,Z6284,Z2156,Z2156⟩,⟨(R u113 Z2927 113),Z7730,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z4704,Z497,Z497⟩,⟨(R u84 Z1447 84),(R Z5527 u87 87),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2270,(R Z6672 u64 64),Z2270,Z2270⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7826 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z589,(R Z5005 u96 96),Z589,Z589⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨(R u109 Z2409 109),Z6863,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),Z5173,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1937,Z5841,Z1937,Z1937⟩,⟨Z2626,Z7523,Z2626,Z2626⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4482 u39 39) u103 103),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1350,(R (R Z5432 u86 86) u96 96),Z1350,Z1350⟩,⟨Z2184,Z6444,Z2184,Z2184⟩,⟨(R Z2996 u124 124),(R Z7753 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z516,(R Z4926 u96 96),Z516,Z516⟩,⟨(R u93 Z1488 93),(R (R (R Z5560 u39 39) u87 87) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2302 45),(R Z6706 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3335,(R Z7845 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5032 u39 39) u103 103) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1788 u39 39),(R (R (R Z5709 u39 39) u96 96) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2483 u80 80),Z6951,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4091 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1035 84),(R Z5220 u86 86),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1971,Z6012,Z1971,Z1971⟩,⟨Z2738,Z7590,Z2738,Z2738⟩⟩,⟨⟨(R u72 Z383 72),Z4566,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1382,(R (R Z5459 u86 86) u96 96),Z1382,Z1382⟩,⟨Z2220,Z6548,Z2220,Z2220⟩,⟨(R u60 Z3054 60),Z7777,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,(R Z4960 u86 86),Z546,Z546⟩,⟨(R u29 Z1506 29),(R Z5598 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6798,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3427⟩,⟨⟨Z722,Z5066,Z722,Z722⟩,⟨Z1825,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z7087,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4168,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1160,Z5253,Z1160,Z1160⟩,⟨(R u72 Z2071 72),Z6192,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),Z7710,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4631 u39 39) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R (R Z5486 u39 39) u86 86) u103 103),Z1410,Z1410⟩,⟨Z2243,Z6596,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7806,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z568,Z4981,Z568,Z568⟩,⟨(R u29 Z1567 29),(R (R Z5627 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2357 109),Z6844,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3498⟩,⟨⟨(R u16 Z789 16),(R Z5110 u87 87),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1847,(R (R Z5761 u39 39) u103 103),Z1847,Z1847⟩,⟨(R u49 Z2529 49),Z7241,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3793,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u16 (R Z799 u8 8) 16),Z5129,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1853,Z5769,Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z7266,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u72 Z172 72),Z4204,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1172 u24 24),(R Z5261 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z2110 109),Z6218,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7715,Z2841,Z2841⟩⟩,⟨⟨Z471,(R (R Z4642 u39 39) u103 103),Z471,Z471⟩,⟨Z1416,(R (R Z5499 u86 86) u120 120),Z1416,Z1416⟩,⟨(R u60 Z2250 60),(R Z6628 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7813,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z574,(R Z4991 u96 96),Z574,Z574⟩,⟨(R u16 Z1612 16),(R Z5648 u120 120),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2362 109),Z6850,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z934 u86 86),Z5158,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1870,(R Z5807 u120 120),Z1870,Z1870⟩,⟨(R u49 Z2590 49),Z7356,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4356 u86 86) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1317,(R (R Z5290 u39 39) u103 103),Z1317,Z1317⟩,⟨Z2161,Z6382,Z2161,Z2161⟩,⟨(R u60 Z2950 60),Z7735,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z502,Z4911,Z502,Z502⟩,⟨(R u29 Z1470 29),(R (R Z5536 u87 87) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2279,Z6681,Z2279,Z2279⟩,⟨(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R Z7832 u64 64),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3312 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z601,(R (R Z5013 u39 39) u103 103),Z601,Z601⟩,⟨Z1749,(R (R Z5682 u39 39) u103 103),Z1749,Z1749⟩,⟨(R u16 Z2444 16),Z6870,(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1023 84),(R Z5183 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1946,(R Z5858 u120 120),Z1946,Z1946⟩,⟨(R u84 Z2664 84),Z7541,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z291,(R (R (R Z4523 u39 39) u96 96) u103 103),Z291,Z291⟩,⟨Z1356,(R Z5441 u86 86),Z1356,Z1356⟩,⟨Z2189,Z6508,Z2189,Z2189⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7760,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z531,Z4931,Z531,Z531⟩,⟨(R u93 Z1493 93),(R Z5572 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2313 109),Z6739,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z7852 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5042,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1813 u103 103),(R Z5715 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2490 49),Z6995,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4104,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),(R (R Z5231 u87 87) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1976,(R Z6026 u64 64),Z1976,Z1976⟩,⟨Z2754,(R Z7626 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (R Z4591 u39 39) u103 103),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1395,(R Z5467 u86 86),Z1395,Z1395⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨(R u60 Z3062 60),Z7785,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z555,(R (R Z4968 u87 87) u96 96),Z555,Z555⟩,⟨(R u93 Z1532 93),(R Z5603 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6831,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨Z767,(R (R Z5091 u86 86) u96 96),Z767,Z767⟩,⟨Z1830,(R Z5738 u96 96),Z1830,Z1830⟩,⟨(R u113 Z2517 113),Z7152,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5136,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1857,(R Z5775 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z7279,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z176,(R (R Z4222 u39 39) u103 103),Z176,Z176⟩,⟨(R u93 Z1281 93),(R Z5266 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6244,Z2133,Z2133⟩,⟨(R (R Z2862 u24 24) u64 64),Z7721,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z483,Z4652,Z483,Z483⟩,⟨(R u60 Z1423 60),(R (R (R Z5513 u39 39) u87 87) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2255,Z6648,Z2255,Z2255⟩,⟨Z3202,Z7818,Z3202,Z3202⟩⟩,⟨⟨Z579,Z4995,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5656 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2382,(R Z6855 u64 64),Z2382,Z2382⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z5163,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1924,(R (R Z5823 u39 39) u103 103),Z1924,Z1924⟩,⟨(R u113 Z2604 113),(R Z7387 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,(R Z4427 u96 96),Z244,Z244⟩,⟨Z1323,Z5296,Z1323,Z1323⟩,⟨Z2173,Z6412,Z2173,Z2173⟩,⟨Z2965,(R Z7740 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z506,Z4916,Z506,Z506⟩,⟨(R u29 Z1475 29),(R Z5545 u87 87),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u124 124),(R Z6688 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),(R Z7836 u64 64),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z611,Z5022,Z611,Z611⟩,⟨Z1759,Z5688,Z1759,Z1759⟩,⟨Z2467,Z6874,Z2467,Z2467⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4056,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z5210 u86 86),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨(R u49 Z2682 49),(R Z7545 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4531 u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R Z5449 u86 86),Z1360,Z1360⟩,⟨Z2209,Z6520,Z2209,Z2209⟩,⟨Z3045,(R Z7765 u64 64),Z3045,Z3045⟩⟩,⟨⟨Z537,(R (R Z4952 u86 86) u87 87),Z537,Z537⟩,⟨(R u93 Z1499 93),(R (R Z5582 u87 87) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),Z6757,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3373⟩,⟨⟨Z696,(R Z5052 u120 120),Z696,Z696⟩,⟨Z1818,(R Z5720 u96 96),Z1818,Z1818⟩,⟨(R u49 Z2505 49),Z7018,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4147 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1112,Z5242,Z1112,Z1112⟩,⟨Z2044,Z6082,Z2044,Z2044⟩,⟨(R (R Z2782 u86 86) u120 120),Z7698,(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4607 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1403,(R (R (R Z5473 u39 39) u86 86) u103 103),Z1403,Z1403⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨(R u60 Z3072 60),Z7792,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z559,(R Z4972 u87 87),Z559,Z559⟩,⟨(R u29 Z1554 29),Z5610,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),Z6836,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3471⟩,⟨⟨(R Z774 u80 80),(R Z5096 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1834,(R Z5745 u96 96),Z1834,Z1834⟩,⟨Z2522,Z7165,Z2522,Z2522⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5141 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R (R Z5790 u39 39) u103 103),Z1862,Z1862⟩,⟨(R u113 Z2558 113),Z7288,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4228,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u93 Z1293 93),Z5279,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6272,Z2150,Z2150⟩,⟨Z2893,(R Z7726 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z491,(R Z4679 u120 120),Z491,Z491⟩,⟨(R u60 Z1432 60),(R Z5522 u87 87),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2261 60),Z6664,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3209,(R Z7822 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z583 16),(R Z5002 u96 96),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5661 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6860,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),(R (R (R Z5168 u39 39) u103 103) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1931,(R (R Z5830 u39 39) u103 103),Z1931,Z1931⟩,⟨(R u113 Z2615 113),Z7393,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z4448,Z267,Z267⟩,⟨Z1343,Z5305,Z1343,Z1343⟩,⟨Z2180,Z6430,Z2180,Z2180⟩,⟨(R Z2993 u124 124),Z7748,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z510,(R Z4923 u87 87),Z510,Z510⟩,⟨(R u93 Z1485 93),(R (R (R Z5551 u39 39) u87 87) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R Z6698 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3325,(R Z7841 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z5029 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1763,Z5696,Z1763,Z1763⟩,⟨Z2475,Z6878,Z2475,Z2475⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4081,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z5215 u86 86),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨(R u113 Z2726 113),Z7559,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4548 u96 96),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1370,(R (R (R (R Z5456 u39 39) u86 86) u96 96) u103 103),Z1370,Z1370⟩,⟨Z2214,Z6536,Z2214,Z2214⟩,⟨(R Z3049 u124 124),Z7774,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z543,(R Z4957 u86 86),Z543,Z543⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3413⟩,⟨⟨(R Z719 u80 80),Z5063,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1822,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2509 113),(R Z7030 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3675⟩⟩,⟨⟨⟨Z139,(R (R Z4159 u39 39) u103 103),Z139,Z139⟩,⟨(R Z1118 u24 24),(R (R Z5250 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6150,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2786 u86 86) u120 120),Z7706,(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4627 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R Z5479 u86 86),Z1407,Z1407⟩,⟨Z2240,Z6586,Z2240,Z2240⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7802 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z564,(R Z4977 u87 87),Z564,Z564⟩,⟨(R u29 Z1564 29),Z5618,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),Z6841,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨(R u16 Z783 16),(R Z5103 u87 87),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1838,Z5756,Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z7207,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),(R Z5146 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1866,Z5797,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7345,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4327 u86 86) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1310,(R (R Z5285 u39 39) u103 103),Z1310,Z1310⟩,⟨Z2157,Z6288,Z2157,Z2157⟩,⟨(R u113 Z2928 113),(R Z7731 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,(R Z4715 u120 120),Z498,Z498⟩,⟨(R u84 Z1453 84),(R (R Z5532 u87 87) u96 96),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2272,Z6673,Z2272,Z2272⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7827,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,(R Z5006 u96 96),Z594,Z594⟩,⟨Z1723,Z5670,Z1723,Z1723⟩,⟨(R u109 Z2412 109),Z6864,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),(R Z5174 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1938,(R Z5843 u120 120),Z1938,Z1938⟩,⟨Z2628,(R Z7530 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z282,(R (R Z4483 u39 39) u103 103),Z282,Z282⟩,⟨Z1352,(R Z5434 u86 86),Z1352,Z1352⟩,⟨Z2185,(R Z6448 u64 64),Z2185,Z2185⟩,⟨Z2997,Z7754,Z2997,Z2997⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R u93 Z1489 93),(R (R (R Z5561 u39 39) u87 87) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2303 45),(R Z6708 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3337,Z7846,Z3337,Z3337⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5034 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,(R Z5710 u96 96),Z1789,Z1789⟩,⟨(R Z2484 u80 80),Z6986,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4092 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),(R (R Z5224 u87 87) u96 96),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨Z2743,Z7591,Z2743,Z2743⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z4568,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1383,(R (R (R Z5460 u86 86) u96 96) u120 120),Z1383,Z1383⟩,⟨Z2222,Z6550,Z2222,Z2222⟩,⟨(R u60 Z3055 60),Z7778,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,(R Z4961 u86 86),Z547,Z547⟩,⟨(R u29 Z1507 29),(R Z5599 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6802,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨Z724,Z5067,Z724,Z724⟩,⟨Z1826,(R Z5732 u96 96),Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z7122,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4172,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1161,(R Z5254 u120 120),Z1161,Z1161⟩,⟨(R u72 Z2074 72),Z6200,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),(R Z7711 u64 64),(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4632 u39 39) u103 103),Z455,Z455⟩,⟨Z1411,(R Z5489 u86 86),Z1411,Z1411⟩,⟨(R u60 Z2245 60),(R Z6598 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3158,Z7808,Z3158,Z3158⟩⟩,⟨⟨Z569,Z4982,Z569,Z569⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R (R Z5628 u39 39) u103 103) u120 120),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2358 109),Z6845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3500⟩,⟨⟨(R u16 Z790 16),Z5117,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1849,(R (R Z5762 u39 39) u103 103),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z7242,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 (R Z802 u8 8) 16),(R (R Z5130 u39 39) u103 103),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1854,(R Z5770 u120 120),Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z7268,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),(R Z4211 u96 96),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u29 Z1255 29),(R Z5262 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6228,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2843,Z7716,Z2843,Z2843⟩⟩,⟨⟨Z472,(R (R Z4643 u39 39) u103 103),Z472,Z472⟩,⟨(R u60 Z1417 60),(R Z5501 u86 86),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2252 60),Z6632,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z3183 u61 61),(R Z7814 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z576 16),Z4992,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1618 16),(R Z5653 u96 96),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2363 109),Z6851,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z5159,Z936,Z936⟩,⟨(R u109 Z1905 109),Z5809,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),Z7371,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4379 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1320,Z5292,Z1320,Z1320⟩,⟨Z2162,Z6393,Z2162,Z2162⟩,⟨(R u60 Z2958 60),Z7736,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z503,Z4912,Z503,Z503⟩,⟨(R u29 Z1471 29),(R (R Z5537 u87 87) u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2281,Z6682,Z2281,Z2281⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),Z7833,(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨Z605,Z5016,Z605,Z605⟩,⟨Z1751,(R (R (R Z5683 u39 39) u103 103) u120 120),Z1751,Z1751⟩,⟨(R u16 Z2453 16),Z6871,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),Z5185,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1948,(R Z5864 u120 120),Z1948,Z1948⟩,⟨(R u84 Z2670 84),Z7542,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z298 u86 86),(R (R (R Z4524 u39 39) u96 96) u103 103),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1357,(R (R Z5443 u86 86) u96 96),Z1357,Z1357⟩,⟨Z2197,Z6512,Z2197,Z2197⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7761,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z533,Z4932,Z533,Z533⟩,⟨(R u93 Z1494 93),(R (R Z5573 u87 87) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2314 109),Z6741,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5043 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1814 u103 103),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2493 49),Z7010,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5236 u96 96),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2030,(R Z6028 u64 64),Z2030,Z2030⟩,⟨Z2757,Z7628,Z2757,Z2757⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z4592 u39 39) u103 103),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1396,(R Z5468 u86 86),Z1396,Z1396⟩,⟨Z2231,(R Z6565 u64 64),Z2231,Z2231⟩,⟨(R u60 Z3066 60),(R Z7786 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z556,(R Z4969 u87 87),Z556,Z556⟩,⟨(R u93 Z1533 93),(R (R Z5604 u96 96) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z6832,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨(R Z771 u80 80),(R Z5092 u86 86),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1831,(R (R Z5739 u96 96) u120 120),Z1831,Z1831⟩,⟨(R u113 Z2518 113),Z7154,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,Z5777,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z7282 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u72 Z178 72),(R (R Z4223 u39 39) u103 103),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1286 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6252,Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7722 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z486,Z4656,Z486,Z486⟩,⟨Z1425,(R Z5515 u87 87),Z1425,Z1425⟩,⟨(R u60 Z2256 60),(R Z6650 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3205,Z7819,Z3205,Z3205⟩⟩,⟨⟨Z580,Z4996,Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5657 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2383 45),Z6856,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),(R (R Z5165 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1925,(R (R (R Z5824 u39 39) u103 103) u120 120),Z1925,Z1925⟩,⟨(R u113 Z2605 113),Z7388,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z4432,Z247,Z247⟩,⟨Z1327,(R Z5299 u120 120),Z1327,Z1327⟩,⟨Z2176,Z6416,Z2176,Z2176⟩,⟨Z2979,Z7741,Z2979,Z2979⟩⟩,⟨⟨Z507,(R Z4917 u120 120),Z507,Z507⟩,⟨(R u29 Z1477 29),(R Z5546 u87 87),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2291 u124 124),Z6692,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3317,Z7838,Z3317,Z3317⟩⟩,⟨⟨(R Z612 u80 80),Z5023,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1760,(R Z5689 u120 120),Z1760,Z1760⟩,⟨Z2469,Z6875,Z2469,Z2469⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4074,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),(R (R Z5211 u86 86) u96 96),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1960,Z5988,Z1960,Z1960⟩,⟨(R u113 Z2708 113),Z7548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4536 u96 96),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1362,(R (R Z5450 u86 86) u120 120),Z1362,Z1362⟩,⟨Z2210,Z6524,Z2210,Z2210⟩,⟨(R (R Z3046 u124 124) u127 127),Z7769,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z539,(R Z4954 u86 86),Z539,Z539⟩,⟨Z1500,(R Z5587 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6760,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩,⟨⟨Z714,(R Z5058 u86 86),Z714,Z714⟩,⟨Z1819,(R (R Z5721 u96 96) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2506 113),Z7023,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4148 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z5243 u120 120),Z1114,Z1114⟩,⟨Z2047,Z6086,Z2047,Z2047⟩,⟨(R (R Z2783 u86 86) u120 120),Z7701,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4608 u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1404,(R Z5474 u86 86),Z1404,Z1404⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7793 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z561,(R Z4973 u87 87),Z561,Z561⟩,⟨(R u29 Z1555 29),Z5612,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),Z6837,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨(R u16 Z778 16),(R Z5097 u86 86),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1835,(R (R Z5748 u96 96) u120 120),Z1835,Z1835⟩,⟨(R u49 Z2523 49),(R Z7166 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z5142 u96 96),Z883,Z883⟩,⟨Z1863,(R (R Z5791 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2575,(R Z7289 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z185 72),Z4232,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨Z2151,Z6274,Z2151,Z2151⟩,⟨(R u49 Z2908 49),Z7728,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z492,Z4687,Z492,Z492⟩,⟨(R u84 Z1441 84),(R (R (R Z5524 u39 39) u87 87) u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 Z2262 60),Z6668,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u63 Z3231 63),Z7823,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u16 Z584 16),(R Z5003 u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5664 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),Z6861,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z988 u87 87),(R (R Z5170 u39 39) u103 103),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1935,(R (R (R Z5833 u39 39) u103 103) u120 120),Z1935,Z1935⟩,⟨(R u113 Z2616 113),Z7493,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4464,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1347,(R Z5308 u120 120),Z1347,Z1347⟩,⟨Z2182,Z6434,Z2182,Z2182⟩,⟨(R Z2994 u124 124),Z7749,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z511,Z4924,Z511,Z511⟩,⟨(R u93 Z1486 93),(R Z5554 u87 87),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z6700 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3328,(R Z7842 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5030 u39 39) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1765,Z5700,Z1765,Z1765⟩,⟨Z2478,Z6879,Z2478,Z2478⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R Z5217 u86 86),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1968,Z6008,Z1968,Z1968⟩,⟨Z2734,Z7562,Z2734,Z2734⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4559 u39 39) u103 103),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1375,(R (R Z5457 u86 86) u96 96),Z1375,Z1375⟩,⟨Z2217,Z6541,Z2217,Z2217⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7775 u64 64),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z544,(R (R (R Z4958 u39 39) u86 86) u103 103),Z544,Z544⟩,⟨(R u29 Z1504 29),(R Z5594 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6771,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨(R Z720 u80 80),Z5064,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1823,(R (R (R Z5727 u39 39) u96 96) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2510 113),Z7032,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3677⟩⟩,⟨⟨⟨Z141,(R (R Z4160 u39 39) u103 103),Z141,Z141⟩,⟨(R Z1119 u24 24),Z5251,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2067,(R Z6168 u64 64),Z2067,Z2067⟩,⟨(R u63 Z2796 63),Z7708,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4628 u39 39) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R (R Z5482 u39 39) u86 86) u103 103),Z1408,Z1408⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨(R u29 Z1565 29),(R Z5621 u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2339 45),Z6842,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3495⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5107 u39 39) u87 87) u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1845,(R Z5757 u120 120),Z1845,Z1845⟩,⟨(R u49 Z2527 49),Z7238,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),(R (R Z5149 u39 39) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1867,(R Z5798 u120 120),Z1867,Z1867⟩,⟨(R u49 Z2587 49),Z7347,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4336 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1311,(R (R Z5286 u39 39) u103 103),Z1311,Z1311⟩,⟨Z2158,(R Z6292 u64 64),Z2158,Z2158⟩,⟨(R u113 Z2933 113),(R Z7732 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,Z4904,Z499,Z499⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z5533 u87 87) u96 96),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2273,Z6674,Z2273,Z2273⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7828,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,(R Z5007 u96 96),Z595,Z595⟩,⟨Z1734,(R (R Z5672 u39 39) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2421 109),Z6865,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z5178,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1942,Z5845,Z1942,Z1942⟩,⟨(R u60 Z2633 60),Z7531,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u72 Z284 72),Z4492,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1353,(R (R (R Z5435 u39 39) u86 86) u103 103),Z1353,Z1353⟩,⟨Z2186,Z6496,Z2186,Z2186⟩,⟨(R Z2998 u124 124),Z7755,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z522,Z4928,Z522,Z522⟩,⟨(R u93 Z1490 93),(R (R (R Z5564 u39 39) u87 87) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2305 45),(R Z6710 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3339,(R Z7847 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5036,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1791 u39 39),(R Z5711 u96 96),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2485 u80 80),Z6988,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4095,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),(R Z5226 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨Z2748,Z7612,Z2748,Z2748⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4572,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1386,(R (R Z5462 u86 86) u96 96),Z1386,Z1386⟩,⟨Z2223,Z6552,Z2223,Z2223⟩,⟨(R u60 Z3056 60),(R Z7781 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R (R Z4962 u86 86) u120 120),Z548,Z548⟩,⟨(R u29 Z1508 29),(R (R (R Z5600 u39 39) u96 96) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3451⟩,⟨⟨(R u16 Z729 16),Z5068,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1827,(R Z5733 u96 96),Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z7126,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4184,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1165,(R Z5258 u96 96),Z1165,Z1165⟩,⟨(R (R Z2077 u103 103) u120 120),Z6208,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),Z7712,(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R (R Z4634 u39 39) u103 103) u120 120),Z459,Z459⟩,⟨Z1412,(R (R Z5490 u86 86) u120 120),Z1412,Z1412⟩,⟨Z2246,(R Z6600 u64 64),Z2246,Z2246⟩,⟨(R (R Z3179 u61 61) u64 64),Z7809,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4983 u39 39) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5638,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2359 109),(R Z6847 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3501⟩,⟨⟨(R u16 Z793 16),(R (R Z5119 u39 39) u103 103),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1850,(R (R Z5763 u39 39) u103 103),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z7244,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25708 ok25708)
