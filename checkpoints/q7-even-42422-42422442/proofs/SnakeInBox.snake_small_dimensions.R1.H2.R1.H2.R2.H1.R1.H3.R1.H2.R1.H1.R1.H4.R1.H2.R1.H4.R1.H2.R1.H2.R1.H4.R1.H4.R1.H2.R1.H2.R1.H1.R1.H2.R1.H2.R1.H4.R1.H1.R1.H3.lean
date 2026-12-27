import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s33872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7852597305) (lf 7305658332095684329492) (lf 57349)) (node (lf 6510092319) (lf 105564055535646) (lf 9003074085033454960744) (lf 6510092319)) (node (lf 12684992669) (lf 116559507521566) (lf 12684992669) (lf 12684992669)) (node (lf 53332287332425) (lf 1062939682415673380) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 110511187370119) (lf 3424537) (lf 9002803831672416895012) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 1135006070465912884) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1035937878814244998) (lf 864786797241565230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510338135) (lf 1152999579059339272) (lf 6510338135) (lf 6510338135))) (node (node (lf 5435924489) (lf 3424585) (lf 8560118009296671146032) (lf 5435924489)) (node (lf 11879702701) (lf 864774695634059288) (lf 11879702701) (lf 11879702701)) (node (lf 59928551661581) (lf 8265096203806836424750) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443547845) (lf 9002650696090946486284) (lf 16443547845) (lf 16443547845))) (node (node (lf 1253401) (lf 3391869) (lf 8707755023276515573828) (lf 1253401)) (node (lf 9076653869361651925158) (lf 864783497901375516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 882790748243132424) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911023) (lf 6493992582353198022670) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 7158066364012550996100) (lf 1153060609204125884) (lf 7969885233938512265236) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 138549404860446) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4362543153) (lf 954858784151683102) (lf 4362543153) (lf 4362543153)) (node (lf 123709622493337) (lf 891820488761327684) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 9597722763) (lf 3227943) (lf 9076680879959936892964) (lf 9597722763)) (node (lf 90673421238059478307651620) (lf 963875879145463872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120437257) (lf 1008911880922333248) (lf 44535120437257) (lf 44535120437257)) (node (lf 141302345490641) (lf 7674638242969750470664) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 8707800048277673082928) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7527046284777389129752) (lf 1482805) (lf 1482805)) (node (lf 130305886822541) (lf 7896161325630509187124) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577798375) (lf 7231916387398939181068) (lf 16577798375) (lf 16577798375))) (node (node (lf 5972893705) (lf 810731500307120152) (lf 9076843027138708570180) (lf 5972893705)) (node (lf 101717107974313) (lf 6715398554930970476572) (lf 101717107974313) (lf 101717107974313)) (node (lf 134704738771093) (lf 828747552983023628) (lf 134704738771093) (lf 134704738771093)) (node (lf 15906513073) (lf 6789194530728616263694) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 10000375941) (lf 17249050817) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 100616656707719) (lf 810742501865848876) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 900825483422728222) (lf 1630403) (lf 1630403)) (node (lf 1827037) (lf 140751448006736) (lf 1827037) (lf 1827037))) (node (node (lf 112711552966797) (lf 3391797) (lf 8707836070477622345764) (lf 112711552966797)) (node (lf 8707709976289488437388) (lf 954875276826345539) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311039013063) (lf 7822230229749414133804) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925349) (lf 7674737322161552801800) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3473755) (lf 9076861030542101807152) (lf 99516339658901)) (node (lf 101716973625493) (lf 7896071238244798824472) (lf 101716973625493) (lf 101716973625493)) (node (lf 100949364644900102929432590) (lf 918839882334961728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1049465172316979368) (lf 1153029266142167052) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 972878684850667668) (lf 92369916755996) (lf 8707908146763358076998) (lf 972878684850667668)) (node (lf 516147) (lf 819740899323330588) (lf 516147) (lf 516147)) (node (lf 65426780905495) (lf 747682759824424974) (lf 65426780905495) (lf 65426780905495)) (node (lf 1108019665060905138) (lf 7969876223440722624526) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4765048839) (lf 3547567) (lf 7305658340891777351716) (lf 4765048839)) (node (lf 128104447402121) (lf 900827139535339566) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747289221) (lf 1135019264605519902) (lf 117111747289221) (lf 117111747289221)) (node (lf 6241820749) (lf 7231754255613330292744) (lf 6241820749) (lf 6241820749))) (node (node (lf 95667109314694) (lf 3375425) (lf 7674737338654227218470) (lf 95667109314694)) (node (lf 96218744414351) (lf 1135030259721961539) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769540) (lf 9298167914032467279916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349))) (node (node (lf 47832447049751) (lf 3195245) (lf 7969930289725995352120) (lf 47832447049751)) (node (lf 30239992635415) (lf 774704900767727644) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206733) (lf 9298167929425630068808) (lf 15101206733) (lf 15101206733)) (node (lf 139104127639725) (lf 9076770938758344933388) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 846763051944411276) (lf 918841536836894748) (lf 1153049061915164752) (lf 846763051944411276)) (node (lf 1548349) (lf 7896125283639350624284) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 936833944576983060) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135041811574325428) (lf 8707836058382994440206) (lf 1135041811574325428) (lf 1135041811574325428))))) (node (node (node (node (lf 1138821) (lf 1024123) (lf 9002803822876323872788) (lf 1138821)) (node (lf 794653) (lf 109955995164702) (lf 1153055660595642472) (lf 794653)) (node (lf 4362592303) (lf 810742494416699422) (lf 4362592303) (lf 4362592303)) (node (lf 5973385241) (lf 936839992360697894) (lf 5973385241) (lf 5973385241))) (node (node (lf 110512261111941) (lf 3440927) (lf 7674674287159932289060) (lf 110512261111941)) (node (lf 11611234443) (lf 900825489529700416) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 1008901985317683246) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376054815) (lf 8707529810309797806088) (lf 6376054815) (lf 6376054815))) (node (node (lf 401417) (lf 3440973) (lf 7674728336952530599984) (lf 401417)) (node (lf 11879686313) (lf 954846689523646488) (lf 11879686313) (lf 11879686313)) (node (lf 100344827939109294114947084) (lf 8264961099116549947444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1892455) (lf 6051207673089068548108) (lf 1892455) (lf 1892455))) (node (node (lf 48929945346069) (lf 3506557) (lf 7969930296323065118788) (lf 48929945346069)) (node (lf 9076653868811560468630) (lf 954855490448949276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 1044920334828765192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16040960177) (lf 7674584203072756809742) (lf 16040960177) (lf 16040960177)))) (node (node (node (lf 2483101701) (lf 17249001695) (lf 9076689878363098628116) (lf 2483101701)) (node (lf 99517413531813) (lf 95668787241006) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197695665) (lf 864790088797028382) (lf 141300197695665) (lf 141300197695665)) (node (lf 1008925627905638552) (lf 1062957274601717828) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 8560181053094384680996) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 1008913531800387648) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 117659019165774) (lf 57730333810761) (lf 57730333810761)) (node (lf 141302345441489) (lf 8781442887394336833544) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 46731190542357) (lf 3539285) (lf 1153035865627951152) (lf 46731190542357)) (node (lf 31339638464533) (lf 783709903281045528) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854109071898132620) (lf 7379562420672666271798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911047) (lf 8560081960708442816524) (lf 16040911047) (lf 16040911047))) (node (node (lf 84122774184073) (lf 878307490654584856) (lf 1153055658179723332) (lf 84122774184073)) (node (lf 101717107875993) (lf 7895990175650529263644) (lf 101717107875993) (lf 101717107875993)) (node (lf 9003002018649834406084) (lf 972862741059141644) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248690353) (lf 7969786151448175050766) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 13221666949) (lf 17249050849) (lf 1153018271696814102) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 878307491996762156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 963875879145439262) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827027) (lf 1062977065811017832) (lf 1827027) (lf 1827027))) (node (node (lf 918828892453707914) (lf 3359031) (lf 9076861023945032040484) (lf 918828892453707914)) (node (lf 61026184060943) (lf 117653516173379) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502125705) (lf 7527136367765052981292) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925351) (lf 1153030365385375752) (lf 1925351) (lf 1925351))) (node (node (lf 117110136348821) (lf 3408225) (lf 7305793459875714990136) (lf 117110136348821)) (node (lf 134702859460757) (lf 900803493592891416) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 963875879145553984) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726059) (lf 8707754992490189996044) (lf 15906726059) (lf 15906726059))) (node (node (lf 237595) (lf 878296495806578716) (lf 1153051260267364422) (lf 237595)) (node (lf 94905178124558540946620442) (lf 9297978754052024352796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103367511432038389123694614) (lf 936833944174329870) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566517) (lf 1153029266276384782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 8781397866791225835556) (lf 13355786375)) (node (lf 101716168319113) (lf 954858784151855150) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 138546787237918) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6241755165) (lf 8559919828922833928200) (lf 6241755165) (lf 6241755165))) (node (node (lf 1006739465) (lf 3178821) (lf 7969930279830390702118) (lf 1006739465)) (node (lf 7010555477762724118670) (lf 6420169582758764707864) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8560262142083443769480) (lf 8264961095818015064110) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 1153055654153191432) (lf 7315693637) (lf 7315693637))) (node (node (lf 84023517546408279848181766) (lf 3211631) (lf 1153035866164822072) (lf 84023517546408279848181766)) (node (lf 101717107957927) (lf 864776894657314844) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839167571) (lf 8265105231896812109908) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 1153049057351761932) (lf 16980484301) (lf 16980484301))) (node (node (lf 8117414155484147122316) (lf 1008895937198424092) (lf 1153055658985029712) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 8265096193911231774748) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571222) (lf 738675561106538518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 8707908115977032499214) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1138823) (lf 14020088513050675216444) (lf 7969822183543728963604) (lf 1138823)) (node (lf 794689) (lf 5235040286) (lf 1153056760375722092) (lf 794689)) (node (lf 4228243487) (lf 94563234840606) (lf 4228243487) (lf 4228243487)) (node (lf 103971162662587912732344344) (lf 882802294390292528) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 900812293645844612) (lf 3178789) (lf 9002839860469435924516) (lf 900812293645844612)) (node (lf 1417261) (lf 918839882200670272) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 1008905283852566580) (lf 48933703852103) (lf 48933703852103)) (node (lf 1827031) (lf 7305649318299359805448) (lf 1827031) (lf 1827031))) (node (node (lf 10035389090457404407816) (lf 3359055) (lf 9002893910262034235440) (lf 10035389090457404407816)) (node (lf 1466419) (lf 810740302104395800) (lf 1466419) (lf 1466419)) (node (lf 114912724082829) (lf 7822284277342989189172) (lf 114912724082829) (lf 114912724082829)) (node (lf 7047274535) (lf 9002749775282748817420) (lf 7047274535) (lf 7047274535))) (node (node (lf 31337759301641) (lf 702645109250031640) (lf 1153035866970128452) (lf 31337759301641)) (node (lf 3825655861) (lf 7084324429206577840156) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 1107970729612066824) (lf 134704738771155) (lf 134704738771155)) (node (lf 17248936145) (lf 8781388847497343172622) (lf 17248936145) (lf 17248936145)))) (node (node (node (lf 4630618117) (lf 16577847487) (lf 9076770943156391444500) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 109964250382408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151792) (lf 954862082686615582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 761939) (lf 936857584546742342) (lf 761939) (lf 761939))) (node (node (lf 3020136461) (lf 3522861) (lf 7969930278730879074340) (lf 3020136461)) (node (lf 130304007577741) (lf 918844280247222339) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485877828) (lf 1135024765116842070) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1153045214564942032) (lf 9002839845076273135624) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 9002983982254581809200) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 8264952076524132401176) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523106831) (lf 8265096208204882935862) (lf 44535523106831) (lf 44535523106831)) (node (lf 15503777959) (lf 1153018271025725452) (lf 15503777959) (lf 15503777959))) (node (node (lf 119307280507017) (lf 963853888912908312) (lf 8781587036667273412678) (lf 119307280507017)) (node (lf 106115288604825) (lf 7527082315773431414812) (lf 106115288604825) (lf 106115288604825)) (node (lf 9003002017000365523092) (lf 1098963530625744908) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153052362061512880) (lf 9076590795872761413646) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 1543577607) (lf 3162371) (lf 8707800033984021921814) (lf 1543577607)) (node (lf 101716168335525) (lf 94568939372588) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681079912863791333380) (lf 109956397858846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1728667) (lf 1108015258624950299) (lf 1728667) (lf 1728667))) (node (node (lf 3154370575) (lf 3178809) (lf 8707655927592038826022) (lf 3154370575)) (node (lf 97318524510375) (lf 1008922871206674499) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 7527172396562072010796) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891))) (node (node (lf 7822230218758660702340) (lf 3162467) (lf 9002893914660080746552) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 8265060162915189489688) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223439) (lf 8265096213702441074752) (lf 6510223439) (lf 6510223439)) (node (lf 1071986469458493610) (lf 8707800028486463782924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 810733699330375708) (lf 8707836094666878156880) (lf 1269899)) (node (lf 1548443) (lf 7822284264148849655836) (lf 1548443) (lf 1548443)) (node (lf 122610110881991) (lf 1071941932995690510) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 9002902898769591320590) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 6789194542823244169252) (lf 11208417415)) (node (lf 128105521225897) (lf 1135014320159031342) (lf 128105521225897) (lf 128105521225897)) (node (lf 98531217821735768226848834) (lf 1008923970718318622) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980386013) (lf 6493893499862860808200) (lf 16980386013) (lf 16980386013))) (node (node (lf 122889) (lf 3342661) (lf 8781623047872106397734) (lf 122889)) (node (lf 8781505959783715618958) (lf 702645109988229144) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13758980235) (lf 7896071250339426730030) (lf 13758980235) (lf 13758980235)) (node (lf 6778560549) (lf 6789041407241773760524) (lf 6778560549) (lf 6778560549))) (node (node (lf 118207768879239) (lf 3482023) (lf 9003056044246666379320) (lf 118207768879239)) (node (lf 101717107859607) (lf 954848888546902044) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134419) (lf 129752774959212) (lf 14430134419) (lf 14430134419)) (node (lf 9298226494919463764140) (lf 1153055654421626892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 253981) (lf 11275624478) (lf 9076843038133824847960) (lf 253981)) (node (lf 8389107741) (lf 9298167905236374257692) (lf 8389107741) (lf 8389107741)) (node (lf 53332287348821) (lf 792723704772952100) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 1153055654555844622) (lf 1112522164304265398) (lf 1112522164304265398))))) (node (node (node (node (lf 1204363) (lf 141304224719069) (lf 7969876226739257507860) (lf 1204363)) (node (lf 1368227) (lf 117653516083230) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 810743593928343582) (lf 12819292335) (lf 12819292335)) (node (lf 123709622509769) (lf 1044931880975925296) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 1138699) (lf 3309861) (lf 7674728330355460833316) (lf 1138699)) (node (lf 59926672416805) (lf 954868685058244672) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166964745) (lf 963870387090407478) (lf 48933166964745) (lf 48933166964745)) (node (lf 6510288977) (lf 6494001586253917896712) (lf 6510288977) (lf 6510288977))) (node (node (lf 12013707411) (lf 3539279) (lf 8560181059691454447664) (lf 12013707411)) (node (lf 16308936883) (lf 954855490180513816) (lf 16308936883) (lf 16308936883)) (node (lf 130306155323589) (lf 900818886755680308) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798663) (lf 7969741114352389636108) (lf 7986798663) (lf 7986798663))) (node (node (lf 5972893717) (lf 107212584501272) (lf 9002983993249698086980) (lf 5972893717)) (node (lf 3825639449) (lf 7822194192156302082076) (lf 3825639449) (lf 3825639449)) (node (lf 134705007239381) (lf 698140415009931276) (lf 134705007239381) (lf 134705007239381)) (node (lf 15906709713) (lf 6494001589552452780046) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 9463472261) (lf 140753462083774) (lf 1153055654958497812) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 138549740724348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581699) (lf 864791188308672542) (lf 581699) (lf 581699)) (node (lf 778315) (lf 140750776918086) (lf 778315) (lf 778315))) (node (node (lf 95118293049483) (lf 3178801) (lf 9002947946860493013028) (lf 95118293049483)) (node (lf 8707709976289488486564) (lf 1008916274136809539) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 7895990184446622285868) (lf 114912455614661) (lf 114912455614661)) (node (lf 876645) (lf 7969876220142187741192) (lf 876645) (lf 876645))) (node (node (lf 99516071190675) (lf 3277145) (lf 9003056039848619868208) (lf 99516071190675)) (node (lf 134702591025331) (lf 7379562404179991855128) (lf 134702591025331) (lf 134702591025331)) (node (lf 61028197523471) (lf 7822320312737077985344) (lf 61028197523471) (lf 61028197523471)) (node (lf 15638241481) (lf 7305793435686459179020) (lf 15638241481) (lf 15638241481))) (node (node (lf 119309428007061) (lf 1134990677303123992) (lf 8707836089169320017990) (lf 119309428007061)) (node (lf 864792845495894168) (lf 9297969746852769595420) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 52232775720983) (lf 698140415144149006) (lf 52232775720983) (lf 52232775720983)) (node (lf 16443662547) (lf 7969822180245194080270) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 9076861016248450646038) (lf 2617368583)) (node (lf 97318121824393) (lf 1008913530458210348) (lf 97318121824393) (lf 97318121824393)) (node (lf 125907840344261) (lf 1135017065582231582) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510321749) (lf 5239505895649074839560) (lf 6510321749) (lf 6510321749))) (node (node (lf 43432789794827) (lf 3473723) (lf 7674728331454972461094) (lf 43432789794827)) (node (lf 97318524477583) (lf 1008923970718318659) (lf 97318524477583) (lf 97318524477583)) (node (lf 128107668971721) (lf 7896125292435443646508) (lf 128107668971721) (lf 128107668971721)) (node (lf 1990819) (lf 9002983960264349253640) (lf 1990819) (lf 1990819))) (node (node (lf 30238650343447) (lf 3228009) (lf 7969885253729721565240) (lf 30238650343447)) (node (lf 1499191) (lf 8265096191712208519192) (lf 1499191) (lf 1499191)) (node (lf 6510223433) (lf 9298167925027583557696) (lf 6510223433) (lf 6510223433)) (node (lf 13429720636300764741676) (lf 8560262104693537964044) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6241361941) (lf 878307490923020316) (lf 1153040265822011472) (lf 6241361941)) (node (lf 1466539) (lf 900805692616146972) (lf 1466539) (lf 1466539)) (node (lf 119311441649815) (lf 738675560972320788) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980628) (lf 8707800029585975410702) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1122313) (lf 3293461) (lf 7969786163542802956324) (lf 1122313)) (node (lf 8560118009301034123428) (lf 954862082686738484) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127008023060679) (lf 864785697729937452) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832803997) (lf 7969633025762309292040) (lf 14832803997) (lf 14832803997))) (node (node (lf 663567) (lf 3260743) (lf 9076843010646034153510) (lf 663567)) (node (lf 4362477615) (lf 9297861658262689251352) (lf 4362477615) (lf 4362477615)) (node (lf 42336231399437) (lf 8265060175009817395246) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638241445) (lf 7969633027961332547596) (lf 15638241445) (lf 15638241445))) (node (node (lf 963870386017198226) (lf 3539321) (lf 1153055657374416952) (lf 963870386017198226)) (node (lf 135801968418967) (lf 774711505353801756) (lf 135801968418967) (lf 135801968418967)) (node (lf 46734814781461) (lf 698140414741495816) (lf 46734814781461) (lf 46734814781461)) (node (lf 1648378493358686254) (lf 7305586271203111387150) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 4362330137) (lf 107213926793246) (lf 1153052360986968152) (lf 4362330137)) (node (lf 16980123837) (lf 105564391079966) (lf 16980123837) (lf 16980123837)) (node (lf 6510288983) (lf 936838892849070116) (lf 6510288983) (lf 6510288983)) (node (lf 7986815065) (lf 7305649324896429572116) (lf 7986815065) (lf 7986815065)))))) (node (node (node (node (node (lf 155653) (lf 7852466233) (lf 7969741118750436147220) (lf 155653)) (node (lf 237593) (lf 105557613084702) (lf 9076861061328427384936) (lf 237593)) (node (lf 16980091053) (lf 117659019165726) (lf 16980091053) (lf 16980091053)) (node (lf 6510288981) (lf 1071946881670430756) (lf 6510288981) (lf 6510288981))) (node (node (lf 110512261111943) (lf 3473693) (lf 9076590807967389319204) (lf 110512261111943)) (node (lf 1400875) (lf 864791188510081078) (lf 1400875) (lf 1400875)) (node (lf 8486466154191170060422) (lf 900815594260594734) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338127) (lf 5534689829625983565832) (lf 6510338127) (lf 6510338127))) (node (node (lf 401421) (lf 3457353) (lf 9002839867066505691184) (lf 401421)) (node (lf 11879702697) (lf 900803493189894168) (lf 11879702697) (lf 11879702697)) (node (lf 100344827939109294114947140) (lf 9298122879135705120814) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547813) (lf 1152999579327774732) (lf 16443547813) (lf 16443547813))) (node (node (lf 1677910037) (lf 3416479) (lf 9002902928456405270596) (lf 1677910037)) (node (lf 9076653869361651925142) (lf 900812294920405020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 891797947497889800) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040960233) (lf 6789140487533087719438) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1089541) (lf 1153060608667254972) (lf 8560181044298291658772) (lf 1089541)) (node (lf 10773348927599370608674) (lf 138546787147806) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568176) (lf 963865983540641822) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 119311307448473) (lf 936856485035114564) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 11476770955) (lf 3260711) (lf 1153029267752779812) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 963877535526600768) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57730333745221) (lf 963880282695057480) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709890961617) (lf 7969786148149640167432) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1220629) (lf 3424597) (lf 8781587024572645507120) (lf 1220629)) (node (lf 31339638579237) (lf 8264916047727113371672) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132676) (lf 8265096207105371308084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638257863) (lf 7305703363693911605260) (lf 15638257863) (lf 15638257863))) (node (node (lf 5973155865) (lf 819738699561877528) (lf 1153049061109858372) (lf 5973155865)) (node (lf 101717107974297) (lf 7084333436405832597532) (lf 101717107974297) (lf 101717107974297)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248886993) (lf 7231916388498450808846) (lf 17248886993) (lf 17248886993)))) (node (node (node (lf 11074117765) (lf 2105569) (lf 7674584207470803320854) (lf 11074117765)) (node (lf 100617059360903) (lf 810742495423397932) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 918839882200645662) (lf 1663171) (lf 1663171)) (node (lf 1810643) (lf 1044953871208480856) (lf 1810643) (lf 1810643))) (node (node (lf 774704907278172292) (lf 3424565) (lf 1153040262869221412) (lf 774704907278172292)) (node (lf 1433647) (lf 963882476215304259) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 8264952087519248678956) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990885) (lf 7969885227341442498568) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 3490139) (lf 1153052358302613552) (lf 117108525703317)) (node (lf 134702591025317) (lf 8265006119719660945432) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644899552838074382) (lf 7822338327135587500096) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449976939) (lf 7674737324360576057356) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667656) (lf 107213659275292) (lf 9003056051943247773766) (lf 972878684850667656)) (node (lf 516139) (lf 7822239228152575868956) (lf 516139) (lf 516139)) (node (lf 103367511432038939215151174) (lf 792718756098211854) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 8560172033800502018062) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9597689991) (lf 3178761) (lf 7674593222366639472676) (lf 9597689991)) (node (lf 101716705222821) (lf 918841538044854318) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412670172896167502018) (lf 116553870327838) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8389369941) (lf 7305541231908302716936) (lf 8389369941) (lf 8389369941))) (node (node (lf 11678113930) (lf 3408193) (lf 7969885243834116915238) (lf 11678113930)) (node (lf 105015105872015) (lf 702645106767003672) (lf 105015105872015) (lf 105015105872015)) (node (lf 7969930299079227113608) (lf 7084360467899201519662) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 9003074032256896827400) (lf 7047258181) (lf 7047258181))) (node (node (lf 84022336846697872777953286) (lf 3244397) (lf 8560226100085774745656) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 783712100156686364) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 8265096220299510841420) (lf 15101206729) (lf 15101206729)) (node (lf 16980484325) (lf 1153040261258608652) (lf 16980484325) (lf 16980484325))) (node (node (lf 990878240020267148) (lf 85767142006812) (lf 9003074071839315427408) (lf 990878240020267148)) (node (lf 4362575925) (lf 8265060165114212745244) (lf 4362575925) (lf 4362575925)) (node (lf 135804116066455) (lf 1044920335634071572) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 8781623034677966864398) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1153018271562596372) (lf 1204357)) (node (lf 6510092317) (lf 109964249595934) (lf 1153056760107286632) (lf 6510092317)) (node (lf 4362592287) (lf 864785690750451742) (lf 4362592287) (lf 4362592287)) (node (lf 6510288969) (lf 1044926383417786406) (lf 6510288969) (lf 6510288969))) (node (node (lf 110512261243017) (lf 3473695) (lf 7969822192339821985828) (lf 110512261243017)) (node (lf 11745452171) (lf 900825483422752832) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964805) (lf 864790095776448564) (lf 48933166964805) (lf 48933166964805)) (node (lf 6375989279) (lf 6789077433839769534472) (lf 6375989279) (lf 6375989279))) (node (node (lf 663561) (lf 3457357) (lf 7969876242132420296752) (lf 663561)) (node (lf 12953460909) (lf 963853888912605208) (lf 12953460909) (lf 12953460909)) (node (lf 100344827939107644646129676) (lf 7379562419573154644020) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449944167) (lf 6493992581253686394892) (lf 7449944167) (lf 7449944167))) (node (node (lf 1677910025) (lf 3539325) (lf 8560226106682844512324) (lf 1677910025)) (node (lf 1515577) (lf 1008898685977493532) (lf 1515577) (lf 1515577)) (node (lf 102762974708232082422267924) (lf 1062934733338279944) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248936169) (lf 7969732108252646506510) (lf 17248936169) (lf 17248936169)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 8707800032884510294036) (lf 4630585349)) (node (lf 99517145063557) (lf 107214062026798) (lf 99517145063557) (lf 99517145063557)) (node (lf 869299194305118384) (lf 900818886352863262) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 977398781112287384) (lf 1071964473856475204) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1155085) (lf 3440941) (lf 9002902910864219226148) (lf 1155085)) (node (lf 103915728511141) (lf 1135012670153392192) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852041) (lf 1008922876038611028) (lf 48933703852041) (lf 48933703852041)) (node (lf 9445746397716005191888) (lf 9002803816279254106120) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 46732801155093) (lf 3359063) (lf 8560262124484747264048) (lf 46732801155093)) (node (lf 64325255864357) (lf 8264925054926368129048) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854107422429315212) (lf 8265006136212335362102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911015) (lf 8707655913298387664908) (lf 16040911015) (lf 16040911015))) (node (node (lf 101715094462613) (lf 900803493190197272) (lf 7969930297422576746566) (lf 101715094462613)) (node (lf 106115288703145) (lf 8264925057125391384604) (lf 106115288703145) (lf 106115288703145)) (node (lf 8117540287063797563540) (lf 1044920335097200652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153052362330144976) (lf 8560081961807954444302) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 13221798021) (lf 17249050817) (lf 8707745990788493377558) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 918828892922937388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336097181701) (lf 1008911876090232862) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 1153055656032239652) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 123151745400899) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147913) (lf 7822284272944942678060) (lf 128106595147913) (lf 128106595147913)) (node (lf 1990887) (lf 7969930263337716285448) (lf 1990887) (lf 1990887))) (node (node (lf 6641530511650192507012) (lf 3473761) (lf 7674728341350577111096) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 7822320290746845429784) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465229) (lf 1008911876090347584) (lf 5436465229) (lf 5436465229)) (node (lf 16040943819) (lf 1153030365653811212) (lf 16040943819) (lf 16040943819))) (node (node (lf 253979) (lf 783715955829489692) (lf 1153052359779008582) (lf 253979)) (node (lf 1564861) (lf 7379562406379015110684) (lf 1564861) (lf 1564861)) (node (lf 119311441748167) (lf 972862741193359374) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852433461) (lf 7674737325460087685134) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10134610055) (lf 3326217) (lf 9002758795676143108132) (lf 10134610055)) (node (lf 128105521160357) (lf 1008901984982138926) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 963886874261880862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389369885) (lf 8707493781512778776584) (lf 8389369885) (lf 8389369885))) (node (node (lf 122893) (lf 3195205) (lf 8707800042780114944038) (lf 122893)) (node (lf 8781505959783715651750) (lf 7084252369413516525592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8560262142083443753096) (lf 7527136368864564609070) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693605) (lf 6051171644292049518604) (lf 7315693605) (lf 7315693605))) (node (node (lf 100615582834835) (lf 3244399) (lf 8560262128882793775160) (lf 100615582834835)) (node (lf 101717107957911) (lf 900805692213149724) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430150867) (lf 9298167936022699835476) (lf 14430150867) (lf 14430150867)) (node (lf 16980484269) (lf 8781713105571002810380) (lf 16980484269) (lf 16980484269))) (node (node (lf 2080563215) (lf 1008892084880957468) (lf 8707908156658962727000) (lf 2080563215)) (node (lf 4094074909) (lf 9298113862040845713436) (lf 4094074909) (lf 4094074909)) (node (lf 9076770979996205891734) (lf 936833944711200790) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 1153049057485979662) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 1204359) (lf 14020088513050138345532) (lf 8560117993903508357140) (lf 1204359)) (node (lf 303139) (lf 116559171977246) (lf 1153056760912593012) (lf 303139)) (node (lf 12953575607) (lf 954857684640038942) (lf 12953575607) (lf 12953575607)) (node (lf 123709622509781) (lf 891809493645049904) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 9076626836764408348708) (lf 7379454317793297612932)) (node (lf 26941055131685) (lf 918841539252813888) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874311) (lf 1135006073419169844) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 7674584199774221926408) (lf 1843297) (lf 1843297))) (node (node (lf 1204243) (lf 3408207) (lf 1153029268558086192) (lf 1204243)) (node (lf 3691421747) (lf 819747501359153176) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 7896071253637961613364) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986864231) (lf 1153011673955860492) (lf 7986864231) (lf 7986864231))) (node (node (lf 48929945346057) (lf 878287699444989976) (lf 8560262135479863541828) (lf 48929945346057)) (node (lf 4362543159) (lf 7379472334386467536924) (lf 4362543159) (lf 4362543159)) (node (lf 119311307530389) (lf 140747891343368) (lf 119311307530389) (lf 119311307530389)) (node (lf 17248936113) (lf 9002749776382260445198) (lf 17248936113) (lf 17248936113)))) (node (node (node (lf 2483200005) (lf 140753999085790) (lf 8707908119275567382548) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 112163273637964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231119024) (lf 963869282075574302) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 761931) (lf 972886381565771846) (lf 761931) (lf 761931))) (node (node (lf 5167620109) (lf 3408175) (lf 8560226089090658467876) (lf 5167620109)) (node (lf 103915460010125) (lf 109956397858883) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135164195684672269221896) (lf 1135030262674980960) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1153045214564909264) (lf 1153022668803866632) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 83418980840614172431630340) (lf 3539287) (lf 9076770958549554233392) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 7084369463003828371480) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 61028331806735) (lf 9298167919530025418806) (lf 61028331806735) (lf 61028331806735)) (node (lf 1908841) (lf 7305739392490930634764) (lf 1908841) (lf 1908841))) (node (node (lf 119309428007063) (lf 1008889885857701912) (lf 9002947965552190685254) (lf 119309428007063)) (node (lf 864792845495992488) (lf 7822230220953321111580) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9003002018649834291348) (lf 1107970729880502284) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153051262549885104) (lf 1153018271159943182) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 2617319431) (lf 3187075) (lf 8707836062781040951318) (lf 2617319431)) (node (lf 92919941079177) (lf 107213927071788) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115941660810297348) (lf 954873077803057182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1663131) (lf 1108015261108060268) (lf 1663131) (lf 1663131))) (node (node (lf 5301854223) (lf 3277113) (lf 9002803832771928522790) (lf 5301854223)) (node (lf 97318524510351) (lf 1008922877850550356) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906181) (lf 900814488709169196) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925315) (lf 1153035862943596552) (lf 1925315) (lf 1925315))) (node (node (lf 7822230220957683957892) (lf 3195235) (lf 9076680890955053170744) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 963853888912998424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53331750395977) (lf 9298113881832055013440) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 8781587004781436207116) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 819740898585133084) (lf 8781623070961850581072) (lf 1286173)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 135804653084887) (lf 1098956382188822542) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664461525) (lf 1153030365788028942) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13355901063) (lf 3178773) (lf 7231916400593078714404) (lf 13355901063)) (node (lf 128104984289417) (lf 864790095440904244) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 1135024762163740702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101304989) (lf 7231763262812585050120) (lf 15101304989) (lf 15101304989))) (node (node (lf 3288457225) (lf 3162439) (lf 9076770953051996094502) (lf 3288457225)) (node (lf 1450033) (lf 7822122132363240767512) (lf 1450033) (lf 1450033)) (node (lf 1053954476615417994) (lf 8265006131814288850990) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906709733) (lf 7231763265011608305676) (lf 15906709733) (lf 15906709733))) (node (node (lf 118209782161559) (lf 3252619) (lf 9076843020541638803512) (lf 118209782161559)) (node (lf 135802102669479) (lf 963856087935860764) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309182611) (lf 698134917183275016) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 6051198666989325418510) (lf 1957999) (lf 1957999))) (node (node (lf 4362330141) (lf 13087604766) (lf 1153049062452035672) (lf 4362330141)) (node (lf 12953559221) (lf 94569274638366) (lf 12953559221) (lf 12953559221)) (node (lf 48934106603593) (lf 828752501791981604) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913385) (lf 6789077440436839301140) (lf 7986913385) (lf 7986913385))))) (node (node (node (node (lf 1335435) (lf 141304224719037) (lf 8560172037099036901396) (lf 1335435)) (node (lf 1400995) (lf 123156241842206) (lf 1400995) (lf 1400995)) (node (lf 1564855) (lf 864786790262095902) (lf 1564855) (lf 1564855)) (node (lf 123709622509721) (lf 1062946279485440048) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1006739467) (lf 3326245) (lf 7969876235535350530084) (lf 1006739467)) (node (lf 59926672416781) (lf 954868679756505152) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 1008906383364194358) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944728738600517712) (lf 8707610875103090622472) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 14161191059) (lf 3178833) (lf 1153030368069730352) (lf 14161191059)) (node (lf 12282388627) (lf 963862689435271192) (lf 12282388627) (lf 12282388627)) (node (lf 114912724033677) (lf 7822320306140008218676) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798631) (lf 8707610877302113878028) (lf 7986798631) (lf 7986798631))) (node (node (lf 31337759285257) (lf 92369916723224) (lf 9076770969544670511172) (lf 31337759285257)) (node (lf 4362543129) (lf 7895981168451274506268) (lf 4362543129) (lf 4362543129)) (node (lf 121510599237781) (lf 738675560435449868) (lf 121510599237781) (lf 121510599237781)) (node (lf 15906709681) (lf 7305658328797149446158) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 10000343173) (lf 135255903944894) (lf 6125057705276382412822) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 138551552704636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 900819985864507422) (lf 614467) (lf 614467)) (node (lf 680011) (lf 1044949473161969744) (lf 680011) (lf 680011))) (node (node (lf 112710479093899) (lf 3211569) (lf 9076734923155465437220) (lf 112710479093899)) (node (lf 8707655931444491223180) (lf 1135017065582231619) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119310502125765) (lf 8264925065921484406828) (lf 119310502125765) (lf 119310502125765)) (node (lf 827427) (lf 8560172030501967134728) (lf 827427) (lf 827427))) (node (node (lf 99516339626131) (lf 3359067) (lf 9076843016143592292400) (lf 99516339626131)) (node (lf 134702322573461) (lf 7527136356769936703512) (lf 134702322573461) (lf 134702322573461)) (node (lf 100949364644900102929465414) (lf 7896107289032050409536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638241449) (lf 7674728317161321299980) (lf 15638241449) (lf 15638241449))) (node (node (lf 119309428007049) (lf 89620666892316) (lf 8781623065464292442182) (lf 119309428007049)) (node (lf 864792845361676440) (lf 7084369465202851627036) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 65426915254343) (lf 738668406630473742) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662515) (lf 9002839848374808018958) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 6494001601647080685604) (lf 4764852231)) (node (lf 128104984289447) (lf 1135001675037114412) (lf 128104984289447) (lf 128104984289447)) (node (lf 125908377215173) (lf 112155421147166) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510321741) (lf 5460866824533992112136) (lf 6510321741) (lf 6510321741))) (node (node (lf 43433863667727) (lf 3506491) (lf 7969876236634862157862) (lf 43433863667727)) (node (lf 131403519221927) (lf 1008923977362178134) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311039013001) (lf 8265060173910305767468) (lf 119311039013001) (lf 119311039013001)) (node (lf 8929278100447367282850) (lf 1153040260990173192) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 47830836387863) (lf 3260777) (lf 8560181064089500958776) (lf 47830836387863)) (node (lf 31339772698647) (lf 8265105198911463276568) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632502292552) (lf 963880277192065096) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16980484331) (lf 8707836057283482812428) (lf 16980484331) (lf 16980484331))) (node (node (lf 85837127663780156267462668) (lf 900805692213452828) (lf 8707908152260916215888) (lf 85837127663780156267462668)) (node (lf 1466523) (lf 9298059818845317169180) (lf 1466523) (lf 1466523)) (node (lf 135804250415255) (lf 747682760227078164) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513980596) (lf 9002947934765865107470) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4899151881) (lf 3162391) (lf 8560081973902582349860) (lf 4899151881)) (node (lf 8560081976655523119240) (lf 1008905283517022260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 118210990497927) (lf 918828893258481708) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980353229) (lf 8559928836122088685576) (lf 16980353229) (lf 16980353229))) (node (node (lf 5436219407) (lf 3293511) (lf 9076861025044543668262) (lf 5436219407)) (node (lf 4362477613) (lf 92369177526296) (lf 4362477613) (lf 4362477613)) (node (lf 59928820162629) (lf 963865983540903982) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443613413) (lf 8559928838321111941132) (lf 16443613413) (lf 16443613413))) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 7674737355146901635140) (lf 7896026202252887867526)) (node (lf 135802505322663) (lf 783718704608559132) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327403610181) (lf 738675560167014408) (lf 64327403610181) (lf 64327403610181)) (node (lf 1958123) (lf 7674521152677973508110) (lf 1958123) (lf 1958123))) (node (node (lf 6509813785) (lf 95668450738206) (lf 9076897081329353392216) (lf 6509813785)) (node (lf 12685058221) (lf 109962437656606) (lf 12685058221) (lf 12685058221)) (node (lf 5973401673) (lf 936838890701586468) (lf 5973401673) (lf 5973401673)) (node (lf 7986815033) (lf 7674584206371291693076) (lf 7986815033) (lf 7986815033)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7047159865) (lf 8560036929110215540756) (lf 77978150488493595035746308)) (node (lf 4362313753) (lf 107215269134366) (lf 1153051262549065832) (lf 4362313753)) (node (lf 16980091037) (lf 123156577386526) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1098968479434702884) (lf 5973385289) (lf 5973385289))) (node (node (lf 92919001325701) (lf 3522845) (lf 1153018272636338212) (lf 92919001325701)) (node (lf 3154485291) (lf 963870386754863158) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575395639430) (lf 95668786544686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6510338079) (lf 6789068426640514777096) (lf 6510338079) (lf 6510338079))) (node (node (lf 663565) (lf 3375437) (lf 9076626843361478115376) (lf 663565)) (node (lf 12953460911) (lf 918817891967811608) (lf 12953460911) (lf 12953460911)) (node (lf 100344237589254090412032012) (lf 9298167915131978907694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15369543845) (lf 5534689831825006821388) (lf 15369543845) (lf 15369543845))) (node (node (lf 13745439023113) (lf 3441021) (lf 9076689904751377694788) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 918826693429919772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 936833943771676680) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248936173) (lf 7231862345302922264590) (lf 17248936173) (lf 17248936173)))) (node (node (node (lf 872488965) (lf 1139544861982818492) (lf 8707754996888236507156) (lf 872488965)) (node (lf 10773348923200854310916) (lf 94569275613228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 1008901980485435422) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622395033) (lf 972885282054144068) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 13624254603) (lf 3309863) (lf 7674737337554715590692) (lf 13624254603)) (node (lf 97318390292645) (lf 1008911880586788928) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 1008916278968844360) (lf 48933166948361) (lf 48933166948361)) (node (lf 141302345474265) (lf 8560081958509419560968) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 46730922074131) (lf 3473749) (lf 9002947953457562779696) (lf 46730922074131)) (node (lf 29140480991253) (lf 7084333434206809341976) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117504253868195217548) (lf 8265105214304626065460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638257831) (lf 7674638245168773726220) (lf 15638257831) (lf 15638257831))) (node (node (lf 48932092846089) (lf 864780748853870616) (lf 9076861041537218084932) (lf 48932092846089)) (node (lf 106115288719529) (lf 7379481341585722294300) (lf 106115288719529) (lf 106115288719529)) (node (lf 121510330671253) (lf 891797947766325260) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248886961) (lf 7305703364793423233038) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 13221601413) (lf 2105537) (lf 8560027923010472411158) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 864785697394393132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728707) (lf 105558351282206) (lf 1728707) (lf 1728707)) (node (lf 1810635) (lf 1062968269717995608) (lf 1810635) (lf 1810635))) (node (node (lf 918820095354028164) (lf 3506485) (lf 8707908128071660404772) (lf 918820095354028164)) (node (lf 26941189316623) (lf 1008918473160097859) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 8264961094718503436332) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876163) (lf 8560181037701221892104) (lf 1876163) (lf 1876163))) (node (node (lf 117110136316053) (lf 3318163) (lf 1153055656837546032) (lf 117110136316053)) (node (lf 134702591025301) (lf 9298023787849274884120) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 7896125303430559924288) (lf 1712209) (lf 1712209)) (node (lf 16040960235) (lf 7969885229540465754124) (lf 16040960235) (lf 16040960235))) (node (node (lf 972878684850651272) (lf 774708756574732316) (lf 1153049061244076102) (lf 972878684850651272)) (node (lf 417835) (lf 7896026204447548293148) (lf 417835) (lf 417835)) (node (lf 103366625961301253300994070) (lf 882790748645785614) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8389566579) (lf 8707745986390446866446) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 10134560903) (lf 3211529) (lf 7969741127546529169444) (lf 10134560903)) (node (lf 97318121808009) (lf 95668451000366) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 117653516173342) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6241820701) (lf 7674476113383164837896) (lf 6241820701) (lf 6241820701))) (node (node (lf 11678113926) (lf 3522881) (lf 8560181054193896308774) (lf 11678113926)) (node (lf 131403384938639) (lf 756690509505986584) (lf 131403384938639) (lf 131403384938639)) (node (lf 8560226109437932765320) (lf 8264952088618760306734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 9076861008551869251592) (lf 7047258149) (lf 7047258149))) (node (node (lf 84023517438318590189256710) (lf 3309933) (lf 9002947957855609290808) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 810733698323562524) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329734856) (lf 1008923970718318670) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906676941) (lf 8707908114877520871436) (lf 15906676941) (lf 15906676941))) (node (node (lf 990895282651873428) (lf 954848888547205148) (lf 9076861048134287851600) (lf 990895282651873428)) (node (lf 4362575917) (lf 9298077833243826683932) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061571270) (lf 1062934734143586324) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 9002983963562884136974) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347548) (lf 7231952420594004721684) (lf 1335429)) (node (lf 532505) (lf 112155286855710) (lf 9076870070726705397868) (lf 532505)) (node (lf 4228309039) (lf 900814488306286622) (lf 4228309039) (lf 4228309039)) (node (lf 6510288921) (lf 1062940781927301158) (lf 6510288921) (lf 6510288921))) (node (node (lf 756688309476966532) (lf 3490079) (lf 8560118002699601379364) (lf 756688309476966532)) (node (lf 15772016811) (lf 900827140743299136) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 900818892795478068) (lf 57729259987013) (lf 57729259987013)) (node (lf 15101321431) (lf 8707538817509052563464) (lf 15101321431) (lf 15101321431))) (node (node (lf 5436219401) (lf 3490125) (lf 8560172052492199690288) (lf 5436219401)) (node (lf 12953460905) (lf 1008889885857398808) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939109294114897932) (lf 7527136372163099492404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986815079) (lf 7674584201973245181964) (lf 7986815079) (lf 7986815079))) (node (node (lf 3825410071) (lf 3383707) (lf 8707800059272789360708) (lf 3825410071)) (node (lf 35737953558581) (lf 6420241642551826022428) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726248130400518164) (lf 1071941932593037320) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040927441) (lf 8560027918612425900046) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1409392645) (lf 17248936159) (lf 8707836061681529323540) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 98967322124340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9445602264933595545776) (lf 918833285130780702) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1008925627905540248) (lf 140750642962500) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 5167489035) (lf 3457325) (lf 9076689887159191650340) (lf 5167489035)) (node (lf 97318390243469) (lf 1135012667535679552) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874249) (lf 1135023665605214292) (lf 57729796874249) (lf 57729796874249)) (node (lf 1013431976714764496) (lf 1153018270757289992) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 46732801187861) (lf 3408215) (lf 8707836077074692112432) (lf 46732801187861)) (node (lf 64325255864341) (lf 7379508360984463310872) (lf 64325255864341) (lf 64325255864341)) (node (lf 8707854109071898083468) (lf 8265042165009354391606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781959) (lf 8781442889593360089100) (lf 16577781959) (lf 16577781959))) (node (node (lf 119307280507029) (lf 918817891968114712) (lf 8560226107782356140102) (lf 119307280507029)) (node (lf 106115288703129) (lf 9297942725255005323292) (lf 106115288703129) (lf 106115288703129)) (node (lf 9003002018649834406036) (lf 1062934733606715404) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1153052362330144944) (lf 8707655914397899292686) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1105927) (lf 141304224555201) (lf 7969885235038023893014) (lf 1105927)) (node (lf 8486322024707295297670) (lf 918828887084392492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 1135012667535654942) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826971) (lf 1071986464089030764) (lf 1826971) (lf 1826971))) (node (node (lf 918828892453707908) (lf 3424567) (lf 7674638259462424887334) (lf 918828892453707908)) (node (lf 91276186993368266130636814) (lf 138546787237955) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 119311039013061) (lf 7896071249239915102252) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892547) (lf 8560226073697495678984) (lf 1892547) (lf 1892547))) (node (node (lf 7822122132367603810436) (lf 3490145) (lf 7969876246530466807864) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 7896107267041817853976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412361) (lf 1135012667535769664) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943787) (lf 7969930265536739541004) (lf 16040943787) (lf 16040943787))) (node (node (lf 1286299) (lf 783712101566103580) (lf 1153055658313941062) (lf 1286299)) (node (lf 1548467) (lf 7527136358968959959068) (lf 1548467) (lf 1548467)) (node (lf 135804250415315) (lf 1044920335231418382) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329169461) (lf 7969885230639977381902) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 9076545771971115532324) (lf 11208351879)) (node (lf 128104447385737) (lf 1008901980485607470) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 1008922871206674462) (lf 1630279) (lf 1630279)) (node (lf 15101305045) (lf 9002641686692668473352) (lf 15101305045) (lf 15101305045))) (node (node (lf 3288457229) (lf 3260741) (lf 8560262118987189125158) (lf 3288457229)) (node (lf 8781442908838841073806) (lf 7379400274593406222360) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1663051) (lf 864786791201767470) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 6124958620587021942796) (lf 7852564549) (lf 7852564549))) (node (node (lf 118207768879251) (lf 3285391) (lf 9002983986652628320312) (lf 118207768879251)) (node (lf 135802102669491) (lf 918820090991067164) (lf 135802102669491) (lf 135802102669491)) (node (lf 16309199059) (lf 9298167937122211463254) (lf 16309199059) (lf 16309199059)) (node (lf 15906480301) (lf 9076861010750892507148) (lf 15906480301) (lf 15906480301))) (node (node (lf 86441664369572064459407374) (lf 1008913529384468508) (lf 8781695132953935151192) (lf 86441664369572064459407374)) (node (lf 8389107765) (lf 8265105201110486532124) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 1062934734277804054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 9076861011850404134926) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335431) (lf 114852565098911132447113276) (lf 1153022669609173012) (lf 1335431)) (node (lf 319523) (lf 116553870237726) (lf 319523) (lf 319523)) (node (lf 12953575599) (lf 963864884028997662) (lf 12953575599) (lf 12953575599)) (node (lf 119311441764553) (lf 936845489918836784) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 900812294652502150) (lf 3227941) (lf 1153022670682914852) (lf 900812294652502150)) (node (lf 59926403964965) (lf 105558351306816) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 900819992307105846) (lf 44535120453641) (lf 44535120453641)) (node (lf 6510338137) (lf 8707601867903835865096) (lf 6510338137) (lf 6510338137))) (node (node (lf 1543675923) (lf 3440975) (lf 7674737344151785357360) (lf 1543675923)) (node (lf 12282405043) (lf 864783497632940056) (lf 12282405043) (lf 12282405043)) (node (lf 130305886871693) (lf 8265006135112823734324) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449927751) (lf 6494001588452941152268) (lf 7449927751) (lf 7449927751))) (node (node (lf 1677893641) (lf 89620398456856) (lf 8707836088069808390212) (lf 1677893641)) (node (lf 3825655833) (lf 7527046286976412385308) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 698136016963354636) (lf 134704470319301) (lf 134704470319301)) (node (lf 16040730801) (lf 9076536752677232869390) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 4630683653) (lf 140753999085758) (lf 9076843000750429503508) (lf 4630683653)) (node (lf 1368103) (lf 123156577935456) (lf 1368103) (lf 1368103)) (node (lf 1153027620096901296) (lf 1008905279020367902) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 761883) (lf 1044943975603830854) (lf 761883) (lf 761883))) (node (node (lf 5167751181) (lf 3457327) (lf 8707800041680603316260) (lf 5167751181)) (node (lf 130303739076749) (lf 954873077803057219) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754491495030974873608) (lf 7527055302971760164908) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1153045214430691536) (lf 7305793433487435923464) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 83418980840616371656237060) (lf 3178841) (lf 1153040263674527792) (lf 83418980840616371656237060)) (node (lf 93091568025198314593222676) (lf 7379517368183718068248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 61028197556295) (lf 7527172407557188288576) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621353597059760200) (lf 7969822179145682452492) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 1153035867104346182) (lf 101715094446217)) (node (lf 864792845495992472) (lf 7896017197248293535772) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1761367) (lf 140747891376140) (lf 1761367) (lf 1761367)) (node (lf 1990771) (lf 7305739393590442262542) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 9002983967960930648086) (lf 4764803079)) (node (lf 128104447402149) (lf 954857684640227372) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115943859833552900) (lf 963880277192015902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 999920077649821850) (lf 1108015258960576620) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 5301985295) (lf 3359035) (lf 1153018272770555942) (lf 5301985295)) (node (lf 131403519221931) (lf 1135023665269669972) (lf 131403519221931) (lf 131403519221931)) (node (lf 119310502109321) (lf 8265042159511796252716) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925283) (lf 8560262102494514708488) (lf 1925283) (lf 1925283))) (node (node (lf 7822230220957885309060) (lf 3178857) (lf 1153029269094957112) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 1008889885857792024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5436448841) (lf 8265105220901695832128) (lf 5436448841) (lf 5436448841)) (node (lf 68726792233005) (lf 9002947933666353479692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946329101) (lf 864780749122306076) (lf 9002983999846767853648) (lf 1946329101)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 122610110881943) (lf 140747891392526) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 7969930266636251168782) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13356032135) (lf 3195157) (lf 7305703376888051138596) (lf 13356032135)) (node (lf 128105521160329) (lf 918833285130903604) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 1135030259721961502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832804045) (lf 7305550239107557474312) (lf 14832804045) (lf 14832804045))) (node (node (lf 5435940873) (lf 3211591) (lf 1153040263003439142) (lf 5435940873)) (node (lf 35737416622125) (lf 7895909108658213191704) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679437) (lf 9298023799943902789678) (lf 1679437) (lf 1679437)) (node (lf 16443580645) (lf 7305550241306580729868) (lf 16443580645) (lf 16443580645))) (node (node (lf 819738705199775878) (lf 3424633) (lf 9076861034940148318264) (lf 819738705199775878)) (node (lf 135802102669463) (lf 1008892084880654364) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 698136016694919176) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1648378493627318318) (lf 6789068429939049660430) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 6509813789) (lf 94568939094046) (lf 9076861052532334362712) (lf 6509813789)) (node (lf 12953559213) (lf 95668786282526) (lf 12953559213) (lf 12953559213)) (node (lf 5973401685) (lf 882795697320525860) (lf 5973401685) (lf 5973401685)) (node (lf 7986913369) (lf 8707538824106122330132) (lf 7986913369) (lf 7986913369))))) (node (node (node (node (lf 1597579) (lf 1153060609204256988) (lf 9076680871163843870740) (lf 1597579)) (node (lf 1466531) (lf 123151745310750) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 918829986595848222) (lf 1564847) (lf 1564847)) (node (lf 119311441666201) (lf 1071953478740197424) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 2885804043) (lf 3162407) (lf 8707745998485074772004) (lf 2885804043)) (node (lf 59926403915789) (lf 954870336271843392) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933703852101) (lf 900825489865244736) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025179345) (lf 7231916385199915925512) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 12013723795) (lf 3244369) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 16308953267) (lf 1008898685709058072) (lf 16308953267) (lf 16308953267)) (node (lf 130306155323533) (lf 8265042163909842763828) (lf 130306155323533) (lf 130306155323533)) (node (lf 6912794663) (lf 1153012773467504652) (lf 6912794663) (lf 6912794663))) (node (node (lf 48929945329673) (lf 774708756306296856) (lf 1153040265016705092) (lf 48929945329673)) (node (lf 11511056563710617616408) (lf 8264916049926136627228) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 134704738771141) (lf 747682759690207244) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248919761) (lf 7969741115451901263886) (lf 17248919761) (lf 17248919761)))) (node (node (node (lf 11074084997) (lf 2105597) (lf 6493992586751244533782) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 783720904101576748) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 963870381587218462) (lf 680003) (lf 680003)) (node (lf 679963) (lf 1062963871671484496) (lf 679963) (lf 679963))) (node (node (lf 95118293049477) (lf 3244337) (lf 1153035864822644772) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 112155421147203) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 7084360466799689891884) (lf 128106595147973) (lf 128106595147973)) (node (lf 106994141370981130044981282) (lf 8707745983091911983112) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 117108525670547) (lf 3391835) (lf 1153049059767681072) (lf 117108525670547)) (node (lf 103916265447573) (lf 864774696573861912) (lf 103916265447573) (lf 103916265447573)) (node (lf 100948774286038799349235726) (lf 8265042170506912530496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 128108474212521) (lf 7969876222341210996748) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 828746454143238280) (lf 85766403506204) (lf 9002983994349209714758) (lf 828746454143238280)) (node (lf 499763) (lf 7379517370382741323804) (lf 499763) (lf 499763)) (node (lf 48934106488855) (lf 738675560569667598) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 7305793436785970806798) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 6789149506826970382372) (lf 2617434119)) (node (lf 101716168335497) (lf 864786796906020910) (lf 101716168335497) (lf 101716168335497)) (node (lf 117111478853765) (lf 963882476215304222) (lf 117111478853765) (lf 117111478853765)) (node (lf 8389402717) (lf 5534653800828964536328) (lf 8389402717) (lf 8389402717))) (node (node (lf 95667109314694) (lf 3522875) (lf 8560172046994641551398) (lf 95667109314694)) (node (lf 105015240155279) (lf 1135024762163740739) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 8265096202707324796972) (lf 128107132035209) (lf 128107132035209)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069))) (node (node (lf 47832447000599) (lf 3309929) (lf 9002902921859335503928) (lf 47832447000599)) (node (lf 65424767508519) (lf 9298167903037351002136) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906726093) (lf 8781623033578455236620) (lf 15906726093) (lf 15906726093))) (node (node (lf 103914386137229) (lf 918823944650850332) (lf 9003056057440805912656) (lf 103914386137229)) (node (lf 1400987) (lf 918820091125661724) (lf 1400987) (lf 1400987)) (node (lf 135804116164807) (lf 792718756500865044) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513849524) (lf 1153035863346249742) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9740205143286557491204) (lf 3277079) (lf 8707655926492527198244) (lf 9740205143286557491204)) (node (lf 8560118005452542083208) (lf 1008905279020490804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789314) (lf 963864889532268588) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 14832738461) (lf 8707502788712033533960) (lf 14832738461) (lf 14832738461))) (node (node (lf 106505) (lf 3342663) (lf 1153052357631524902) (lf 106505)) (node (lf 1369129474381430828) (lf 774702701744472088) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535388872717) (lf 1008901980485697582) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676933) (lf 8707502790911056789516) (lf 15906676933) (lf 15906676933))) (node (node (lf 963870386017198214) (lf 3219847) (lf 7969885260326791331908) (lf 963870386017198214)) (node (lf 135801968320663) (lf 810740302372831260) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972254741) (lf 747682759421771784) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958119) (lf 7969669057857863204878) (lf 1958119) (lf 1958119))) (node (node (lf 532511) (lf 95662008287262) (lf 1153055659521900632) (lf 532511)) (node (lf 12685058205) (lf 112161460944926) (lf 12685058205) (lf 12685058205)) (node (lf 48934106505241) (lf 972867689868099620) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986683961) (lf 1153011674492731412) (lf 7986683961) (lf 7986683961)))))) (node (node (node (node (node (lf 1106053) (lf 1693418338862694456) (lf 8707655917696434176020) (lf 1106053)) (node (lf 532509) (lf 109962102112286) (lf 9076897090125446414440) (lf 532509)) (node (lf 4362592311) (lf 783720896249823262) (lf 4362592311) (lf 4362592311)) (node (lf 48933972287513) (lf 792724804284579878) (lf 48933972287513) (lf 48933972287513))) (node (node (lf 110511187370117) (lf 3408159) (lf 7305739405685070168100) (lf 110511187370117)) (node (lf 11745468587) (lf 1008906378532118582) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 963865989043896366) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 7969660047360073564168) (lf 6376054863) (lf 6376054863))) (node (node (lf 5436219405) (lf 3391821) (lf 7305793455477668479024) (lf 5436219405)) (node (lf 106114751766697) (lf 83568118448152) (lf 106114751766697) (lf 106114751766697)) (node (lf 100344827885064449117683724) (lf 7084369478396991160372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9003074085041038983332) (lf 6493920523659648335884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 31337759301653) (lf 3473789) (lf 1153030369411907652) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 92369446354972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 972862740790706184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16040960209) (lf 7305649321597894688782) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1409359877) (lf 17249001711) (lf 9002902902068126203924) (lf 1409359877)) (node (lf 10773348927598900822020) (lf 107213927809068) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 141300197728441) (lf 1135002771930857502) (lf 141300197728441) (lf 141300197728441)) (node (lf 1008925627905638600) (lf 1044942876092203076) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476787339) (lf 3326247) (lf 7969885242734605287460) (lf 11476787339)) (node (lf 95119232770189) (lf 1008911876090257472) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259970569) (lf 1008918477992099916) (lf 57729259970569) (lf 57729259970569)) (node (lf 141302345474257) (lf 8707655911099364409352) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 29139004497941) (lf 3490133) (lf 9076734929752535203888) (lf 29139004497941)) (node (lf 64324987412517) (lf 7379481339386699038744) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707800064226900869260) (lf 9298167918430513791028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577847527) (lf 7969786150348663422988) (lf 16577847527) (lf 16577847527))) (node (node (lf 84628054252196339615170568) (lf 864774695835664408) (lf 1153051260133146692) (lf 84628054252196339615170568)) (node (lf 106115288719513) (lf 7527055294175667142684) (lf 106115288719513) (lf 106115288719513)) (node (lf 134704470204565) (lf 936833944040112140) (lf 134704470204565) (lf 134704470204565)) (node (lf 15638077617) (lf 7674638246268285353998) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 11074183301) (lf 17248821441) (lf 9002803823975835500566) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 864785690951942188) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1613893) (lf 954868679756480542) (lf 1613893) (lf 1613893)) (node (lf 1810587) (lf 140751984877656) (lf 1810587) (lf 1810587))) (node (node (lf 918828891447050372) (lf 3522869) (lf 9076843009546522525732) (lf 918828891447050372)) (node (lf 61026184060967) (lf 1135019264605519939) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107668906183) (lf 7379562415175108132908) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876131) (lf 8707754990291166740488) (lf 1876131) (lf 1876131))) (node (node (lf 99516339626117) (lf 3375457) (lf 1153056756349190192) (lf 99516339626117)) (node (lf 103915996881045) (lf 7527172385566955733016) (lf 103915996881045) (lf 103915996881045)) (node (lf 44535523156041) (lf 8265060184905422045248) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726091) (lf 8560181039900245147660) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269787) (lf 774704902311346204) (lf 9076861042636729712710) (lf 1269787)) (node (lf 1007659) (lf 8264961085922410414108) (lf 1007659) (lf 1007659)) (node (lf 103367511432038939215151126) (lf 891797947900542990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 9002893891570336563214) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 11208302727) (lf 3260681) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 128104984289445) (lf 107214061289518) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 123151745400862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389369933) (lf 7969624018563054534664) (lf 8389369933) (lf 8389369933))) (node (node (lf 95667109314694) (lf 3547567) (lf 1153030367398641702) (lf 95667109314694)) (node (lf 131404458745999) (lf 6346382606463792283672) (lf 131404458745999) (lf 131404458745999)) (node (lf 8560262138234951729288) (lf 819750794927980590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852630117) (lf 1153051256106614792) (lf 7852630117) (lf 7852630117))) (node (node (lf 84023517546404981246148614) (lf 3162479) (lf 9076734934150581715000) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 819740897712521244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1135030259721961550) (lf 1728595) (lf 1728595)) (node (lf 15906676909) (lf 9003056020057410568204) (lf 15906676909) (lf 15906676909))) (node (node (lf 990895282651873420) (lf 963856087936163868) (lf 1153051260938453072) (lf 990895282651873420)) (node (lf 8389140541) (lf 1008892084881047580) (lf 8389140541) (lf 8389140541)) (node (lf 8191327264458147414166) (lf 1071941933398343700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 1153040261392826382) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1597573) (lf 14020088513050675347516) (lf 7305739396888977145876) (lf 1597573)) (node (lf 794649) (lf 10939383838) (lf 9076897092324469669996) (lf 794649)) (node (lf 4228309023) (lf 918828887084204062) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 1071947981182058534) (lf 5973286937) (lf 5973286937))) (node (node (lf 900803497552822404) (lf 3522847) (lf 8781478931584518651940) (lf 900803497552822404)) (node (lf 8633859947400709554314) (lf 918839888039215168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 954862088324022324) (lf 40136939708425) (lf 40136939708425)) (node (lf 1843423) (lf 6493992579054663139336) (lf 1843423) (lf 1843423))) (node (node (lf 663601) (lf 3539277) (lf 8707746005082144538672) (lf 663601)) (node (lf 864788446912544936) (lf 1134990677302820888) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 114912724082885) (lf 864790089736650804) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047274567) (lf 7969732107153134878732) (lf 7047274567) (lf 7047274567))) (node (node (lf 5972893719) (lf 734172511369134104) (lf 8781587035567761784900) (lf 5972893719)) (node (lf 31339772813337) (lf 6641602571436743295004) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311307530437) (lf 1098963530357309448) (lf 119311307530437) (lf 119311307530437)) (node (lf 16040927409) (lf 8707601871202370748430) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 2483134469) (lf 17248936127) (lf 9002983966861419020308) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 105564391891008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1153027620231151800) (lf 98961281417246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1008925627771322520) (lf 140750642700356) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 42334217674763) (lf 3506477) (lf 1153030367264423972) (lf 42334217674763)) (node (lf 103915728511117) (lf 1135014321366990912) (lf 103915728511117) (lf 103915728511117)) (node (lf 57730333745161) (lf 1008923975550238806) (lf 57730333745161) (lf 57730333745161)) (node (lf 1153045214564942040) (lf 7969822176946659196936) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 83417800140907063963435012) (lf 3424599) (lf 8781623053369664536624) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 810731501045317656) (lf 64324987297813) (lf 64324987297813)) (node (lf 61028331806791) (lf 8265060179407863906358) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927))) (node (node (lf 101715094462601) (lf 954846689523949592) (lf 8707800060372300988486) (lf 101715094462601)) (node (lf 101716973658265) (lf 7084360458003596869660) (lf 101716973658265) (lf 101716973658265)) (node (lf 9002984002601856041108) (lf 1071941932861472780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1071986469257216176) (lf 9002803819577788989454) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 8560181045397803286550) (lf 1006706695)) (node (lf 97318121824421) (lf 918841537910636588) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926090784102505085681668) (lf 918844280247222302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1728715) (lf 1099008061853302892) (lf 1728715) (lf 1728715))) (node (node (lf 1171471) (lf 3522871) (lf 7969786164642314584102) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 963886874261880899) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035269) (lf 8265006130714777223212) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892515) (lf 8707800026287440527368) (lf 1892515) (lf 1892515))) (node (node (lf 7822230220957885309074) (lf 3514795) (lf 8560172056890246201400) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 8265042148516679974936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 7896161332227578953792) (lf 5436465225) (lf 5436465225)) (node (lf 15772246187) (lf 8560226075896518934540) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269907) (lf 878297595318222876) (lf 8560262142076933308496) (lf 1269907)) (node (lf 1548459) (lf 864776895597117468) (lf 1548459) (lf 1548459)) (node (lf 119311441748119) (lf 1062934733740933134) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 8560181040999756775438) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 1153012775078117412) (lf 13355835527)) (node (lf 101716705222793) (lf 1135002771931029550) (lf 101716705222793) (lf 101716705222793)) (node (lf 47834058006599) (lf 1135023662652096542) (lf 47834058006599) (lf 47834058006599)) (node (lf 15101305037) (lf 1152998479547695112) (lf 15101305037) (lf 15101305037))) (node (node (lf 5435940877) (lf 3293509) (lf 8707836071577133973542) (lf 5435940877)) (node (lf 8781505959783715651726) (lf 7526974227183351070744) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5302231115) (lf 7822284274044454305838) (lf 5302231115) (lf 5302231115)) (node (lf 7852564517) (lf 6493893502061884063756) (lf 7852564517) (lf 7852564517))) (node (node (lf 100615582834823) (lf 3342703) (lf 9076770962947600744504) (lf 100615582834823)) (node (lf 105015777091735) (lf 85767141703708) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295916691) (lf 96767426125872) (lf 14295916691) (lf 14295916691)) (node (lf 139104127393965) (lf 1153051256375050252) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080612377) (lf 1134992876326379548) (lf 9003056061838852423768) (lf 2080612377)) (node (lf 8389107757) (lf 9298122869240100470812) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 140747555692566) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 1153052356020912142) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 1597575) (lf 141304224719085) (lf 7305793440084505690132) (lf 1597575)) (node (lf 1351843) (lf 117658683621406) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 1008900880973791262) (lf 1581247) (lf 1581247)) (node (lf 119311441764505) (lf 972874286937866288) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 900812294652502148) (lf 3260709) (lf 7305793448880598712356) (lf 900812294652502148)) (node (lf 26941055082509) (lf 107215269249088) (lf 26941055082509) (lf 26941055082509)) (node (lf 57730333745223) (lf 100066833055798) (lf 57730333745223) (lf 57730333745223)) (node (lf 6510321753) (lf 1153011673687425032) (lf 6510321753) (lf 6510321753))) (node (node (lf 10134659219) (lf 3457359) (lf 7969885249331675054128) (lf 10134659219)) (node (lf 12148170899) (lf 900812294651969560) (lf 12148170899) (lf 12148170899)) (node (lf 121510062301381) (lf 9298023803242437673012) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927719) (lf 7674593209172499939340) (lf 7449927719) (lf 7449927719))) (node (node (lf 3825410069) (lf 83567380250648) (lf 8781623064364780814404) (lf 3825410069)) (node (lf 4362543157) (lf 774704903049543708) (lf 4362543157) (lf 4362543157)) (node (lf 117112149942421) (lf 698139315498287116) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248919785) (lf 1153011674090078222) (lf 17248919785) (lf 17248919785)))) (node (node (node (lf 4630814725) (lf 140753998954686) (lf 9076861015148939018260) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 123158389915744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565315) (lf 1135006070465789982) (lf 565315) (lf 565315)) (node (lf 778323) (lf 1062958374113345606) (lf 778323) (lf 778323))) (node (node (lf 42334217805837) (lf 3522863) (lf 8781587017975575740452) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 963880277192015939) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99135754527527676485861384) (lf 783720898397323308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 843877) (lf 7674728314962298044424) (lf 843877) (lf 843877))) (node (node (lf 86321931657363) (lf 3211609) (lf 8707908134668730171440) (lf 86321931657363)) (node (lf 101716973740181) (lf 8264961083723387158552) (lf 101716973740181) (lf 101716973740181)) (node (lf 61029271330887) (lf 900825483825446976) (lf 61029271330887) (lf 61029271330887)) (node (lf 15638257865) (lf 9002839847275296391180) (lf 15638257865) (lf 15638257865))) (node (node (lf 119307280490633) (lf 1134996726496591896) (lf 8560262136579375169606) (lf 119307280490633)) (node (lf 833265998702641304) (lf 8264952078723155656732) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48934106587159) (lf 698139315632504846) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577896691) (lf 7674674275065304383502) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 8707908120375079010326) (lf 1543626759)) (node (lf 101716705222823) (lf 1008900880973979692) (lf 101716705222823) (lf 101716705222823)) (node (lf 117111747322053) (lf 1008916274136809502) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810525) (lf 140753327317100) (lf 1810525) (lf 1810525))) (node (node (lf 25840603750411) (lf 3391803) (lf 7305793449980110340134) (lf 25840603750411)) (node (lf 105015240155303) (lf 1135023662652096579) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 7822338316140471222316) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990851) (lf 8707836055084459556872) (lf 1990851) (lf 1990851))) (node (node (lf 1237015) (lf 3211625) (lf 7674737348549831868472) (lf 1237015)) (node (lf 9002857885867424645268) (lf 7896161310237346398232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510223437) (lf 9298122889031309770816) (lf 6510223437) (lf 6510223437)) (node (lf 13429788191944845590604) (lf 1153035863212032012) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 4093878293) (lf 864776894858919964) (lf 9076770976141740277840) (lf 4093878293)) (node (lf 1564827) (lf 9298023790048298139676) (lf 1564827) (lf 1564827)) (node (lf 135804250415303) (lf 140747018821646) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664330421) (lf 8560226076996030562318) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 7674638258362913259556) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 954862087988478004) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768159698950) (lf 783720904437121068) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980353237) (lf 7674485120582419595272) (lf 16980353237) (lf 16980353237))) (node (node (lf 401423) (lf 3227975) (lf 8707908129171172032550) (lf 401423)) (node (lf 3288719405) (lf 8264843990133075312664) (lf 3288719405) (lf 3288719405)) (node (lf 59928551710789) (lf 900815588220796974) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241477) (lf 7674485122781442850828) (lf 15638241477) (lf 15638241477))) (node (node (lf 963853893275631750) (lf 3449251) (lf 9076897063737167347768) (lf 963853893275631750)) (node (lf 135801968418983) (lf 1134992876326076444) (lf 135801968418983) (lf 135801968418983)) (node (lf 1744981) (lf 698139315229851656) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 6051207674188580175886) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253977) (lf 94562496643102) (lf 1153051261475323992) (lf 253977)) (node (lf 12953559197) (lf 100066832859166) (lf 12953559197) (lf 12953559197)) (node (lf 53332287348809) (lf 936838887815544859) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986913337) (lf 6493992585651732906004) (lf 7986913337) (lf 7986913337))))) (node (node (node (node (lf 1335443) (lf 1153060609204256956) (lf 7674737328758622568468) (lf 1335443)) (node (lf 1351717) (lf 123158389325854) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 95662746484766) (lf 1581121) (lf 1581121)) (node (lf 123709622493385) (lf 1062950677531951160) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 5033287691) (lf 3211559) (lf 9002893903664964468772) (lf 5033287691)) (node (lf 90671650296583557193433100) (lf 963875884313002048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 963875884648546368) (lf 57729796874309) (lf 57729796874309)) (node (lf 141302345490649) (lf 7305703361494888349704) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 14161207443) (lf 3375445) (lf 8560226095687728234544) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 7084324427007554584600) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121509793800333) (lf 1008905279020580916) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040927463) (lf 6789194529629104635916) (lf 16040927463) (lf 16040927463))) (node (node (lf 3825410057) (lf 810737553325326360) (lf 8707908145663846449220) (lf 3825410057)) (node (lf 106115288719541) (lf 9297933718055750565916) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311307415701) (lf 792718755963994124) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248919729) (lf 1153012773601722382) (lf 17248919729) (lf 17248919729)))) (node (node (node (lf 13221568645) (lf 17249050849) (lf 7231862349700968775702) (lf 13221568645)) (node (lf 100617059377319) (lf 878297596391964716) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 1008906378532012062) (lf 1614019) (lf 1614019)) (node (lf 104576584825608356753915930) (lf 1071971070926241872) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112710479093893) (lf 3375413) (lf 8560262117887677497380) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 112163272900684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 7527082324569524437036) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 1153029265873731592) (lf 1892581) (lf 1892581))) (node (node (lf 86321931657349) (lf 3440987) (lf 9003074054247129382960) (lf 86321931657349)) (node (lf 134702859493557) (lf 7822284261949826400280) (lf 134702859493557) (lf 134702859493557)) (node (lf 100949364644900102929465358) (lf 9298059838636526469184) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15638012073) (lf 8560172032700990390284) (lf 15638012073) (lf 15638012073))) (node (node (lf 972861642219094152) (lf 107212852936732) (lf 1153040265150922822) (lf 972861642219094152)) (node (lf 499739) (lf 7527091322972686172188) (lf 499739) (lf 499739)) (node (lf 65426915254295) (lf 738668412469018638) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577880243) (lf 7674728318260832927758) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 7231871364596804927524) (lf 4764917767)) (node (lf 128105521160359) (lf 864786790463569966) (lf 128105521160359) (lf 128105521160359)) (node (lf 125908377247941) (lf 1008918473160097822) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510321693) (lf 6493884492663606050824) (lf 6510321693) (lf 6510321693))) (node (node (lf 9597698182) (lf 3350935) (lf 1153029267886997542) (lf 9597698182)) (node (lf 131403519221903) (lf 1135030262339436640) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107668906121) (lf 9298122878036193493036) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437))) (node (node (lf 47832446984211) (lf 3342697) (lf 1153030368606601272) (lf 47832446984211)) (node (lf 65424767508503) (lf 92369445961756) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 8265105225299742343240) (lf 14027432137) (lf 14027432137)) (node (lf 15906726061) (lf 9002983962463372509196) (lf 15906726061) (lf 15906726061))) (node (node (lf 121506572181645) (lf 918820090991370268) (lf 9076843033735778336848) (lf 121506572181645)) (node (lf 855787295240175770) (lf 7822338307344378200092) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 118211661586583) (lf 882790749048438804) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 8560262105793049591822) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 92919001325703) (lf 3326231) (lf 8781442902787499622436) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 1135006073083625524) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 963880284776317062) (lf 1008900885806055468) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16980353181) (lf 9002650693891923230728) (lf 16980353181) (lf 16980353181))) (node (node (lf 3288440841) (lf 3408201) (lf 7969822198936891752496) (lf 3288440841)) (node (lf 106114751783085) (lf 783709901133430808) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928820162573) (lf 1135002771931119662) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676901) (lf 8781289767206029213708) (lf 15906676901) (lf 15906676901))) (node (node (lf 963870385950048390) (lf 3375485) (lf 8560181070686570725444) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 819747501627588636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610133) (lf 792718755695558664) (lf 64327403610133) (lf 64327403610133)) (node (lf 1958063) (lf 6125057700878335901710) (lf 1958063) (lf 1958063))) (node (node (lf 794655) (lf 98960543219742) (lf 1153056759033544792) (lf 794655)) (node (lf 16980091061) (lf 11274928158) (lf 16980091061) (lf 16980091061)) (node (lf 5973401625) (lf 1044925283906158628) (lf 5973401625) (lf 5973401625)) (node (lf 7852597337) (lf 7231871355800711905300) (lf 7852597337) (lf 7852597337)))))))
set_option maxRecDepth 524288 in
private def p33872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2372466c97711994cbe0708fb0a5c310fc380846b0cf2169c90b457387ea0b0421f932104360f7499784570a26116428f882d0caa15cc36d87df25c21c9c7d8482fa2020fd41838785057209a44175339a6622bdc0f88b0ca66307dc1018b74905f0fd4417842aa6231c1421f921b08d64cdc893c679242d440621f80830112022c8938ae3039a10040f39331267244049885339905e491a99bc43f0e0a4adc09e846aa6632b8c20081cd03ce02e490b921b087e4c8408d9330a66b4ccc99a821103fe2c0299ad333161a07f45a1533383ee083c1068c4aa66320b42798654a24f1e140458309224e2b8a997c2b905820a240625127811210fc045932f266211ac382870109aa135c268808308020ae441392e11f63449c07c810f1f5e3eac3f98fb0a663486c3378aeaa65f19e43368aeaa65b07340f352cf87561f82575d2cf0422083c1048aea95c74cb410681fd040e2b8a996d32d15d607c4580532d83ee080c5b4532b81ee03ac792532981420312993c1d1039a0312992c56d0f81449e89380f71fae3f543ff8fdaa647028406f5127a24e447a8b0c0f9020a043c77751018172485c08c8020a1ff458408790ff22014c8610d828900414c7e91083b102954c761ae823aa63710542155319802a1b6a8fdc71d22ef10e4239516fa2ee20043ff916ea2ef45dc40291faa62f0c541ef53158fee1fd48b5531384321cac36d5311905e0f7a987c0e510c54c361e88654a61725f443248bd92e622f2984c58f0ca94c1e39a8239260b03944aa48b992f622e2981c1031ea9246e978891aa603161497fc985124725dc4915127a24a1fcc89352fd887e135401f8468a5f71b6c3de8654a5f310e410a889d11e608ec3f2847492eb1024211485d930a201c42e8974a5ef0f9c40752f5886e1142238c43908e14bce44892f192f623ca977c2130449203e404880ea5db040c0878f4ea5d703f408581091e493fce0ca818b033e3fca406c80910194ba640483ed101d4b9e21b86e3093e1142972c7b90ca94b8e19486e50066089a468c89d12f62342970c28725bf029c06e47d78fae2082066c4ef0cb61412064c0c90012033296ec6910fde20da96dc7d30f9e1b6a96cc3ef0eaa204a96bc4170d1e211c41b872707f219c4411874502a9143634792d68a0f141c319850ca5af211c96ac41710714b4e9308888a5a3083c10481ff15c54b3e9678af7040e2d0a967c203041a2f5221ac67b1045055641088230f6e1bec36d414f829e002c0aa4433842e00f4381834304d208c204bc435079610ca04ac097000e0252966c06501294b2e0248464a593006400980de90af001442b8854a4971d2c279513b814a1444063448580e61212899c2ff249522064bb8880890b11042f1872d090944162f192bca20344ac88087fd227543fe88290ff0ff644ca882c8050ff24412963c41d10754b1637b8462a58708641b8825f04954b063728224a54f110495352bf883620d243cc899025e216642c88788b2b16542d1865484b70864392825b04914af61be92aea577029c17080dca3bf1cb48ebc7b706ea1fc287cc31d07bd43ce87990ed0ffa43e2879c8050ff643ca8b3c3150701458e0248150a2c3475c8b091630ff2459a8ebd1d7239e1ff48ef51d7900a1fec8eb52b9822e05ea956c44125594ade21f82170096008295ac56b0ca9259e4aa897b12cd37466e88654a5671c140258466a5632514477489392fa224a957c7b70fe14ab62ec84c108fd4aae26192a98e464a8a953c5d90982120a44dc11907bd216e023834b02a10b5e42d889a8153074405442d185ae0b441ef526fa4de114a49cc96d12714a96220847ea547110424052a18e524a7e39882eaa52b110494a529da4aa370a94dc01902fd222e29e885f11154a66126872b252f1cbc41d52958e621202949c72f04954a4610c824ca51f04740ba528d8aba1ab290cc67324314a2e20081e4a51304f40105287850e0bba0f2c67903c94a1633a85aaa5071cb4940c441090949fe1d883f5060e10aa93ec4410e62121293dc1cd24bd49e610c8731049949de1fb8430a4eb20f44228d58a4e70fe4218527190ee04ca92ec1cd24b924464c68910a4df04cc936c8ed24d725b443b496392e6258a934c6710ce62f92463c7b70fb1218643088c6a4cf25f4475492b8e62092a48bc98d1255217e42f89169153260c454526593022522931c92b131a25fa930c85d125d49660e69258a4bf19f492ec3f703cd496e4778945113124de475897d126d486e33e921aa4b319fc929525791d625f44ab525583a2037a929c40503cd49463e483ed1021493e4618977130949360f88c50a4970fd42155249875a487a923c21b043a0f7a922c287057948a64049228a487018c048800901bd48ce9198422a483238c460c983118148fe22184450ca948f63db87dca47717d42b48588a47315a42e35237862a48d614383fb07bd48ce4c088e2a4632dac5818c2b245f0ff40a09216a45b079c0f183fd02a148ae1898366a45319ac40852278e0211a24a8c89101cb25ec44e40e381c6004407248e590c2239245bc861116d214e42989510d7922d64b888b4a44b045c01052238ad616b24c0c983130122364a7888ca4430eac90fc3f3085548761fd82b8a437073406092198802079a0f2c1cd0286079290bc1cd03c948563a883dd0ca9) (ReplayFast.packedGroup 6 0x10fc02293fca82b14e43bb53f58b3e16849fa9098a827176c1ba8178a8230d14a07c5a10fbd503608493ea867b0b4c1ef4337867a0cdc1ef471b842a1c6aa05c7430eb149b69368452a81304540b3540786420cf419f8ffb2172160c08a8132a80b1c8c22084c726c9096e16c825aa8071b343678020a80310e41b2937527aa4e869d088faa7ff03c47c453fd8a42119a28fc51f0a2619522eec5dd0ca94fee03e80271ff54fe638e843906b20dd49ea9043114e16f446f88fd08e94fde3488838a7eb1bb485c471980aa1c624a9c7bb07bd1af64be89530d794fce10c824aa7e31c8c25e93ef8dee1d020eec0a303ba0f7a9f6c5a7068a1f7a9f5d07727d31e9485e53a5a74a0ee29f3c78f216d4f961a2931d832a3fea38dc71b26394f8e20e83dea7c30dcc12553df886e00ac22952b983564ae29e8c43f27a14f763db88170fb14c2e98588eaa7b700ac9c853d9842a1c6c1b2823aa7af20f43ec53d180924f429eac2150e3a08ea961c725258503660b18005013203640738f88a7a7008c01580271ff642642cf843f0dee4f462698468a79f0b1411c53cd904e42da9e5c4390fe2209c2da90b70e2a11d29e4c2c301cd4f1e47d93a104714dce85b8f55904e42f238cc4390e3216ec23a49a5934a3d5424393731d2601a403190a51f12125c07b90b120ee4f0e9c193c6a6e703c424d8f8900de42927aac9a5009a4f0c749806900ca019c03190a52086418c7aa8f8901ee41dc9b990b1270613549e3d0b9100242249e2c1bb04de02529e1c04d01e23e24036806f20c63d549dfd3bf278325ec4aa8734a77f085444e8239277b0b0c0715373842a10e42de847511f62514452823905964dca9ddc007002e4ee6380859d08d14dce85b939b217926960269099134a3a4c01584a701e23e24036806f00d63d548529043273a062c9b953b78e22064c9dac07d276721ac46f93b192be1cd29d7d26711e94eb646f88fca75716849d4c34502a14e9e10a818d06b6058c9ac823a934b426403490a500c63e2403390631eaa01344d253a5885242f29d1c7f10e4e14329d0c94511494e7e0c081bb036a42c47fd85bd022a05924d2c215091a26949cec48d0e694e6e9bf882721754e6600380110dbe42d437182b12132148406345cf8baa173c32a5397a5e225529cac0271ff6045c0159099087e4de40118df9021203c483b8f890142008410e821b272a0f7c16e889aa72b0abc0ee932aa7270b1c11c5391886e1bb42bd84528bdb4c8c7c445eb8bd619242f6538f80ea4a529c6c617271715ac2f453898afa114a9c3c43700be12342e09385a6ea4ddc0b353838e02167497e5227887e489a9c0c05102ce000c03e537f86ca4d9a9bec6e321314dee40287ff21120d1485c5379805200947864165887211d40b29377a6ae23e29bac7190b8211d29b9c95d00fa4dc64a28868a6df06c40328092870f1cb40348482870b0e141e98386a6db00e47d8536b80ae07ac0b253698dea1d02971c21325c54d9e10a9360a6cb17642414177800e05da9b1c21504724c3c03e53618e22017411d535f888211f29aec215022a061c1ad823b26b7059c9acc8a326af25b443e535584ea137c04a435780de12021a9c357079a0d4a9a9c66d26a31a34356492b80ea24aa9a7c1430cf216b29a6c5d708f94d2e20d883682fb00e40468011018d05e60be801302f11f8608b814a8fbb1f8436187dca693006405d922ca68f19c42b1934590921ac29a1c83f10714d064048667016a4b643aa82a32677261c456c9711159354e3e487cb1aa522c647388b0934b25544bd889d11e608e406a91fa83cf079c04589a526764cd299fc70504654cf61be837504f1165e2cb8654a6770fdc35a532b8142030a976c7b70fb54b863db87010fb5269626a84d124bd079e26884d524be079a4cad2e1134a07f44ca52e183ee0834500528988320dfa92fc8430d6545864028efa83cf022c0f3830d26693d56387871121c10896109802f053a08920f3c4d509ae1344044808b03ce4cd435a81cd24be4b847aa8105021e3ca479387ff1e5d3d56944810325da3d343ff8f54a1ff45849958ef702063e9a0f3c08b03ce105c99a489b814203720f3c1e709aa135c26880830112022c44d4fb18142031a44dc89b08624cd244dd335244210ac1d290ff0d6a073444d80c725c2006400d80a126763ec244dc1cd2442115c28f92171136054299dc3df0f7e0c7a87fc43f07ba086c0518021018e030c22c85130a3e485c08d8655027a43fa99cc7b70fbd43fe414884121fe4c8c7d84573908a10c209ec13d224d079e2b9830703ce135c26888450f614b3e10c824d8e5e093287fd2cf0fb21edc87f5289a24a447c3ff911c8ae7134426a857301161a3c356882f8ce62b8a2b9c08b2669079e26a84d1087e020c044808b0ae61b54360882f26722bac0e6921b080211ac33c81e7242e02e49445339887e4c443568ae30c9a486c20092190172485c944846aa62310fc988482f8ae61d143a680830112022c18383f505720af41348097105e211c35a53118cda19bc235482f81724c422b9c4d509a2022c2b9882f060e4cbe1fa9101882e10c2417c6b326691ad696893388d671ad432086b28ae7135426b84d1010602243c29101060e0fd441783d505120a1c910842b04d215cc90d92e1104e4cba46ec3c911ce)) (q (ReplayFast.packedGroup 6 0x28c412090891d2601549e99077049a237c435807d0056009c84c8ffb0b3e1aea126c72f043223f4a3e824900da3e24a26937284834224749805502d21c3c21c873304fa09042da847511e625ec431824d208601c4a44424d82d21c3c21c8e9300aa11d447c896d10fa23cc4bd886304324f4c83b819100fa4e049bc835906be51ec85d8303049909060b4873304fa4224749805527a641dc12080712902237c4359489833e4e52a43c0e91e194e5602a9394a90b1cbca41c37d27ad52060b488fd28fa51fe51893f580e208641be824c848305a48448e9300aa410c0c8824100fa00ac01390991ff64fd435d8a30a8fb0b6416d8f89289a42daa3dd3d320ee05a49ccd39913494f5e0b488010fe21edc85c46bb82d2200485c90bd0f6e1c049eb424182d21ccc13e8e9300aa10e4821886b11be23f49ba90bb0e5e257c84481910e1e200485c87b70fe20d64120823f0d764fd42cc46bb9d26015443588df11fa05a4387843908e6218c4bd887b12be21944be88552112410c0c88ffb004e045406c86bb0e69513e163944ea8f351d40b4477592de257c0b490bd104e42dc38587750d721cd2a37d46f02d1518e10c9462a8ef05a410c892b06e651d63fc90baa8e7009c0ce807ca72b4e5403e54718b7a11d2a37c80521114e4e10a9392a8db01cc23f546b900242e2a32c05328ca086483154698c7e24be4978977127d519e3f990b8a8cb014c02890632086518e1b8892aa8c31c449e7545f80de4a02a2ec6e328b71c2c39a54558fe642eaa28c97b113a4d9aa15c7b727db1c049f653e18e5e4f82a0ed2af283928c63fd90ba8b3305a439a88010dba1b7c85c942b2179164610c82f302d21ccc6fc8a3110021fec85c90bb217a1edc3978829104e1ebc42186fb0c4e1b6c2c885990e8e1952a20cffb004e065403e541da17250563708734a80b1c3439a53f582d2126c21c85770b3e4fd484c802b08a64fae985807ca7d3168431788490fb94f4608a818902cd17860da94548bbb17842ee535d890e4a8a859c0732809164e2c98654966b01bc991487f888201cc2f184828f3701749ae44818e4611de220848082d311dc859872302d2121c2208b35090301a42404477a88201348528439216621fc749806500ce018c82190631f12085438e879b0e3e1c8485b90bb059614e42e0836508ed1e6e0b490b310fe3a4c3cd8275214a4fbc84c848b21624d560dd93548f37510443f8e9300ca410c033906321120d6ca0e90a5288221fc749806720c61c7410a80631f120134859878f0f3642dc85a82cb0e8608f4a289414a6b71d0c3bb487fa88242940b490b30932123c8589099274a3fec43f87250e42418c85d945b20ee4d6c9f5904290ff51040268169214a123c84c90b3090e1bdc3a0887f28b641dc12f90630e3a4f4485e496192fa25829e8c2150f161e5c85b90b5058e1d0c593823890ff42cc9f48169214a1264858944110fe01b49e84477847a4e8423b545ba7d242ca4b5c97312d5516614d86e90a02502a9adc055030a04549ad54138366504a9adc3650b824d6c9ea5457836e515601d8092a8a71ddca28c8a711be25ba9d2c6f7274950c6421942d8d1e1ac2a14d4431ff54f9e41e90bc90ff41dc0b48487216601e42478277213210fc37b87410e4221fc85d53d19f1203cc83b53a58b3e4f4243fc87f274923564c688d5079121fe43f9088a74b11a402280ff1e1921fe2ce942c82d342cca20816900de3e2403493e71d2505a6a20804d2166429421c887f166a0194033806304ea410c8318f890e3a4e7ca0e9355216216f423a88f912da21f40f5818f02d20d649d2541d80c63e2407b9076a81b105c2b953ffa7ea4bf484c4b35966a42ca9f5c06b01e63e229e7c215279d4f4e0848e92825f10e423a88f912da21f447a897d10ea04540b2816703e20d640978321076d4eb60b08afa966b50347494b27914e237c4b7877490ff42949e9806720c61c748448065208610e402693ad10fe019c03180652086422426f818d20c64224821835b1f122cd404a827320ee0b14a148b2690ff019c03280631f120134040807f20c61c748449043087221fc9d6d0b10b7a50c243fc18120c64224821835b036e50747fd81eb0f1e04540b190b710fe4eb4a2653d3a11242940268e9327a642c49f59063288e410c03593fea8930d640bc54478b7a511a9f5ce9300da3e249f3c0f327d54f4e844804d289201c403590631f124f4c0cf871d27cd51269e99089009a410c987944920c54c3e0c8930ea89f4dcc85d544d8e2a14e48bb53e7a6c60b1416593e720ed511e21c9446a70b17041af9384a8973fec84490b906a60cb42c18c8ea61f01f49879444a89301b49ff54478e3a50c6a18944586b64f52a21c1b70076023aa20d0b327d250fe83b80f702063e249918f0ca87b110439184cb090116ce10c892a8b5f16bc32185b2a87707ac7c44b2d9ff6422485c8353065a2cb2a1cc06127a950de0c18ffaa86b00c408a857d03aa04c2a19c43f08d14e7e0f5939ea8634e8423a542f8cf2078aa16c7f7217150ae9ee90b4a83b422483b8421192a507464e5429a51210641ec82e8a84f2cd4a0e84211671509644d8f88917322e444e54238472508616393cca83f211404b541d88260dfc1e6842aa8371c9413093ef89ae4fbaa0cc97b10f5505e1ad823aa7fb) (ReplayFast.packedGroup 6 0x4d92126ce9302d2000c2539099087e12bc858849b214a121c126859f009211a435f8701217211f42eb9454849b3a4c0b48003094e426425790b109364294243824d0bb210fca36424d9d263fec38d8169000612bc858849b214a121c9e99077208604540c28b1b0b6a175c85d824d02ce21f44b688a326ce4e3c8314b1b82d23a4c00184af2162129c84c848716364eec85c86e113492c6e0b48e930006126c8528487094e426421f847e92431cb49a6471ba1123a4c001848702d2129c84c849b214a12bc38d90b090eb2524434c98312411c6e21f816910021fec85c90bb2776175c396848280073a4c85a906300a642d48318b1b0e3621a400190b11d2605a43fc87ff217642e485e85e3208621d47fd942b21321b8c01593b6a4a7205c3ed50b596361c6c00190b127a641dc12b947690eb064c0b4802728e60454432886b12fa237c41388eb10ea257c85b870b1952426492990b50dbe1cd2929c70127ba205c2bb92e1064204ca654c4370dc64e2258dc71b10d216d400190b11d2605a485284390e1e015423a88f511e625f44bd88eb10c61ffc85c94731ff605a43fc90bb28564264371802b00fa182422948698e36000c85893d320ee3a4c0b487f90ffe42ec85c90bd1036418c388805310d2410c1ba92af104e1cb485b90a504fa3e2403592b91ff651cc43588df12be1cd436f879f216921a60b487f921761ffc85c881b20c6014c0c9886928e601f47fd802b28564262434c1691036418c388886b10d2237c4a288fd114a4d9c1ac92af0e5a4294495c43928e1206e3978373255d1c6e00185eda8de42c22d2c2d91135165e03a927c86d3046c32a42d18b4a165a126c35906ca418c12b85b2800705a4749824d0b6a000c2eb90bb0bb2410c3fd908927a641dc6fc87f3217a42e4168906326fe0d9444e88a312f625b4431887d03164e02168c429043201d43988257125609241b482d1067e206c1dd86170fb9093600193d320ee3a4c12685ed00a6519412b90628d4b085416582388bdb2c6c6549043049a3a4c0b48df90bda42ec3f990bd217251040d981170b420d143148151029e1f74352804124a517b658d80031952410c039824d1d261cb41ba85ed0e352c6e0018ca9208601cc12681b31d2605a4432886b10d22c6c4be88df128a418c475895f114a0854388823b06b24ae40bd8ffb0016009c9bc90bb088205a43f990b926fa426425d93b8a6fb09040b4537980e64ae47fd81690e5a21fc95784bb21724264370931d8b064c3e21b845299534c3c85d8e93049a32a40b487f32172062c03e871b004e1b2c35f94111ff54c3e7498ca900061cb40c5871a9953000c0b4886b10d2237c4a2895f114a2c6c831871126fe4d9c85d83590e5a507258dc86b11be257c126800308824f4c83b8169043201d43988257090624ac25d8373213242ec3719404849b05a48448a3127a641dc749824d00a60144027906320863e2416c93f4849b000c396824d1d26067c38dc00308824f4c83b8e9302d201f40159379213212ec9cc8482849b4f4c83b8e9302d209340298051009e418c8218f8905b251fa126c00302d221a44a288a5049a28c4396816927ae3d541ac837d216e418c38586bb842a08ea126c003049a410a2ccc2150e22505a126c869128a229443588df12be11040b487fb21761cb49eb8f5506b242dc9b3870b20c601d424184bb21320906371873480073a4c8528055048205a43878439049a16d423a88f312f6218c58d88fb128a22949e990770006176c2cc90bb0fe642e485e84290e36418c10a823b06b24f941da40039d26429402a824102d21c3c21c824d0b6a11d4479897b10c62c6c47c896d10fa4f4c83b9043000642ec3f99401217242f4831842904ae0eec1dc834506b23fec0c293808007410c74990a500aa09040b4870f087209342da847511f6251445286bb20c6085411c818b058605a438784391d26015423a88f312f6218c03e800326f20594a3d80d128492c6e0c081b927f51aee74993d320ee086412b83730e5e092c0368f8928f6521a126d0a504821aec82181b3049a42ec749805502d21c3c9e990770e661fcc85e90b908521c6c83192f912f6218c2cc81951ff60d1408b85a10c56458c272471b84ae0dc41dc46bb849a42ec85282411d26015421c93d320ee50049ba85c120c623cc12b897b10c6062c03e8b1b004e06e47fd424da14a0934a0982408bdb4ae498e427d842a513416593c6849b4f4c83b90a50482093483190431d26062c13e82411d2601540b4870f00fa00ac01390991ff650ac85c86e101e24efc7c4427d842a3a4c02a81690e1e21a44a288a504723d5416190b70596038c7c4424da086429410c825706e61cbc125824700da0b6c7c490b70a7232a464b816117fd0906120906321123a4c02a824d10d209f44a290bb114a1c6a126d0891d26067c844824120c6093482185999d2601549ca807d28f64de213ec1690e1e21ac46f895f02d2200485c85990e6a16749be424d9d2601540b4870f08720644987835b288a000c9bc88a71146237c4b688fd10fa51ec239816301a617b2120d08902d228c40b4870f08723a4c02a824d0b6a11d447c896d10fa23cc4bd88630432090484485db0e5e410c0c8938100fa0d649bc947b049509368448169049a410ca428a30849b422474981690322))) (q (q (ReplayFast.packedGroup 6 0x2321a4c169214a1c3c40290b106924e5c11e873502d10d26852834908d2422242ac6fd27f9049601a88eb10aa114c0928004964f106491b4ae5929e236a234c24d06ee42ec06b818102d24294387843908ea4dd42da8b1b208508f612681690dc21b8c85c93832131035e852824d02d2035c11e90b1092e20143fc9089217642f40da837720c64fe435c423d81ae429412681691bf206dc11e8487091a426421f93830b3e4b2c85c862b0c5e19bc40087f30d1a422485d85cd0caa144c786810306d90dde033825d08d108f606b82dd049a06dc01d8169214a1c3c1bb9063042a08ec844837b2086500485d90bd12de41dc137842907720d6404680631f122c9c47d8945114a08f41658ae4964f51349e64ae58f2642da4b7c1690e1e11cc85b939b165a23ce46f88a68bab09bc21483ba86f709340db803b02d2019408b93ab21721fcc85d83750bb64ae211dc2dd02d21c3c11d904312b6166211dc2dd049a06dc0b4870f00ca045c9e0823a86ef093406b81b7007642940b480670baa410c1bb908904ba11a4a2b90bb09aa1fcc84c90b90b420d141db815106b2044c9c3437781ae0b740b490a50e1e4d341a4c1690ff642ec397880121721edc2d090bd049a019c0db870f087237e423a93cb0b6a0dec1bb8629104e20fc85b923d289a0d247c492bb07bd17560b485d521121e7e3fd90bb0e5e176ca41471b8c86179211dc21508722274479823b08ea0d7e1ac85b502f50cf601880b508a10b7612681690dba1b8c9ff40d782d24294387824d1bf23fec1af871b20c6035c24b87f90ffe42ec85c90bd12de209c35c90b7035e04bc8219077273e09bc2148f890766018c19f83390f3e0b7419e479f81ba0c3c44d80a70f3e0afa4b7c169092e1c3c21c835906ea410c2de93d126ee11d235cc24d02d2209c85b812f20ee09bc21483b8825f085438782c708e608e435c8b2681af1c6c831835f214a09340b490b101ae121c2469099025e0db69e29076825f05a41269383217242f43f990bb02d21c3c09788a711be25bca10824d007e06ec0b4870f011e018c7c48827216e14e43bc412f842a508a06cc5db108618b206bc35f21621c6c8318ffb02d24294387843901b2410c57280d721721b843f990bb217a04bc83b8473279904be85c824d03763fec21483b907760db41aa812f2132135404a412f82d21b8401a858324da501a06bc24d2706426401a8ae5022a06ec0b4870f01ae4eb409740d7849a05a49c190990dc61c3c06b873495cb05a4387824d04de500483b90bb15ca42e4370895e965b05a438793b095cb500485d81690e1e09349c190990dc6257e9b98473842a257a06cc24d216206ec7fd843902d20194239892f21321b8c01a80d921721fcc2c190bb08a60dd42ed88ed076e05ec4b68321022649c206ccffb216211cc0b4870f0872036423a88fb128a2574126892f26fa426206cc24d216211cc4979099006a05a43718065037610e42da80d906b21f941db83b902f642ec19081130f6e4e8c314857724dd036610a81690e1e036411d4473842a05a4387824d04de41dc23990b90dc21fcc85d8f55216e257e163930692b74c1439a4473849a42c40b4870f08724e0c84c86e308e64d3423a4473849a09bc83b821502d21c3c06c93d504721f94a2740d9849a42c49c1909902d21c3c45388df12be4df206bc21502d21c3c21c824d12ae25544be897b10aa21ec44e88f3000a058c11e847301ae0b0c06c80631f1124be01f84d526dd1c6e1af8169049a019c12e846921761c6c126835f04ba019c8528169037624bc243848d012600fc84c492f849a0d7c0dd825d00ce11a485d82191ff605a4852870f1bf21fcc85c93832132175482181150b8205949c38359048a0edc1dc83f3067210541ef82e128751756126825d00ce11a40dd821906e20914125872b02f21754963435f86be17b22c8c80521610d7e8448169214a09341af848d21324e0ca35435f8bde42247fd8169214a1c3c1268dfb1bee0d7c82181b10b22426437187fb0b021cd22bcc0350872227c453897d11be23ac47e85788b0300d421c895712aa25f44bd88eb11e615e6228845308ea11cc2c085790d0e13bc31f892f0b8d234e00480e086fb08641be92928b2309349c184d516590d7e8448ffb214a093408a88d321764d248318067216a0d7c852872f0b21234e21c93848b230864125824906b20b64a3e8f8911f207ac4b6887d02c50d7e7fd8115211209340b490772692418c10c8591162e135484c86e306be42ec397895b049625b41ac837b10fa234c0b18421162a0e7421583f707f20fcc1968ae5217207d491e861f16391646844816920ee4d248318219049a10843fd90bb0e5e164412584d50c460d6484c86e32896256c4b688d3073a0c849f387dc8b2305a484490770842327410c872f049616441bd8617100210ac92490b907f21f729a6d3970e694d260b4870f049a166440088a72172237c9c1895f21321b8c9ce435f86be4e1a4adc1690e1e256c39a50b59ff604548448169214a1c3c21c824d287e096483182150b3220049d3889f217207ac4be93831f12215484c8035000a026406f4e9382063c3258dc37102f11c6e3fc90b088fb19f49a4446984324f82126ce9302d2000c24384a7093612bc84c90a5216210fc126804d00a6014483190430e62) (ReplayFast.packedGroup 6 0x8e610a823891cf2024928481190122042409c809102508f6251823c919f239c467488f91ce223a442c8e7110922764a7889c920f253c4a64903929e249a46fc94f121921ae46f886a91f7251447d490192e2242a477c971120523ae4bb8900918725dc461487f930621fa428c98310a1236e4c18906914f263445348c9931a232246cc973123900164bd80048c7f24fc31f48d7928218fa453c93b0c7d22764a1863e90ff24f431f43c991b60f2243ec8d90791214646b83c8800b2144002487b8e3a0184298917690ef0734a17479f8e524d7a3bac05b28991c663099352870f11041c346b989321c621abc44106ad17b610b933e844b1bac11245d580c247ea2e7c4432495173621f92ca8b73105489945b780e64ab22c8c43f258915e603992a68aeb073490c44f38cde49a2090c1cf02410a3e10d828e8493086412442478432091a241c44309e507860e681e083c707340f141e9839a07a2119c217046508c610b8230845f085c117424584320912232c43f08c911ae21f846a88ff1104241431f843a0c7a234c4450ae908b610b822c87e30fc49144467887e119a231c43f08c50df6038837c88a71cb443f437b80e24b0a12dc06d04b50d8e20d92dc86c301d493c42e3887e4aca126c05b00c23dfa0b4c51b08cd035e1ec83d5070102761b18169214a035c03090630432016c7c4824d013a01946fc836106f642241b8824505c60b8494783df08a30edc1f983b886f702740b490a501ae01842ea906286c305a485280d700c2418c126809d04ba0d821b5c56b0bc90d8e0b490a501ae0184831809d049a06bc1b0c5d521110b0612c809082d3093404e8065088205a485884c905810cfe137808c8583176423f42bb835e09bc966424b84ba518a0b4c09d02d220143fc87ff211242ec85c81638bc6477a092c11727510276126809d00ce410c092805f214a1cc4951816902c642241269043024a017c85284c90b210766033821904b20b64124412582c6093404e806701ae0494398935c83af0aec1e782c082c70764126816321620274033904300be075c85241d9849a058c858809d00ce035c0ebc73109924a8a0b1c24d013a0ddca3c4131897e4a8a04ed04320c6092c19f90b1031e410c831824b00ba035c0b48711042a09341b58487097e4264371809d12b64d8204ed04320c6092c0b18f8902d201741b584870e2208541b290bb013a41dc1628239114e237c3ba409da086418c12581311ff6027419f85cd2161058e02e80d702d209341b584bf21321b8c243871100d202740988ffb067e42c410a873512ae25544be897b11d6227411c82c301ce093401d81690dc610dc00c80a11e1a00c422993910aee4ea485c413180ba035c126836b097e426419f90b102d2121c11e88ef128a257437187110e6902760b4805d01ae09341b584bf213210dc243833f216201a410a8dfb1bee06d47fd81150afa08f401a88e911da25ec4b6885110f621dc0028131013207640eb809d01be3e2204fc0692501027602e81eb26d6027c04e81630b7216dc1b083630c7e0f24572894286df017410a93d126b24d821b6c4a319510dae02e80d7067e42c41268069254605a43969474867f093402e80d700d2132419f818328510cfe126805d01ae036485d8365037605a49b388a312da21f419f8167022604547fd803b2756519a19fc24d099201a422085b508fd092e0b490890b22410c831908902d2017406b824d01b228c2092c1250bd908f601a8ca8824b093406b8169047a132406c90bb0e1a049419c90b70496418c239836c8673132416ec06905a71ca4951424b899208ee0349294824b05a412680d701b242ec3fd908881b3132422085d7070d035e1268169214a035c0c082dd024a121c24b848d216242649c190b90fe642ec06c90bc824b0b7406b8181214a09340b4823b2112049485887f9217642f41bb83750d72418a092c23b211205a406b818105ba0ce483b941321761fcc85c824d04de42f421483bb067e0ee41b5836f0496418c10a837b1ff624bc84c823d00ca429421c808d05a600e43c98f891e1a42dca26809b11ea25f40924339847a05a4852870f0af242ec125906327824be2125c2dd047642241bd8ffb049a05a43f990b92706426401a90bd047a019406b8181214a10e46fc821908d209741b888f507720edc122824b12fa109421383390d961b3435f86c911d60f7c2298451051605e42bb84f50fb213cc40c85ce8af308f411d908902d24294387824d06ee257c831423b85ba055c06b8169214a1c3c1268dfb1bee201440087fb072a42c485c823d270642642ea906304764f542bc8ffa8bab05a4402879f21610b7606b904305ba50da169c24d00c637e41ef82d325bd0d269d7917685bb035c0c090a5049a05a416e90770b9a42c41a48487091a4f0c84c45cd849a05a4402937b2112175485e434985ba41dc126803b01ae0604852823d0692418c11d908904de09340b489a501190d2616e9077049a00ec06b818100ce096404642dd849a00ec06b8181214a05a46fc82dd090e125c24690b1213210fc9c1859f21721194317862b0fe61a3433790bb0b9a19542898e9285bb410c85281690692418ca0090bb12de1b7437086e305ba42e484c90b10b4e1edc9bd87de92df42944b790bc8693093401d80d70302019c1a4908904ba)) (q (ReplayFast.packedGroup 6 0x255c4aa926701ca08f485e86bb1fee44cc81e4dfb904e42126add03f2142477c84f43498136020c243809d04de42641a48f8d20ce42346ad90a90992410c85f4d5b8a6249e21a4d09904de026c243809d06923dfc7c1835b1eaa37ec7c34349a132026c041809d0692356c384870f250241826adc26f20ba356c82f86e300ae121c4029065099241842988e93a69a45da6adc4d51ab50d2602b826f090e3a4c1a4908b210e250413e9093211e209c84a508b810613248459043a506410a1a4c71100ae121c2cc835b114a039447d895510f620141a484c91bed0d261a4909a9d27015c1378487097e13547499087211614c44a0827d2162424c84783590e4e1ffc95790909d27015c2cc88a511f621ec749509984de026c0458487013a49d47bb8f7f1f1a3e0c6fd8f8728923d563fd8f9521622b944138f969bf7132494c4df78482425a6adc80520c92d363378522962f14cc940872920d10d2638891fb0d750cfe4aa8240830f0d640bd409b9bf6026c0c3833f06923ddc04a806708fe3e1c12e8259162d2d2639a82410dc220147c28f9327063e2a58bcf811f0606342108b4d167216f4786862d1f150d2619f809b2566026c04a809d1bf6026c0c3833f0692019c23f825d162e356c8434b47806242921a4c06708fe2d1c049803f00720d225a3c25901f640f219fc187013637ec19f8b49168e025413a8f7f1eee3e0c1ad8f81031a509a5a4c09d013637ec0c3833f168e37dc04a4b17813a14c458b8b488ddb1bb49874df784ea3d542988df7213209d482e818d1691426602d909924f241c27aac27524a2421c8208d5b83d606345814b4781360cfc1398094962f356c0ad8c50867f3d5493a8f8d1bf63ddc0c3809b013a0cfc58b45e195ca1e4c7cb433f9eee3dfc19f8f870e2201741378f830b32229447d84750b7a4a9c7c543878b3e50ca19fc069070e3e543fd8f8304de0cfc2f080931dd63dcc01f8f850306075427e8aed24de2d1a68cd0410a624ab2651d0790b7e420a58bcb171946056c5fd4b2f8dc611ca0c3c09b013a49d40c38f7f00ce11fc91b90b9007e09840494187813602546fd92751eee027404d8d19216e494491b93a51ee64e0c7c98f870e3a09d47c18353030e0cb43cd846f165d42de85c8f8d216e0e1c9c18f950fe63e4a959c261012948f61e58388a16b00fc831c6f708cd346604e9275216a3e2c92884911f0d25de39087408137026c93a92691bf625dc91e8039013a34640338ffb012134667bb809d1efe25ec04e81811f0e06dc0dd8f83254e3e3413990631f060d6c7b981151f0e017c2ea88f926ae059c2e08f950e424da41a98f93065a3462953c71d00be166440080e51f2625549c182411f09357e1fb9216813749a493a8f871bf63ddc7c585bd013625dc04e86991abe1acc6ad878b15c937de02d92a72075026e9348977247a00e40c08dfb013a37dc93a8f771f1a3e2c7c3870f0b7a017c23a88f912721a6404d86111f0a15ec3fc88051f263e5440d8f829bef49a44bb923d007206046fd809d1bee06d493a8f771ee63e347bf8f8b1f0e1c4403085bd0d3211d447a88f924ce24e411e809b1f094ab681d805920824a9e84c903c9bef49d46fb8f82a53320147c5527986b642c2925c57d245125de04e897724d203e491b4977a47a00e404e927512ee42e47c386f7092250cc7c58621036e06ec9c18f731f063e4c1a9832d24962b9493c524b8f1e25ea4bbc06912ee492a949c26100ce024293cc5591a3d49d607c809ca4e3212c218526f8cfa078a292c5ab0c9e1492822c64b0d593c2612c806705b50d267849045208240fc387853100b600c41a490a49bf3078c33e8464813718443ff85771bf100b608a802d0136215a936c5a7244d49a603492a4a087410c84987f92119495e3d28f96a4a301a44bb524b9f1a42d40dd93831f0620047c9523d965a027291bcf8709123e126fdc09d1bf600e4596522da4ae09028fdd305048137ee032809d1bf647ec047522984821b8c01a89572433499c98751fb835e03e47c1513386b24ae2863c70f22ed42f602c9460a1771c4411c50b99f1a124c7c350b79f1a127c7c250b59f1612a47c650b18baa4e84a1c50a589fa4b9a84cc71d058a26964d285d4a1131bf423350438ffa410a83bc37d1f2937ee0328dfb0121418e3c78ae4a08720148634ffb84b225ea7c4c87b0e3a0b144d24dfb9bf63d564bd809c9e1b211c04b4dfb84e637ea749c805214d37ee032809d011e06c407c8df69bf350cc3808f929bef3e2c4028f8c995319cc0f14b2d81f204147754ae58a6214bc7c84a318362023a4d2c8fd11e608e216dc2db131b1cac12449839306429c244909a93071274248909692fb1d0ca29447f8e6211fa4bdc0f9021e3e024bbc72308fd04be030812e82cb017c0b2497380a64d8a4b8c1cd245911ce3888472867b10dc19e427d8e2a09f24b7c199286925b6030944692bf0fbc9a0494f80964cda4a6c219253105a621f8168928b01b4160433f80720cfa4a1c1b9275525060309400927f0184a22493d8fe64c5249dc2132581249e1079330923b202496c490da5ae1432066c5490199242e4219274902b202440a42238426088a110c2130441089e109822683b707240ed444d886e1132227c437089d115621b845483db072c0f64237842a08da23ac43908e9) (q (ReplayFast.packedGroup 6 0x41642f585bd1efe0e2c1c2835b1931113e01a857d089e4c3c27a86f126da0ab486442d9a3ca04147b640ad9f1210dc09e86e31eda00c40ec82d923ea06dc0dd81b1206e45d482c8115128a43ec10a805d0b32227c9338857015a4bd24a2c1d905b247d409e89451b7e136c8f241d98e121c440ec90fa85b304f416c8dbf23c90b667aa91c700c6131416c80909eab3e243878f5525e224ac82c81af1ac93e26031808d1f0b09cc16c920288b32b9447442d9827a3db412c826505b2432219ec6a924210b6601786e521f61c44120895724ce224c19e92ee827b00e4050813d23ca0b6412c826f04ca43ec864871108b2469424f8f8288b345d422c84a923ea3dce9c185a59002483a22cc6e50e2245d4031873512ae25544498ae525c6471c81b84bf24da510c8b742d9814200e40318091090e116486486e50b4a469425f91c70e1e1cd44aa8ae521f60b6406e45a588b2432403180390122121c09e91e506923e0c87d870903b1116603180390122121c09e91e501420ab4063822f0d7e11640ec91a5069243ea157c14107fa19f490b413d8142018c7b9920d0e1600e42d2808f128a024487d826f04ca45d48648f85234a10fc0b4851b0d8e4db4994846500420abc09e4f8580c63e0c251848d23ea471c0d881b7254a416481b85b50f353e0e01b86e50e6a255c933889325ea4bbc27a829126d9169605080630072131426884db238e46948fa8f5515ca169487d4f5580c623a411e8f55206e02344028f7f836a45d27bbc80523e93dce16f80e09eab09bc6b24f099bf645021a4c7111bee36fc0508091011a09044ab895524ce039457291c7099247d411e9037036a06a48ba834920b137ee16f889a9bef00e46dfc37d1ed9359640291749ab73fb407c91e496a71c447aa48cb8ffe483a296c2412349149e43288631126039411392ef04721aec1f48325050a103442888cb06cd061e29386450a59057e0728ae5287200640c340998e3a018410a843901ca4bc4572943908ea02640af800496931c7403082c70a5e2692572c71d00c22636072859ba79208e22c9c2e513190df69168b4685b71c3c4ab895524ce4bc4973854b22ed026e2cd859280af015c0339275013649f47c3409ba4ea015c04d809d06fa0b6c7c58b4915ca356c7bb85bd12f61a646328d6516a607f43598f83085235226adc1af1f062d4c4bd4b499e1225ea16dc08b00ce121c26f81bb03623e347c18f770e1e25ec02f82db15ca45dc978895516910df693a805700ce026c243809d1b7e02340058023007e00e401d8f851dd63dcc27e81071f020b6c7c88ae50e2a0df47c684df1f1615f422788e925e211c449585bb20ee3dda1bec715168e23a4978917700be3ddc1be817b1ab63e526dfc0571ff60272495c05f125536ee39792bc9ab70dc43fd8f828e930e9c21542a985521d241264d19862a0d32596c28d0db52c6e0d78b1a962f41c43fd908290f7169c23545d58e9a0936051828e80af027402b897a82fb1ffc8404057a4ea3dfc02b809b090e02741268f8b09be132426a8f8d1f0e3e1443d8b2d02fa17522f0c67d1abd17562f086e3162e17520bec4f509f605f41588f8e965b3bac5a388e925e217842ea487b836206ec7bb92a71f05093693a8f7f00ae026c04e85ef0d322cb47c3824d16a63e0c68c887b1eee16f40c78b5b0d6610a458581fd1681346638e84870302021c0d781b51eee3dcc2de847511ee23e446c935712724f44308835906ca15dc2be857f1f2a3e147c98701255e11ac39384f515ca156a5a9c80524ae3e32596c09b099601a47c687f925063e5258bc8f711b223d4933844d0ab615dc349862892cf13ec973487b80ca0cfc596477988360f7a1d0c67110390d2602e8598867f00e4046405781361cfc04e834900ae3e3407d907a825f19b42d5408380b23e2202bc34904f2026c0458487025e015c7bf8f8100ba0cfc7c389411f2a0e847c584d51f0a1b8c04143a19f0e02742f787ff0b7a13847c98f972856209c7b98ae503122d4a19fc487099212fc7c58f850ff21b8c7ca80839f2e11cc4138f9080af027404d834904f204bc0418df70136121c04e8711067e015c85e88a501ca23ec4aa887b0482429c26a909680af015c2439075128209f48218dfb20fd0cfe243809d0ff2410c07d905c8107020c24384c9097e0cfc82d8b1720ca417c3fc906d20de209c834870b05921de44b38240867f1c4481f87110ff21ffc19f90bd01ca255412087352142427c85186dd0dbe1cb495787b7213a0e84929433f8e2241cc841908104821cb4957895506b25142097c34904f2026c04184871ab60cfc6df8dbb1eee3dfc7c08f870e2209340978f8b09aa3e14371824112aa0394978943908ea0d643f292b90b023dca097c7f91f2a3e5c413812f1f210cfe04e809b069209e46ad84871a320cfc6fbc0fb20b50cfe0458487013a1c4481d8df70a6241d485390bd09aa039419f90969bef0274243808b20760164a248711090e1aec85880e5214e255426a8df6a0771fe481d8178a0bb016483a908504fa209c83f504380b242b47c49082a0770d6499e90ad0a6242c26adc083090e132425f903b1ab63ddc7c587f90ffe3e548ef8f92a07740ec83287f90ffe41b48ef906a9ab71c446ad903fa0f2426c7aad1fb2179356e38880590ff21ffc6ad86e30e6a) (ReplayFast.packedGroup 6 0x4ac48e3845508fe154c3098c9091e700bc14b92ee91971e2c9084897806a0ca4113487380c2019405681b1000a45040478009004600f401c90c91eda0a5c977898d1121216602e835b0d751e6e05686e30dc246949c1920e811b3e0c3cd808c8f5f1c3c033852f0a6248347f68f830b261e6e12990c886bf1624491863e85c319042f4425b8d7e4a8a125c16d024108de03281af01250886136803d00ce2c9a0b2c6f9045d057e46591f4826b1924356412591e20b5c11340ada3ea00148a08165238e08dc86480ad004600fc01d8039234a40dc7b6848b0afa0a5c7c440ada3ea02b40b291c7046e04949018005228204d42438491091647948d286f702d2040c7b64135a3ea02b40b291c7046e049490190c900ca00148a0815f0d6e1b7437886ef234a483c26b825b24da023c9499433206e060487d85770066018412582211122225c072926b279e04d47f681d515ca02847b6424b852e3db40b491e501064c8c7f6415f824a480c864806502be1e6c17091a5022e00dc81b834911e20b5c113824b06523dcc046415f824a480c864800522820c840af81a9206e00cc113889111320394958921106924694a0d878b21f64834030871d27250d262be930e82bf01940029141011a023c13084dd09ae43ec8f291a500c21c7404180371fda089c0af889085c301941a4889f11ea1e6c8d2803705c223c416b82270496023413090fb00c21c74a1c835f08e9092e0d481af04951e6e002914109ae1bdc087810310b247921a4c06524ce224c17091a509ae096c0478227035200cc81b42e1806e4c3c2bb857d206e06a40a8425b80ca135c4a2808f04ea06a4125d175065240da092d0c9049604946b2424b800a4504011803f007600e48d290371eda15f414b824a824b06bc37284970e1e019400291411ab6023c12e90fb00c21ffc9078125234a13448f2808304b61cd2092c2e10aee15f4092903685c300dc372930f05b3499c4394237815a47d401e8237240620148ba82691ab5096e7f6895502bf4bc40af85b508e908de01e80ad00ca00148a0826d0122137408791e482cb02b403291f5000a45040b28023007e00f401d8039234a432481b8f6d0afa0a5c11b829704b6092e2518f88846f121c7c44165815a47d411b8fed0882019412590fb02ca121c25f84cb098a469490191e50dc61c4439a837d12ae3db493380a11f0608f48649037042e489212dd2a92405092e03287312546092c8ba84cb05b108de05691f5019e32640b2c065011e06bc8ba82d900ca4aa2056c0ad1efe3fb2056cf851eda00e482c91f500c602b4048848702ca43ec02e8237238e16f438e847511fa23cc44d82c3047108de2438063097e132c26291a524060d248f2416580c63e147b68039015a0244002859302ca471c26584c50f5d059603180ad0b2648347c28f6d0072024424380a120b247d40028e5300be16f438a847511ea23ec933895d02ca480c26b8b270e4a469486482490de200dc97a82e109ea031c99484010571059603180050e6609043d78df7234902b67c28f6d20b247d4056816521f60974130825a82cb121c7c590c902ca471c25f84cb234a480c3888f8282cb017405080630b7a1c7423a88fd11e6166a056d1f520b23e147b68f8b2192018c01c80052282023c0c0823722ea097413a83b1036a43ec901903700ba1c443728115015a471c2f584970b7a34ec0fe8164815b02b4239879a815b02b425491a523ca05a435f8356846f018c01c808f0302028482c88052406484413090fb00ba0d6c11b88a3114a4d5c47d878b241a1c5c7c687a323ca3e3c95191c69f1f16f424884749f1b1b3436787230042471c08985bd02cd08de9e482369f1709a4136825a9f131bc4977925b261d02b624e84a30916479405692029f0b0014081914090f321e449d4b278e4a1be49f9824904622c9c1174f7f800a03dc8a04f7384ea45d27aac3d5057937de01f84d1012136fe382822e9ab701940d7808c993313146ad496f88524842476c03d045921e6449887392ae1cd242cc1691ed91e6e169920c88b31e94908444f9126089a002c00523ca1ea4908425b9aca480a0ecc0690996024209ec0692879001600280f91fd902b695591c6800b018c002827304b209bc90190fb22ea076409e91a5015a096c24f84a3091a47948fa91c7288640dc95285b7057716d43cd905884b704f48d28f85000902b609e91a5000a121c04480ac827b0014137917504e6480c7b98f76800b018c002813d234a00fc26a8090827b001464c8023007a00ec01c90c9206e3db4378813d090e132426f84db238e480c8f2870f1bed04f604a93c5030206c48ba90590652075408a8879044d02be9358896800b018c8fa844f206e04f4901825b21f625148d280350afa3264004803d007243247b686f108b202540c0800522ea0ca4113889724d6075409a40058de215f401a8437042a0aec82c811500ba25bc439885924d6001444c88ed25de02bc22a445980c6121c265930f08b2471a64cc0630122121c0564945807e135c048413da3ea018c09e8f6d128a469401f809109a204148f24945889e40dc0ec88578946492a227c063007602440468487036a02b48ba91a509ae0b664029202815b018c7c480ad2406096c13990fb0122132c26e84df238e47d416c80a115ca23a422790370352))))) (q (q (q (ReplayFast.packedGroup 6 0x1f27c4c5a10fba206432a858125ca046c2344f858e1e1cd27c1c25128c53dfe2ec84bb08fd3596131834304612b960259432929f03f47b6433d867a23f61108f6c8b0317442e58654867b116490180051dca0cf424384ad093612bc25391e5238e47d48d280450a3614d417184650dba1afc38090c90aee167c2bc920f005240dc82c832f030a0454057c0af044d14de00281951dc90cf619e91c70a6e00140788ee48a6f2cd47f64535897205a219ec0051dca0154906845924061c2c7288e55067a008c0228041234a40dc3718735245225742be93710b02061403e433d800a3b9419e852d81e23fb219ed20d08b2480c38580051dca02846ad91e511fa0cf4014802b004e43248d290370e0a146c0b49329099a253c8fa806b1256416219ed20d000a3b9402a845924061c2c47e91770a6e14d423a8d5b23ca02ac7288e55067a40dc0ca807d10ca499c44988d7234a146c9948fb10522100449d9217219219e4382846a867b483422c92030e160014772805511fa11d42da91770a6e14d46ad91e5014202ac7288e551aca14b48fa85a115ca469446b88f110d601f40c0833d0c512b96266926c91af1b8c46b452d800a3b9402a920d08b2480c38581a1125601f482c886326e201ac08b895d15ca43ec10c8021087e14b26b2d20d000a3b9402a845924061c2c47e91770a6e14d423a8d5b241e35947b9c7ff23e9359622c9203241e1b848f280ab1ca239546b2895724ce235c8d2851b099a3a4e2cf85cc9acb1164901920f0dc2516c90648fd9ab6479405080051dca015447e886b1aca01f4084819f03160654106820f034245048ba9059206e47d4035811724221aa42148aa5155200826b2c4592406001477280290056009c86491a5206e1c1428d816908d613340afc5a702bd356e002810b1dc916de13185b722e93266385852f1d2511660028ee508b232560849140964f1bc497a92ef09ea0a447d849a58dee133c0b4492f809249b20b4c04502d1235e98792f50cc215a4468c5091202235a44dc717272521ce13586f9068208c23d7c32b0f5d216603992a8815b1c8c05647af8dde089a3cdc1a100f91c2618a838282671c8c1ab40af815e04ca35bc57d1f1116de002819f1dc90e7616189a4867308d48ba9059070a0d6c64a4221800a03f477240ad89860d5a04cd31d241d024e0028ee5032206148ba8341206d02363988248806b00140c58ee4800b023401c80ad006a45d40dd8005238e01a4264808e800b023401c80ad006a45d40dd80050e1e1c7490190fb09be09d402dc06701250016056803522ea00149aa9202800b023401c80ad006a45d40dd800522821e6c02d801100ce018c87d8fed217a227c072889312aa0aec8f284db012a09a48648099091a469428d8465018e167c1489037006624ea04cc0ad000a45043cd805b00ce43ec0318fed217a03944aa82bb23ca136c45288fb009a00d48ba81bb08ea16d419e862c80b7023401c80ad006a45d40dd808f0f36023405680052282121c26d84d523ca469415d805b12aa43ec0728061010608e47f682c31135023601a9175015a00148a08f6d011a4164110826904ea0974864920321f60a5c017871100ba24ec44880e5279e3fb40318339090e132404c91c68673088401a917504ba43ec0029141011a416402e827524061c4413490c91eda00bc14b893b112203949e78fed00c608e416180ad0376234c04742bb89261cd2110c0ad006a45d40dd822123ca136c04a42219eda00140839140811b3db4056808d125e469411084870992136c26f91c723ca480c387837c84433db4056808d006a45d40dd8094811b00d48ba8005228209a413a825d2192480c87d86e50e2223cc44880e5217a3fb4046810723c9023605684db10e616dc8e34035811a479401a8fed000a03ec8a04035815a00d426f8221000a450403182bb00720244949808f288609b487d8181036240dc21090c920b20ca41ad885911a20e7215dc005228202348f281071ed9023635b8035815a480c400920f2706469404691c7091a00d2046c2bb21f6019c90180ad011a479426d9294806b0aec87d806724064844056808d23ca1aa4400920f2706469411080ad09b61e6ca218565206e13d401a82d985b24bd215dd203242202b404691e51002483c9c191a5057601340348063238e3fb4246827d06710aee9019211015a02348f284db1002483c9c191a50f3600148a09443206e0aec8e3848d00c211cc19cc79124190aee056808d23ca136c11085b7057649a2046c0ad1002483c9c191a5000a4504110849f04820df44aa8f6d067213248e3805b21f62d4c7f6806301422b9202dc49f06fa3db401c824112aa4bc405680670f5e45dc02f805b20b23fb40d8808c867302b4400920f27064694110849f06fa3db401c833921921c2487d80671463094c0484709800a45040568801241e4e0c8d28221093e0df47b68039048225540728b5310b23fb482c806314610ce611080ad1002483c9c191a5093e09044ab889324221e6c9718037044e40dc19081b727d10886056822124061c2c387920d0672471a110c6b70442479235bc7a32421088605684df044243ec38e8717238e0b749064221815a137c38486b70716394c033941b04c208848d2945726d2432401b903706a6483c44b83290b06323444c8c8f0912) (ReplayFast.packedGroup 6 0x77e20983a7085d061e37888f282bf1be401e822e812701040a981cd03be1952002c33d1196001201ac06b2449001619e80051dca480c01a90c901260134028805300aa416487d91c71f061cac7bb91748127480c0af91c7012640dc159833d0e5214b4037935d034a001477284b9098208b2049c221006a4324023852d02be471c037833d0e524a040d292031ca6024c8ba8805100247d4908920f097613042e886150e060d2c42d940f1f120064368848305ce061a049c0352192057c8e3833d0e5214b4037935d01260014772826322820d0c4ae937108b200941a34459800a3b9422c80ff1ed90d0e9018093006a432412890fb0e22057c8e3833d0e5214b4037935d034a09048d284b905670d0c8f24221a406057c8e3833d0e5214b4037935d2502069401a90c9000a3b940c0861d23ea08848d2802b0dc601f4432926727224c3c90785770e060d2c40287df22ea48443dc81ab105a17a2110c0051dca394c19e852d006a4324023806f0566253a0afc0352192480c0028ee508da0884011802b004e00948d290371eda1c1429b815f0b4a50cc7c981b90a3613a22d2c03521921c14901853702be0d041738f9282bf167c0af4537806a43243829203012614b419e80051ca645d4400920f0696169c1198f93055a0b9c13f806d05650b9e11980c1029d0ace0508705087e085c0108119027208cc15982a707be0b9c0704221800a3b94901849b006a4324049822110c6039429b90bb21f6093c64a45998e9a0f7a29bc2c301c614b2116d1a5067247d2110c0051dca01f464a85b7012500d690180930a5a033c19e8773000a3b947288e55043e00a411091c700aa126c29b806d21f609ec179822d006a01f2116c6e500522194431889301ca24ec11390bb07d20a1411640358a5a01ac01a90588a6f23f4002821f012614b429b833c8443087c049852d067a001403782211eda14de0508dfb0b2609ea22cc52d014201bc19e872925020014772845920b217648fa853700a643ec2c9c2e501cd14de002879b1dc9116619e852d034a0014772805100fa0d0c0c991e5098247d2116c71100a642ec35d8313081a026616788b510f9024e19e852d045a069404c80051dca024c86480290b2643ec029834323ca02b425c84c1240646948fa8339206e116416182df2176450444f80ff24ce224c7b68041164d1166296822d00de001477280e10142253a1a1c52d00de0cf40028ee5020204347848f6c845b471c19e822d1f190aee3478836845b0cf4296859321f61c746ad91e5012643243728099000a3b94014833d0a5a164c87d80530f2a1cd48a0895712aa224c07292ef05ee42ea04cc52d067a00147728487034a471c24d80992405069603782d281330cf4002903f1dc9024e19e80051dca0aec049848705a6471c24d84952076480a049c2bb000a3b9419e852d0b2643ec0298099238e1ca41699281045a40dc7fd920f034a480c1a184bb0982176430e91a523ca4164015845911d223c4072886b26ce166403e835922ea024c1db44598a5a2d1c1a3cb351ed90d0e11690371ff6483c0028ee5067a14b42c990fb00a602648e382bb05a606947b99202834b011c0028ee5097a131c43991a523ea45d401581a527d64e42116c2bb0132471c19e8729250208b48d28f8d000a3b94013833d0a5a164c87d80530e221b8c19c91f50bb241640c293b48673009ca39930b06d908b615d8099238e0cf4169804b0e0a12f425d8231240647d43ff920f0686410c8ba4099867a02647c641918b061bb204cc0051dca0cf4296859321f6014c1168191013240dc0238ffb0682483c11886e10e0a4694015807d10ca1ffc93391f5261e06e43e58b1081330644116833d0a5a164c87d871d000a3b94029802700fa2194431937101ca257411c82c301320d0ca0a920e81330014772802724ce026415d852d11a608c20c8c22d067a14b42c990fb0e3a0aec0028ee500a645d40c88339206e009c03e897310c60b0c07292f1287211d41ac85b52536039c29643399ff61692116c0051dca08b40cf9174845b0014772822d0682065481b422d830200d482c822d0a6e40da116c2bb042e14b40238117068e08c411686c500424c8405082bd12de0eea15dc0051dca14b40359059031614b4035806f238e001477284592406126c0c8833d0b2643ec19c91e505760ce40028ee50a5a01bc8e384592406126c003833d0b2643ec02982310dba1c1438191a509ca483c0158c8d00fa21943e5921885770014772849b0e3a014c1a08343206e483c01386e100fa4dc44ae82ba86730cf4296859321f601bc8e3871d000a3b94029806b20b21164901849b067222949de823886730014772937111f601f4495802b004a47d48d28f6d0e0a13340b44191867a14b42c990fb20b20014772805322ea0e1419c893f03220d6c93c896d114a2c4c8fa93710c4a01f464d802b0aa2469426691e48b2701b42c9505d808608ba821c801100a483c8fa859d097650ca572c70515c940fe24a903b8f1a47923ddc7bb063d026636e87050e0602648d247e180e20dc49f94347808e0d1c11684010fc13fee0238703069608c27f6c92d0b853e5e0228464870f12ec1c3452d800a14b47724f958dca23ca7c9c705009611aa7c8c0a50b9d3e3646592029eef4a042ec8f768e9b1d341474f8b8056)) (q (ReplayFast.packedGroup 6 0x23ce06988888d5b1a3430d86ac90c307c40fe8bca8e5f0cd443090590e5e0fdc0f88b828e5f218419a872f11e62e9620b884718a925ce3388c3a91e721843b083350e5e213c462906d082e5034286868f12e6240c2178ba50f2a1ac45ed80c917b2038c359866d11e6036c9e287dd1cfe03f47804ba5860a07c45d2506d866a2184728872e994b0c4c1c880d111111cbe82c81ff1949091e3978246a0d702ac0f0506987f2105c938495f850a0bdc4af5067861a3c32832c137024315c4090505987623dce186941e92e7211c1fc867110423dcc82c8972a0bf00ec048505987f221340ef4bdb83e22f6a7c4c0b71edd2f669268bd89cab0fe44114e518ce60fdc90b8417108e1a3c72a842e98ab0fcc1d6842e916f22dc4c2438382e60e0a629c68f0d5d313e20b8841085d310634892d48a6f05040f042cf859e14dc29f4c3b909a208a615c2f308612bb608d87bd8f7a11a2430c33510c20cd45768c0d8ce60fdc286940d0f2a50c25fdc84728592c0e06d888895db07fc0fb8b4e90c307dc0f88aec866b218419a8c4117f60e2ca0f4861866a31044228335188221845818c4f17f6025a430c335188221841078c571e1a2fee1868bfa92071584337943090c30cd462088611ca230ea430c3351882314c3b08c0d120631641f78c5510c230ac1d58bfa90c33e243e4831310c131563f187e518aa1a4420b8845106d314e30685ff0c12315c62a8c53109e169633685a49f13048c093812b16d6314c7bbc3f7224d39461d28bfa9a6f212c18680969a531964301869a94171c0c37f8824940f1da421a4903866a34a462b8c41140e282c48648c5882a0c14218463d866622fc46288d5120618f42c44d29866a31041fc8841082e10bc627820f1605313e1d88bfa866b1d844418207030208445b58c570ce648c41cb8334919b1d54333881490e7101441147678cce247219acc0d05f60cd21e0d13b10e50cd6694867307ca0f0419a88cd189e1584a1843359a5202ac14e9259195231640918143066a314c46189850f710f061e080ab24b21d9a694c7c90f9631646298c95880a07921e0c6730782048c90b84050ecf31643b392e8919b19cc4668c59080a485c0f2812318a632543e583c0992b1d4c64a43c187ca0f02466c66711ce1d543b343c1919a238c21183c3078232761518333118622aa466c8a91182233259ac83d10450a4e1e2829306612c9e2778508919b0a8c1e283328ecf0f944c289871316230c45688e508460f0c1e082a3015608b465483fd024630ac3e483328ec32c9c4418b270ec206043b3820704222dac62b840124364a2c3398c4f18a6485c9188661024606e47b98c590f9a0e2c466831318760ea45fd48618666201c4308978916f248c2c4424384864a223b3c761116e1d9c62c48b7964e1d8420188b70422315a3b3c76103022c9c5058a0710160f9c103821116d6315c200921b251619cc7728c4f18a648c490b86670f8e0c841cb88e702461f744c588cd11ca0f04211810917f601fc758475f8ece1d7c36d474988261d22593c7611196310248bc41708551d860fb88cb164e07f459c896f1ca24a2c69c921b08022a3454486731dca485c09181411a161d8469f89171a76186c0b881c300fe327248bcd3503961a242b487cd101219842fa85891a6e247a3b0c6731ee6100433992170246486c69a928b1a7219842f7861b0ec234ec48f85691f1216223b0ca8d1512245c7bb8d290ce2100c347883f0836208c41b88390ec22cd2821c6211a72186c69d85690d12072c69bc8a709de34da81fc229069940ee44e8988a06f48cc4084b2783fa2c9a7fdc3130f9a23327c6c6711ee53e0e1a38502964f232c5938f8d1f0625ba7c6c3fb0806342c3e48d3e9f07232c5938f8303ee2ce47288f89a516485c69c81410f96342a7c1c66d0ce234e43e38d3e964f232c0fb8b39164e342c1d78c9c9dcb19cc7724f778bde186c3108d3b1a721a240b087e524713dce3478f6d907e1aba593c8cb03ee2ce45938d39251639460f88bca964f232c4b788cb164e0c4c7288d3f1e13100c45b4ee58aea485c02080b9026e0082728ce510716198c4664e5583721aba728c123025a2f2c20092170ce625be0ff8d3c919b0fb44b74889881e1a240b087e503da0d9c46688889bf7186c35948b78ce222da6adc70108cd346e3958246992b20fc4114b27919607f40fb8b27167132360718fae966b1c9c0aa4929907e1aca442c885125122de42488b6964f34a41d48c9c96271a2c06d81ec92e7186c28684170d1e20dc39392ae92df0ccc4618985102125b642285d187ea0c2c21842b1882e0fd4420843124b219fc158882285ff0fd417f85d0929f15ac2f3493f8d1a186c35748fd80da0082479c7c70f92346a416c3f51059234e0718fb291970fd4185940c916f1dac41148b59312241c34d488b8cc6239a441c1fd041a2c0a43ec72d26bd21ce97287de90d71a2c0b0846f111607b242dc98111cd20b620b884708611ee633187c710210fc63e383f08e9b052490b46ed882e10ba370c9230b09174620a84308b6f19cc6af45a58d1a16920edc12d03b514b629681da8b4b184c3574537916e2462296c901110511663968476868f237c4c443438906195219ec1d520310b9e209839f243d0ace11f82e884c719cc92e422d8ce64cb2110c0732549) (q (ReplayFast.packedGroup 6 0x84295844109fe1dd414d90b71b5e368c6d28d9d21620bac1638dab04da1cfc6b9848f14c11dd632386530a560f740e683d71b5a39343ba82eb1c1a0b1c53180b7139d1dd6129887889ff0f441ee82bd09f207440e7821700421b141198251039a0f5c4fc8e2d139113e606783d107ba0af40e783d703a213fc27c8a4f149628f41758219004210fc5298dd514e21dd46d587a31b6929c60e690b894a7293c0e689c9016636b251eca4f03a228f45298e4d059203746e74a53947a074407381cf03a2278410c8021087e294a528c2c901ce3652527ca4f214a36b227cc4ff019e0f441ee82bd0ca6073c1eb864703a214ac21f802104320bac45289e1147a293c27c8dac949f0a5c14d8e0093c3278416482c51c1d2786329864d0c8e19446e082c71ba122960e880e689ff033c1e883dd057a194c0e783d70c8e074470d8d9f1c3a37c427f829d0a5610fc010821905d6381c51e82cb01ce370a067c3d107ba0af432981cf0c8e07440678e1b1b3e14a46f8829d09fe14ac21f802104321b3c4fa8e07144a42ec1128e1311221c7403080e504720b0c0738a5101b6370a27fcdf1053a073c0e88a4b09fe140470a8e11087e008410c86c7114a119a294cd9f1c360f441ee82bd0ca6073c0e6864703a2085c95b80210a5638442808a4f0162278227ccd9d1b2a366c1628299147909460e781d10a51033e06783d107ba0af41288653039e191c0e884f905320a6c6cd8217256e008429584411b4a29c46ea8da7157e14c484e4a71853607440e782991b364adc32386530a5636741ee83d724aa0ba46ca8a71058a1d545314a719b3a0f741e883d70c8e0ba46ca82c50f22208c5384529845e085c362802089f30f441ee82bd04a2033c27c86470ca614ac92a85289c5b48840f98a489497073c0e88a4b149e00826eacdd509fe13ec6d14dd59b4e1404711452987ba073c1eb81d105d228f4529802114a227d42948a4a94a7294c52789f90a53036c6e285011b2913e61e883dd057a094432981cf039a191c0e8843f256e008452889c509f222942948a4b0a9602cc6d348a5899e134413d8a2489f30f441ee82bd03a2073c21f80210d8e194c32384670a5207440e7843f004227d452883d724aa424c51e879101b63752067c3d107ba0af41288653039e191c0e88dad1c1a033c01082170d8e1b3c7008297144a229471490bb1c6e4324233852909f2227c4498f951c59432610b8dad07a20f7415e86530c8e43245258529099e134413d50c9839a02cc4e250bba54612fc25e827a914b0f441ee82bd042e38046d68297039a27143298647088e14ac0598a4a89f3074438e806109f1033e1e883dd057a09447068dad0ee6074421f84411c5238dc018871d00c2033c70082970de24bbc4528890819f1b1411780cf1c9209b443c48a581ca13e69e790ba819f38342208e3700c21c7421f8e29006235c41ee81c7039a0f5c24686e3114a4ac447d930f25ea2d1c8bb84750cc213e42b4868710fe244c29f80cf058a0ba44e780b7147d2296030871d03a2229485e90bb84724f246e7487981fe362a128c653039e191c0e88219004210fc362852b10f236b485d8e01045e094412a8e1f1c921fec72b88271ca542ee0e68297217538b63c68e4890f3191c329843f0a56110485b82990dd6293c7168da31b4a00dc8648dab0e1e123443c50c98c8e194c21f852b0532293c7168da309f61e346d34e2d887e140427f8e23087e1e4471650b78d8a110421f81cd216e0a6c85dca4f217302cc4e450b7839e07346d18da51b361ba4117825104a609546d08d731b5600ac25380550e1e1cd44ab895d24ce4dc4987807d0aee06040cd814d1b2d1dd66d68daf0eea42c66d78dad0dbe0f441ee82bd1b3e073c1eb81d11b3a0bac1638a3d0532366c10b92b70042368c2208da5215b01842468472947b073c0e88a3f147a00823bac70b0dbe073c0e88219004210fc2208da31b4a123439a895525e21dd2852c2991b35428601e8d73213f074407980df1b291dd62208da5091a1dd484ed2551b291f5e33b83ff0fad220e1088882a13308fc1d4827e8ebb1d743b286daa12b1bf437d85a88e971d2c32a5093843608641745091a4b201045e5508f8ad618542d54b8386962e0a846c43f0886148a3eac7630eb61b6a3e8c7d10faa1b6a498c6cb0d7e1f7a42fc85f1261410e380892f286602fc0f445e98c9e192c2f44b698c2e41ba441c20903fe2da21e0d18b1d9a123c8d643358782220c19a4bdb8e8e120a4b7c40510411cbe7c88654866b0cd439783c103ee2ce21e0c72f066a0f040fe896e90e719fc4394bcb8cfe2f2a3b0c3e505ea1d8259ac67f080a2cd25c1c70304650bc633f8bda85db0bc41ea82ec923b050c43b453787fa14da430c65b116a24723b0c28505450f0639783350ec221845c183c09e0315a44534cc7847e0e121e0cc3b0ce607343478cc7080a49645e5883f17b207944118821027e1bec1e04cc7987619cc663908a9a73210c69ac77f1e01331e3478cc71a17210c3574cc79a1634fc3e48809198e0fa43108d390cc6158469a904312fe2332845c673286141de01086d509050e0e3f78382a0df050c2d540d7847e035c175506d82e2070a11dc385047617aa780c41d107130ee339922e97b705045e54bd98ce21a3c9a24bcb880a485a5c1c1fd0669) (ReplayFast.packedGroup 6 0x36b42a28d731c3636540e8806f060203726b9cd73198236b42a283dd07a20bcc15c8d958ca6073432381d10192030c02285229ae733046d685450ca6073c32381d1008635cc6608dad1b2a373c15680fb1c350ab602181cd03a20ab26caccc11b5a010c0e681d11b2a365e70d82ad855a030a6cac063021a362a6b9d2b70a464c9a660ccc10202362a660c0ef1b9e074403180de996f189430d935e996b094495148a580de22925c1c4ad0669039e03680e696f337342498dc6811b01d40464a2b87ae193441c49c98a0232d2429c36d10a6367c07e80eb1afe018c6e148538212040c07b8d7300c636521b6ccc106da2724067887910a6022c0e68ae3019e33041e883d70f3a10c24e4c9c9145622940818dae94570cd466080cf07ba0db43c3887910a627241eb82ef05d6293c13081031b4636ac2468da4945328ac514848d094638ca515ce211c4e125c7124a29996e38d243cc6fd007e134443c485393920f741e88853042e0adc5128a2b052e495410c8d9d07ae424c6ca82c5145128ae0e689c1042e02c46cd485386da2724515803d10a6040c6cd485386da28ac1e883dd007a0adc5bc803b1392214c14b8d9690a70f441ee836d145600f415b803b10a633044e481cd1706368c6d48087066a12346d282d3149e36be07b8d949b53368c3238651012a136c2d58da9033215f458c4b79839a2fcc0f88b7897070a5c5c14a2b839e0744515802098f727640f88a04945727cc0e681f11385214e51588531b5627241ee83d1042e003415b8dff052e31ea515ccc1019e1e1c5154cb78916390a515c8531b560db44e48a2b24aa214c72589c907ba0f5c1778dcd0592214c7258dab06da27241ee83d1114a02341248dcd1c6a094429c803d056e37fc14b8cb69457392c1ee83d71c160bac16381cf039a07445bd8a2b004200ec0ea8de29b43124c24f8e209b3307d45544cc1a4aa33044e48d9901f636526ccccc1020e27226c9c4891c4d2afe1ee83d7157d33066d38103139131ee0e781d1144a289c0104b8383aa2de2590c48d06691c4e2668712957f0bac4524a71999e2e440fa8c0a94c7254411c4a61808e2e0a4f0c9e11b21292e24382d314a612bc253849b1495294e6c1848d1b01294652884a7095a388a528cd85093e3602527c3dd07ae0744073929f06ad15e602780511b9615e46dc4a4b9c4a164c71047138b3a118a1b6c713019e0db4521c79d1b250db64e4836d1ae527e66c687851b251c4e4e480cf13f21e743894a3d80aa11d24fcc0fd1b690d2e1a5815293c3209c6c9498f933a02c44c749c99b3e49544e449cf8dc61b94708804b1be127260758dc292cf289405889c092cb1bf426688798a32119a1bec49f06f9214e06787598c9a0f5c3cb8783107109460e781d12805033e06782511b3e1d64708803f10a51d661288d9f1c36033c3ac829d1be200f442947598c8e194c223852b04a2367c70d8501019e0f441ee82bd0eb2214e07e8d7e8eb307345ca803b03aa3772128c2511b5a03b438fd2551b9d164e26082d289ff49546db436d820e3612128c3d107ba0af406782510b26040c011865307a2191c1ed8d73007e00f401d852b1b46293c6cd8d9706da36ac38f84ff0f1a37543ac84df26d2021413a8b211b420d341cc8cbe8eb3365c6d186470ca236a42d5857d19ad13fe6cb8d9b1b460f4432383db0ca236c41aa85b109fd0db6374893b1132224c958895712ce0db46d38da909b60b4c6d2848d1f091c4e07f810d1b4d164e07f909e8b07140425392f48a5307442c944ff8b060cbc66044f9912622ea128c3dd07ae094492a82ee84ab073c0c0819b030a37cc6f4837102e9094612884ff03a203b412a80e71ae9095607f825189fe0f441ee82bd019e095427c8a4f0c8e19343298651242a008c6cd8d730dd64bbc44880e50a5209446ce8053113509463a18d9b0dd6008c977889512c61d64449895711225064109800d001e21e46d5872504be4a443898da31baa10dc12888530f6a1cec36d42518e2a369405682508e2736846cd8213001a003c1e883db00921bdc6cb834d0db60ca43da8a4310a61c4c3f48db290f31c2c39a8487094e126c2578da31b4a36a40248f7f08fe0d846cb8d990b6a0d643bac051030a5022294c3d107ba0af40e88a5118ed13fe1e883dd057a033c12a84f9149e13fc0e688a51b2a0b245c681f1180d13fe3238653019e00fc29583d107ba0af412a84f9149e074427f8225112a258ca2c80ed01ba371227fc03f03a237d42808cb5059203746de44f9949e380c27c8daf0ca607343238b7909fe379c024852b1c56140463d44ff83aa36ba27cc6eb1b5e089444c92b109f200fc6c686530c9a191c32881d101e6039c6e844f99b5e008c32981cd0c8e14ac7158501172a115407f8d8d007602146f381291641095606783d107ba0af432981cf039a191c0e892b7008e14ac12a8e2b1b5e379c280829b03aa2e5212ac6470ca607440e792b70a56033c01e83d107ba0af412a90a103a20a6c27c8501196a13fc07389e089ff19341eb929704910956023803d03a2073c95b80230456428412a84f981fe360212ac29b039a14043749459196a2e5465f8965058e4ac497a8455025a376c6bb8255094e378a128c0f31b29033e1e883dd057a194c0e783d70c8e074406784f9042e087c95b82510a52)))) (q (q (ReplayFast.packedGroup 6 0x49542bc404f8882298c021804100ea14a4328804f0ca738542c9c0f31b91013e05781cd0a3a164c06482910ca6013c07983391c2d194e6de86b71b9519466ee80f31b6d169ea2e82da8af3013c2bc8dc885b7194c32686470ca249546e8425584aa04ac11342d785ae001c08680f525390b5e2d388530dfe02bc0e681d1021a030c16b925b05b51bfe99388528b4f071c220885300f202bc0e681d1004600ac014802714c608bc37e852110aa11ac06584bb056a37f42d38dd8845f37d46ef86ff045e0ad4119834104fd071e4298109038e384a16dc4f50a3a148470a92e71c210b5e0578291056a24ec6f841c780aa02bc0e681d1038e008c01580c50a4238420e3c0af039a07440e380c50692030c27a85211c2a0a4415a8e1125ce37c447882d71275071e3878d6f0156071c0e680450086273c7088df105b60324148893b1122226497892b122ee11d497a84ef0d0e152c46b42db808a384438780af0a3a385416d8240822b07340e88115018924ae49d92f322ed23a628e85211c45218e3c380ae8f3738642538e108e3f0b2c6e147138f0e3852117c043045d169e2d387ff1c091bbe0618007264506760ce8e3a8d7305cc0e0422f8dfe0ad411745278a4e07cc10089ec8a4f36644ec44d9839a0d2a219ca05137e082c50f434b8696281410389be869707c40fe89d88693147499342df93d207c450d42ad892e0cd20cecd931c69064e0e686b482cb124c19a41158eda030a067c48b066902be05782df1c7a064c6c584c51c6e1374724870f09b6391424381cf019e23a4978892b0ff237b4729880500ca387c1ba81af02e9033e05782df1c7a064c6c584dd1c92136c72280cf1c52059470086f1006e121c0e781cd261e0d242bb8de5007605340da81148327067471b8055019e38a40b28e01006e02bc24381cd03263914156807d124e0b7c71e86a91cad0ab60b28e01015e0b7c71e81931c8a1364724819d1c6e1c3c0678e290de2099e24393b28327067471b8055019e38a40b28e01006e02bc24382671bda064c03e80af00f2067406785ef09ce38dc71481651c021bc401b848707a2191c432886324ce4bc49ed930f0d7224ac72785771ca61c5437a87b71c9a1f64413882284cf03c46e7806b24a906760678e2902ca380401b80af090e0b7c71e84c11c8a06743cd82671bca059470082df1c7a02bc2618e49019e38a43788037090e194c0e7864d0ca221949338893261e4bd4113893b0aee0c8404980b51b59099e16f8e3d015e130c72484c11c8a033c714848706720676026804f0e3d05960b2803d1b16001c021871282cb0b7c71e80af02ca39240e681d10f4e157c062885282cb0b7c71e80af02ca362c26d8e4504ce02bc16f8e3d02ca362c26d8e45086604520b2c0cf1c521b8c10b80af090e0b7c71e81cf039a074401581651c6e110426080211c8a013403983391bda37940c9807d10ca499c98793db0aee0d2c72741658e1e033c71486e301fa01540678e29005602bc24381cd03a236b40b28dcf018a495427a806d25ea038c70688e905860ab20b2cdad039a07440798d96819f0b7c71e80cf1b2a36b2067c2df1c7a02bc2688d8b099a39140b28de5033a033c7008705009607440e792b7004a12e471b8055099e3924387848700fa218c07292f1147a24ac3ff85b51bda393c03580711b9e383485e94391c360d646b281c502f105960678e0100960b7c71e80af099a39142678e49039e07343ff8e4f0b4e0d2a067c2df1c7a02bc2688d8b004a033c6f2804905be38f405784d11b1600942678e49099a39140b282678ffe393a0b2c0cf1bca0b7c71e80af099e39242668e45039e07342d38153068a04564028e1e819f0b7c71e80af09a2362c2678e490dca12e471b80550e1e133472284871ae2071ca3988630ffe20143fc92f11c9e387c7298a3d125616d4293881b1c1902be16f8e3d019e001c0b28e29066a366c6e7806f00c601ac71b8d8b1bda126c24c8e491c8a269437b93a5277636b4a198de51c9e099c0128577022a061470086ef065e02ba133d3a5134a0f741e882671b3a36fa133c3dd07a20f6c133826b057a0d442f64d9b82ca38a416f8e3d1b2a03ac6d642ad81ca08e20b2c33505be38f40b28d8b094e123c7248e370f4e033c0378dcf01e6386a0b2c0cf000e0b7c71e83dd07a2018c033806900ca373c71b848d091639247228d9b04da05941568d9d8f4e0af2156c2ad01ee386a6cdcded03d638341ee83d1039a0f5c1ed81d101d636b49aa80c31c3e0dfc15c835b04e62fda067c0cf1b5a49540758dce8e2736b492a80e91b9d09463808712819f033c72482df1c7a365471482510072362c1cec4a7066909460678e4905be38f46cd8e3705a6393438584411b2a38a437181cf039a074412880c314c600841ab82911c1a085c6e78e0100b20b2c01b839c9b37033c7248d9b066936560228d949b370b7c71e849b091a362c71480391b2b146c99340cf85be38f43d382df1c7a033c6c592ab1c6e0db44d28e291983123c19a40cf998235cc3d380ce9ae700e40484cc187ba0f440e681d104da09cc1b682b90072030a16fc2df01f2373a531c1cf03a2086403a802085bf330416f439d94c64bba16fd25500da38346b98e1b073a0b7c071439d9c6e1c74030925500c6362c24a8e4d0a5e0e740714cc19982) (ReplayFast.packedGroup 6 0xe4c59b48638cce1d54431440b8812102c61248fd872630fa1eec3d9079e0f7447e431986321f024a0c5791aa121ae3f6886a9257027c003803f250213a2490c2fb18fd235e90b88d7265923f69238b2d07bd23c62058407187d23a617c88df85f632ea46bc041018d233620e9286915f1b0c35f87f08eb31d641aa48a580e2253244bc04508d5027e275809f09c1148e22b852290f7115c31185ae90d71fa436d4863816a214e2a58b268e9b1d543a647bb8c4641ba3cdc40101820af22bcc3fd0af11dbe32785228eb30f6415f474d816a0a8a38fc8df115d1c4e0a083fd03d11c361fe92168cf7103c43543db8cf60f6a37fc44320ed0a4e1f482928d6f124c64c447d801211f216dc70105b50e0e20d83828ca715ac5b4465180be3e3a2f6c059279d169e1fc8c4e8b270fbc46645798cf21d3229ac5db1b750e1e02483868a63110449045298a721c54164935a897745bc3f987fb0ff245b219dc3f703c9046619d8118824b1c04092448187f225ca23fc67f12dd057e136815e88e7135c85a407580ea11fa21ac04b0bd90f6e28c850f261a208a1ebc2e310aa0ada1c4d32d2122031a1a4c23f25110ce6347934a865f19bc2b086aa85b7118c33e904285af100477242c1908a4b5215ac3fd03c90ace425927284fb1064159424185d60bbc05088fc845f0f9c3dc42158ede10d20cec41d0efe20d20c8c0670581046608c87ba824b012443d411789ae120208ac065022e06a40bd4083800e4a8a011c95b0471000e0018115004636146bf808301f635d2011c083015e0f741eb80230f0e0bba011c0af0f32064410c8125000604540418d750046361c6bf8853015e36244318d8d05921c2c0ce8d830882298c29480411b02215c6bb419d839e074423684970a72299c67b8021008a139a0c8c003022a020c6ba80231b0e02bc6be80590322360c0ce8d89092e09f43c38d8c833b1e6405741919afa214c6bf85290f0e36046c681910f3236220c8c6e3094611ca092c853015e001c1a4408390a602bc04180070692000c08a808300de360c0118d8700d635e40368d7d1afe36142488b49128227846c64083a646214a016c3b104ed008e011802d00d2132415a8cb4809b023c04881bb04f1008e0168441000602bc0e68853009a121c26084c7097636146c48d810dc6020c53180230082010c6bb8d7b024a363c37d819112ae517439a8d8d0e1a1d1498987b71b210646933889325ce13fc27a82910191020e25d8d81098e36246bf84871afa1c445a982411aea255403780e501061ca445292810586176411c805d1af1020e0378abe809b00b4001804d1b1204cc00180af005a01346c487991b0a42cc6bc8d7f08820f741eb83db1aea1e0c6c682ef0a660b24954892100ea36441c482d71af901360018853015e215419a8a4314a100b600180af0a6a020c016885310aa294c19a402d810614d4057819d005a0db442a83351b4238c42468e22805b0674041853500c60b6c0168e3101f6371a016c53501060674031802d02ca3722016c5350106067416d806700ca013415a80af039a0744016885301f6215406180c5045e388c14884f5013a1b8c0c8402d887202bc24684931c4638246f586fd25fa215410a90bd0b3e369c44f802d1bc10b6e1eb806707ba018c1748e131c2a370c249853119ee0344628419d856a0b6c05740838672000c0578d89056a0b6c19c8e350006362470c8535015e38ec0ce8063010603ec5bc419d86da21540ce83348107019c0318e0b0106373215ac00700720db2117c1cd03a20ad40614191806e08ba092c191065e049229ac4870672000c0578535022a214c6bf8d831b1235f403085791b2a1e1c6c08b2f1b1915e629a8003022a35f46c18d7f090e02bc6c28b4913f104564298115015d14d6057853500ce0db408ac039022914d62438339000602bc0e688531b06362438785351b2a147408a8d810192010c12082911af6255c44984fe8a6b36246c1870f0432121c05781cf039a07442728d85087e1bf40228521004211ac065804d00da167c14882b51aea35dc6bd8531006624aa27fc0370de24bba19cc759015d0b6e1a4885285af0d946734255802e4c62117d2f524b64bba001c0af0eb2000a0e3c64d07ae4d0a027c6f1112d000e03c80af10a6000c24388550f36013c24d84a714a2388427f80071496293c29a404f8006214c057848710aa1e6c0278007038d000e00181091c31071e07992551b99013e08683491c75000e4298079015e07340e881c708820b5c0278023005600a40138a6311d208bc0658529056a000a027c2d710a6013c19c82db10a6071c16b804f0672110412a8a63008a15e212ac853038e0b5c0278339015e073c0e88579256e14a404e8e3f1c2a382437282548af34954708853581e63712294c6fd0a690ce605788e9000e4c9a027c2d7038e214c057804f000e01bc1a48652809f0b5c02782db85b6218c92a859285b71c4c057404f809e1b8c16b81c710a601e41ee83d705d60b6c7038e151c3a014c27f80410086377413d83391c2e1304527871f190513fe1a480ae85b749540798dc105b609560298472809f0b5c0e3844110a601d4531804104aa03cc02784fe84ab01d492a80f11b85013e027844114c6010c39880750dc603cc16d85a70e16255c4ae922911264dc42be825500fa)) (q (ReplayFast.packedGroup 6 0x23a85ad15f09164552859d1570916452a858d191091646d2857d1a709164722852d0e70916437a851ce9d09163a7a850c09d23d20cac8b4424980ce092284fc6490d5d4276857848b2145424e1fc881ea0ef2134410506f8cda184c9114abf90ba2afa1dfc6030f8e199c40485690d0234a44a3894910d226042c28811101a0efc27b88a6a0bb0c1c1fa8748a0870fe44258a069f630e342114f858e464d7a45bc88b0f9a22da732cfb1094e126c88345c78d12171a3ddc6790f7511f60e6847c9bfb103c6fe416b875205aa395c0290139090639582409c2b3ae424f8ed49c27384c7ce8fe3058e3ea2709ce151c26433a125c3ef102104e609c824a81f71c0423540f3820203cc07680fb1cc9041e08681071cb12c9e0228466912f2c9c7c28e7901fe3be2290c521112d3ec6886848f2231012e02584649f1f3864726ceb91c9a3b5271ecea51d3a123474f45b19c7a16c27c2c0ed01e6399a7bfc0190016031a0a6c11b0299393e10b8e4e9e9b19fc4124ee587e64c6a72bc4a72311394e09d92169c3338648c9848f236d393e10d82b89c9b12347614e198936129c8be45719c322fe2125c5710495392e33f925901420e223acc6f72865012e02587589c9317e43018c6a9c8b08240ff8b5e9c7f083c0ff8afa9bbf377c9758105021e397a13bc21704ed38f617183529c7702cc5b04e37982a31cc3aa8c5c9c6b1b1c36a877084970c5c1254e3187a64c9213bc21904ed38b68d591cf09363b2a715c80910fd38a637e8462912f1bf444b4db987a60f2c1aa47e988361fa46dc4e2386da19525abc60d16ad382e05a80b116d92d5e2fc860316ad1de618a8778868306fc1a081c28eb30fec02280490eb132067058c809c3f17e43018d4e9c3b1b2c2344e1b8df225da70cc2fb17e531e617b8cf098ef31dc63c4e178d0a229a640cc0b05ee306a63ccc8105ee31e270ac2c9058a43c2709c2cb225d384636586bf0fb10d3e10b821d069d383e3018c6e9c1b2fe417c8bf4869f1b64363834e9c170bec17c8c069c133c9c14e90789c0f08440ff8bf89c0b257c6054e038d264cd24b7c3510f6e1c0e381896e98ef0bec17c8c769c031a042e14dff8026001c0a94dfd8d1205840f64df58dae1b143ef4df380e2179a6f6c67725b620826f5c1fd186937a66508de783fa30126f2c7dd1b7a4512295c0ab0a55378e964831e9bb30fdc8804dbd9bb236f46934dd98f923762329c6790ca51bb61fb86ec8b33287c0fe8aa88637006418d85989bc30c4c142809886f302f409f81e0823b0de408e4ddfa5d639940818ea09b0700246c14ddd8012001c06f4ddba47e4bea08ec11d063d1efe5f882071ab10c7e3df831e83b70fac33281da9b9f07240e58b749b4f19f409f8dce82d705ac6d34bd597aa081c0fe8b7497ab2f540f88c4a9b67049c6d94dd98f8e348a6eac2cb21a937461f183329b9f02fc0f1481387ce204a6e6c0451f61372e7518ea5092e3a7a4adc95b16a537262b484490b09371e1d88d3690a30a141f488508f371db43cd4dc589b6510a40ac3ed1029370e1d88096864f002400c8150854322a4428832705410856201821481bb006c00a80dc900f1f942fa88069b83006400980e086cf0e3c1b34dbf8ada1fc26dec7cb1ad536ee3f7938c9b5736ec6d58d149b770e5c1c88d2a9b730c741c04db786260cc26dac4c5011d36ce0958be89b63085c10c82789b5f13bc2a5853e9b5b1dfc1754a638836298a6d5c3931a1136a6192829e869309f41ec83489b4f0c6c1a443c5874a025a191c3c506460a7a6d2c2b900861be41184da38df2075a6d0c6bf0fb5367e26285e69b3b006c00680c49b37105418282b29b330ffc6cbc83d140d36561d685a685470f941514d7d9faa3d340748eca85df0bbc175806d2645256e0088007018d203e4ad880e9abb0ff40a08d7d0a6d2d3e5a7860f0c1235725a7cb590c0a2d3a597c3052819256e4ad8b2e868f1d542aa84490a0e0d1c3b34d93860a10aa407c95b1a5511e623c84e8852b0a544074d918df21bd41a94d8f8da21b243f84d8d88ae4a126c5cd4b139e351a4bcc8cf12f11cae10d821905d50ba617782e90e564fca6c2c6752569360e00380e096d30fcca064243848611fa080cb69020203a407a8f249aff18246b44a53a5aa20d436886c914a529462b88654828f0ff40a38a509afb1c0c82e834c9af726043dc4d7992fe1ee2381c34d0e060d426bbc8db10d2141431d85849aeb0fbc151933b102923a64748d659aca33ca4f4ccbb13d135c6348877325a922360918bca879322341e44d6f850a32ea6b2c2f905ee333a67bc41719cf211462a4cbb87de164c99d874c8b8f1f942b485f502c2171a65ac30d122d326637d86f50f55320e1f98845085d314632085aa84870d145e5416f82de090a627c797012d2de62468ec0820339c477781011f4d2da67388e5f01de3a821a7c7d9069d2d4e01c808e969311a432a4b2f872a2d0a596c06727e52c9e7938ea301d23ea2122c24706c2091403885ea957f0f9c4084a638fde20ea3c0c781258d294e34887f094a308ac1a642bf87aa0afa527c06300d606fa525c0630121290e2a7846f0a7928f60e281c100ca02424fcc6170ad64d3a4f4c2af1a8d27860e783172469273e3b3834710c525ce038824892df1f641a8413b8276051c010495b8736) (q (ReplayFast.packedGroup 6 0x110421f85ed084242f413986d78dae122c24b91a28daf110421f9187094647122f6c441087e42d229cc20703fa26fa294c43f088a04ba28ec5fb0445112e220843f15a6314456d4269887e09a42458497229d09a6220843f22b6128c8a44253888210fc129917f095245ea129c4970922462a111ce4d088210fc8a58269044644bc1398261223a094c86d90b1231244bc3c58797217246542978743127510ce13a809684a709a4244822304a6474421f912f08821e5c858425384d2088c726914b087e44bc130848921d21c74030826d130609cc88e8017003a09641298891131a3f52111c43322963934111826d218609a42948061089610cc111851d087e46748fb82591122039444d878d23f114a62198e4d2296088c13090f4889710cc8a58e4d044609cc89a44338f46088a12cc29909fd094e14c8e6e84471474134914b1c9a10fc4b1822323263f7c8f586e904b21e443d491ed22561c543a18539059214a449d877712d243b4225889304a63c0c85f4259a3e6088e4b1851d04d2452c726843f091a3f048ca88a1147e436c12c910b12d610fc134848d229639344b18fc10a3a465436f85ed2136228451f90db04ba45342208a29090e1b1400b800f0dae225411192e306420cac80c9199233a37d43ed8443011e09740a18d37086528fe8a5843f147e03dc8854a3f887e1e541848303232e0b2c51f48a184d2123421f8e4d2296258c7e0851d232a17b484d8487001e0a6488581910f2a0c0c86d91970a72299a2f6c70f04ca094c88590db0bda22844b5c96b0a52465c3c8919c92c7007400b80de8eef47ac3a1893b0eee43b44b4825312c24504a05493b8e2a43ea45dca9308922a7228ec7990f3a47cc134848d087e4672134c441087e45f4726914b04d2438c13091b7093e46ac12990a70de200dc12c9117001e007445d8f9512763c0c7a282910a3922ee22091bf0882393421f917d229609a48718259222e094c8538261236e121c24f91ab112a258c3788e330f221e7422191bb23720a648aa4269888210fc8be914b1c9a121c00b800f04d2429c45d915904ea46dc24f91ab011e11041379117087e45f40d7904d00ba46fc3c8879d2376334c8dc48bb888210fc8be82692296393445d911704e646dc24f91ab0f5246fa45dc38b0882429c11a843f22fa0bcc13c84210de200dc08791ab0f1a1e648dd91b9058e0a6427c8f028a3b031c28e91b884d3110421f917d2296393413691b7093e46ac1328269090e005c007808f0882445c362800f01ee3f3445d82330882456488b84211c6646fc2218017003a159407082af1dca27641048aa8917711048ac9117236e108421f917d0dc638cc14891bf0f221e7422191bb23720b1c17e88bb12c24556a0584f50ac9452e0078017090e0244726511da23a12248854983888210fc4c1809ca28342fc14c91ea852f0a5c7ad512fa25e462424691cea25f124c2449192a203121c36686c50e8142e68e98489232d334e14c8cd311353ae6885848f222d393621f84411c9a3ae470c87a32171386670c8499095e12948bf4e4d9d7244043d1912f1c9944ce3488654a25f110421f912f213f122c24b8eba952f11bc54b4eb9a13e3ae2726c441087e3932897ceb5224f128c7625101888210fc85c4eb9888210fc8808eb91d8612247655101888210fc8808495094245f2880c441087e462424791aaa11b19bc84646a18ce6433a221c443088a1a843538654a1f701841639453113543c6220843f22f6128c8d685ef0f1642c284fd09f088210fc8784b79894e2de2878d0f11d6a124475b50f1893a122c760509f894a427a873c3f30861433e347923ea13f110421f84ab093245ea12ac25501c1299e1658a6684ef09dc5174c518ad631444a7507787ee2312732ce651f53042407b8e789ccb3ea40788ea29c7b399471e48178df6205c9764879865200cc113804f0dd645fc43c91c09f2714748e045278b56356c2d644338a4e10ca668c67119a1066e02a8027033601f27c5c4db036e02527b4c6e3094e4f7a7b1c7f30009160e01286df0b053d2e2538f8a9e3b186c9344bd591062f52373c5d9044115ee373857b09f61132789cae50aba3e4a737c71d0bda334e4a884fe99a30fe483b43eb8ac21e443c680c91ed2433c2b080c90f220fac737452d80c2008a1f5c56101921e343c387950f22158c16e83eb19a23dbc064852d0dbe3d2c78e8061277a008a296c06319a614b227cc4f905f93c0e14c92ee99a70b8c01f846708ca37dc878808f0e0219b413c81b5213e16b2668c5610192439c3c880f71e0514b67a5848d1e810fae2b182dd0ac2032487387870f2228c47b18f4b1e261c3c06485450dca1cd44ab889307d60a647b743eb99a22e4c669822325de13fc277866907d600cc29685049ec73d8c24b8f4a9ec73d2c24690fb1ec53c3e14c8f0e9463019c01e8a30a1f743ec01f8f40a1f7019c047862108ca3d02878c03f011e188423250e78f2a1e4479850df8e0241ba867c5610f221e5406481091e6142ee24d83349c0f0fdc0f040238e22008a6f4ce071bd142e685c90bb1d9142c685891b5230e12748df50c98afe323a85ed1352236122c88950bba30e12948df50b9a1723b6c247919ca173122c24c8ebe91730184163889b11720bf2858d0b1233a12248ec50b188da124485850b780c6) (ReplayFast.packedGroup 6 0xe6c64540c1801605da027c04f03ea08045c8404f96c2082c605401d828240fa007c00f04b221e2007c539001e21e406081c6801f0074546804f038e003c30d8878801f00745518879003a2a3402785ef038e0964310800f13b22a7455786650ad20fc43e38985124616144818894840b248c48440c18c4a03020e3c48b09f20964102400f801e071c220494b8d1e20ca102c01d040922f620d883891771a444a748b99f6637548a148a1873e169a44dc84125a9226647385f91169216e20b88348e9306ec0d785ea8da710546c946c587ee1d2200ec01d10f10d2e24682d8803b003c2864017892612b475a400f891613e412c848b09f2003c2b0866f211a1d4c3c4885a801f003c24584f901821a8c34e8795002e48fa007c48b09f20d2c427800f06164cba007c48b09f222841a5884f0da61b14007801d01961dc445c830d11321b143698771113522e624584f9109e030404b87b326aa377a450c48b09f20d2c24083f90f12503244dc00f003a032c51989c31f12289a44cca3314761d54513489591762a323ebcebf0fae3b22448c6e3006e0b6243cc48b09f1216e00190ce8faf1234770444588fe16845e54205888a08144df442b87ee10aa3d7c49b1d6d1dde480894a8917084424545998d36216c4a4448b891607fc4f9448b8b320c3424545998b32122a374c76910e516664228dc3281a0fdc968451d882e0f7a27cc599155214742cc8aa909f227b436bc3f72819166620f85988d9b1994350c7cb2475193633f840510e6281c3b583888bdb1dac72a45b990961f5a294c40503d114761868a3687cf0f9c81b44ff87da48cc44544f983e2287a26cc41306fd08162228a05040a2662245c1ff1409112e2b1925e888b11144d481ef13b111160fc81f3132508c613682308887193435744418ce2433a00bc017001e4c9c1b6443f887e03f40848f2a887f3a9c0818e6a85fb03ac0788e6a84d339f407e8efc84b3073435040c1908603043594253908e314a060c5630181088e34685e681830cd4027c2530182013c11187a70dd23c32111c223087e013c12984411452110c36b42538446094c305860f1369094e111860b0182088c50f860515a60cec0f889ec830f1a442f340c18896088c12980c10896061c22580c104b2088c72684870882005c00784450bce023c0d485290c0a2a7212cc68d030f2a5c55140c19c9a030424386c50d9a1d04130826d009e1e343cc87a3030e1e9c2258223088210fc84e90bd215e472c852829904b20b1c27c4187809e0304220843f0f46461a060c44b009e10fc2208a290182061c1348aa90886461a134c60b0445061e0608441087e003c24380171c9a088c047809122fe0ec44028268818339342438017001e023c2208223094603048548e4d090e005c007809104ca110411184a32232258c07b8fce8183110411184a305fa456c027844b1c9a121c007801d030e43940c8911909b2122c7a384ff01822a4c062844925162a72060c0c118f513fe220800f003a147452444d98882088c2518e4d090e0bf48ad818721ca003c0278191223210fc514801d09b213fc148851d85323e4c06344ff890e003c0c88017012200dc378801d09fe226495880970886147452c80c70c0213d422a451d8d9a005c2dc905d252113662208e4d090e3d1c245c441001e0644081911885fb088c2518e4d090e110400b800f036a408c2be80911c9a06d4225822307622a7429482538c162aa20c3c235006e1bc410f82231c9a121c00b800f0716061c44c92b10c0a115412982790121094e27a84410446128c7268487002e003c00e809104a647042808f470612031a129c7a1009d061e1c58235006e1bc422082230946013c726848709fe21e43d782270522408c8e18321030e44641298f47044a1e848e04253801e007428e4187843e110400b82f3030e09e46b98f46809f088c220804f04a6122c251849d2359013e1118e4d090e110400b800f087e007426c848b093a4404136827504e6260c85991150de200dc04782fd09fe013c0c387af044e0a4480f8f4323660c8428ec0c3028637d217ece4d0446112c26c848b093a44041368983088209cc88a843f04c2438444a88bd216243c43cb91b1235e0b1c14c82fc89b3121c36686c50e82110421f84d922f63934139810f220d1366220843f2162121c36686c50e8210fc11184910f2e46343c5918f1c9a1e94884844b04da09844c190d9053222e2225c5ed0446147424884d90896094c21f8441090e39343bb90b30f4a1084884444b8446147424b84d90bda110421f889b1452110c22582690f52224244dc7a30bd92246210910c8a3b10fc26c84410bda3884448844311364524225c2231c9a121c00b800f011e06bc0da851d0c161814225489b887e136422088910bda1ea42109106912310fc26c8441090e39342f6822304a61e948838777084245223bbc6cd0d8a1dda26cc4d904461274251848b0bda11043d287a923591366111848b0946127420f8e4d090e110400b800f09b20244448889b235a09d48ab489b801e121c00b8e4d011e088c251848b0bda11043d18269035e06d422190230a3a15f4305844a912317b4111848b09461274220889108421e8c88c4891884244523bbc2750e811ba67268275229517b68a582231c9a17b413a86d7887e1b5a2f6c2231c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10147848849140e0e2221fc68f10710d0e2348342842b0bf410a8481087e1e24286443f8436085c1fc82b70045085641f8214886710cc5008211143510ce0ff81fd1549109e20e8dac8593081c164436d8c8e110a197c21d042e0cba1a7c68f05b10d363478d388697198c3e385f5157d0cbe1a68145069d0b2616489ba85b3210c19742c9883e2752093c21921aa1b3c00a801f0db216940bd87f12092451c9408365024e446a163c68d0c261aaa14ec83f08fd0a66271827509c109560688fae83cf176c316414b8cfe14a2093c5c11509032e3b988b905920b1c7cf4023882e008a061c58f0a3d00b62af85228047003410d8015043a006c01183f914720f7c1b690430195008e36386d9004600b4a0f81e704aa0fcc1fb8427024e1f6c00682170036030c0a58753001a00540ec82990f66023c26884db0b5d0a6636786c704ea1d049f784df0b5d049e016941f04aa0fdc1f9814b03ce008c36386d903761f6c09381d9053216ba093c6c70db21f6c00682170036030e061812685330954a0f8427076200b401180151bee0ec436793ef0ea61eca12ac21b043a09520f3d41f043608740f3825594920f7a0f3c3f7138a28941d882031339052e006801f036a052a093c127053a0a6c84041279e220a64797402d804621142b9809707ee0fcc0168a2d0d8e1b6410b87db144a451414c90ca805b1b1c006801f0db2085c016931f0fb6049c4db899f03ce3ff414c900a83cf079c14c81951d2d079e0ca8eac824f085c8a290cb20720a6409341d9946600de3e48a288067127c16c402d8432085c01640238006491c1fb800d0036030c10c8015003e085c2968023087e3cac83e90d1020a03ac8908fad006e443c37881d9226e1c444b38db107624c7c047898f200e121c01941d9801a137452582750f46025a01bc00d002a13446fb808f0762025c3d18db08047491c1fb800d0036030c00a8e35006e0414075834b1bbe008c88481d912ce36c40f38a6683b3005421989448047003400d80c321fe38d427a802304aa0764219c7970865095610b809d0de200bc10c90cd001a005488f871112ce0b646d8848714cd008e36a86cf0d8e1b6400d911504aa08648668061042e0274378821b05860bac3c1911f091a008a1a5c4f50d9e086410d8015042e006c3cc87870a32157c17592a301c23e947d18f811f323eac38e848d112100de27a86cf0432005410b8f0b1e2a272c3cc85190abe3ca479092a30dca1c4401b834b1e45272e36a86cf0d8e086410d86d9003643fc4e582eb04a9272e3c28f308a5b000c92383f307ee2774006801b01860054081810f01ee296c71a84f514ca43fc6ef89cb0f0a1e0c04b8f4f01ba0b0c29684871496299e1d8808e8a5b086478b8711042e027437286cf112214b479d81311e85272e087821902063c5c10d82eb13963d4a532c6cf0432086c00a821700361e643c385190abe0bac95180e11dda3bec77a8eeb1de63bfc37290ac94b7043c0818f5114b608640818f1b04360bac7b589cb858e29ac10489ca94b71e447b749dd801a006c06182190436005452d89dd0206043c07b8f511dfa0fac17580e094b7005400d8e350ac2037c87f49dd8d8e1b643ed800d0036030c795913f020a26dc89080b5016215844ee4a599eb6040c8964a49801a005400d81cd01860db2456ca7b0f922b7a1e1c1971d05067e0cf81990342068c742419f833e3abc0cb8e86833f067c0ca90108547261c4c588ad11ca0a8c1e184229483100406342fd93aa0bf45004a3f8802393a17ec207137509a617e826891a3072c34588d0842b003400d80c3042a36724eac1fd03e22752468c4ef11a128ee2ae86b2947307342029246941f283c4fd80d314c926de52087c914b5267e4cf87c9136d049e520899d024e2712516ca2d0f9228e2507c0d101aa283a51bcc4f1b6128ce53f87cb15a928a63e38a7686cf0c4c1b347518eb628a441c86410c96208c1e7875094530f2c1ea88230c8a1d42083c86b257d04063f589b481ff1dfc41d40f3820203cc0838e7701fe3bda513d09f1d69031600880070189287e0b083910fca103c9154a05862a0e8c1a849f39012198c43f49ed8a0a18ec2c345418d0e153c237854093b3181422486610b19270e37a88c6825704ac41b48158fd61f9c36d42a1854220524dfc68f108e105c41b49b58d2220ca4d4c46d0ace179a48dc83f07fe2082412c68f0ce220dc09588388e8b19cc6294727810e0204010444f8926156c48d90c6801f0284020800e82571c9c411874502a900ce01987352452255c095844e80df01bc952436b8d1a0daa290c0450a4211ac380882493331d1c01ac0a50905003e00780349327003c729498d801e37b209dc00f02750f7600783dc90d7003c4354241801e090216bc00f05ad1d7e007875e8fab003c3ea475d801e1d723e8c00f0fa1260e007931292d7003c96d490d801e24320aac00f02a91b6e00786da8043003c010426b84d6386a4b4d2a30d92120a098c069026108c601e823092c7326c0ff8bf6916f167c8b1489580be1ada43cc5690a73198c45b44f9807e1192245c72504c22cb2220c08f007607a21f8c03b00ca06a4047439b8ad6184c2d4425983d216ac2d680450e02144c233404f809e29c45ce81f3182d071e7f98e8503063a2a0bbc177162a0e5c58841778732) (ReplayFast.packedGroup 6 0x17bc4218d35053a1b1c5348a7915ae1024435c2f90f920e5c33383e68d8f10dc21e843b0cc21b8456e8a6f15022b343e580d50b0a0b14488891e853b210c3399431039a1a3c14e887324b224c437d875b0f0e0cbc363894a8fe317bc27a861b0c2608344d786e1040e26e40958990864f2aec3708ab485b71b04241412b8ce60734421868d053a21cc37d875b0db2252c3be82fd05924b941978483064e052a065c4050ce607342b6843708720a7441f80cb05b621cc8c391910f0e252c39687b70fe204ac2ee45038a0608142c245cf8b9e11922b6c56324be21ac312856d2116226e106899091230c541d1838290d7081c2b648638cd6199456b45c585ae24b42e24815930e2404285456d8ada158c501856d102a2fec33989bc904b247c2c24815908e15b435986250406265a3eac66b086e10f43e385848fa3213c2e847bb887210ec2a5853c8ebf1d144f1475d817602fc03480208adf072c21e843b0d1217fc43f892d0add15b62b6844a8e9b229c6bc47478cde4a3239bc7ef0bd51b8621b843d0f8e198c980822e8adb17bc30c861f0c4a07dc2b6458d8cc616320f7c68903f221a40e58437087a0b5c4048ad7155a161c0f781230b6e27ba318c7c70cc61612065c41b0195163621b843d087620243e3858b8dc218fa2b7c43d0872056c2e2456d839610f421c843b136226bc344856d125a170c2e387e313460ce44df883f134e26e4404822f0cc640ea2b6c1cb086e10f421d886913e626e42b6866513222f2c09181fd0a4a269c3e18cd08adb10ec21e89f3137219c443484370b0a1f0c3e5891b134114962c586310b1904c63968130891f14948d1848f23891496253849b230d0b5e21d843d10fd035e20c80d68037115c311867502861eec00d85250ade15b416b80bb0db61cdc27542e5987207fc69540e785ca0284073471f8ce21c7c411881d07960ffc380933905751c7e28c8e288af7101472542b385ee0a14431871f056508de2bd82368e4f100499646ff8072018c99481d916a504ae37d8747006d000e001812a8437000c10d4277800609da007c003001d041e00181068db7000c39346d980062052065c00301950c8e00183228d8f000c6ed45998006263209dc003027510ce001886a884b000c3af42fd80061f5216bc0030eb90b2600187d083b3000c16b4155800625aa093c003121903760018154806f000c36d402180060082016c05d27b1007e4a98820803700b43278d8c802b158c359400d8cba182c341854d0b31000e17e82c9001a000c4ca400d85920bf40068843000610ca006c003001a006c00a891d2516031c4818432802b000c21981cd001a005400f86d9003619cc34789030e8a1bfc30d8b48804719cc35640038d8e00dc01180dd0db220941d587db074a0ec41488003084a45144cf81d9024e083c4564425806e008c212874c904b00dc01183f5146e393a17ec2fd006e2092419c66d0c552096465802285930b2451781fd13e11d360e68401248d1aae33685630c3e1aaa01bc037061a0b264f881ff03ee07c451a899b1ca2270210ac65d116a222a01bc037086503861fd8778806f085401b8aab03fa288201bc995006e30ec17e403781c20b243a680370ed718843cd474d81c20b24339876b0e9a1e6c31081fd14251e6e42187448ed71a34356861b0f351d363a681fd142d1d3611789851246198c164923b0246240c3a640e18d8e1b6410a87db001a005400d8a730f921dac3108625153250cc544834d120603845078a8f08923f1a3b5ca730f921dac1f682fd12061d3454781230286199c54c8811130a248c91d8a9f0d1a1ab43cdc7a90d5d1dae33982fc8ea345448b8849f22c91d36339800d0036485c5208ca8887f107421f471d872e0f9a123cd1b048e20ca37cc61926a11bc639180732501066e247819a80b700fc26a81bb00b51b5625c83568b9f001c9524511814a14442e746cf97960a742d08f8c8d9b0734348856b0a3e194a323c301248917b62028f4c8b83119ca1985af8a2e143c984457b8016001c0bd45739af62522296c76b1669100e3488402805b19d40164529825a1b32291c499213d145624f8b78884f12742bd440382e636ea163c66d058d0f7641e875086d7184c1b540ff883a03fa1cdc66d07350ef637a92ec87130f541ee432f8a2a2662118c6f904610b7626282dc8637073c18d404b9c52012a191c3fd13250b7e1de8322858b1a1c52142b387de1d3213bc691102a20da10ec4130565086e348812b87f2105c420812b113508662b785aa842f0a1c3cd40cb907e2092001c0cb05be0bcc00183f50802085a001c2f30006109c52e81fd13f5085e1c482c914b9032e06582de81bb100c29140cb843603dc08782170586086417980dd05fa032c51f4217843610cc1798f0905fa100490d8e4f0f3a0be417e84330ce6485c16180dd05e6280454780d1021e04244ca8217036a39da065c0cb0f0e3f72065c2f301963fbc16290fc84370fd417980039c9e1d4c001821b043a147210bca2f0d8e1b6410b82771b620cbc04587990f2e29cc3ed8a890aaa428216fc2f313ea008c0fe8a44842b0b7c10a8432871b0e341898dd08a471dac7274443880a365a213c2f30713086410d842685bf085400d844307120b7a221c84b20860fe433f85ed11ad0e2610481ff1375085600d8671042a)) (q (ReplayFast.packedGroup 6 0x171433246698aa22af2332c1ff141917163408e07015610dc21d8557090115be2a58aca85eb05040a185c30ade2b0417a8a748adf05040a180cb0b8a15bc56845c58286155c0ff83bf1429170e0658ae10b1b07fc511458b819619743338ac48a0f032c2838ad10cc22b122b7c2f514f915b648489230c61141e32c865b158113ce21f844309e607fc283833b09e6084450145078a0e28542838a23055e0bd44ff450783fe13ce0658ae10a0e28740e5856d15a213cc1578a7c8adb032c2aac33b0a4307f455342f58cc60bd2283c0cb0d0e2b2a279c809086e10f421d86630f9a162a21fc43f09e5140e4d38201132d13ce4cb80cb03fe26ca240c69b0eee141221fc20f087d11ae33b8002887f032c0fb8a1c824b101433f852102960124092846b0dfa17b215dc8750d3507be06586e1154d072650e80cb819613cc2bb84810ada072415d89e70ade07ba15dc5030576032c2798577090215b428689bf0ee61f8c283843f0aaa15be728862a8aab032c28687730576140c4df87e30a0e07244f1443f839210fc3af4503839210fc279856d0bde07bc2f9874513b507be0e4843f09021d144f341c9839207bc2408ac90d1628620e4c1ef0902032c0938add0a1a1dcc0e482bb09e610f421c843b13e6244c29d8ac883df140c2aa868909e619940e480cb0aee10dc21e8439024e26fc3f185c305ae24b4404886903de26e42c38ba5025a2a022aac5f509e5140e2b68a0909e60aec06585f30b8910fe42380ca8577032c2a282bb0cae2fea15dc0cb108e12042b682bb156e151435985ef0196049c4df8bfb15761f8c339880913b6072445a82d6857715140658bfb0ce619bc15d86710a8a1acc2f780cb087e140c3438547158e26fc40487e305ad140e3378555157910fe2408ac30a8e2b2215dc1c913be151c45c40cb81962a540658a030a062ab45ec8545107e13cc2408aa10ada2a2c2f9856f01b6297c20e843f05761dcc3f185068adf12040658aa114061a242818aad17b2151441f84f30ada2a2c2f9843d087210ec29e867b122a2a0c93087f10671140e06585030396280a281c0cb140613cc24080cb154215b454585f30d121632279c0cb09e6120428189d7153615bc48186c68adf13cc06585030f36275a281c0cb11ca13ce27985030cda120421e843908761a3c2868127137e211c3b987e30d621abc2a285ef0c4219a40e587870ade1a2c283853b13ce2b74489866b1c551e1e0e589b1132226e4344866b10120b5a2b7c8470cda1a3c35886af0bde1884334812709022b344048ac913c619ac2b74669890219a44f38203136119a62a285c5937e1f8c28687731422141e21e843908761a1c29d885f0b850b5e21e843905ad140e09389bf0fc613cc4f2886303922b5c404856d156a1204567843d087217ec50a868905ad13ce240856d09e6211c728862b0e8913ce42387450ce62fec04dc69d0ce6357c13181cd0a1a144404d44b38a0a08142c34481928a171430d86130bde10dc4b3891b0f0e120456089ad096623fc4348631158e254c2798cd113be357c3e181230a4912063c3891b128a171430d86130bde10dc21d8503135e12cc47f88db0cd2279413180ab0a0a141c333875309022b5a334c437087602cc33485048a07246c4a285c50bde10dc21e85030cc223bc4928587024616dc48087d512a5240631889ee91df1e1c48d89450b8a186c2f78437087623bc48084b30a0a02ac059826313211e1e48d8967128a171430d86130bde15b421b843b156226ac55a86610a062aec101863113b624943c382628a0719844a285c50bde10dc21e843b090233443a987c30a05246e2b6896712d6246c558496b92ce15542a78abc92cf19bc4a2868d109e158435849538cca25142e2861b0bde10dc21e85870b0a04a43e18cd1137118c621b843d0c6125160658a030b8a186c06581f7134d246e2a58ab2921b0d941b74877886e10ec3338f830ecd171634685c50ce6342a3c3c901015614122e2c5c5019615b4486850d024e211c2d286b31236276c4ef89ef10ee232c3ca87870192271c3aa8a589237143446583eb016602c4526490d93ae23960f88a02909b19c442686ae917307244f145c58d1a0b620f9c43d08721712065c1f31206239445c8ac717b21b3c2a280ca9173239448188b903e6243456088430e8a1694363490d8c0a1b82472c90303e6081c4ef48d7855e15e44d748b98ada07cc4818ab0916b1a1c559489ba6be4a9435f800708cd21de30289e48963119c1cd41f3896207cc3cd472f90864d7c43e872e8963081c204c1fd13790c9e3388f6c84b71194231800704b50bd621b843d11161f3498041f3840e0c9c44d83270d1e210c69a89cd03e63c244e382f507ca10242b689db0bde10dc21e8439087618844f286610aaa02d42828909121e23ac49188e509621614400842283e70c9c2f788770c4207cc4f286e113dd07ce43b86210bde22d40f98a22916b07cc3708a1490ef0c9c106820713211fc63f185c285af0b5c7f6472f8efa252a259c437087201ec25943278fe213d419386c7908619cc0e6868f0ada1b1c3be935f116a167c2c7872f10ed22d621b8439230d22b60e69217265a3e4404d46c78ce60734347894b10720f2c20d9217265a363c01a809a864f15b43f8862b187617bc14e83270ada1fc43158c3b0d1e) (ReplayFast.packedGroup 6 0x3440698cfa88d707dc624443f9f2e173465442178602085a21ec7dd226110ee17d8c78887310dc5ad81f718e110de0ff820f161510261048bee87c3321c17b8c7c87bb1f2438e409b8b6e098c33981cd0d1e14344df884717f61d14288809b15da19521e3cc9505390e561d8941e86cf104c1d2842a85eb213c83b41f98d2207e2141c6910ad619dc40e88230fa607e61e583d104ee1d2c41c41f38e02118a065c723097a4d7a001c0030412032a0b0c7390f65055633b8155103904c63bd83dc8197000c06581f11439000e09880cb0006058456885f515b227ac0f98ae10cfe086c23541f38262032c0f98aa70262032c20b816115a2000c30489b303f2339c53e41f9819604c40b08ad10cc6202450e81cb087a10ec20441f3819604c40b08ad10cc6202450e81cb087a10ec17a822e82c304c406589eb000607cc56c85ff13660cec55381f915c20a0c562858b123a4a2c05581608507032c09889eb000607cc56c85ff136617ec00d8ab883f3032c09889eb000607cc56c85ff078d07ce065813103f207cc50e41f98262032c4d98a1d03f20a0c199c84506c50a0e0658131143a072c00189b30c1e2ae434889eb039a19e42b586550bde2a1c2078159072a0f841fb821b082e2b8440484370246052453e83130f920fb419988bf119223541b382830fc60f7c2f485e508f64a3a21bc13101963ddc4f543e18262032c4d98a1d03f307e455343c7992a26ca167c08502d601fc01041f3819604c42aa89ea826304c434b800283df49041c641318262278c001869902621a0c21e8439078e275c42282cf122624b40f781f30ee60b0442d89bd0d221f8c0f585c913cd0b3e09883c713ae105c1f0884518aa27444c082cf139a366c47389ee859f04c41e389d7108a000c34c8683086e10f421c843b137a072c06d82cf10fe375c3b98e391c5e390442d872d0da90f1e0988480859f105c21e843b0396104406d887f10120f1c4f782cf10820fe461543e18262000c30689908263000c09881ff0add02fe05d80bf004104c61f08003087e04c464a85f915b904c621f85ef0a06194c22e813102e205b4010856b0cf207343488655014a2472281c43f0c16194c4fc870102862aec0a5850b164d04c632981430d224e344a78131037d10fe3068679137217e44d8821b0a050f8600183e10c1a10fc2bc865d101210f421d89a111ce25fc4cb81cb1c2d10fe306843e87c3084432e843b087a2024001869507c225fc45381cb0a0e150c19d8a0287c3141c32e8521067607940a183e110221f0c4fc821115222a8443d85f7151514862a185078d321a5432e8809086e10f421d85070ada229c4828505015614822b6c6990a0e072c2b6856e8a43180c48e8a551196148454d45438a861a142b7c6031429150e0c0865d101210f421d86031582235c53c8a150a86239a2b6d28b13ed006e2af801a8a87072c81d452184022852283c75510ed10fe30189ae85af19e42b585068393187419a41618b8a1d5452b40038006058406582d7087e2b8456c81c9019619fc10d85208a7720f4439847f0eb60554080c77d0201142e3668143029510fe0b0800305ae163421f80030cfe086c10881ff1405141e30a85ac887f058421f42d781960b5c56c843f83fe286216bc43f03fe1a4421c82d71406105c4228d35106e28444fe80e301aa3f9c2eb8fd289e71fbc07f443f819610fc235c2d7154d10fe34880cb087210ec4228d3505822b2c536877301aa10fc5688631123e24442a1868b143910fe065833b143a07dc4d9440991ce0bd64bf88a70d162b2a16bc0cb042207f450e41f3887210ec341853a800705844f380cb13d610dc21e843908761a444de81cb0d0a10244eb8417000607cc4f7884108d620dc4f281fb13220b5c31f89230b0a31543e589d085af38e42eb8e4683e705844f386910812275c0018417019627ac4de8685039610f421d8809113a26240fd88e703e62642001c0cb13d6195c32e800313dd07be21c843b0d0614f20b0c1ef02c226f20f9cce713a105860f784f313ae105c0e582f5019627ac340843f087a10ec0f9815702c2274c1d385a713de202416b88a70fc625fc38488e713a107ce0f784f313ae0bd406589eb0d0210fc0f9880913de21042d38e47036637ba279c1ef019627ac10081ef1379120610089bc85eb07bc4de81ef05ea275c065820113d50bd606581ef13d610fc21e843909020bd4700448183de032c4f5865d13de0fe421f8933119e105c4208c5503be26f44e88a1f13a50bd606589eb0cba27bc1fc86570fc61f944e984171082216c1d388230f1210b20f7c43f09e607bc17a8481192a141a240c0cb158a12044888acb0d0e1eec0698a1c890319fc21b843b120a247c240856f0a161d4c59a4481819610dc21e81230286161c56842f5887e13cc0f782f517961a0421b843d0246050c2838ac10b0e21a44a486690d350bd621f84f30d0207bc21b843b0aae196c92c80ab090107be2e182f50ada07bc340858b086e10ec1088a910aae1a6c4308949148e236c200906b0a0907be2b682f50b86162c0658ac501962a9c0f78ad10cf215bc2e287552516295a2e2c43708762054409456f819602ac05a81e90802295a2b6c2f50b86162c06584370876381c05585c5158a15b42b785048adb032c19d856d15a1171617a85c30b16))) (q (q (ReplayFast.packedGroup 6 0x19fc10d47af8baa0cda3a5c30d06cd1bfe05a8e3a8bcb1d2c2f2460d8c1a182c3018b4a87ff1bfc9b64237835e08da12cc64f04b109fe186827e87cb21143d74037907a00da00ec3af00390cfe031833e80b7097402d431987561f72151c3e5054500ce371803284b3191412c42c9907a04c41ff82330592190c40f876305fa1b6418c423387fe0b2441041c98d06307a0a5c6830d0a3112023c22f24ca0722021c233008e010c0a5427f81161cfc13f43d7897647ba15cc2e307ae0ae23d7c77b0f5d10b620983a708591ebe20b827684ff0ec413f47878f9631ba122c0d517fd023604682450e6f05cc39b46f38de6368a3bbc69114c51dbe2b585ab0ebe023a2d5c03f007616aa3afc06500d2253a3adc5d700ed1d2e9fa85e68e734e3c22c83848e3b0fd4a0646fb8d2225341b08df28dab034436a42bd9b4a0af2370c03f01f51b6e42c85e48dab034c67f46cd81aa318a144c0d101aa2c1a054c289015100de09886d9006e1df44da46c7895e128c75b46958d8e1a5462246c781a6035460d46bd8d2234d234cc6430edd012e2318701009501ce2b585e500e64e2a34bc7ef070913ce34884f28d2b0344676466b95ca075a334c1cf14a1199601f8049037d18fe14393e28c63100490b46098f220d8a2e4c229061248722e2cd531a2e1f1c68845c38b86194a170c64305c10b5e84792e105ad170e6ad89f88b1b1f1c2c4458b81aa3fc21e0c3c10a2a1ebc8bd448f891e1f5a2b7c00902a2052a25ec171097902f605c80bc8adb05c42f38069037d15260348db4856f0a1c15b450b8aa2155c6a044258c06311a066c0cd0d26232c5ea40cd8802033418082870d2210743bf80ff0fce1fac21244bd82da008221cc16d026e070216ac61d05a9033646580cc85ab008436d906c83931a0c2a48d28819b07fc90d82111886100470181e5188e306c1bc869105aa48bc09c85370c8602ac05c802102e231142ab868301aa13bc69489471292244446d853d019a11b422481c90bcd0b5610881ff05aa14b462642d583fe0844614921b188610041088e0303ca07fc623888b1312241c2ab8d290d06311215bc301056d02a605c80a90c8a1c9a00ec4010039046622c938a803f026c21d827d087211fc33f8e550df60cec91787df0f6e2f2c1fc81df023249740e684bd082a10c400f82d510b512f6154851c8873026c33f81cd04fa0fe492e8bcb1096193472a847f01461d8c25e841321f210c421794110f421acc21c44bd813619fc13e8bcb109611fc92e864d014607341fc846b8232147221dc27d1082026a215c43303391026009800702a10e365ab8d7f16b509f613e858b0b1909f6285809b1796496409180ab0856212432686e910e611fc05080a30ea61f0c20481fd041a30546328c5d161630ec64a8c3318d619844298909121e230c458838d0ec230f46118c03060609f2204cc4903ee10245a0442b8a163c2404d424186060902204cc3b078d0f866d48850817b02f4010409b88d6026c17983e1087612f466f8cb1076215b417982f71a06105465883b10856102225ec3e108d610ec04d82f3097a32c22b6cf0d1ad912f61fa85c4887712f41f0c09b08d615b42b7843b069a0f822c3c3b11e190f861f083b120cd10ee1a6843b0b0d15be2b6809b05e620b42b7458b840e17222b7c56f069a15b22b7c09b0b86162c304856e8b1715b404d846b18764a2c0ec858b0fba01fc07b86158212038c73f460983e2081c62445c3993e0be4643456f97a60be45d4456d81360bcc235850b0b86182420a856f195e0ec4215856c8adf026c28585f70add18261f085f987620bcca0f45f785e61b5a2e2c3b1122d15be0ff856e8b87232c285458799720be4666409b88d6026c2e185871ca22fbc0f88c728b87026c6b681ff18e5161e04d84bd9aae07f4639409b897a0d3404d45038c42314a155c0c52645026e04d8587097a11ac337868f108e2e942e186ae813712f42c3809b03a6143446580e3055603242818eef0f1207c471b8efc813712f41a684bd0b0e1714235866f0d1e211c04d8ba50d5e2ed407182ab0c421f243ee8ff08b8b12f42c3841701362ea45f0895f0fa22e6a2c3c4bd069a161a177c30105dd161e2c382070b0e12f42e285c983fa2dca2e2c84308d630ec3a285c38c42162c3ee80e305563fc22d6c4490a09161e25e85870b1b2f4c0f88c488b0f240c6a2884319e211ac61d87451a26352431086250f9203541598d4f0fba34ec666844906f211940718fc6897b161c2b6850b083e120425e458b8f921f1c69045878a16107c10481ff097a12045b9456f84122dca212c42505de191a2aac73b06060b3c84c450b8a1615540fe8c708aab0844285437988020de225ec50b097a15542b6cbed03e231c22aac3f7281a0c3465744bd83fe08245b981ff08d60cec4658c1518d639241f787c70f7212f44c4867d24f60abc4838d5f18661f7409181370a7202fc31b8c031a520c3403f810b1d55150e05f927a8a430ec4183842a8a1735540ff8c4889030c1436b43df908a34d2155c4811846035463242a5854a0aac1ef45078f9a35ba281c503016a02cc5cd450399b202c45f044bd984631744af8c1488d712f423581fd161512f6106846a8007000c35e446b88d62d0421c809b15ea07c4585446b88d6080c0fb8b7288d710e404d846a8903) (ReplayFast.packedGroup 6 0x197e3e58391100d18e641e847e8c6f1f2c6e445e9939e31122dcc1ff188d154e0ff8c4c89e31a043428c488967196c2a984490c02101c4a4869b0c7218dc259440791b621a44f641ef83de101c7d844618d22110c0e6861713f2194c6c2846125c213c42f444378f7230da212c669017d0da60ff8c0a849707fc108814b110605bc6148c450aa20da4626824b188e006c0068334849715dc12543698886220a125c4250429083e18983911111073e0a981cf06d1082e396945e83f70ea466341f58be221e20b7c16f0cb2092c0fa8579041e07fc58441f582de092c0fa85b9086e07ec10545b98d2616e457541f58cb2197c0fa81fb15e5092e0b786590cbe197432b922f03fe220c5bb85b916e105be0b7824b1c05093e1088c428497092c1788579055e05bc0ff87d30422093a3e9c2110a15093e212814b049d10961088424849f08446268c0b049e311a3ddc20916c115ce93185c6849f0fbc2b9869a849705bc44141d190ba092a0b7ccf70bc905ae1278380828f0ebc1fe831502d607440b7814700411e863d087a910e51bfe37f8e0b181d10660228d5a83a3074420c46d3875a1b4a2ccc8af12ed11f620a90e6864719f423e83228a473e3c2cc8e190a46449a0f0c495236d04ee09d81e08bcb07fc1078e03056a2bea21bc65d0cbe2be21cfc39f0826320a080c1010bca33dc21b45e5820233dc2f247af801e070a2f2c1010f760fcc34980cd0d6a49ec0e6867d242e0fcc20b88450d224b543d7842e856b0fcc3f242a584122dda080c10104f907261b085e4820307fc10881c91886011c0808c4d019a3812105c65d0cbe2dda0fac65f0cb22dc20e4ce03055e220a023c04703fe3062023c7d303ea011c40f82af067607fc60e8c210aae180c1df8c23039203344308c06840305040e683ad07e6104c18a86c5054a3462023c1f50fa6204c100820b16c60ad41578c21183a011c60f481383fe306a0fac7d3102607d240fc1ff04122d8a409cd95075a2114376881283eb1f4c40f820103ea33d41788ba2903f306c613820b05e22d8a3f2c3ab19691b2e3658da08d0702cc0588cbe8c171f1c5d941618abe05822a6c6830a9a182a1a5c7e50695205601c932a902708245d6481188222c4a14ac31307d2238c14a88c11b6d201e50f8979100d0a5640488e111c623544c0829485430fb4404898105411f5636387d48fe30f3491e419389de064a363c7f10d8e19da3f8c49d095212ac75d47e79d9a38b424b8ec08fab385476547cf8092119a07dc92b01f51d3635f935e8d0f36f48bc42c983020b2233dc56928d2171a2f4c4bd0bd105563b4883d0262365c0aa83cb0efa20d439087aa8c9b10ac951458d8fe6420a294c6051a79149664c8106888b32441898c9a859317fc1c64283872e3242021c4050cfe282c02142778b8e4b4c6fe412b837a176c0e240dd907a3254202847f126204c40ce8d350c82037201bc131107a04ac01b82770db21f3c7184101907a04041644233874608ca0edc1db110a14a2119c3151ab904ae30b856b050502de05b823302550a261448b2901a62bfa119c233181a2bbc0f88b04846708cc606880b11960d343ea81f115fe2bf41598b06846730340938b0f03e22be2102c5690b1904ae05b82330255064e2b4874c82572cec4218b3d088a04ac7848b4515c6169459f86730e8a15d420085ef0c3202ac90b8b3902461f1c2248193040a1492095c843088a169459e834d164a2cec58f82b3168a04ac5714445967a0d345928b3b04fa11145a282b3163e0354421864d0ac62ce413e8b3b167a152c277868f15c62c043398745080219ec3158b33115a22f2326c82f286111167848b1f016a0d34592868f10863e345ec9347167a151459c84ef0d0e11bc06a853d1226236c0c98b3f088a2b8a119c0b7046607f458245ad88923d02119c5ad0c9a210c347834d0b4a1aac11980e304fa0cd4397846f05123f4a326c1fd160d16b62d68ae30ce6210c1a694310466038c2b18335087e11241448fc88b5b07f458443738cc248ea149c6871e0108ce0fe8afe8327198427785470b5902de99a8b51161a064c5ae80b711962c8a05bc0b7060a2cac1598b5483274cd435a83f70326212c92c8bcb0c9a11fc051846b109608ca05bc3ef1012072c5b48b310f9202dc2c989851316230c1b98b37081e0e44189829311b90dce4228097074a2c7205bc3ef1012072c3e4859312fe262c46480b7166e103c1898a1f11ba2d6c14287d1165502de3e480b7050a2cac1b3c413108a1dfc1b9819c816f1d543338d75016e2c741b38af68fab2b9c57487d515f11f5e71485910f651f561598af08e530c541aa4677a316473c2528ecc8b333e3c70c8a2688571ca49c782ec851f0734200863e846721cc3b1852d0cfe04c420281cd083608cc215828e8adf028c0634233907a04c4119831b8d7e1df4083428f820e1df418d859905fa43e42ea856f051d056e0ae815b18710dce4628097079e0dcc175442b826220f4215876310451066145841885bf0b7c42842838cee425414147bb8f76380a37ec6fd0e02424a20cc419262d1eee3dd87d18d220f7a3ddc7d51c064b4410d83f7019a1a443e9820f0fa21eec3aa82c1281a038c2ab87890f2a0a247ec47d583fe083c58247d383fe083c57f47d183fe2bf23ddc1ff161d182e305869a8437)) (q (ReplayFast.packedGroup 6 0xce428887bd01250a7e33185690ce6100490b812324361a240e58ceb0bea0da41af419383260034190810111960cec4058dbd053e30946368c1705ee0a1465d8c5f0cfa0b7c6af429f867608d414f800d1a023294698429f849e0fdca06830d04ee258a127c00d01a6034467e423587ee0aea0c9c00d02021f246798c4b082203440e588090326333c17b82851976351c14f8d510286006c69e81e5123a0f2c05580e31a9608d4428824f064a0c4c7ba8ca1075234aa11ac00d0bf633cc66782f7050a32ec6a3841101a21a2444388b3122637f40f682cd058a34ac0ab82350c660a82192c28507da202445483e0853f00343e48cf3199e0bdc1428cbb1a8e19f420880d10d12072c33185f504ee34ac20d829f110e22cc0f682cd02ae08d416f82a18cfa485c1e687f106fe1f8c1c581d0853f17d43318569050a1f241f68809115221a4150885113e648ec2c28753064a13b4223852b053d064e006810103264a2c6a84193801a486c6a3800d1896198c34481cb07da20240c98d4a86e719cc200928b242e311c16fc1230ad217d429c4211801a239c44586671ac50406080821105be07f461342df85be0844080800d03fa3092108c10104220dcc33983210b6a07f4481884328621d1463085630c4231a43978c5918de10fc3ee846f0f9611248c1437384220b7e1908208842300340808211055307f463a4211820200340fe852d088620f460b8c5f08fe21cc05a87c30ea61d844558923001a32545e5821118d9093e45482de8203040412783f720860aec0ff424f801a040412789031ab1093e221810083ff003419d8c0d18ea34146b58d3302df034413b4101864205bc0ff824f001a0cec1fb8c0d108a35ac0ef8100849f0fdc0e692591796212c15441ff801a038c2da81ff1ab2313433986d52862210c2b18d3f0e5e11bc7e9421182460dca0ffc0e324b232540558209001a312c6a38d5101a6152c48585690cc221cc6eb875311a105be10881ff049e00340b7424f87ee073492c8bcb2122212c23580c683ff3534190820903fd0846465852d1a9907fe0068d4a82df30346b34101801a34cc32f8c74819b13dc406400d8d2613c4006816f019a0bbc5ea85371c05033600685e509e21a4c0808bd505e205bc90d83fb019a07fc12787d30422154c1df85b8801b0034278821103fe30a2284c50916c50d9e2858c26819b0794701400d8aa203342788e030a5a0032066c4f10a4a03342a6827d0aa2486c1b384f10fa51546278888285df0a1c20e877f05dd153610884f10aa5149600684f11c05142606a8b6e86cf19741b344f189e214241fb8845082e10c41868e3e8a1703540688c688a134b44278c8cb001912ce3668c20886f0e9c3764405897a41940104107883604c441c8525020e19043b1881c86bf20243e6835e86d313bc67643678d0222621a0c41724fd0c8e1a0921c840b198c102431b8cc63fea16bc579064505863b28160854b17bc363429d860a0d9a14dc60d169d09fe364831a808f011c672410186420402125c67905ad0826367829c83eb20fc38f4125899a1702006c00d03ea049419d81ff0f7500360ff81f5024a05bc0068623082e08241d8830d04fe1cfc0458281086a139c2cb856b0fa20ccc37d4209824a07d419d820916bd003609281f50676092c14d836920860a94006820916dd0da609281f506760a6c42286930192382c2ac85651ead0a6e1048b6a849704940fa833b0495085630b81c483eb07d410a81ff182508560ff81f5024a05bc60487cb042a0fdc14d87dd108a2cbc60880e30b16301a14dc12503ea371c5f942158f7607d60ff8125042a0fdc0fa940d061a300210ac1f503fe08245b841f5824a05bc1b484050fba07d421b82150f9a049430e829a842b18740ff8e0f0f96085221bc61d09661f743e3829b8c06085642291fc83eb1014092816f01361a042f8829b09e210dc0fa821503fe048c2a885571abe19f462d443787de07fc2f886810cb210dc3e389851312248c483923b0d36048c2ab8d5f0cfa30b2278c7dd096607fc1fb87cb108a2cbc63480e30b16309a259c1ff186d0aee42281de8537101404d85f10d0205bc3ee8369024a082414d82bb0f9a08540ff810b021e2d7c186808b1d550b566d3927b01760b52202c12507f2212c25981cd1796101492c446b88fe077c051846a896704942d383b11c890aee0b782ba849705bc125436986d20cd2202cd9b055321cc23f81df055211aa10dc21b003d0da60ff816f080a1f742ac8601024a0da41fb869309661f2c422940d23fa47a43138795188112ce32c8c3707de1ee44c489070a9a30ba202c1ff024a0da45e5812324b202ac2598dc720862ff21b4c33506d208240ff816f16ee2d940068b6e86d30da410481ff16d50da6092884b208603241b4820903fe382c2d68b6c86d3410c42586fd08c50a6e0ff82a4852f0a5c704829b1e1d0a5e860829722590aee0ff824b84122d920a5c7af038904961088369042204942a9824b0cd207fc2f441258422220c64a85b90c06092c10888830af6496433f8405192a2f2c091866902de0aec2858125029616e409180ab09660cd430e865b0d3625240ff8c290f96236c434858917f218ec045873f0a12399427587530f52208a15dc5b90cd209f42788e1f03fe196c61486a10aae0aea334c1ff1885) (q (ReplayFast.packedGroup 6 0x20ac08e81dc81bb4964023801f107a0372172c00d0a523542146c691083a03fc175828d0db10b3616682e51dbe12a476842e5895e12ac8ee42df801a330c67084ff19b90b3676c91ef095a47520b7c00d1a7a335468e8d611a5a23c40b742b7a2723aac25791308553146c7cb42a7801a333c6a88d3d1ab20d1c6a342a5801a2482151c7d5054a0a8c33b84a123250a8e2568e5683f300340fc424b8b5611842e141e9801a087c023801f0d7a07a44fc8dbd04ed07e63ee868683d31a440e687dd0cf2050c2b586530496116c00d859503f226d47c881e884b31a440e687dd077a050c329859510760f2c12c40dd8d2214ec06e42a188ee17aa14ac00d11d10a3e0068c0485070034650427783de31dc187910283df00341418ca08087003402184350fba36f40f791031d5644446d5825509421ddc3c8912483df0034640827703de237a13bc00d1ac909560068d3d072e347211fc23f195a1f24647423f8f8e1f2c6494233821e4c0a10fc8cb015302a410bc047003e186c3cd4211a262042476c40a981521004023801f039a18fc34884f306021dfc07f8de3119902a6296921b015208160fe82048153003420081e50a5a1f746de83792436011c00f8cf31a2a35646a388090cce08444bf89111a960354277854b0d22038c62580a91ba63f6c34584bd0aca229c29e861d13510816006840b0409083e0068de4840b30d46128c7510d6317a0f7c2f904a9051e1f181ee808f01dc0a3804707fa1b4a0a3c00d041e081403b8c3b0642011c06682af0af2051c10b81fd03fe351c66782e50f8e15cc2c94217801a312c1548c6c828f051c119420f80ee011c1778536840b0bc403b40158c4a00520ecc0d3041d05be17d822a80ef011c1a68077008e12040b74077808e120403b40e1801a305c62f89cf18cd01de00680e100ee011c1028dab043e085c47881d905f608d43e4822b87da108c11583e6846b00340fe8c3e843f01dc3e4800d00ee03841028dab043e00341f688f103b20bec10083e7084634bc115c6350529087e00682051b56038403b804708020fb4147831105de0adc323821f0ea60cc492792f6840b011c07080d7001a379a100c2fb0eaa02d4151876683b300340fe8c1683273a445258f8681c300340c98dab1a560c4c0704193801a011c06b8ca082d7042c04e40d78efe1074181823f0752035c3f482eb0fda0a2c2aa838881bb19fc0e6847f10e624c4197819280ef003403b80dd008d03860068d2b189623cc6a5407798ea07f46ac4047808e303403b8047012630ec67181fd1831024e0238c0d0126011c61d8077078e05ac0708c3b1852341c06882770ed63442049c047187601dc100809301c3038448181fd185a257c60440e18ce630ec200928b242e048c0fe8c310bea038411740938402011c61d80770126240c68640939876024c65e82b31a1d024e61d86730b6a10040ec85752516485c00980928403011c61d83c700ee05ae68b81fd186d038697f8204819b003463a81fd053d011e006807701c2011c612800d05e234142bc8d010f8e17d4404922f0cae0abc67c85370156072c34481fd19e605ac67482770cf6171c07c892d1aee2604066416b875a15e4178814107fa080418a8d1908261b14119896f02d50386006807701c208ac19d8cf71a4508ae006816f07fa07fc0fe81e518d907fe006894082df00341238d1481c301dc070816f03fe0aa467b82a083ff01dc070816f04560a8417881fe82df0034684816f186908ae00682a681c3038403b822b059a08d416242cd901615dc0e6824707fa050418a877907461c0c368824d0a6d0b160068ccf1a2a0bdc14287c713d108ae00680770456107c48584368457073414f824707fa050418a8779074634641578d5d0a6e08ac2b7429f801a35641788d1481c3003403b829f01c20aa415084170a4230140b789628577003464842a9801a07f461f88fd06950386006880b0aee106c15480e111963452154c40102820c541d18a05003a25bc1c08e1112e61c2214fc00d00ee0a7c1588d27040207fa14fc00d00ee0a7c15082a7848e0bc415442a1801a312c0b78d2a853f01dc14f80e18802073412381410a6e03841d182a71a310a7e006852d1ab1091e0068dea83274b9417e407d890e01f2080c1cb07da202418983c91bf901de03b810110160c840c988430f36188407187dd0f920e5c8bc8ff1037603c47744193801a01dc08083ed0816064c61282f9072e0f744ba84ff0c66199c4708c6d18be244400d8c5718ce06b606a82c4832707f403bc077181a064a03bc193020201dc60d87c9035a320460582851976240c62141ad820201dc1b9819280ef064c3b58101032601dc40583210b8a06b46778ccb05ee0a1465d89031a8506b6190810110161f742e281930ce616d448194310ac6038c34a872f087e3f447e38335089211bc6a04077832619cc080880b064216d420081d90aea4a2c90b80130b8a1f740d68cef01a2024c03b8247191906b60808193251619cc20092170642202c3ee85c5053e03440d682478ce61a3c42186af036e18520d6c2a10202064c945829f01a20c8440587dd0b8a16d46468077861219cc200921703b21a3c42194310d5e091c2b18f8b035a038c39780768543064c94586730802485c19081d9002615d42da80938d1e210ca18841b1072) (ReplayFast.packedGroup 6 0x30fa172c00d18690b7e0068b4285bb00346ac42cf801a351a166c00d19850ade0068b308547003469142a1801a349214ac00d16b50a360068b368517003457b4277801a2d72139c00d19c109be0068c1684cb003466d4259801a2c7212bc00d195d09560068c888497003463f4247801a32ca120c00d173908ee0068be2845f00345db422b801a2fa210bc00d195508560068b8a84230034653420f801a156a102c00d1acd07ee0068be683f300345d541ef801a33ca0f2c00d16a907760068c6683a3003468f41b9801a31d20d6c00d03a22eec0dc8bc9130a2f1c0d681dd0b4a08bc5e141dd801a210c5e341ad801a2f1c5e28843035a07745df41ad801a2f1c34781d117762f040dc8bc9122a2614277834d174208bc5e186ab035a2ef20e8cbc103a22d9a0eec00d12062f1a0e8c00d178e14343b989150d16034c6d78903177d06e65b3800d178e049c0fe8bba83671a3c35988330d6106c60628d72832300346ac81f703e22d145eb816f8ce648bc070416d8fd61e020a1c6190d1a1d1a054d22f015104fe1e58f5482430d0400e8bd4817300343df401d843e011c1d7801d0282007c18b853706f202e405e84bd00fe06f208ec49f0669045e151833481c3085c00d40dda0aa07ac7f240bf8b8a07f404640a58eee0b7439b408d811a30c43e38c36811b1f243c3404380860f5c25d91710ffa481a021c7c3127a12ec8f8880322e5006e10f8047003e006c02180dd011a02944fc8653077a135c08b8749027d029605282751bd1029600687dd1b7a37a40fc82731b5645140b9829502060b3c1a480a11ee10236006801b00860374023801f0f461e2c3d287771b560234052813f0fba36f405f40a584ea0eca021c01b008e007c06e808d0086029400687dd1b7a3ba40068dbd0fba042c08491e90f4e083a021c08d01ba006c10f8047003e1e8c3c587a5008627e430b8258808700343bb8dab0fba36f405f83b30e76097c146829500863aaa05fd165021e440a046c01b0e7e37a2021c10b2249006e023801f01ba010c00d808d035e06ec0da80bf0cf227e42b581e5123a194c2d583cd0e024b8423381210eba17aa05fc043011a06d40dd81af00360e2c06e821f008e007c05f83b3010a01fc137825d01c20a543bf841d05d60f64145840481c300346de87dd2262402489c904721a60b941b788f1048e07f416f822b18e902fe3bb87ef0efa0a82046c01b008e007c04680a5828627e448e86170ca6038420c408d801a023400d804301ba087c3ee8dbd0716035c774920902de12b425380fd23d246a41548f70811b006c023801f011a27e448e865308c21062046c00d008e007c06e801b00860e2c10f87dd1b7a02340b780a5059a1ea415b80bf01c2048c0c882fb19863314670831b19b903866d381bf24de02ec25e40bf8aca0b32052c00d043e0374021838b008e007c6de801b0fba02340b783b3039a06e40d980a50cfa369c937921701760f341e583cf0242101405f877f048102fe348829501c602fc070879304ae1d6c41d40e19d5644e42569124817f1ea428d913b0b0238f2052c00d0bde36f434880a501fe1f8c05f81fd182e31d41008c5e817f00346678d511ab2198c0e840a5840a0772046c3a909e61ddc14a830f0f223aac89c8b832249006e021821f008e007c0e68691011a02fc4fc891d0ca6006c22e8595014a031a046c61d035e06d404583b309e61fbc04682e10fe2485a05fc0dd008e007c021838b023a06c40b8816d0356038405f926e81c3087c06e81e903fa00340708c7483d300346678d8b1ab107760068ccf1ab2351c4af8cf283630034023801f0c3a06fc0918191048e07f463a8c6d063630fa0c8c00d1a2a35446ac831b1a55047602180d7875237a2021c047003e035c08e8043027f19e40a1856b123a185c2d585c3087207040b880be8087003408e80d70086037410f8047003e1f746de81f9241236ac0f7825502e6021409f8191100a47f20c8c1b70bae4734249848d23d246a41548df8827f00340fc81ef010a36ac1c281fb03220a54107411d81ae022c02180dd03d1035e02180dd008e007c08e8617001a36f43ee81f91dd236ac0f780f101ae038c7f8411d801a010c06e8047003e070c0e28173028636ac0fc4043808e007c021811d027e19e42b58617049504fe00680dd008e007c021811d043e1f746de813f036236ac0b7917122da12ec24b845922b906c60b987ef047504fe06e8047003e1a44021811d043e06dc09f803f08ca37a433e926f0a2601fc212413f801a06c46de87dd0d2204fc6f4808500fe07746d5816f22e245443a8848d0f52457402685d701fe0d820eec3830eee1a5c18e87850ef61c1c4c1413f801a36f43ee869111da099451886971b5605bc8b891512206123414a915d0bae03fa08ec08b1bd1010e023801f0086050c10a4043801a0474023801f01ba087c3ee8dbd008636ac0b78eb122e212b48b287a9027e12bc108413f801a011c00f821f01ba04740218dab1b7a1f740b78eb122e2129c8a884ad22ca126c8ae81cd027e06f42e585cd0a1e19f48994043801a36f43ee84f30eee09dc071879300860a0209fc00d1b7a1f740b985d91b5645740b78eb1093645c208ec00d008e007c06e81cd0c3a070c21c81c502e205cc09f8143004236ac3ee8dbd1d6245c407e84bb1e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x10e419740a98152090a051c41f07c60f74023922f055e09f43218641009e04e405e40779bd20dbc1d682bb119606bc0dd81b5039a0fdc703829f00ee357c00f867d05c23dfc063831f0146147223ac4870e690cc62438330889b121c2264471890e4bd2237c48708e911ae2438470841f121c1074335896e0cd2230c4b506691176252833488b7128c19a444f8a9e0cd2225c605066911262508334888b12ac19a44438bfa0cd221cc5fb066910de2f98334886b126419a442b892a0cd2212c4910669101e244833487d312bc19a43e789520cd21cbc61b072d040620781008477134c11d42c58e260b12121c24317a9055e7cb815687bb107c0704107907a041a02cc05907b901de190807681270b0c04943898dee0e221f0c84312950f5e37b87ce848309f4093809a83db0cd4120859103d90d9e36a83668783127419a43b5a71615ac36d438f8c0e0cd2151c43b04fa395404d4245988607c45e6423b816e18842c84201840209145fa420181a2034c64241e98d1a0a8a03dc07b0669033633084068173150419a404f99ee013c0a0870d05e20c841e681fd019a0f9c137801b0401013e67b804f05e233dc05c823b03d2273c10381fa86e74c441e041a5802e06943d8416d8d0605b20cfc1c5033e02da1b8c93125450d86237833485370a6c31787dd029e0dfc006902e802f139400b83348693148c19a42f19016051c17888a126690bee224833485af038499a42c5a4ba038211bc74b051d02d6055927b016907263078334838f163c34c4175838e48240ba9212838f071c3f987ff23fd071e90587f523e505d63fc91fc82db02cc5d8413ba216384c14b89c9225904b672d818b1e0904a60598bdf0162335a08fc1c7031a0b1207fc64b0d5d0036006828b056e04b418b400d801a04a411740fb81f6027a038c46721be119200cc23706e203fc00c869100e2072408f817480330bec1b88071046e10740b680ff02ea278400c834d17a9006600c83fd05ae3dfc09d416d8d220dc420b83ab114a05b43f042fb846e1a441b882fb082e1f4445242fb81fe0dc41da40ff846e1a441bd837100e206bc17d81e10bc603fa0f0c1e109d20cd217dd29106c211e40f08334846f165c1bd8b1b09d20cd41bd8371090e078412e823685d7123c19a42cf8ee21eb2121c8cb06e5086e3909166802b213c00a41bd8c3606fa0a3c24305d6086c05b8d99016e410c16f814705f606f41a54147816e410c16f82b7051a1da4167828b0bda1f0c4468146859f02dc821820705bd086e17582cf05e207bc1b7804704350bc667b82f117a9093e127834901aa0772167c2eb059e371c5ea42cf9b8e0f5a11dc2cf040e08ea175c2eb048e0c34121839504ed0bae16e82a583fa06e2121c24326650a0e1528282856302cc1f08264848721140fb81b903ee090a05ac0b505dd090e121818105620fe44629043040609bc18182e505d60bbc1a4828505ee02d41f4887308fe2f2c189838f0ea61f0c0918c9c8487080c12142b185621ad2121c303048634dc147442390a2221c40840bd8ada02f21e7c4ef0a9614121e6cbd5079a0f3c0908282879f19f40f443cda6660b7a1e4c42b08ed07861e483cd03c20f3c7614419a5424a8a205c7cb17d510160c58e8887cf0b3c0fe82ee87c714dc07043e1816a02c411d439b873612c21eec7170d490e6e1cd804920dd0f667a291b90a0245f2151c71b0d5d04a609482a2816702cc05a80da87af0bc4070423d8afa08f21e7c3cd09263b521e6c3c903c212a42488ec483c312b425581e087931f9c71684af093246b21e3c4c924d104d6321813486ab0fec394431586aa0c541dc417782ee40540ca8eb287831c6437c9432857f0f2c15f4017878e0f0428a8016878f0f041e384a109123b121e3cebb092a45fa1e1c5310f3e252a1dfc64520890e5e17086ac85270a4c41242418482428c75142419d72129424c910683db372c0f69117095e44620f6c499093644aa0abce290cd5036e5b080db03fa2e4206dc0db02ae2b9a06dc24101b619b4427850282af07dc5b040db84822d841a68b8d048207dc57380db024e2e7a06dcb990f8e198c120884f002a2e4c302841103961a3c5d2850d12062e3c3b98b97172a036c345854709de14fc489891910d227cc447863713b2159c0f68b9b0246055c30d856d05a6179a1c9c625089509561828254845708ac0f8831a870b08bc0f882e486e709bc0f8824086df08540f8828e84ab0c3412a42c5838e3fcc1e1411789d6045a153c0fd1ea10a7e01d80391c0d08d673581051d9d07fe2fa8316837b486c575412ba4361ad200dd33502560e2c5ea81bd003507be00d8bd482570e2c1b78373064208d4141812117aa011c0a081ff053e0abc29b922f0af20bc400f82c5015619040f780ff0256022c1534235872608d20dec315008e05041fe857905e2007c68c896f02e61ae41c281bd0c3a28c21c4c4d7007e50ca11ec4a3047a24dc1984307860e20b2006c00d1b650e0e0068444816f003405b4381801a113a1bfc00d1b790de60068dce86e700346d5436f801a203a1b4c00d12150d7e0068b0c869700345914349801a30921a3c00d16550d060068d04867300345f84331801a1842197c00d1ad10c960068bc6863700346364317801a2d62184c00d1ad50c0e0068b7485df003462f42eb801a) (ReplayFast.packedGroup 6 0x41c404e82790ff620048429083210214d4413903d112a41fa019d07f0a5e0e02007c031001e41d4264804c801f016c839809d031a11b400b803300ae003c0828f0b00720cfc0dd81b720e2006c465936d0bc24caa02fc37d1e15003e031818d20f61c3c37180310116022403a895712aa499c0728b471e16028401080010d6e41fc6e080e7058608e482d4001968e3c2c000805f00c24b9c81e905b09ea003c12e80b71fee065c8384075831a41ec38786e308ea00c2019c05b031a41cc04e803120f616d403a870f08de11ac000854b006501d6018818d20f61c3c37188fb12ba11d202dc03109aa01360b58e8e8063063483d8031009a02740b28b83011d013612680d920e6016c28c851b03ae3c2c28b8031031a41ec026907521763a3c0dd81b7270641c47fb81e321020d4c129832d045d013602d80d920e6145c2878df10b0201343a68386809b37c406c907300b6143c28b858100ea0634026827b0a3606167fb8f0b03c6075410a404d9be20364839805b0a1e145c2c08075031a00fc034804c81b300c40c6907b073a2c84047ce8f20ea06ec06c405b8062016c74781bb031a41ec0479073164241d406cc0d9162d023e018805b1d1e06ec838818d20f64e0c400908080b7063483d90bb073a2e0c83a9073013a0944840818d20f61fcc10b4031831a41ec0188e8f217641d40ef8031031a41ec7478b83013a0e74839805b0a3603f4785405b831a41ec0188e8f073a41cc05b8e93030900c60c6907b011e41c4018905b00b607448394031831a41ec1428031207a17642ed907521062c8483993830fe64202018c1e7051e00c483993832102079c1428df10b3e3fdc15090830ba60992150c18d0fe641ea018c18d20f6079c590907501b201a48418b531e160a3c2bb908500621b8c016879d113e41f4933850108a90a3e126862e850b079c126862c84cb16bc0c180b683cf063483d809d023a05948399075270603642c6908083bf1b9c81e408f8716063404741d196424e3c83a408fa0f6025413c8067271e023c83a803f164241ca0c6c1df20ea099474784df031a074404e840720e60e2401f86210c2642dc02b41d1849a06360ee828504ca3a3c26f81df20ea02742039073270642049d28ff7071206348388353065a0adc30b82a106c207420c6c2651d1e4d540c09071032e3fdc0f3818d2079079e1328e8f09be18bc2d090810fee079c841428584ca4d5474742658216095e0ee809c84a741c47fb908106a60cb405882cc849b1aa4842424ba4ce11c20c2c1851fed091e0039432842f14c484141df827a085c7c081dd03bd085e39184c706ad077e0ef809c84231e2c84241df81ea3a3a0eec7a3210905c67fb800f207904de20f848f02de040610680b68133026413240d18cda188424c4099883e083410380b702de036a049c1dd120601b61238211046e0fb4190880904aa0c2c18682f304960a1414781cb082203440368429074e258c1c18101013235c412b406d861a0844123830b049608dc147825501a2104414283ed064220240ee90430f920dbc33e83f701260cec6af8137003e0b5410b87dd0246150c225866302e2077c31e8fbb06220e0c03684d883bf21141c881df12c5091e1868259061a07dc1474237846e1ad41858247073e0fcc0ee8305039a19f4386927b082e21142178337049a17545294247846e0adc0fb82e4846f07741868237055e0aea11bccf70709084618681dd2086091a0eec30b03ba03241088305061a038c11b850d06dd08de10080b30f2a3bdc2a58b8703e22ffa0eec305046e077412a884f04de2ca40fb8c1e83bb0fdc108830b061a0bcc60681dd016e0cec027824b042e0aec2838147048e212c0ef41dd981a08dc0fb81dc846f084418582f504a608dc05b425386160c34049825304ae092c1598333028d0bd6182830d04aa2fd442782ef83ee02dc137c673060d094e42782f4846f07dc606826f046e0acc0a34211842202dc12981f7181a0bba129c211016e080c0fb8b6c8423094c186821084a70c2c129884f05ea032400a830501c60c6c62d86ff01aa113c24e8ef68637094c42782f5002a0cd418d861b0d6612763ca850c866b07c45ee431b84a60904068844f06c2143439787951f950bd6339809305e9094e182825504a630345d34307808e0bd649f801e84a70c140f88c1c847f0f0476b408d84a6311c0468c1306360c1c600408d847e0bd417b8253188e300418d884f061a3c341d58319011a451211fc253047e311a17ac253188e30041868c2106360bd45b882030b0e2c22129c41f0636081c1068b7102de2c2211fc1270635035e17d8335019a23fa03bc07701ae005406e41b58cda094a06ec077037612640dd81af01ae01dc427849b036a1acc2b0867101360eb433687dd248616dc28688cb07d61bfc21c823f01b90b86170893e893724fc32182e108b2088a24cc68f1a1512062408b5e892f1a346fb84bf026a179a197c1f1065d125610382448927406c0ea8f3e89230914247c1fd16d912365e881fd16e11226244844b16e1122622581fd17a1035e06b847e867b0cf479e447f88fe121e0f8848183fa2e0223fcbf9040e2d7a23cc66d0a4d03fe32280fe87bb31141038b6e865f081c623431fa21a4464067912a853f442c156910681af05bc03bc077018f0e9c06b40bd8896)) (q (ReplayFast.packedGroup 6 0x1440298055207a416c83a801b20e20dec83d87f90065006e00c8e8f00a6416c02a90750e62014481e800120f2200c3fe9081220a420a007c01b210a003c3d1907a8037027400c810b1d1d003e00090790ffe42043fc9083100a41c40078163207a421400d80191d1e009c25c907301b23d2c7fb8865068a499c40b8f6920fa15dc2c187dd1e16206415180f108f64c8c7c04027800241e43ff90810ff2420c40290710f6e1ccc00d80191d1e045c9f687011fee009c03e886712720cc42bb803112521f62007c00120f21fe484187ff21021ccc842801b00323a3c83a84e703c200d400780628067121484140198032000483c808f0066013402e84d720f6000483c87ff0ff24204a159082806700640009079034641c200cc04d00ba135c83d800120f2016c065903d009a017425f907509ae41ec044809d000241e402f8019016e416c27a8061006642143fc88272105032e026805d097e41d426b907b0e1e006c044809d000241e432887ff11f2420449c870106621fe42bb9083006224a4463405d8036022404e804d000241e483980cb099641ec84288050dc61ffc3fc90712102420c02f816306ee40f482d871100ba03647fb803b068a205c83e84fb08ea255c4aa895924ce039446c844d0472083c2bb82c301aa05446e08f8081b3062411e40cba0e6006c044809d009a000483c907509c2032c06c907f0a5e11ac47a926701ce420421390850f2e41f2073c0e720ea0004026808909c2032c00d809d01b241fc297846b11f224e447b88d920e60414838805f01120274026820f09fa25ec19f8f0a820b1bd400d804d000241e40d187fd0662420c84285770f6e1f64424803081cf41d4000804d01121384065801b013a036483f852f08d623e449c907901160a6439e907103461ff440180b70662420c84090850aee10ec0a1803081b30224000804d04221382065c715042241fa04fc68d0ebd02260009079009a137483d805b009a017c04480b7013e097482d804d098a41d403084dd20f6134483986e30e1e000483c847510ae25547fb80e525e250e4237835902ba16d408a903c813f013402f8089016e137483d800120f2027c3fc908306ea063c81e409f809a017c04480b709ba41ec00090790ffe0edc8408345011f06647fb40898abe01360009079009a41d4156907b084a095a02bc68d1b09013623b800120f21c8c396907b0ff2420a015c6bf08ed006e2da800120f210e42ff801b20f6421401587f90ffe2014841908120e2013402b805f811601da02bc81b20b6209c05b84f50aba027402b820b20ea0184019404d8b6a000400d907920f61fe4841880520e200ac2ff84390bea032c18b80b708ae19d4026903d0b7a41d439684c5013d0136032837502f64ae410c401b800241e42ff84390b6a013402f84cb09ba015c83a809d0b7616f4841903d0e42006c8428827011d006e0d7804720e2041400d8f0b11962052026c00120f210e42da80d901ce013481e85bd20ea132c0448e8e809b000483c804d1d1e06bc0d484d709ba41c409a86b3100604bc84088491385036600090790bfe02dc000834e80bf00ac00090790bfe10e42fa85b501b20c5c05b84570cea039c390805f207a05ac838801b108a421202fc02b000241e421c8e8f0b7a017c83a416ba3ae0dd46df85a881cf000483c85b52106328c2dd903d0de241d206cc02b1d1e16d4044402b9d1e000483c85ff087217d42da907b0ff21ffc4029083210241c440d905b04f6014c06580b7163200ac22b90728197000483c80cb207a16f483a872d20f616d43ff9085100a42044139071255e206c83f83590746416c385881700ba41f435d86df01ca255423a40cba0f60364000907901961cb483a80351d1e022c03b805a81b3000483c8453055a41d2065c5b50195023e00090790b7a40f42da808f019741ec00090790ffe201484091d720e1023e05b907f0002135c26e809d0a5e079451d83bf0f2e2d32044c03520ea02240659072811300d483a800120f2117402fc4c302d5013601a848520e900d60009079086a0134839816b099e158c000907920f600d402dc80520e100d683d800120f2017c2de903d0b6a016c026907300f206ac01a827b103605f201ac37520f6000483c8df10ffe420438080310b46363c22b8185210a20a401a859480bf42140c08055009a41cc02d80632102000483c805f0afe3fdc024810b01fa03c404e8f0b1f02146c6e69329119601d60a080e080bf000483c83310ffe24d483d92f108de1c5402f4063800241e438080310aee0cc449a92f108de1c3c38a907b00bf1e2c83f40318f6e00c4463405b809a41cc000907921061fe483d84cf02d50136000846d00f2111c27381dd09c500c617887de8003063483d80310002136c26084cd1d1e41d4839870f00aa1b8c026818104ce3d2a026c18d20f600c400084db1d1e133483984c120ea0154026802b80561b8c7a580b710ca13d4125404d8062000426d8e8f01fa03c40ca818b1e1605c47c0400f8aba02da000c04d00b600c400786190c4a02740c6907b09aa132402b907320ea018c371870f06fa11d4785895712aa0cfc050926701ca097482d80010b35016e0c6907b0062013426490750e1e1354839800f0c32015c312809d00b60cfc02f405b831a41ec018804d09aa41cc37184c920ea) (q (ReplayFast.packedGroup 6 0x211404b83a504b1023e79f80cf1eb102267518cc1221501fe21a80cf1d3901f618f829f1642116c88b406b80061592026c04d17a9016642583f90859013604986b51196009c15880c9108a3cc2001c003012601342b18845082e49dc1b740038ac6157c02c8003041a02dc02d80e10c3a05040514003a66a000c07040598ac62f52026c563009a2f5402680590ac6157c99a804f01c10136035874b00d60e9404980590e7e01342b1855f01920ac47948f1f00fa1e443ce8f2d1e561c2c36f8805100211d47938f2f12ba136c26684c126e20a0472f8f211e4629840cd8f0680fb024c1e2806b908a158c0a3880b0126016439f804d0abe01ac3e8877f033a22bc6c782ce80d7038c1278fb280b3232c2b1801d266901362b1804d004e0bcc36b9334809b158c2af8027124e02da019cdc51b3d00c6018828280432f4417d8bcc8033030c3ac400f801e0e4c013400f804e00540b7802105e6013408480f70206003c019807d0ac201fc00c8e591bba01ac02c8e61015a116c734406b8ac20bcc035908903ae121c2b8407fa4860f2477c8ef5055a033c77d84731de501f687f92431bbd01d6770845b1d7d01ae2b082e280b3398473180cf1ccd0136013801502de0134155804d1bba0134010805902960134010802700b24c8c07182f3002a05bc995828700d60ecc3b6832280b300e4525404d804e00540b78021009a01dc01c8091018a158402c806500ce01f47ea8f9d1f723df4227807480fb01a4031806500ce01f47bd8fcb019e16f47df827d013e0e2203ec425089e3de47cd8fb500eb0d6c64b406380c601d47eb84251f9d01d61f382ad1f95018e7ea8fcd02ca3f7a030c0611f823f345908fde80c301847de845b1f9d018606782ad1f85013607b804c80b30d34100404d804e00540b78021009a043402c8561018a0184031845d086a0fa47de92a91f85018e7e0839d19823f7c9548fcc80c326940b486bf254601847ef90bb1f99018621a83e91f9d01667ea845d086a0fa47df8fcb27e23f5a026c0211cf2009c00a816f05e6043c0078e770ac200cc06480c50c9a0a1c73a82e9019e0f2c15c8e72802b009c01082f3021203dc081810f0bf20184026801500ea01f403f81c51cee3ea41d680630f460162031c0630ac2031203fc077007228f203ec0891cb101d600a85f9021e040c07b8109004201d472c8ef91dee01dc26e91611de101d6013810901ee043c030801505e6023c03e4015804e0054013804d0042293c06f80a701c610549918ddd259217e4081810905e6490c20c80191bbe06fc731856102fe033c0388e60809b00840138061009a0bcc07192c91bba105492481b502a5013602680610bf2043c08180f70212009c179807500fe023e01385f905e6022603b8f0c80ff396403ece770aba20b40644075821e040c07b8109004e0bcc010905f1cb239dc7d480631e1a1e8c1d680598ac21e6402c80c880c739ec156845b1cea39cc42782d310aa1eb2026c061004e004c003804d174a054a030ce51004d017e02f8f3d16423d1202fc2ad08b63ce2021ce110085013601380210369009e179802700ba0bcc36b802680430084312861d00b62f5401086250c3a016c02f4021804201342fb805f85e601761ca836e809b186c026805b808e007a026c02105e601340dd8f0c809b043c08180f70212008430d862105e6213c02d804d00ba158402f8e591bba01bc2328e631642398202fc2a9018a0aac9528e73164239d202ecddf1cee1ecc42a81a480b7213c02d8ddf1cee038c05082ff0ddd016e3c6850c80b317441fa83d50579013673d8e6900b23b32010c021004e188430d816f006a043c08180f70212016c72c8e770552158473982fb0099016e13e816f005201bc1b08ec11cc601662b082aa804f009c00ecbd5003a015607082af009d009e02a802700ea2f5202ac00f02de0d34019ce0d03e22e02018c34d18ed0086018816f004211fa018c021036e009e5ea800f01c248bc5e583cc8043009c010827d008e2f52010c08500fe07bc09c812100422f5402780bb07c5009e01380310c3609f40b780531e3a00ca029c3610051013624a8137048900d6197848c806703dc3548fd280530f740fe80288063009c30d827d02de01fc0dd92a501ee043c7db8fcb06c210841ee802983e22f3a013c34d01c5006e1d78076803304240818e66801f0be4103800f042a0d345bd400f82de37a2001c2f1079a48ba000c001001e09d4001400f800601dc04a40038006111421a91150f46446a001ce9f084a000a000c72300024fc423b800f088a117488487a32225003e74e83c1000700647504001800209d412f80031d32003c74e83c11d4209d400cc7a31d59003e0078ea10032215475381331ce2006c754878b1d59006e299871700b20b2c4be4019801e1c8c1ab80f2801f2694056878d0f32397c7388ea91d4e08944a880588007097c222800f00061e8c8664003801e117422280030f464422001c00100521c8c10986f70f161e8c3cb912322421c5c3a186eb0032011423384f502663e9c02c889f12c2224c0018757044e1ed440587c506421f6c89240199e4a03a41ab8fa6801f11742229113225226940568f3101d23eca000c00120f20064747800f07d2111412b907a801f006c00c8e8f000241e40d0800e80370064747800120f2) (ReplayFast.packedGroup 6 0x72e21f801c838b0b6400e41bf87fe00720dcc327003906de397801c836b213400e41ab841200720d2c7470039068e163801c834326fc00e419d86d600720cdc3eb003906662db801c83233c4c00e418f996e00720c6cbd900390626a18801c830b3c2400e4183845a00720bfc263003905f6481801c82e7169400e4171995200720b6c719003905a6286801c82c31a3400e415d8d3e00720adc69d00390566309801c82ab188400e41538c3e00720a3c66d003904ce312801c8263210c00e412b908e0072094c5610039049e359801c820f1ac400e40fb8d5e0072070c6a90039036e351801c81a719cc00e40c78ce20072061c66f003902f6347801c81631c8c9c7835705d9029e35f943281130d3400e407f841a056a036c4e706910176044805d00fe441a02ec08900fe117474f40279dce479c21591c8803b029c061801d00da080c02e8026814f007403686d6813f0fa488c402786be02dc013812b0695009e05b8027001a055413b880903960fbc0f280d303fa0b7c04f88450666105c3e880a718820a341a382b70ee6103c17b8de0806706a401940a5812641a2051c495092101360b980a3009a029406381c2814b028c058404d814602c4052804c81470d8c02681730d1a186c35380bd01461ce435c894f044600ec448864f039e015407040bd86c60134353861b02e6070c1d183a70f46038420180bd0c3606fc34682230692193c33281ce817b186c0b981bf03860e8c1d380e1080637fc169877681770fa422e91a280eb01d476d40b58c3602c630b80268153456c1c4914881470ea403b404d82e61fbc1cb8403009901ae09980ba80ab0e9c0a8404b812610c2010c61b093500765ea801d05ad0036010834d083a0034182884524ee02a2006c021069a012c001800d00d619d40518055015307c406140a3869a0a44054404b80420d3499a834d108a41dc35a40218146158442180b5004214340938093082e232c1f590e700960344058404b8ac205b404980e303e204a408180b301d62f943e687dd1f5d008605a80a301c615840018ae301a200d40fe81f102d200a40a986950042198427780fb03220acc06d8107009602f430d84891f81041e0c88809006a072c5d787cd020e09f430d84890fba3f92083c569086e0a4a07dc0d11086000c33881f5127e02f6397827d06c23ef205ac0a30ac2210c17740b183ee02da051c003001a07c4061857902f60b5a031d11b1642444a027cc3b043d011e5a98440804f011c20b8093108a439c027880b009a026ca0683f701860e14115824303e202c40ed400d808e105c049884521ce011c026804f1016018c31384170126009c0bd800c804f009c924837f0879011e026804680c7013405e405982ba46740ac8eda801b0dfc314800d059207fc1c6404f80b2051c027852d016a2f52027c04f00b2232c16e40598146051c027836900b209cc16e809305ce0dfc3ee829d03720814069834101c60bdc7d74059883609fc02682f10262041c3bf80e3049e058403181710ed21d8c17e878908660c7441b86490f8203ec314805903dd05c63d9887300da2f52031d35f0c4e018a0b0c78f0f0621cc10e8bd48147013c1b4800300d6028c82186e917a9028e0268627028e013c1b4827f26be0c2404d82dd040a10dc04982e706c20dfc3ee91bc809f013420f804797aa09f40239334809b01340a38363107a0a941b4404d809a028c0b080c3003b4cd400e804e82c3028c0e98bd48147013420b809301450136405817102f61a441ef82c107ca013442280930fba0dfc0b0817b0536038c013824f1f5d05ee42280931bb105c616b8bd482d719b430f859f0b1e16742d8415181263c32027c15102d6013c4658de882d70ff499a940d01264cd20a8c2af266a024c157933507fa50320a1c14302a105a60fe8244817702ec8c840cfa226446c067913482c7465486091b91fc239bc877415d82ba10d422e918682bb3b240678ebe82b333048df4153983607c45d1415182a24632044c089222d04ee2ee887c8003000409d8f2682a346bc6608ece829f41440c58ece81330264664414b907e0e820a1c143080e10ac75e4143a302112476341418f9e0b44073c6bf01ce00449514139862a0eea09bced7085646e2099c133080e10ac75f41339d9211248c3412da3b6112476e411d823a0e74767412181b61d545e6411588162ee2087c10f022a0ab485d8ed6822b3b1c1f491b8821f3b748f584352381043677391c91982469a085c1091dae3af422d8edc821304248ca83e9233d04261ce845d23d504160828ec71dae033c75e4105820a465421a9180820b117466091b881e71124222919481e336441a98e110e81039e360845f0905039609681950306397206cc0d9032a060c74640d9880a3fd206ac2fb2339032e304877681872f5404980cb01aa0a2c0618b69045e41a419c80d903f2232c06d81fb01960c941898809081a0de4211830281b30c0c161825503ee0a2c06ac3950429032e0498215074a507a05ac093043902c605880b50605030e1928159060500363ee800d029e40ba05dced3198246d2053c321266a08dc051c84521cd028605b8903013f024c422809f051a079414a80a3068e0d7c23e80a08147029c05182b6814f0ad412c40a3813e0a340f2829506260e44581835e8143076415b409f8126)))) (q (q (ReplayFast.packedGroup 6 0x3a3205fc70103e6119c0048007113625a40f340bb8186143c09d40a9854608842df8e8c814f00bc3ff8ed6805f029c2ec802f1d26036405d402f814e05645728e950dca176474685d7000a172c0b080af0a3e39ac9c7802f1d3600b444f8893044e0c843f98ee327760dc2053c0bf0b3a03547714051815201ec028409d82821732028cb8307d201448e8809d113601bc28d8fe101d23d6a04ec3e9170601448e880af02c202740a3856b0caa143c07384670012001c4b4409d84b64e3c87782a91eb605842da80af0186143c32a85dd0bbe00148298365005a228c9ab877501d240b47f08049014e0d5a028cb83015e02ec04380c701d616d40ac85d70bb22b940029051013a1cac9c780510dca43ac1b2802d113e228c4499357044e1dd40b383212056044c45b40eb815e02ec04380bf0b3a478c06ac5311ec502fe95280bf26bd031e05a8155031e4a9405fc6bf048d02ee05b8155016a173a043c0db02b6143c04386550b964a949af80131c3902a65c187330212463407091a6810b02148cf8ebd21764602042c085073a2c84763409fa096062c75e409989aa13e201ec03d12c9024604d80c7054502068e28b831d9100e60408038811703840864087828e056c9844085a382330476e4081810210d404f40819d3e0ab4752407588c6119436186c1001611a403a407981c20baa03bc161028e4ad203ac15b01b6002400384831c45019603a80bb23e60e748ce404382aa054c0d181b2807b00245ed403b8012083a01cd12b1d4642ec88b4033852e075c04c402b8b22118c27c84650d7e020c0f0402182c2051c3b7401d8762037200dc161016a071400d80330116021405a846708ca00ac010401b803a00cc01c8161016a071405a90590076006c0b0816f007a022c0dc80348077058405a803d011606e40214035814600d417d803a807f028c01a820101a900f604580b502c215ac09781a9023100e605a80390ad604bc0d488ba807300cc82c8033011602d40b0816f007a00d48be82fb038a028a00ec2090066022c0b080b50e7609b413a905903721e8c0b7813d02e6077c00e88c703520d4c01c803a807b05bc100403b8fba080405f9198807300d405f90270afa46f2019c0b5007200cc1024039816a05840328069030e190c09880fa806700fc0198077016a06040408087007200ec0e0803d00f2403c8069011027a116c80940798b6a01e439980910bc602a48a687f922a502a611e8f3501d6490c7dc407980f2178c8a4819322b101e603c9149027a453a03cc5b500f204f43d181de80f305c4048916b05a615f40b48034807b02d403b80810076070401c8171010e01342a2803f0066058403c85b5030200f42d985e3027a03c40548135032243cc5bf8b8906ba15f48f84191832207542be8f58826b08f409a81d50ff63d8209acb8905f607145c240a982e204d440290db067a02a48cd413582e24684230849321ba23ac1ae81ac81e304d40d2845b203a03c47ff41a5a06203c48014135a06a4014078c35d17ee07c45bf40a986ba2dfa01ec077007600e4043804d007a151401f803302c202d403c80a9091604d407890a71ff2064e2be800d180103c60b080b5007e00cc043803900760134054848b02e2064c80081a501e212045bf832b036a0d7481389c320510696810844b0321064e1948161016a01e403b803f006615140438039007a00ec02680a9091604d407881d51e8a15f40c8c1f1180103c603b803b007205c401e808702c202d42408b7d036a03c209ac73302e2405c79c909708c2435c0ea832911d606b42408b7d06ba06d41a989c3230902a601d803902e2021c01f8033016a02a402f8805204207540068b5e815345fc8db90231e8e15f40ea8b88812345248ac915b047a403a040c003012100ce0b080b5028e05b42b5875f0b5604bc0198090807f058405a803f02da1d7c6fb403f807e0204382819103a1020610b803f00ee01e40409087015201341098091032612f4033904120c207ac09a40a982c202d410b8389010242a485381a50dc21ffc855408182c202d410b844700ee02048ac80a903f6069437087ff22b907ee22380b5042e01dc0549159007e292c1f38fb522ae0aa40758f3281030e2410b803f043a020402682131496024425e8fcf00ce413c0f590e5026b0d6c5fb4081843a04d41c48161016a085c03b8081034a07ec37081a906a6470c10c9022843b201409ac389016a085c01f91b7043e40840d48187026a1344913821c843f058405a8217071246dc01f8077024628f40d286e1043b20048de42198652432210bc03f00d212fc04842159fbe04f47e642138012004404842118ad604ba107cbdb0ca9082e7f38ff10ffe3faa104c0b5040b04c40934201889600d20f3c1610b29010e23b84590085008645d856b0352079a00ec021003907fe6fd801c80ab015400e40d181a200720a5c14b003905460a8801c809f013c00e41fd874200720dec1bd003905ae0b5801c83f7125c00e41f984de00720fac49b003907be1c9801c83d30b8400e41e788f20072097c12f0039015e02b801c83cb08ec00e40ff81fe00720f1c36d0039077e0f4801c83bb0f8400e41db84820072038c0710039008e011801c83b30e6c00e41d3878600720e8c373003904d609a801c839f24fc00e41b3836600720b7c16f0039) (ReplayFast.packedGroup 6 0x8e06884f88037000400d827d0126015400a8038803710e400d80010032016c0119059001a0f72011c00d17fd006e1b08131237d0066005820480231c94124874106021bca000c161016a071400081ef002207340698023058a013c0e5803d227601da008c001016a07bc0b080250262022400c8011005207fc00680490581004600081ef004a07cc05a8591026213e423280891b06082c003804d02ea4b3c714814b00323e5c171827b002220c43d58367001a023437f87c7003500a623280071c52164427c8c77061e07b416987ac804b04c40b9401b9cda3d7c1f48f66803338a47cb82e302ae0afc008d3f70f2a00aa000c011026207bc00080b500c900460008209025202d40f7801b08da00443d4802500f9004605a81ef041204a400881f903ea06bc0a8803e80030824094801103de02d40b087a30f1a07e4000813d03ea06e40ef81a9035e270c0a8883907a6006401a4001816a07bc10487a300b202d40f782090f4607e43d3878d0f3204a4008938f015a4aac42c80b1018a07a40de81c304d637fc1d683af03ae31dc0004011816a08440a281470ad616a40f7816100220ed401b83bc802302d40f78161005206e40084029842222ec1f8806c802302d41088145028e15ac2d486cb03de058423b92a30076045c008807302524bb416d85dc804b11b408180f700c206fc02f808e802f35f43d38896801705f4022802900a2005c098804b0016009200bc133002d014605a8133036d00a605a81330052015482c8599034100a605a81331f0a06040f28045026201ac0998131016a09f47c2818103ca016c0aa8028804b011409981310049002e099800b0f2a28aa025c13302aa01440be87d6808b02d402d813302aa06ec0a8827d008a03840948099078e00a6006808d014600a417d8361230d012609486ff0335011609880450376054405a805b0266113c0144045816a06ec0a8827d00b604cc0e9815100a646d2011c02300b5010e2049442807b01140248170807700ec01e8e4308ba389a01ec3e9073a389201dcd891b0e116c6c0402f8d2a0834103828902de1422013c5ef0256049c07f81e300060034221838f096601dc04d40058c5600140aa8153012a009c00b815302b206da013c0bd02b2054c0a3813103121e340ee88bd0b31005e03c8016800b04c4021812902a6055404a800502b202842ce859f03320b8c013815b0b1e051c049800d12da012c1e88655007a032437f80e50336030483187ac804f02842098db9076e05e408f40058b3e163c2ce815502a602540a3804302b6009c01d82e3005e0eec1dc81390af20d541e88655007a001405b820d040604845eb403b8086167c0aa851b24de2b8a017c59f02aa054c04a80b702d605da013c15b0b1e16740a383db03fa20844b283d1007500960138081004a10ac7704027a3c246d485d8ed2804b0594040401986a20d4c1fd815e800b00640178025000a050c057806f085610d48e8802702ba015c1534027800a0094013406f803200bc0128005028646bc2228137274a40940ca817d03c9015e02290630eb2071c28f401980ae3b9c0128ec7000a3b3c2128137005e050c057815d046a011400c4057804a00140a1802f0b22051c0c4402f800a00940178ec71d9e059476e402f805e2e0c21591c0805f476c85d91ae800b00940578005005e043c04280570252002c05b402d81b6056c74980490b3e146c28781250caa1b0c016811b016a11a202bc0db02b602bc0c0819500ae3a4c2cf851b0a1e00b432a400b8252036c0ad80b502aa118c23286c30d820024005834280af40cc85d902480a304a405a8155055201d2017c025005e022c082402f804a001407e89a51e9210d47ad80e11edd00160948051004a00bc0878105134a39ac37b8ed71d8e418c2c8800512ee09c475380ed1bba39f2002c147000a06742dd82a280a30094017810f020a04a41eb819e805f0384773402d8092046c4b8814c804b0094223802d021600bc0708ee7073a0384902402f805a009408e812c805b0094391938f10b20d5c0168057005e01440c7878b0f4a0bb414480f9029d01460288ecf08ba474202bc7a30059014622380f3047d00be73e84491fb100b67c281610e460d5c95480af04d205cc01680fb039e172c083802d000e004432a812909061d3c89d80c50d8218c43a085c9081100b606980c301890096038802f00a2020c02b938f21ee02bc04e80c70dce14c482b800506ca00b444f88a311264d5c03785b502c2172c0ac87750a3e2b948198f65218a0e1c01286dd0d7e089c9518321081101be04e80af010e476c03780f51fd102769c790f7018602bc8f5844523b6143c05d8005013a088415185bf20ad027605785b502c219542ef905706ca00b445193570eea1fd4819892f2401015e0418071015e3e1495480070eb2015c287816c810701c4094802f233e1c8c1ab8fc500a203d48c64071805e01440578071233e3e1442c809d231a020c079409d8f46469a038c89b02c202740388009000e4a8c4b486bf08c616540ec4083816a027c05b4051805e3af476e86f70e460144041846680a31c8c37b80af1f0a4aa41ab80071cfa50cc02b850f0a263b3c0778e6a805f02bc0288ebd005e3b5c1f38ecf014e3b8c4978e89017e030c28780bb271e001474d80a90b6a058432a85df121a)) (q (ReplayFast.packedGroup 5 0x4c409380038112000409480b7041a000c0008129016e072400b801501a60024006801b19021004023806700d2004417980e3188a306c0038fcd1c260d843c6801f00320182003c01b001200346408185189a31140948c430006000405b81c9002e00540698401008e019c03480070026383400882f300f60734071854501c218c43938123005a02ac00e8c4700860bec06b87c704521ccc7e3894304f100760a481730b4230a400f87c906c23f4200bc0110006000409480b700f6038c0e48016803704ac0088003000204a405b807b01c6006c04a8e808037005400482f307ee04ac21883d502fe066402080970022000c0008129016e01ec071812900060004740895b04ea152415c8feb1fa62c847e4401181ee002600a8009000204a405b80a50036009c0bf8199008204ac0498097001a000c03d81cd226a004401680950a9209d4031913c80370024049812b11a5002600681290036310c34a8003000202dc03d80150a8a07240048399032e30a41fe85790306311c05582fb0222033443740098252003400d8695002a038c00e8009189a1e8431c8bcb03560d147d0401d8006000409480b70392003400d8c430d2a007403d801501a615140c286310e4e313409180ab0cce0444436886f10e2244446d8881079e069c17d81310042311c03f817303b5008609880bd0006032c45e81db0ee602e200ec00d188a006e0008129020100560008129002a02da00cc4f902b2008200ac1f70029005e73c80e11d01005600b80150f2a000438e8ae2802b000400a40178252000437f819b002b05a4571401181c200bc07b80931d59003e0078ae28017000c007800b026205ec20b80930112000c0be85d10192038c87f400f81a60622005c00115c500266228c4318160acc60d400183de002c00c800100361e640488019003604a400790630012001c06f89a508e6151421c8016801f000400c801b1f0a1e9c02d8439002a003c0299116801f003c00a80290032006c3d387990002016c0948031004a06c406e80110de6075c09f8741043608c2007c029001e008a00ac0010032006c7c287a700aa007400a805c8053416421c80010032006c7c287a70f1a1e6402d8129004a09b4130802b019200cc05983d91e4e3d6c7ae80291e3100ae00d802504c209b421c800100323e143d3878d0f321e8c39981290522075c0df80cf02c603dc7f182151f3a00a63a1836112750096000801900363e143d180588047000400c801b1f0a1e9c3d180ce803700040db801a803b00740a8401b8036006409480230112038c03080f700320224071800d004a01f40308093005d009600c801b0252) (q (ReplayFast.packedGroup 2 0x41c06180b7040602f4001800f0256041c0028f730012051c18c80d30756024c0069145017a000c007812b020e051c0028f730756030c00480d30632003411988cb01910016003800f012604ac04b8001001650340d080050fde1142007c0030002003a002c0010009003608a87c90c150026001818c800f) (ReplayFast.packedGroup 0 0x17a0004001800f0256)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33872 : (runProg 6 (evenMask 217) (s33872,get4 s33872 0) p33872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 57] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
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
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h64 h79 h80 h103 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s33872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 Z3067 60),Z7218,(R u1 Z3 1)⟩,⟨(R u16 Z787 16),(R Z4210 u79 79),Z7834,(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),(R (R Z5201 u20 20) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2253,Z6382,Z2253,Z2253⟩⟩,⟨⟨Z176,Z3434,Z7509,Z176⟩,⟨Z1041,Z4463,Z1041,Z1041⟩,⟨(R Z1814 u103 103),(R Z5329 u20 20),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2383 45),(R Z6747 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u8 Z366 8),Z3654,Z7637,(R u8 Z366 8)⟩,⟨(R u120 Z1231 120),(R Z4926 u79 79),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1943,Z5567,Z1943,Z1943⟩,⟨(R u113 Z2556 113),Z6898,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z565,Z3874,Z7736,Z565⟩,⟨Z1408,(R Z5077 u20 20),Z1408,Z1408⟩,⟨Z2154,Z5990,Z2154,Z2154⟩,⟨(R u127 Z2831 127),Z7083,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3207 u125 125),Z7258,(R u65 Z34 65)⟩,⟨(R Z904 u20 20),(R Z4246 u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u16 Z1623 16),(R Z5228 u79 79),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2281,Z6534,Z2281,Z2281⟩⟩,⟨⟨(R u65 Z221 65),Z3501,Z7529,(R u65 Z221 65)⟩,⟨Z1117,Z4531,Z1117,Z1117⟩,⟨Z1831,(R Z5368 u20 20),Z1831,Z1831⟩,⟨Z2469,Z6821,Z2469,Z2469⟩⟩,⟨⟨Z455,Z3708,Z7662,Z455⟩,⟨Z1307,Z4957,Z1307,Z1307⟩,⟨Z1969,Z5632,Z1969,Z1969⟩,⟨(R u113 Z2603 113),Z6972,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 Z583 16),Z4071,Z7757,(R u16 Z583 16)⟩,⟨Z1441,Z5103,Z1441,Z1441⟩,⟨Z2178,Z6058,Z2178,Z2178⟩,⟨(R u120 Z2882 120),Z7107,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3294 127),Z7311,(R u65 Z66 65)⟩,⟨Z970,Z4318,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5258 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2313 109),(R Z6627 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z293,Z3564,Z7547,Z293⟩,⟨Z1147,Z4595,Z1147,Z1147⟩,⟨Z1849,Z5436,Z1849,Z1849⟩,⟨(R u113 Z2507 113),Z6848,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3738,Z7680,Z497⟩,⟨Z1347,Z5006,Z1347,Z1347⟩,⟨Z2002,(R Z5717 u103 103),Z2002,Z2002⟩,⟨(R Z2678 u124 124),(R Z7000 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4126 u20 20),Z7782,(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5130 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2209,Z6118,Z2209,Z2209⟩,⟨(R Z2942 u125 125),Z7130,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3339,Z7492,(R u1 Z104 1)⟩,⟨Z1025,Z4384,Z1025,Z1025⟩,⟨Z1756,(R Z5283 u79 79),Z1756,Z1756⟩,⟨(R u45 Z2334 45),Z6721,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3614,Z7597,(R (R Z349 u72 72) u103 103)⟩,⟨Z1186,Z4703,Z1186,Z1186⟩,⟨Z1865,Z5501,Z1865,Z1865⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z531,Z3811,Z7705,Z531⟩,⟨Z1374,(R Z5058 u79 79),Z1374,Z1374⟩,⟨(R u120 Z2070 120),Z5781,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2769,Z7020,Z2769,Z2769⟩⟩,⟨⟨(R Z718 u80 80),Z4156,(R Z7807 u64 64),(R Z718 u80 80)⟩,⟨Z1500,Z5159,Z1500,Z1500⟩,⟨Z2232,Z6202,Z2232,Z2232⟩,⟨(R Z2998 u124 124),Z7153,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 (R u29 Z3115 29) 45),Z7235,(R u65 Z20 65)⟩,⟨(R u16 (R u8 Z792 8) 16),(R Z4215 u79 79),(R Z7841 u64 64),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1555 29),(R Z5209 u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u60 Z2258 60),Z6418,(R u60 Z2258 60),(R u60 Z2258 60)⟩⟩,⟨⟨Z183,Z3463,Z7514,Z183⟩,⟨(R u93 Z1076 93),Z4514,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R Z5335 u20 20),Z1819,Z1819⟩,⟨(R u45 Z2395 45),Z6759,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3674,Z7644,(R u16 (R u8 Z370 8) 16)⟩,⟨(R u120 Z1240 120),(R Z4930 u79 79),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1948,Z5593,Z1948,Z1948⟩,⟨Z2575,Z6918,Z2575,Z2575⟩⟩,⟨⟨Z569,Z3878,Z7741,Z569⟩,⟨Z1412,(R Z5081 u20 20),Z1412,Z1412⟩,⟨Z2159,Z6006,Z2159,Z2159⟩,⟨(R u120 Z2870 120),Z7087,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3243 127),Z7263,(R u1 Z38 1)⟩,⟨Z920,(R Z4258 u20 20),Z920,Z920⟩,⟨Z1650,(R Z5236 u79 79),Z1650,Z1650⟩,⟨(R Z2291 u124 124),Z6550,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z244,Z3528,Z7533,Z244⟩,⟨Z1131,Z4536,Z1131,Z1131⟩,⟨Z1835,(R (R Z5391 u20 20) u103 103),Z1835,Z1835⟩,⟨Z2478,Z6825,Z2478,Z2478⟩⟩,⟨⟨Z472,Z3715,(R Z7666 u64 64),Z472⟩,⟨Z1321,(R Z4971 u103 103),Z1321,Z1321⟩,⟨Z1974,Z5653,Z1974,Z1974⟩,⟨(R u113 Z2613 113),Z6976,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z593,Z4080,(R Z7767 u64 64),Z593⟩,⟨Z1447,Z5109,Z1447,Z1447⟩,⟨Z2183,Z6074,Z2183,Z2183⟩,⟨(R u120 Z2886 120),Z7111,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u120 Z3304 120),(R Z7342 u64 64),(R u65 Z70 65)⟩,⟨Z985,Z4328,Z985,Z985⟩,⟨Z1723,(R Z5262 u79 79),Z1723,Z1723⟩,⟨(R u109 Z2318 109),Z6654,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3572,Z7559,(R Z297 u72 72)⟩,⟨Z1158,(R Z4627 u103 103),Z1158,Z1158⟩,⟨Z1853,Z5455,Z1853,Z1853⟩,⟨(R u113 Z2511 113),(R Z6855 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z504,Z3759,Z7688,Z504⟩,⟨Z1352,(R Z5013 u103 103),Z1352,Z1352⟩,⟨Z2032,(R Z5726 u103 103),Z2032,Z2032⟩,⟨(R u113 Z2714 113),Z7004,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4132,(R Z7790 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5136,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2215,Z6138,Z2215,Z2215⟩,⟨(R u60 Z2959 60),(R Z7136 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,Z7497,(R u65 Z118 65)⟩,⟨Z1029,Z4395,Z1029,Z1029⟩,⟨Z1762,(R (R Z5290 u79 79) u103 103),Z1762,Z1762⟩,⟨(R u45 Z2338 45),Z6725,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z354 8),Z3632,Z7605,(R u8 Z354 8)⟩,⟨Z1195,Z4907,Z1195,Z1195⟩,⟨Z1869,Z5527,Z1869,Z1869⟩,⟨(R u49 Z2528 49),(R Z6882 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z537,Z3820,(R Z7711 u64 64),Z537⟩,⟨Z1388,(R Z5062 u79 79),Z1388,Z1388⟩,⟨(R u45 Z2084 45),Z5838,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2774 120),(R Z7026 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z722,Z4170,(R Z7816 u64 64),Z722⟩,⟨(R u29 Z1505 29),Z5173,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2238,Z6238,Z2238,Z2238⟩,⟨(R u127 Z3038 127),Z7158,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3181 u64 64),Z7241,(R u65 Z24 65)⟩,⟨(R u16 (R u8 Z797 8) 16),(R (R Z4223 u79 79) u103 103),(R Z7848 u64 64),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1567 29),(R (R Z5214 u79 79) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2264,Z6454,Z2264,Z2264⟩⟩,⟨⟨(R Z190 u72 72),Z3488,Z7519,(R Z190 u72 72)⟩,⟨Z1095,Z4519,Z1095,Z1095⟩,⟨Z1823,(R Z5347 u20 20),Z1823,Z1823⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6797,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z376 8),Z3680,Z7649,(R u8 Z376 8)⟩,⟨Z1254,(R Z4939 u20 20),Z1254,Z1254⟩,⟨Z1954,Z5601,Z1954,Z1954⟩,⟨(R u49 Z2579 49),Z6956,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z573,Z4051,(R Z7747 u64 64),Z573⟩,⟨(R u60 Z1417 60),Z5091,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2165,Z6022,Z2165,Z2165⟩,⟨(R u120 Z2874 120),Z7091,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3255 127),Z7276,(R u1 Z42 1)⟩,⟨Z933,(R Z4276 u20 20),Z933,Z933⟩,⟨(R Z1656 u80 80),(R Z5240 u79 79),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u45 Z2298 45),Z6570,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3534,Z7539,(R u8 Z261 8)⟩,⟨Z1137,Z4555,Z1137,Z1137⟩,⟨Z1839,(R Z5406 u20 20),Z1839,Z1839⟩,⟨(R Z2485 u80 80),Z6836,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z481,Z3721,Z7670,Z481⟩,⟨Z1329,Z4986,Z1329,Z1329⟩,⟨Z1984,Z5688,Z1984,Z1984⟩,⟨(R u113 Z2617 113),(R Z6981 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z600,Z4099,Z7772,Z600⟩,⟨Z1456,Z5118,Z1456,Z1456⟩,⟨Z2187,Z6090,Z2187,Z2187⟩,⟨(R u120 Z2891 120),Z7116,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3317,Z7372,(R u1 Z90 1)⟩,⟨Z1017,(R Z4338 u103 103),Z1017,Z1017⟩,⟨Z1735,(R (R Z5269 u79 79) u103 103),Z1735,Z1735⟩,⟨(R u109 Z2324 109),Z6681,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u8 Z308 8),Z3581,Z7573,(R u8 Z308 8)⟩,⟨Z1175,Z4655,Z1175,Z1175⟩,⟨Z1857,Z5464,Z1857,Z1857⟩,⟨(R u113 Z2515 113),Z6860,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z509,Z3765,Z7694,Z509⟩,⟨Z1356,Z5024,Z1356,Z1356⟩,⟨(R u8 Z2039 8),Z5733,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2731 u125 125),Z7011,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4139,Z7798,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1487 93),Z5141,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2220,Z6154,Z2220,Z2220⟩,⟨Z2979,Z7142,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,Z7501,(R u65 Z128 65)⟩,⟨Z1033,Z4416,Z1033,Z1033⟩,⟨Z1786,(R Z5298 u79 79),Z1786,Z1786⟩,⟨(R u109 Z2358 109),Z6736,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3641,Z7614,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1199,(R Z4913 u103 103),Z1199,Z1199⟩,⟨(R u109 Z1906 109),Z5536,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2532 49),Z6890,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z547,Z3830,Z7720,Z547⟩,⟨Z1394,(R Z5066 u79 79),Z1394,Z1394⟩,⟨(R u109 Z2122 109),Z5935,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2785,(R Z7035 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z4190 u20 20) u79 79),Z7821,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1510 29),Z5185,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2243,Z6354,Z2243,Z2243⟩,⟨(R Z3049 u124 124),(R Z7171 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3196,Z7250,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4231 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5222 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2273,Z6470,Z2273,Z2273⟩⟩,⟨⟨Z194,Z3495,Z7523,Z194⟩,⟨Z1108,Z4526,Z1108,Z1108⟩,⟨Z1827,(R Z5357 u20 20),Z1827,Z1827⟩,⟨(R u16 Z2453 16),Z6806,(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R u65 Z440 65),Z3688,Z7654,(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),(R Z4945 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1962,(R Z5609 u103 103),Z1962,Z1962⟩,⟨(R u49 Z2589 49),Z6964,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z578 16),(R Z4056 u79 79),Z7751,(R u16 Z578 16)⟩,⟨(R u60 Z1429 60),Z5095,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2174,Z6038,Z2174,Z2174⟩,⟨(R u120 Z2878 120),Z7095,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R Z3261 u125 125) 127),(R Z7291 u64 64),(R u65 Z62 65)⟩,⟨(R Z959 u20 20),(R Z4306 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5247 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2303 45),(R Z6599 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z281,Z3545,Z7543,Z281⟩,⟨Z1143,Z4571,Z1143,Z1143⟩,⟨Z1845,Z5425,Z1845,Z1845⟩,⟨(R u49 Z2491 49),Z6841,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z488,Z3729,Z7675,Z488⟩,⟨Z1337,Z5002,Z1337,Z1337⟩,⟨Z1996,Z5710,Z1996,Z1996⟩,⟨(R u120 Z2666 120),Z6992,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z607,Z4115,Z7777,Z607⟩,⟨(R Z1464 u124 124),Z5125,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2196,Z6106,Z2196,Z2196⟩,⟨(R u113 Z2927 113),Z7121,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3326,Z7390,(R u1 Z100 1)⟩,⟨Z1021,Z4352,Z1021,Z1021⟩,⟨Z1750,(R Z5275 u79 79),Z1750,Z1750⟩,⟨(R u45 Z2330 45),Z6713,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z315,Z3594,Z7589,Z315⟩,⟨Z1180,Z4675,Z1180,Z1180⟩,⟨Z1861,Z5475,Z1861,Z1861⟩,⟨(R u113 Z2519 113),Z6866,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z518,Z3795,Z7698,Z518⟩,⟨Z1360,Z5037,Z1360,Z1360⟩,⟨(R u8 Z2048 8),Z5745,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2757 u56 56),Z7016,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z684 16),Z4148,(R Z7802 u64 64),(R u16 Z684 16)⟩,⟨(R u93 Z1493 93),(R Z5149 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2224,Z6178,Z2224,Z2224⟩,⟨(R Z2993 u124 124),Z7147,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z7505,Z141⟩,⟨Z1037,Z4443,Z1037,Z1037⟩,⟨Z1799,(R Z5316 u20 20),Z1799,Z1799⟩,⟨(R u109 Z2362 109),Z6741,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3647,Z7621,(R u16 (R u8 Z362 8) 16)⟩,⟨(R u8 Z1209 8),Z4919,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1931,Z5554,Z1931,Z1931⟩,⟨(R u113 Z2552 113),Z6894,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z561 u79 79),Z3864,(R Z7731 u64 64),(R Z561 u79 79)⟩,⟨Z1402,(R Z5073 u20 20),Z1402,Z1402⟩,⟨Z2145,Z5966,Z2145,Z2145⟩,⟨(R (R Z2812 u56 56) u63 63),Z7059,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4196 u79 79),(R Z7829 u64 64),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R (R Z5197 u20 20) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u60 Z2248 60),Z6370,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3060 60),Z7206,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u60 Z3068 60),Z7220,(R u1 Z5 1)⟩,⟨(R u16 (R u8 Z788 8) 16),(R Z4211 u79 79),Z7835,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1535 93),(R (R Z5202 u20 20) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u60 Z2254 60),Z6386,(R u60 Z2254 60),(R u60 Z2254 60)⟩⟩,⟨⟨Z177,Z3455,Z7510,Z177⟩,⟨Z1042,Z4471,Z1042,Z1042⟩,⟨Z1815,(R Z5330 u20 20),Z1815,Z1815⟩,⟨(R u45 Z2384 45),Z6748,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3656,Z7640,(R u16 (R u8 Z367 8) 16)⟩,⟨(R u120 Z1234 120),(R Z4927 u79 79),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z1945,Z5575,Z1945,Z1945⟩,⟨(R u113 Z2557 113),(R Z6900 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3875,Z7738,(R u16 Z566 16)⟩,⟨Z1409,(R Z5078 u20 20),Z1409,Z1409⟩,⟨Z2156,Z5994,Z2156,Z2156⟩,⟨(R u120 Z2867 120),Z7084,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3208 u125 125),Z7259,Z35⟩,⟨(R Z905 u20 20),(R Z4247 u79 79),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1628 u64 64),(R Z5229 u79 79),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2283,Z6538,Z2283,Z2283⟩⟩,⟨⟨(R u65 Z226 65),Z3503,(R Z7530 u64 64),(R u65 Z226 65)⟩,⟨Z1119,Z4532,Z1119,Z1119⟩,⟨Z1832,(R Z5376 u20 20),Z1832,Z1832⟩,⟨Z2472,Z6822,Z2472,Z2472⟩⟩,⟨⟨Z459,Z3710,Z7663,Z459⟩,⟨Z1309,Z4961,Z1309,Z1309⟩,⟨Z1971,Z5633,Z1971,Z1971⟩,⟨(R u113 Z2604 113),Z6973,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u16 Z584 16),Z4075,(R Z7758 u64 64),(R u16 Z584 16)⟩,⟨Z1442,Z5104,Z1442,Z1442⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨(R u120 Z2883 120),Z7108,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u120 Z3298 120) 127),Z7312,(R u65 Z67 65)⟩,⟨Z979,Z4319,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2314 109),Z6630,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3566,(R Z7551 u64 64),(R Z294 u72 72)⟩,⟨Z1148,Z4599,Z1148,Z1148⟩,⟨Z1850,Z5438,Z1850,Z1850⟩,⟨(R u113 Z2508 113),Z6849,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,Z3739,(R Z7684 u64 64),Z498⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨Z2003,Z5718,Z2003,Z2003⟩,⟨(R u49 Z2682 49),Z7001,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4128 u20 20),Z7784,(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),Z5131,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2210,Z6122,Z2210,Z2210⟩,⟨Z2946,Z7131,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3351,Z7493,(R u65 Z115 65)⟩,⟨Z1026,Z4388,Z1026,Z1026⟩,⟨Z1759,(R (R Z5285 u79 79) u103 103),Z1759,Z1759⟩,⟨(R u45 Z2335 45),Z6722,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3615,Z7598,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1191,(R Z4904 u79 79),Z1191,Z1191⟩,⟨Z1866,Z5510,Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z6875,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z533,Z3813,Z7706,Z533⟩,⟨Z1377,(R Z5059 u79 79),Z1377,Z1377⟩,⟨(R u120 Z2073 120),Z5797,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2771 120),(R Z7021 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4159 u103 103),Z7809,(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z5160,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2235,Z6210,Z2235,Z2235⟩,⟨Z2999,Z7154,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,(R Z7237 u64 64),(R u65 Z21 65)⟩,⟨(R u16 Z793 16),(R Z4216 u79 79),(R Z7842 u64 64),(R u16 Z793 16)⟩,⟨(R u29 Z1556 29),(R Z5211 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u60 Z2259 60),Z6426,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z187,Z3464,Z7515,Z187⟩,⟨(R u93 Z1082 93),Z4515,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1820,(R Z5341 u20 20),Z1820,Z1820⟩,⟨(R u45 Z2397 45),Z6768,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3675,Z7645,(R u16 (R u8 Z371 8) 16)⟩,⟨(R u120 Z1242 120),(R Z4931 u79 79),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1949,Z5598,Z1949,Z1949⟩,⟨(R u49 Z2576 49),Z6947,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z570 16),Z3879,Z7742,(R u16 Z570 16)⟩,⟨Z1413,(R Z5083 u20 20),Z1413,Z1413⟩,⟨Z2160,Z6010,Z2160,Z2160⟩,⟨(R u120 Z2871 120),Z7088,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),Z7267,(R u1 Z39 1)⟩,⟨Z923,(R Z4260 u20 20),Z923,Z923⟩,⟨(R Z1653 u80 80),(R Z5237 u79 79),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2292 u124 124),Z6554,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z247,Z3530,Z7536,Z247⟩,⟨Z1132,Z4546,Z1132,Z1132⟩,⟨Z1836,(R Z5398 u20 20),Z1836,Z1836⟩,⟨Z2482,Z6826,Z2482,Z2482⟩⟩,⟨⟨Z475,Z3716,Z7667,Z475⟩,⟨Z1322,Z4974,Z1322,Z1322⟩,⟨Z1975,Z5658,Z1975,Z1975⟩,⟨(R u113 Z2614 113),Z6977,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z594,Z4083,Z7769,Z594⟩,⟨Z1450,Z5110,Z1450,Z1450⟩,⟨Z2184,Z6078,Z2184,Z2184⟩,⟨(R u120 Z2887 120),Z7112,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u120 Z3305 120),Z7357,(R u65 Z71 65)⟩,⟨Z986,Z4334,Z986,Z986⟩,⟨Z1725,(R Z5263 u79 79),Z1725,Z1725⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z298,Z3574,(R Z7565 u64 64),Z298⟩,⟨Z1167,(R Z4631 u103 103),Z1167,Z1167⟩,⟨Z1854,Z5457,Z1854,Z1854⟩,⟨(R u113 Z2512 113),Z6856,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z506,Z3761,Z7689,Z506⟩,⟨Z1353,Z5014,Z1353,Z1353⟩,⟨(R u8 Z2034 8),(R Z5727 u103 103),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u113 Z2719 113),(R Z7008 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4134,(R Z7793 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5138,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2217,Z6142,Z2217,Z2217⟩,⟨(R u60 Z2962 60),Z7137,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3359,Z7498,(R u65 Z125 65)⟩,⟨Z1030,Z4402,Z1030,Z1030⟩,⟨Z1763,(R Z5292 u79 79),Z1763,Z1763⟩,⟨(R u45 Z2339 45),Z6726,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3633,Z7607,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1196,Z4910,Z1196,Z1196⟩,⟨Z1870,Z5533,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6887,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z541,Z3821,Z7712,Z541⟩,⟨Z1389,(R Z5063 u79 79),Z1389,Z1389⟩,⟨(R u109 Z2110 109),Z5845,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2775 120),Z7027,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u16 Z729 16),Z4171,Z7818,(R u16 Z729 16)⟩,⟨(R u29 Z1506 29),Z5176,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2239,Z6262,Z2239,Z2239⟩,⟨(R u127 Z3042 127),(R Z7162 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3182 u64 64),Z7242,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4226 u79 79),(R Z7852 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1580 93),(R Z5215 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2269,Z6458,Z2269,Z2269⟩⟩,⟨⟨Z191,Z3489,Z7520,Z191⟩,⟨Z1096,Z4520,Z1096,Z1096⟩,⟨Z1824,(R Z5350 u20 20),Z1824,Z1824⟩,⟨Z2435,Z6798,Z2435,Z2435⟩⟩,⟨⟨Z406,Z3682,(R Z7651 u64 64),Z406⟩,⟨(R u29 Z1255 29),(R Z4940 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5602,Z1957,Z1957⟩,⟨(R u49 Z2586 49),(R Z6958 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z574,Z4052,Z7748,Z574⟩,⟨(R u60 Z1420 60),Z5092,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2166,(R Z6026 u64 64),Z2166,Z2166⟩,⟨(R u120 Z2875 120),Z7092,(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3258 u125 125) 127),Z7278,(R u1 Z43 1)⟩,⟨Z934,(R Z4280 u20 20),Z934,Z934⟩,⟨(R Z1657 u80 80),(R Z5241 u79 79),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u45 Z2299 45),Z6574,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3538,Z7540,(R u8 Z262 8)⟩,⟨Z1138,(R Z4559 u103 103),Z1138,Z1138⟩,⟨Z1840,(R Z5410 u20 20),Z1840,Z1840⟩,⟨(R Z2486 u80 80),(R Z6838 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z483,Z3724,Z7671,Z483⟩,⟨Z1330,Z4991,Z1330,Z1330⟩,⟨Z1987,Z5700,Z1987,Z1987⟩,⟨Z2628,Z6983,Z2628,Z2628⟩⟩,⟨⟨Z601,Z4103,Z7773,Z601⟩,⟨(R Z1461 u124 124),Z5120,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2188,Z6094,Z2188,Z2188⟩,⟨(R u120 Z2892 120),(R Z7117 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3318,Z7378,(R u1 Z91 1)⟩,⟨Z1018,(R Z4340 u103 103),Z1018,Z1018⟩,⟨Z1736,(R Z5270 u79 79),Z1736,Z1736⟩,⟨(R u109 Z2326 109),Z6682,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u8 Z309 8),Z3585,Z7575,(R u8 Z309 8)⟩,⟨Z1177,Z4656,Z1177,Z1177⟩,⟨Z1858,(R Z5465 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z6862 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z510,Z3767,Z7695,Z510⟩,⟨Z1357,(R Z5030 u103 103),Z1357,Z1357⟩,⟨Z2041,Z5736,Z2041,Z2041⟩,⟨Z2734,Z7012,Z2734,Z2734⟩⟩,⟨⟨Z671,Z4143,Z7799,Z671⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2221,Z6157,Z2221,Z2221⟩,⟨Z2989,(R Z7144 u64 64),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3412,Z7502,(R u65 Z129 65)⟩,⟨Z1034,Z4426,Z1034,Z1034⟩,⟨Z1788,(R Z5301 u79 79),Z1788,Z1788⟩,⟨(R u109 Z2359 109),Z6738,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z359 8),Z3642,Z7616,(R u8 Z359 8)⟩,⟨Z1201,Z4914,Z1201,Z1201⟩,⟨(R Z1920 u103 103),Z5537,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2549 113),Z6891,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z548,Z3854,Z7721,Z548⟩,⟨Z1395,(R Z5067 u79 79),Z1395,Z1395⟩,⟨(R u109 Z2128 109),Z5954,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z7039,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4192 u20 20) u79 79),(R Z7822 u64 64),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),(R (R Z5193 u20 20) u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2244,Z6358,Z2244,Z2244⟩,⟨(R u60 Z3054 60),Z7177,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3197,Z7251,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4234 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5224 u79 79),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2275,Z6474,Z2275,Z2275⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7524,(R u1 Z195 1)⟩,⟨Z1111,Z4527,Z1111,Z1111⟩,⟨Z1828,(R Z5358 u20 20),Z1828,Z1828⟩,⟨(R Z2456 u64 64),Z6813,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R Z7659 u64 64),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),(R Z4946 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1963,Z5610,Z1963,Z1963⟩,⟨(R u49 Z2590 49),Z6966,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z579,(R Z4058 u20 20),Z7752,Z579⟩,⟨(R u60 Z1432 60),Z5096,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2175,Z6046,Z2175,Z2175⟩,⟨(R u120 Z2879 120),Z7098,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 (R Z3263 u125 125) 127),Z7307,(R u65 Z63 65)⟩,⟨(R Z960 u20 20),(R Z4308 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5248 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2306 45),Z6606,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z282,Z3546,Z7544,Z282⟩,⟨Z1144,Z4583,Z1144,Z1144⟩,⟨Z1846,Z5426,Z1846,Z1846⟩,⟨(R u49 Z2494 49),Z6842,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z491,Z3733,Z7676,Z491⟩,⟨Z1343,Z5003,Z1343,Z1343⟩,⟨Z1998,Z5711,Z1998,Z1998⟩,⟨(R u120 Z2667 120),Z6993,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z611,(R Z4122 u79 79),Z7778,Z611⟩,⟨(R Z1465 u124 124),Z5127,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2197,Z6113,Z2197,Z2197⟩,⟨(R u113 Z2928 113),Z7125,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3328,Z7489,(R u1 Z101 1)⟩,⟨Z1022,Z4362,Z1022,Z1022⟩,⟨Z1752,(R (R Z5277 u79 79) u103 103),Z1752,Z1752⟩,⟨(R u45 Z2331 45),Z6714,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z320,Z3595,Z7590,Z320⟩,⟨Z1181,Z4676,Z1181,Z1181⟩,⟨Z1862,Z5476,Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R Z6868 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z519,Z3797,Z7699,Z519⟩,⟨Z1368,Z5042,Z1368,Z1368⟩,⟨(R Z2051 u56 56),(R Z5762 u103 103),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u120 Z2762 120),Z7017,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z696,Z4151,Z7803,Z696⟩,⟨(R u93 Z1494 93),Z5155,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2225,Z6182,Z2225,Z2225⟩,⟨(R Z2994 u124 124),Z7149,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3422,Z7506,(R u8 Z159 8)⟩,⟨Z1038,Z4450,Z1038,Z1038⟩,⟨Z1800,(R Z5318 u20 20),Z1800,Z1800⟩,⟨(R u109 Z2363 109),Z6742,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3649,Z7625,(R u8 Z363 8)⟩,⟨(R u8 Z1215 8),(R (R Z4921 u20 20) u79 79),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1936,(R Z5560 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2553 113),Z6895,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z562,Z3866,Z7733,Z562⟩,⟨Z1404,(R Z5074 u20 20),Z1404,Z1404⟩,⟨Z2150,Z5974,Z2150,Z2150⟩,⟨(R u127 (R u120 Z2815 120) 127),Z7060,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4198 u79 79),Z7830,(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),(R (R Z5198 u20 20) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u60 Z2250 60),Z6371,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3061 60),Z7207,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u60 Z3072 60),Z7221,(R u1 Z18 1)⟩,⟨(R u16 Z789 16),(R Z4212 u79 79),(R Z7836 u64 64),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),(R (R Z5203 u20 20) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u60 Z2256 60),Z6390,(R u60 Z2256 60),(R u60 Z2256 60)⟩⟩,⟨⟨Z181,Z3458,(R Z7511 u64 64),Z181⟩,⟨(R u29 Z1044 29),Z4490,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1817 u103 103),(R (R Z5332 u20 20) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u45 Z2386 45),Z6753,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3671,Z7641,(R u16 (R u8 Z368 8) 16)⟩,⟨(R u120 Z1236 120),(R Z4928 u79 79),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z1946,Z5579,Z1946,Z1946⟩,⟨(R u113 Z2558 113),Z6901,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z567,Z3876,Z7739,Z567⟩,⟨Z1410,(R Z5079 u20 20),Z1410,Z1410⟩,⟨Z2157,Z5998,Z2157,Z2157⟩,⟨(R u120 Z2868 120),Z7085,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3209 u125 125),Z7260,(R u1 Z36 1)⟩,⟨(R Z906 u20 20),(R Z4254 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1639,(R Z5230 u79 79),Z1639,Z1639⟩,⟨Z2286,Z6542,Z2286,Z2286⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z7531,(R u65 Z227 65)⟩,⟨Z1122,Z4534,Z1122,Z1122⟩,⟨Z1833,(R Z5377 u20 20),Z1833,Z1833⟩,⟨Z2473,Z6823,Z2473,Z2473⟩⟩,⟨⟨Z463,Z3712,Z7664,Z463⟩,⟨Z1315,Z4968,Z1315,Z1315⟩,⟨Z1972,Z5638,Z1972,Z1972⟩,⟨(R u113 Z2605 113),Z6974,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z585,Z4078,Z7761,Z585⟩,⟨Z1444,Z5105,Z1444,Z1444⟩,⟨Z2180,Z6066,Z2180,Z2180⟩,⟨(R u120 Z2884 120),Z7109,(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R u120 Z3299 120) 127),Z7314,(R u65 Z68 65)⟩,⟨Z983,Z4326,Z983,Z983⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5260 u79 79) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2315 109),Z6634,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3569,Z7552,(R Z295 u72 72)⟩,⟨Z1154,Z4603,Z1154,Z1154⟩,⟨Z1851,Z5449,Z1851,Z1851⟩,⟨(R u113 Z2509 113),Z6850,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z501,Z3756,(R Z7686 u64 64),Z501⟩,⟨Z1349,Z5010,Z1349,Z1349⟩,⟨Z2030,Z5719,Z2030,Z2030⟩,⟨(R u113 Z2708 113),Z7002,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4130,(R Z7786 u64 64),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2211,Z6130,Z2211,Z2211⟩,⟨(R u60 Z2947 60),Z7132,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3352,Z7494,(R u65 Z116 65)⟩,⟨Z1027,(R Z4390 u103 103),Z1027,Z1027⟩,⟨Z1760,(R (R Z5286 u79 79) u103 103),Z1760,Z1760⟩,⟨(R u45 Z2336 45),Z6723,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3619,Z7599,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1193,(R Z4905 u20 20),Z1193,Z1193⟩,⟨Z1867,Z5516,Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6876,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z534,Z3816,Z7709,Z534⟩,⟨Z1380,(R Z5060 u79 79),Z1380,Z1380⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5823 u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u120 Z2772 120),Z7022,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z720 u80 80),Z4163,Z7810,(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),Z5163,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2236,Z6214,Z2236,Z2236⟩,⟨(R u60 Z3009 60),Z7155,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3179 u64 64),Z7238,(R u65 Z22 65)⟩,⟨(R u16 (R u8 Z794 8) 16),(R Z4219 u79 79),Z7844,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1564 29),(R Z5212 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u60 Z2261 60),Z6430,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨(R Z188 u72 72),Z3465,Z7516,(R Z188 u72 72)⟩,⟨(R u93 Z1083 93),Z4516,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1821,(R Z5342 u20 20),Z1821,Z1821⟩,⟨(R u109 Z2409 109),Z6774,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z372 8),Z3677,Z7646,(R u8 Z372 8)⟩,⟨(R u120 Z1245 120),(R Z4932 u79 79),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1950,Z5599,Z1950,Z1950⟩,⟨(R u49 Z2577 49),Z6951,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z571 16),Z3881,Z7743,(R u16 Z571 16)⟩,⟨Z1414,Z5088,Z1414,Z1414⟩,⟨Z2162,Z6014,Z2162,Z2162⟩,⟨(R u120 Z2872 120),Z7089,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3245 127),Z7273,(R u1 Z40 1)⟩,⟨Z930,(R Z4262 u20 20),Z930,Z930⟩,⟨Z1654,(R Z5238 u79 79),Z1654,Z1654⟩,⟨(R Z2293 u124 124),(R Z6566 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u8 Z251 8),Z3531,Z7537,(R u8 Z251 8)⟩,⟨Z1133,Z4547,Z1133,Z1133⟩,⟨Z1837,(R Z5401 u20 20),Z1837,Z1837⟩,⟨(R Z2483 u80 80),(R Z6828 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z478,Z3718,Z7668,Z478⟩,⟨Z1323,Z4981,Z1323,Z1323⟩,⟨Z1976,Z5667,Z1976,Z1976⟩,⟨(R u113 Z2615 113),Z6978,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z595,Z4087,Z7770,Z595⟩,⟨Z1451,Z5113,Z1451,Z1451⟩,⟨Z2185,Z6082,Z2185,Z2185⟩,⟨(R u120 Z2888 120),Z7113,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨Z88,Z3306,Z7363,Z88⟩,⟨Z988,Z4335,Z988,Z988⟩,⟨Z1733,(R Z5266 u79 79),Z1733,Z1733⟩,⟨(R u109 Z2321 109),Z6674,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3575,Z7570,(R Z299 u72 72)⟩,⟨Z1169,(R Z4643 u103 103),Z1169,Z1169⟩,⟨Z1855,Z5458,Z1855,Z1855⟩,⟨(R u113 Z2513 113),Z6857,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z507,Z3762,Z7690,Z507⟩,⟨Z1354,Z5015,Z1354,Z1354⟩,⟨Z2035,(R Z5730 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2720 113),Z7009,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4135,(R Z7795 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5139,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2218,Z6146,Z2218,Z2218⟩,⟨Z2965,Z7138,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,Z7499,(R u65 Z126 65)⟩,⟨Z1031,Z4403,Z1031,Z1031⟩,⟨Z1765,(R Z5293 u79 79),Z1765,Z1765⟩,⟨(R u109 Z2356 109),Z6728,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z356 8),Z3637,Z7612,(R u8 Z356 8)⟩,⟨Z1197,Z4911,Z1197,Z1197⟩,⟨Z1871,(R Z5534 u103 103),Z1871,Z1871⟩,⟨(R u49 Z2530 49),Z6888,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z542,Z3823,Z7715,Z542⟩,⟨Z1390,(R Z5064 u79 79),Z1390,Z1390⟩,⟨(R u109 Z2115 109),Z5855,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2776 120),Z7029,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z750,Z4172,Z7819,Z750⟩,⟨(R u29 Z1507 29),Z5178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨(R u127 Z3043 127),Z7165,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3183,(R Z7247 u64 64),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4227 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1581 93),(R Z5216 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2270,Z6462,Z2270,Z2270⟩⟩,⟨⟨(R Z192 u72 72),Z3491,(R Z7521 u64 64),(R Z192 u72 72)⟩,⟨Z1102,(R Z4523 u103 103),Z1102,Z1102⟩,⟨Z1825,(R Z5353 u20 20),Z1825,Z1825⟩,⟨(R u16 Z2442 16),Z6801,(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u1 Z408 1),Z3683,Z7652,(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R Z4941 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1960,Z5603,Z1960,Z1960⟩,⟨(R u49 Z2587 49),Z6959,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4054 u79 79),Z7749,(R u16 Z576 16)⟩,⟨(R u60 Z1423 60),Z5093,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2170,Z6030,Z2170,Z2170⟩,⟨(R u120 Z2876 120),Z7093,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R Z3259 u125 125) 127),Z7281,(R u1 Z44 1)⟩,⟨Z936,(R Z4294 u20 20),Z936,Z936⟩,⟨(R Z1658 u80 80),(R Z5242 u79 79),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u45 Z2301 45),Z6578,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u8 Z263 8),Z3540,Z7541,(R u8 Z263 8)⟩,⟨Z1140,Z4563,Z1140,Z1140⟩,⟨Z1841,Z5422,Z1841,Z1841⟩,⟨(R Z2487 u80 80),Z6839,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z485,Z3725,(R Z7672 u64 64),Z485⟩,⟨Z1333,Z4992,Z1333,Z1333⟩,⟨Z1989,Z5708,Z1989,Z1989⟩,⟨(R (R Z2651 u20 20) u56 56),Z6985,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z605,Z4104,(R Z7775 u64 64),Z605⟩,⟨(R Z1462 u124 124),Z5121,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2189,(R Z6098 u64 64),Z2189,Z2189⟩,⟨Z2893,Z7119,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z7380,(R u1 Z92 1)⟩,⟨Z1019,Z4343,Z1019,Z1019⟩,⟨Z1737,(R Z5271 u79 79),Z1737,Z1737⟩,⟨(R (R u109 Z2328 109) u125 125),Z6683,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u8 Z310 8),Z3589,(R Z7577 u64 64),(R u8 Z310 8)⟩,⟨Z1178,Z4666,Z1178,Z1178⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨(R u113 Z2517 113),Z6863,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z511,Z3793,(R Z7696 u64 64),Z511⟩,⟨Z1358,(R Z5031 u103 103),Z1358,Z1358⟩,⟨(R u8 Z2043 8),Z5738,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2754,Z7013,Z2754,Z2754⟩⟩,⟨⟨(R u16 Z682 16),Z4146,Z7800,(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2222,(R Z6166 u64 64),Z2222,Z2222⟩,⟨Z2990,Z7145,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3413,Z7503,(R u65 Z130 65)⟩,⟨Z1035,Z4435,Z1035,Z1035⟩,⟨Z1789,(R Z5305 u79 79),Z1789,Z1789⟩,⟨(R u109 Z2360 109),Z6739,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z360 8),Z3644,(R Z7617 u64 64),(R u8 Z360 8)⟩,⟨Z1203,Z4915,Z1203,Z1203⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u113 Z2550 113),Z6892,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z559 u79 79),Z3860,Z7725,(R Z559 u79 79)⟩,⟨Z1396,(R Z5068 u79 79),Z1396,Z1396⟩,⟨Z2133,Z5958,Z2133,Z2133⟩,⟨(R (R Z2809 u56 56) u63 63),Z7042,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4194 u79 79),Z7825,(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),(R (R Z5194 u20 20) u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2245 60),Z6362,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3055 60),Z7183,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3205 u125 125),Z7255,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4235 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5226 u79 79),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2277,Z6478,Z2277,Z2277⟩⟩,⟨⟨(R u1 Z206 1),Z3498,Z7526,(R u1 Z206 1)⟩,⟨Z1114,Z4528,Z1114,Z1114⟩,⟨Z1829,(R Z5363 u20 20),Z1829,Z1829⟩,⟨Z2466,Z6819,Z2466,Z2466⟩⟩,⟨⟨(R u65 Z446 65),Z3691,Z7660,(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),(R Z4947 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1966,Z5612,Z1966,Z1966⟩,⟨(R u49 Z2591 49),(R Z6970 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z580,Z4062,(R Z7753 u64 64),Z580⟩,⟨(R Z1434 u20 20),Z5097,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R u120 Z2880 120),Z7100,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 (R u120 Z3292 120) 127),Z7308,(R u65 Z64 65)⟩,⟨Z962,Z4314,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5252 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2308 45),Z6610,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z290,Z3547,(R Z7545 u64 64),Z290⟩,⟨Z1145,(R Z4591 u103 103),Z1145,Z1145⟩,⟨Z1847,Z5432,Z1847,Z1847⟩,⟨(R u49 Z2505 49),Z6843,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z492,Z3735,(R Z7677 u64 64),Z492⟩,⟨Z1345,(R Z5004 u103 103),Z1345,Z1345⟩,⟨Z1999,Z5712,Z1999,Z1999⟩,⟨Z2670,Z6994,Z2670,Z2670⟩⟩,⟨⟨(R Z612 u80 80),(R Z4123 u79 79),Z7779,(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),Z5128,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2198,Z6114,Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7128,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3333,Z7490,(R u1 Z102 1)⟩,⟨Z1023,Z4378,Z1023,Z1023⟩,⟨Z1753,(R Z5279 u79 79),Z1753,Z1753⟩,⟨(R u45 Z2332 45),Z6715,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3596,Z7591,(R (R Z347 u72 72) u79 79)⟩,⟨Z1182,Z4687,Z1182,Z1182⟩,⟨Z1863,Z5489,Z1863,Z1863⟩,⟨Z2522,Z6869,Z2522,Z2522⟩⟩,⟨⟨Z522,Z3799,Z7702,Z522⟩,⟨Z1369,Z5049,Z1369,Z1369⟩,⟨Z2067,Z5769,Z2067,Z2067⟩,⟨(R u120 Z2763 120),Z7018,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z714,Z4154,Z7805,Z714⟩,⟨(R u93 Z1496 93),(R Z5157 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2229,Z6186,Z2229,Z2229⟩,⟨(R Z2995 u124 124),(R Z7151 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3427,Z7507,(R Z165 u20 20)⟩,⟨Z1039,Z4451,Z1039,Z1039⟩,⟨(R Z1812 u103 103),(R Z5321 u20 20),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2364 109),Z6743,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3651,(R Z7629 u64 64),(R u16 (R u8 Z364 8) 16)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4922 u79 79),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1937,(R Z5561 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2554 113),Z6896,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z563 u79 79),Z3868,Z7734,(R Z563 u79 79)⟩,⟨Z1406,(R Z5075 u20 20),Z1406,Z1406⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u127 (R u120 Z2818 120) 127),Z7061,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4199 u79 79),(R Z7831 u64 64),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1532 93),(R (R Z5199 u20 20) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2251,Z6374,Z2251,Z2251⟩,⟨(R u60 Z3062 60),(R Z7214 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R u60 Z3075 60) u64 64),Z7233,(R u65 Z19 65)⟩,⟨(R u16 (R u8 Z791 8) 16),(R Z4214 u79 79),Z7840,(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1554 29),(R Z5208 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2257,Z6402,Z2257,Z2257⟩⟩,⟨⟨Z182,Z3462,Z7513,Z182⟩,⟨(R u93 Z1070 93),Z4495,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R Z5334 u20 20),Z1818,Z1818⟩,⟨(R u45 Z2393 45),Z6757,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u8 Z369 8),Z3672,Z7643,(R u8 Z369 8)⟩,⟨Z1238,(R (R Z4929 u79 79) u103 103),Z1238,Z1238⟩,⟨Z1947,Z5587,Z1947,Z1947⟩,⟨Z2574,Z6905,Z2574,Z2574⟩⟩,⟨⟨Z568,Z3877,(R Z7740 u64 64),Z568⟩,⟨Z1411,(R (R Z5080 u20 20) u103 103),Z1411,Z1411⟩,⟨Z2158,Z6002,Z2158,Z2158⟩,⟨(R u120 Z2869 120),Z7086,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3242 127),Z7262,(R u1 Z37 1)⟩,⟨(R Z907 u20 20),(R Z4256 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1645,(R Z5233 u79 79),Z1645,Z1645⟩,⟨(R Z2289 u124 124),Z6546,(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,Z7532,(R u65 Z232 65)⟩,⟨Z1127,Z4535,Z1127,Z1127⟩,⟨Z1834,(R Z5385 u20 20),Z1834,Z1834⟩,⟨Z2475,Z6824,Z2475,Z2475⟩⟩,⟨⟨Z471,Z3713,Z7665,Z471⟩,⟨Z1316,Z4969,Z1316,Z1316⟩,⟨Z1973,Z5645,Z1973,Z1973⟩,⟨(R u113 Z2612 113),Z6975,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z589,Z4079,(R Z7762 u64 64),Z589⟩,⟨Z1445,Z5106,Z1445,Z1445⟩,⟨Z2182,Z6070,Z2182,Z2182⟩,⟨(R u120 Z2885 120),Z7110,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 Z3300 127),Z7340,(R u65 Z69 65)⟩,⟨Z984,Z4327,Z984,Z984⟩,⟨Z1712,(R Z5261 u79 79),Z1712,Z1712⟩,⟨(R u109 Z2317 109),(R Z6651 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3570,Z7555,(R Z296 u72 72)⟩,⟨Z1155,Z4615,Z1155,Z1155⟩,⟨Z1852,Z5454,Z1852,Z1852⟩,⟨(R u113 Z2510 113),Z6851,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z502,Z3758,(R Z7687 u64 64),Z502⟩,⟨Z1350,Z5012,Z1350,Z1350⟩,⟨Z2031,Z5720,Z2031,Z2031⟩,⟨(R u113 Z2713 113),Z7003,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z618,Z4131,Z7789,Z618⟩,⟨(R u29 Z1481 29),Z5133,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2212,Z6134,Z2212,Z2212⟩,⟨(R u60 Z2958 60),Z7134,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3355,Z7495,(R u65 Z117 65)⟩,⟨Z1028,(R Z4392 u103 103),Z1028,Z1028⟩,⟨Z1761,(R (R Z5287 u79 79) u103 103),Z1761,Z1761⟩,⟨(R u45 Z2337 45),Z6724,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3620,(R Z7604 u64 64),(R (R Z352 u79 79) u103 103)⟩,⟨Z1194,Z4906,Z1194,Z1194⟩,⟨Z1868,(R Z5524 u103 103),Z1868,Z1868⟩,⟨(R u49 Z2527 49),(R Z6877 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z536,Z3818,Z7710,Z536⟩,⟨Z1383,(R Z5061 u79 79),Z1383,Z1383⟩,⟨Z2083,(R Z5830 u103 103),Z2083,Z2083⟩,⟨(R u120 Z2773 120),Z7024,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z721 u80 80),Z4167,(R Z7811 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5167 u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2237,Z6218,Z2237,Z2237⟩,⟨(R u127 Z3037 127),(R Z7157 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3180 u64 64),Z7239,(R u65 Z23 65)⟩,⟨(R u16 (R u8 Z795 8) 16),(R (R Z4222 u79 79) u103 103),Z7846,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5213 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u60 Z2262 60),Z6434,(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3467,Z7518,(R Z189 u72 72)⟩,⟨Z1091,Z4518,Z1091,Z1091⟩,⟨Z1822,(R Z5345 u20 20),Z1822,Z1822⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6794,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3679,Z7647,(R u16 (R u8 Z373 8) 16)⟩,⟨(R Z1248 u72 72),(R Z4935 u79 79),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1951,(R Z5600 u103 103),Z1951,Z1951⟩,⟨(R u49 Z2578 49),Z6952,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z572 16),Z4050,Z7744,(R u16 Z572 16)⟩,⟨Z1416,Z5089,Z1416,Z1416⟩,⟨Z2164,Z6018,Z2164,Z2164⟩,⟨(R u120 Z2873 120),Z7090,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3246 127),Z7275,(R u1 Z41 1)⟩,⟨Z932,(R Z4270 u20 20),Z932,Z932⟩,⟨(R Z1655 u80 80),(R (R Z5239 u79 79) u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2294 u124 124),(R Z6567 u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z257,Z3533,(R Z7538 u64 64),Z257⟩,⟨Z1135,Z4548,Z1135,Z1135⟩,⟨Z1838,(R Z5403 u20 20),Z1838,Z1838⟩,⟨(R Z2484 u80 80),Z6832,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z480,Z3719,Z7669,Z480⟩,⟨Z1327,(R Z4983 u103 103),Z1327,Z1327⟩,⟨Z1983,Z5675,Z1983,Z1983⟩,⟨(R u113 Z2616 113),Z6979,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z599,Z4095,Z7771,Z599⟩,⟨Z1453,Z5116,Z1453,Z1453⟩,⟨Z2186,Z6086,Z2186,Z2186⟩,⟨(R u120 Z2889 120),Z7115,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u120 Z3310 120),Z7364,(R u1 Z89 1)⟩,⟨Z1016,Z4336,Z1016,Z1016⟩,⟨Z1734,(R Z5268 u79 79),Z1734,Z1734⟩,⟨(R u109 Z2322 109),Z6678,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z300,Z3579,Z7571,Z300⟩,⟨Z1172,Z4651,Z1172,Z1172⟩,⟨Z1856,Z5459,Z1856,Z1856⟩,⟨(R u113 Z2514 113),Z6858,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z508,Z3763,Z7691,Z508⟩,⟨Z1355,Z5016,Z1355,Z1355⟩,⟨(R u8 Z2037 8),Z5732,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u113 Z2726 113),Z7010,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4136,Z7797,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5140 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨Z2978,Z7139,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,(R Z7500 u64 64),(R u65 Z127 65)⟩,⟨Z1032,Z4415,Z1032,Z1032⟩,⟨Z1770,(R Z5296 u79 79),Z1770,Z1770⟩,⟨(R u109 Z2357 109),(R Z6730 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z357 8),Z3639,Z7613,(R u8 Z357 8)⟩,⟨Z1198,Z4912,Z1198,Z1198⟩,⟨(R u45 Z1873 45),Z5535,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2531 49),Z6889,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z546,Z3825,Z7716,Z546⟩,⟨Z1392,(R (R Z5065 u79 79) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2116 109),Z5907,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2780,(R Z7030 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z778 16),Z4183,Z7820,(R u16 Z778 16)⟩,⟨(R u29 Z1509 29),Z5181,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2242,(R Z6291 u64 64),Z2242,Z2242⟩,⟨(R u127 Z3044 127),(R Z7169 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3195,Z7248,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4230 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5217 u79 79),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2272,Z6466,Z2272,Z2272⟩⟩,⟨⟨(R Z193 u72 72),Z3493,Z7522,(R Z193 u72 72)⟩,⟨Z1107,(R Z4524 u103 103),Z1107,Z1107⟩,⟨Z1826,(R (R Z5355 u20 20) u103 103),Z1826,Z1826⟩,⟨(R u16 Z2448 16),(R Z6805 u64 64),(R u16 Z2448 16),(R u16 Z2448 16)⟩⟩,⟨⟨(R u65 Z434 65),Z3684,Z7653,(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),(R Z4942 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1961,Z5606,Z1961,Z1961⟩,⟨(R u49 Z2588 49),Z6963,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4055 u79 79),Z7750,(R u16 Z577 16)⟩,⟨(R u60 Z1426 60),(R Z5094 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2171,Z6034,Z2171,Z2171⟩,⟨(R u120 Z2877 120),(R Z7094 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3260 u125 125) 127),Z7285,(R u1 Z45 1)⟩,⟨(R Z957 u20 20),(R Z4296 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5245 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2302 45),Z6582,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z267,Z3543,Z7542,Z267⟩,⟨Z1142,Z4567,Z1142,Z1142⟩,⟨Z1844,(R Z5423 u103 103),Z1844,Z1844⟩,⟨(R u49 Z2490 49),Z6840,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z486,Z3726,Z7673,Z486⟩,⟨Z1336,Z4997,Z1336,Z1336⟩,⟨Z1994,(R Z5709 u103 103),Z1994,Z1994⟩,⟨(R u120 Z2660 120),Z6989,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z606,Z4114,Z7776,Z606⟩,⟨(R Z1463 u124 124),Z5122,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2193,Z6102,Z2193,Z2193⟩,⟨(R u113 Z2921 113),Z7120,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,Z7383,(R u1 Z99 1)⟩,⟨Z1020,Z4351,Z1020,Z1020⟩,⟨Z1749,(R Z5272 u79 79),Z1749,Z1749⟩,⟨Z2329,(R Z6686 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z314,Z3591,Z7588,Z314⟩,⟨Z1179,Z4667,Z1179,Z1179⟩,⟨Z1860,Z5474,Z1860,Z1860⟩,⟨(R u113 Z2518 113),Z6864,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z512,Z3794,Z7697,Z512⟩,⟨Z1359,Z5036,Z1359,Z1359⟩,⟨(R u8 Z2045 8),Z5741,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2755 u56 56),(R Z7015 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u16 Z683 16),Z4147,Z7801,(R u16 Z683 16)⟩,⟨(R u93 Z1491 93),Z5146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2223,(R Z6167 u64 64),Z2223,Z2223⟩,⟨Z2991,Z7146,Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z7504,Z139⟩,⟨Z1036,Z4442,Z1036,Z1036⟩,⟨Z1791,(R Z5313 u20 20),Z1791,Z1791⟩,⟨(R u109 Z2361 109),Z6740,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3645,Z7618,(R u16 (R u8 Z361 8) 16)⟩,⟨(R u8 Z1204 8),Z4916,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1930,(R Z5543 u103 103),Z1930,Z1930⟩,⟨(R u113 Z2551 113),Z6893,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z560 u79 79),Z3861,Z7730,(R Z560 u79 79)⟩,⟨Z1401,(R Z5071 u79 79),Z1401,Z1401⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R Z2810 u56 56),Z7054,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z4195 u79 79),(R Z7826 u64 64),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1529 93),(R (R Z5196 u20 20) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2247,Z6369,Z2247,Z2247⟩,⟨(R u60 Z3056 60),Z7203,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3206 u125 125),Z7257,(R u65 Z31 65)⟩,⟨Z883,(R Z4236 u79 79),Z883,Z883⟩,⟨Z1606,(R (R Z5227 u79 79) u103 103),Z1606,Z1606⟩,⟨Z2279,Z6514,Z2279,Z2279⟩⟩,⟨⟨(R u1 Z207 1),Z3500,Z7528,(R u1 Z207 1)⟩,⟨Z1116,Z4530,Z1116,Z1116⟩,⟨Z1830,(R Z5367 u20 20),Z1830,Z1830⟩,⟨Z2467,Z6820,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z447 65),Z3707,Z7661,(R u65 Z447 65)⟩,⟨Z1304,Z4955,Z1304,Z1304⟩,⟨Z1968,(R Z5627 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2602 113),Z6971,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 Z582 16),Z4070,Z7754,(R u16 Z582 16)⟩,⟨Z1440,Z5100,Z1440,Z1440⟩,⟨Z2177,Z6054,Z2177,Z2177⟩,⟨(R u120 Z2881 120),(R Z7106 u64 64),(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3293 127),Z7310,(R u65 Z65 65)⟩,⟨Z967,Z4316,Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5253 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2312 45),Z6614,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z291,Z3563,Z7546,Z291⟩,⟨Z1146,(R Z4592 u103 103),Z1146,Z1146⟩,⟨Z1848,Z5434,Z1848,Z1848⟩,⟨(R u113 Z2506 113),(R Z6847 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z496,Z3737,Z7679,Z496⟩,⟨Z1346,Z5005,Z1346,Z1346⟩,⟨Z2001,Z5715,Z2001,Z2001⟩,⟨(R u120 Z2673 120),Z6995,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4124 u79 79),(R Z7781 u64 64),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z5129,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2199,Z6115,Z2199,Z2199⟩,⟨(R u113 Z2934 113),Z7129,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3335,Z7491,(R u1 Z103 1)⟩,⟨Z1024,Z4379,Z1024,Z1024⟩,⟨Z1755,(R Z5280 u79 79),Z1755,Z1755⟩,⟨(R u45 Z2333 45),Z6719,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3613,(R Z7596 u64 64),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1184,Z4702,Z1184,Z1184⟩,⟨Z1864,Z5497,Z1864,Z1864⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z528,Z3800,(R Z7704 u64 64),Z528⟩,⟨Z1370,(R (R Z5057 u20 20) u79 79),Z1370,Z1370⟩,⟨(R u120 Z2068 120),Z5774,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2764 120),Z7019,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z715,Z4155,Z7806,Z715⟩,⟨(R (R u93 Z1499 93) u125 125),Z5158,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2230,Z6194,Z2230,Z2230⟩,⟨(R Z2996 u124 124),Z7152,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨Z175,Z3430,Z7508,Z175⟩,⟨Z1040,Z4462,Z1040,Z1040⟩,⟨(R Z1813 u103 103),(R Z5322 u20 20),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2365 109),Z6745,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z365 8),Z3653,Z7636,(R u8 Z365 8)⟩,⟨Z1229,(R Z4923 u79 79),Z1229,Z1229⟩,⟨Z1940,(R Z5564 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2555 113),Z6897,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z564 u79 79),Z3873,Z7735,(R Z564 u79 79)⟩,⟨Z1407,(R Z5076 u20 20),Z1407,Z1407⟩,⟨Z2152,Z5982,Z2152,Z2152⟩,⟨(R u127 (R u120 Z2822 120) 127),Z7082,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z4203 u79 79),(R Z7832 u64 64),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1533 93),(R (R (R Z5200 u20 20) u79 79) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u60 Z2252 60),Z6378,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3066 60),Z7217,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33872 ok33872)
