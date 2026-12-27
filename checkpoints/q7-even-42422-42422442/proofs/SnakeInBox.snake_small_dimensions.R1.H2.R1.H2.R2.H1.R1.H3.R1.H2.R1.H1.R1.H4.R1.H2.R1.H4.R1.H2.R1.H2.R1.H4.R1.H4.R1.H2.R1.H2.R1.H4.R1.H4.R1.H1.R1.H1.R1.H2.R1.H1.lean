import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s38731 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8389599329) (lf 127553416003606) (lf 57349)) (node (lf 1302685) (lf 954858789453594670) (lf 1302685) (lf 1302685)) (node (lf 1466539) (lf 1008906383364194358) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1107970729880502284) (lf 8523620447) (lf 8523620447))) (node (node (lf 1188959098322862084) (lf 3359023) (lf 16509747256) (lf 1188959098322862084)) (node (lf 128104984289445) (lf 1135023667417153620) (lf 128104984289445) (lf 128104984289445)) (node (lf 42336097181701) (lf 7379517380278345973806) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986815079) (lf 96760781733915) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448974183116652550) (lf 3211625) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 91277957943850287122169894) (lf 112159850332176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082885) (lf 8265006136212335362102) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740300103782) (lf 7674476113383164837896) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 29139004465157) (lf 819744752848519196) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025196665124454420) (lf 9150593952646429409308) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470204565) (lf 9371954912317672259668) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 6493929531958414721038) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3178761) (lf 114360215797796) (lf 1204363)) (node (lf 1368227) (lf 1135006073083625524) (lf 1368227) (lf 1368227)) (node (lf 8389107741) (lf 1144037461929738336) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1130534357884059662) (lf 15101321425) (lf 15101321425))) (node (node (lf 110512261177481) (lf 3277113) (lf 130857453863016) (lf 110512261177481)) (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 8412670170696942895236) (lf 7896107279136445759534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 1007672) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651726) (lf 864783497901375516) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 139650191573046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 9127264264) (lf 16577880243) (lf 16577880243))) (node (node (lf 47830836371463) (lf 819744752982736926) (lf 47830836371463) (lf 47830836371463)) (node (lf 34638441930775) (lf 8264925058224903012382) (lf 34638441930775) (lf 34638441930775)) (node (lf 1108007568553951382) (lf 9372081019704308629600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147449) (lf 127552879132686) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 4630814725) (lf 3195157) (lf 127554489745446) (lf 4630814725)) (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523358271) (lf 8264961094718503436332) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 1130500273559961622) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3293509) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 774711504548495376) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 9371909855430677545006) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 1130537660042870852) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 79724190736521) (lf 1597475) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524493969) (lf 8264925057125391384604) (lf 97318524493969) (lf 97318524493969)) (node (lf 53331750395921) (lf 9298122889031309770816) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104933028069) (lf 6493920523659648335884) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10134659209) (lf 100066833752118) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322647) (lf 112160789856286) (lf 135802505322647) (lf 135802505322647)) (node (lf 1827019) (lf 1130511267736879112) (lf 1827019) (lf 1827019)) (node (lf 1007723) (lf 7674728321559367811092) (lf 1007723) (lf 1007723)))) (node (node (node (lf 73735) (lf 3195173) (lf 127555160834096) (lf 73735)) (node (lf 127005875314855) (lf 954873085252239432) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325151) (lf 9371864818334892130348) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552966797) (lf 3539285) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304812884109) (lf 7527055287578597376016) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772246155) (lf 9150449850652492824628) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 16510050422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940553) (lf 954852740864573456) (lf 14026940553) (lf 14026940553)) (node (lf 16308936883) (lf 9150449837458353291292) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 9298276015816687157320) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 7674638245168773726220) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 864785697394393132) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 499763) (lf 783720904437121068) (lf 499763) (lf 499763)) (node (lf 6241820701) (lf 738675560435449868) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 9076536757075279380502) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 155655) (lf 1729451534465302592) (lf 6494001601647080685604) (lf 155655)) (node (lf 1286289) (lf 13087653934) (lf 1286289) (lf 1286289)) (node (lf 2056363) (lf 1144014372185554998) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 747682759824424974) (lf 8523603999) (lf 8523603999))) (node (node (lf 1188989885118226438) (lf 3178801) (lf 127556503011396) (lf 1188989885118226438)) (node (lf 1044931881915957412) (lf 14362632278) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 11953940561512800755716) (lf 8264961095818015064110) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909415) (lf 1130511270421233712) (lf 909415) (lf 909415))) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221931) (lf 117657408552976) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 109963377180726) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 7674485120582419595272) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 918841536836894748) (lf 12147925139) (lf 12147925139)) (node (lf 103915996881045) (lf 138548935098396) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098995421161226388) (lf 9298276022413756923988) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310192311) (lf 7674593210272011567118) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1597587) (lf 3293449) (lf 134151425392676) (lf 1597587)) (node (lf 29140078338053) (lf 918834390481076278) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980123837) (lf 1144050656069271672) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 792718756500865044) (lf 876645) (lf 876645))) (node (node (lf 1006739467) (lf 3473723) (lf 135255768875116) (lf 1006739467)) (node (lf 1417261) (lf 1135043456478969976) (lf 1417261) (lf 1417261)) (node (lf 179227241021446) (lf 8265060175009817395246) (lf 179227241021446) (lf 179227241021446)) (node (lf 13282196222757368004680) (lf 138004682096696) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 26939175854089) (lf 3375485) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622125) (lf 6420241642551826022428) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966988943) (lf 9150485886046581620800) (lf 14966988943) (lf 14966988943)) (node (lf 68727597867093) (lf 107761266884616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 963859941058854942) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 9371729702649489375262) (lf 30239992635415) (lf 30239992635415)) (node (lf 778323) (lf 130852286586990) (lf 778323) (lf 778323)) (node (lf 66528306077753) (lf 135249460641806) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 9076897053841562697766) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 954868685058244672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 105564659515436) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 1044920335768289302) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3227975) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 900812294115098640) (lf 97318390292621) (lf 97318390292621)) (node (lf 127557309112516) (lf 9371954891426951331886) (lf 127557309112516) (lf 127557309112516)) (node (lf 7315742795) (lf 16846028880) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956873) (lf 107213659176976) (lf 9731956873) (lf 9731956873)) (node (lf 864788446912544936) (lf 7527082315773431414812) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 15101206733) (lf 9371954901322555981888) (lf 15101206733) (lf 15101206733)) (node (lf 136905641205941) (lf 8707529812508821061644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1269787) (lf 116559508168788) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 117658348077086) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056403) (lf 1044920334828765192) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 9002893894868871446548) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 135251742343216) (lf 2617434119)) (node (lf 127005875298439) (lf 1135017070347386952) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575929) (lf 117659287601196) (lf 4362575929) (lf 4362575929)) (node (lf 16443580645) (lf 882796796832153638) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582794) (lf 3391835) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 9371729694952907980816) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 112162266251316) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590573) (lf 1099005862830047336) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 109961632350236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 9150539935839179931724) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 9395699724) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 103914386137229) (lf 954857689941966892) (lf 103914386137229) (lf 103914386137229)) (node (lf 516139) (lf 918828893258481708) (lf 516139) (lf 516139)) (node (lf 15101305037) (lf 792710508485935116) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388927) (lf 96767089967126) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 96768029491236) (lf 1138821)) (node (lf 1581201) (lf 819754099167117364) (lf 1581201) (lf 1581201)) (node (lf 4362575917) (lf 12886278208) (lf 4362575917) (lf 4362575917)) (node (lf 1827031) (lf 882790748645785614) (lf 1827031) (lf 1827031))) (node (node (lf 9731907717) (lf 3391797) (lf 135253084520516) (lf 9731907717)) (node (lf 1044931881915941000) (lf 15033983072) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 112713432342661) (lf 9371765740242601426990) (lf 112713432342661) (lf 112713432342661)) (node (lf 843815) (lf 1044931880975925296) (lf 843815) (lf 843815))) (node (node (lf 96217938911371) (lf 3211631) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403519221903) (lf 139647641436176) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 116560447045686) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 8707529810309797806088) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147925125) (lf 10940022812) (lf 12147925125) (lf 12147925125)) (node (lf 1098981675319574676) (lf 6420241643651337650206) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 7986667543) (lf 9371954913417183887446) (lf 7986667543) (lf 7986667543)) (node (lf 9372063017957968232630) (lf 9002803819577788989454) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 8707655927592038826022) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1008906383028650038) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12684992669) (lf 8264925065921484406828) (lf 12684992669) (lf 12684992669)) (node (lf 942187) (lf 10403086356) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3408193) (lf 11476787339) (lf 11476787339)) (node (lf 59926403964965) (lf 6641530507245635469328) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416069) (lf 7896161322331974303790) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 13154345028) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361882121) (lf 3539325) (lf 44531361882121) (lf 44531361882121)) (node (lf 1369129474381430828) (lf 8264916049926136627228) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 122059750981774) (lf 9371864829330008408128) (lf 122059750981774) (lf 122059750981774)) (node (lf 112434676557187077582389300) (lf 129751499767816) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429708439) (lf 13087522846) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855638) (lf 100066161770526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007699) (lf 1130485978969063432) (lf 1007699) (lf 1007699)) (node (lf 136905708437736) (lf 91269397528596) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 1071953475719856176) (lf 11074183301)) (node (lf 56628540203047) (lf 1008913531800387648) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 109962706092076) (lf 12953575599) (lf 12953575599)) (node (lf 8929278100447367282850) (lf 747687708499165220) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3391821) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390243469) (lf 6641602564839673528336) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309112456) (lf 9298276001523035996206) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040943819) (lf 1098992668690514000) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 878297594512916496) (lf 14026940559) (lf 14026940559)) (node (lf 864788446778294416) (lf 7084369465202851627036) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 15101206673) (lf 9298276011418640646208) (lf 15101206673) (lf 15101206673)) (node (lf 139104664330421) (lf 8707538819708075819020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286299) (lf 136350717468792) (lf 1286299) (lf 1286299)) (node (lf 66524279136309) (lf 9298167906335885885470) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1071941932593037320) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3260711) (lf 1044942872669356088) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 13691543628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559217) (lf 136350985551916) (lf 12953559217) (lf 12953559217)) (node (lf 15906676933) (lf 11141341222) (lf 15906676933) (lf 15906676933))) (node (node (lf 17043571204107) (lf 3375457) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941189349415) (lf 100065222246416) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 123157382692916) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 1130537662727225452) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 1144003925214478352) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 9150503880653881835548) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544200348022960848916) (lf 9371954907919625748556) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136905775538359) (lf 114358605185036) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10551960965571011592206) (lf 1116987276527599660) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548467) (lf 1144008874627416108) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 936833944040112140) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 882787994900561942) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 11006312484) (lf 1138823)) (node (lf 1008911880251736208) (lf 1008905283517022260) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4094074909) (lf 14228455508) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 1044920335231418382) (lf 1826975) (lf 1826975))) (node (node (lf 13490004101) (lf 3408183) (lf 134154378182736) (lf 13490004101)) (node (lf 3154468875) (lf 1144037463741677664) (lf 3154468875) (lf 3154468875)) (node (lf 125907840311429) (lf 105564793733166) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577847527) (lf 107762541953080) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3342703) (lf 10671480967) (lf 10671480967)) (node (lf 131404458745999) (lf 86871887822876) (lf 131404458745999) (lf 131404458745999)) (node (lf 8117504253868195217548) (lf 9298167919530025418806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 8707601867903835865096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 92369916772382) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 9150359766565317345310) (lf 1499191) (lf 1499191)) (node (lf 122060220809366) (lf 136354475212896) (lf 122060220809366) (lf 122060220809366)) (node (lf 2039929) (lf 7674728318260832927758) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483134469) (lf 3375377) (lf 7674728331454972461094) (lf 2483134469)) (node (lf 95119098552453) (lf 1116992774085738550) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1098963531162615828) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559947) (lf 3547567) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 9371648630159615164432) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416009) (lf 8265105211006091182126) (lf 5436416009) (lf 5436416009)) (node (lf 128108474212521) (lf 1062957274601717828) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389073414974177288) (lf 3441023) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318524526761) (lf 6715398554930970476572) (lf 97318524526761) (lf 97318524526761)) (node (lf 130856783528078) (lf 9298113881832055013440) (lf 130856783528078) (lf 130856783528078)) (node (lf 136905641320661) (lf 6493893502061884063756) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118209782145171) (lf 107213927809068) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 792718755695558664) (lf 1810635) (lf 1810635)) (node (lf 16712106216) (lf 9002803822876323872788) (lf 16712106216) (lf 16712106216)))) (node (node (node (lf 1105927) (lf 3440927) (lf 107763951239216) (lf 1105927)) (node (lf 100617059377319) (lf 1144019869408149568) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 8265060173910305767468) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 11007123492) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552868493) (lf 3244369) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 94567664025616) (lf 130304007577741) (lf 130304007577741)) (node (lf 15772262603) (lf 100067638165556) (lf 15772262603) (lf 15772262603)) (node (lf 59930162339885) (lf 16846258284) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11879456909) (lf 900809545336029200) (lf 11879456909) (lf 11879456909)) (node (lf 7717953587) (lf 7527136358968959959068) (lf 7717953587) (lf 7717953587)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 9002749775282748817420) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 11511308769138242404404) (lf 139648580960286) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 8389402717) (lf 698139315498287116) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703836) (lf 135249863294996) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208417415) (lf 3391789) (lf 15570108472) (lf 11208417415)) (node (lf 97318121824393) (lf 1008922875703066708) (lf 97318121824393) (lf 97318121824393)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 1062940781927301158) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 7527172381168909221904) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 136351522422836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 5239505895649074839560) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 116558702215196) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 9298276018015710412876) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440087) (lf 130851279847436) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10671546511) (lf 819750800632234030) (lf 10671546511) (lf 10671546511)) (node (lf 1564851) (lf 1008905283852566580) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1062934733606715404) (lf 16980353181) (lf 16980353181)) (node (lf 8523849793) (lf 7674728322658879438870) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 90117) (lf 8389599297) (lf 130851950936086) (lf 90117)) (node (lf 1302673) (lf 1008901984982138926) (lf 1302673) (lf 1302673)) (node (lf 1466523) (lf 12215189558) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130538755796418572) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205138888510980100) (lf 3408175) (lf 114362363281476) (lf 9740205138888510980100)) (node (lf 128104447385737) (lf 1144030864524427348) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734143692805) (lf 7527091332868290822190) (lf 46734143692805) (lf 46734143692805)) (node (lf 860263) (lf 96765278093360) (lf 860263) (lf 860263))) (node (node (lf 96216999387275) (lf 3309929) (lf 96216999387275) (lf 96216999387275)) (node (lf 91277957880799342247591950) (lf 9150503874056812068880) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323595) (lf 105565330604086) (lf 130306155323595) (lf 130306155323595)) (node (lf 1648378493627318318) (lf 76974940848136) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 46731190509573) (lf 864780749122306076) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025198314593222676) (lf 9298167905236374257692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364932) (lf 136353669906516) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 135805995245751) (lf 6493992582353198022670) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1335435) (lf 3211529) (lf 127554355527716) (lf 1335435)) (node (lf 1400995) (lf 1144013272338382900) (lf 1400995) (lf 1400995)) (node (lf 12953559221) (lf 16644374648) (lf 12953559221) (lf 12953559221)) (node (lf 15101305041) (lf 698140415546802196) (lf 15101305041) (lf 15101305041))) (node (node (lf 13490266249) (lf 3309881) (lf 134155988795496) (lf 13490266249)) (node (lf 15772016811) (lf 16913031292) (lf 15772016811) (lf 15772016811)) (node (lf 8412670172895966150788) (lf 109962840309806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 2056248) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9346855575561) (lf 3449251) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 1008898685977493532) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730827) (lf 9298276005921082507318) (lf 16040730827) (lf 16040730827)) (node (lf 16309182643) (lf 1062924286098341896) (lf 16309182643) (lf 16309182643))) (node (node (lf 47832447049751) (lf 864780749256523806) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 95668115193886) (lf 31339772698647) (lf 31339772698647)) (node (lf 778333) (lf 138555109113976) (lf 778333) (lf 778333)) (node (lf 66528440295481) (lf 129751902421006) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 9463472261) (lf 3277077) (lf 129753513033766) (lf 9463472261)) (node (lf 125906229502117) (lf 900825489529700416) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 100067101294636) (lf 4228309039) (lf 4228309039)) (node (lf 1892547) (lf 137998776074262) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3342661) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 783718703803252752) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 123156980039726) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129196200) (lf 1107993270875504708) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9731956877) (lf 734172510832263184) (lf 9731956877) (lf 9731956877)) (node (lf 106114751766697) (lf 95667980976156) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750363153) (lf 123158187999296) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028053) (lf 666609714423037964) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237129) (lf 105564391891008) (lf 1237129) (lf 1237129)) (node (lf 135801968320663) (lf 9150503881753393463326) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056415) (lf 936833943771676680) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 107762072190996) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1543626759) (lf 3227941) (lf 129754184122416) (lf 1543626759)) (node (lf 127004935774343) (lf 963880284506996808) (lf 127004935774343) (lf 127004935774343)) (node (lf 9371810785588483047582) (lf 8265096202707324796972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7852564517) (lf 1107975678689460260) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3359063) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 7822203192758487072784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 16846340214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 1008895936393117712) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282388627) (lf 9298023790048298139676) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9372062992111659581512) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511255) (lf 96766418878476) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127663780156267462668) (lf 900827139401121836) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 499755) (lf 810742502201393196) (lf 499755) (lf 499755)) (node (lf 6241755165) (lf 747682759690207244) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 6494001593950499291158) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 91270471270436) (lf 286739)) (node (lf 1581213) (lf 1116988376039227438) (lf 1581213) (lf 1581213)) (node (lf 9224227824150015983770) (lf 918839888374759488) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 792718756098211854) (lf 15101321431) (lf 15101321431))) (node (node (lf 9731907719) (lf 3244337) (lf 129755526299716) (lf 9731907719)) (node (lf 8560081976655523119240) (lf 14362894422) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11953940565910847266820) (lf 100067235512366) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7449927719) (lf 936845489918836784) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 3244397) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524477583) (lf 123154966773776) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 8265060179407863906358) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718439) (lf 78074452492296) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 954852741669879836) (lf 14295408787) (lf 14295408787)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 123159664394326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805189939383) (lf 792711603501269006) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3326217) (lf 135250937036836) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 954863187500105782) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 942181) (lf 792714906532446228) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3506491) (lf 135255903092846) (lf 9597722763)) (node (lf 26941055131685) (lf 1144052854756982908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1468229559387750406) (lf 112161863598126) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1621361843598311496) (lf 138005219033144) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 44531361898505) (lf 3391869) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365777) (lf 7084324429206577840156) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040730767) (lf 7822338327135587500096) (lf 16040730767) (lf 16040730767)) (node (lf 68727597867061) (lf 114358336749576) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 1008895937332641822) (lf 14429642899) (lf 14429642899)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 778315) (lf 698134917183275016) (lf 778315) (lf 778315)) (node (lf 8121032761) (lf 6493992585651732906004) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 936845484885475376) (lf 10000375941)) (node (lf 8412526037914533249156) (lf 963875884313002048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341871) (lf 9298023798844391161900) (lf 8523341871) (lf 8523341871)) (node (lf 1925283) (lf 1130531059885998102) (lf 1925283) (lf 1925283))) (node (node (lf 112709673787531) (lf 3260743) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304007577771) (lf 918826692624613392) (lf 130304007577771) (lf 130304007577771)) (node (lf 114362699776136) (lf 136351119769646) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040960235) (lf 1044949473161969744) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015049) (lf 774708755769425936) (lf 97316511015049) (lf 97316511015049)) (node (lf 797232803100295312) (lf 8264952078723155656732) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027432081) (lf 136352327729216) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 6493929530858903093260) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 237595) (lf 123156577935456) (lf 237595) (lf 237595)) (node (lf 1107986125593821334) (lf 9371909846634584522782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1728667) (lf 1130531058946473992) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 9076680871163843870740) (lf 2072701) (lf 2072701)))) (node (node (node (lf 188423) (lf 3162407) (lf 9076897059339120836656) (lf 188423)) (node (lf 8486322024707362447522) (lf 1144024269602144328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362543153) (lf 123156845821996) (lf 4362543153) (lf 4362543153)) (node (lf 15638241477) (lf 1130511269750145062) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980775231620) (lf 3473755) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 7527082309176361648144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 9150503893848021368884) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 1108013062084804712) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3422740499) (lf 13087408144) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 7822338307344378200092) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 1062926485121597452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414155484147122316) (lf 1008900885470511148) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 417835) (lf 954857690277511212) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 85221546852364) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678942) (lf 8707655918795945803798) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 8707655926492527198244) (lf 1204357)) (node (lf 1843345) (lf 900827139937992756) (lf 1843345) (lf 1843345)) (node (lf 4362575901) (lf 1144019869743693888) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 936833944174329870) (lf 17114587351) (lf 17114587351))) (node (node (lf 92918464454789) (lf 3424565) (lf 127557308317776) (lf 92918464454789)) (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 7527136368864564609070) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 1062946279485440048) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 3244399) (lf 10671480971) (lf 10671480971)) (node (lf 96218744414351) (lf 6420178592157042720796) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 117659958689846) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 6124994647185017716744) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 13087506460) (lf 14295408773) (lf 14295408773)) (node (lf 1098977826827436180) (lf 7084324430306089467934) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12618104422856248672278) (lf 136353804124246) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 9076590795872761413646) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 9002803832771928522790) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1008913531129298998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091053) (lf 95669054717996) (lf 16980091053) (lf 16980091053)) (node (lf 13060808272824844976162) (lf 16845537300) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 13624270987) (lf 3440961) (lf 13624270987) (lf 13624270987)) (node (lf 26941055082509) (lf 7379400270195359711248) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028805) (lf 8265096203806836424750) (lf 7047028805) (lf 7047028805)) (node (lf 128108608430249) (lf 16845930564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44533509398541) (lf 3359103) (lf 44533509398541) (lf 44533509398541)) (node (lf 1369121227842879504) (lf 94568469331996) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 130855844003982) (lf 8265096213702441074752) (lf 130855844003982) (lf 130855844003982)) (node (lf 112434676557187077582258228) (lf 130851011411976) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12282159239) (lf 1134996726899245086) (lf 12282159239) (lf 12282159239)) (node (lf 93696104703966975552176150) (lf 9150404802561591132190) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825608356753915930) (lf 738675560167014408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712122612) (lf 792714902036152340) (lf 16712122612) (lf 16712122612)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 1098975073886732336) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 12885426211) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 792723704772952100) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3457357) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577765) (lf 7379472327789397770256) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044949476249731208) (lf 9372062977818008420398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 15570526312) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940489) (lf 810737552788455440) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 8264961085922410414108) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 112163608428616) (lf 123709085556937) (lf 123709085556937)) (node (lf 134705544077493) (lf 6493992581253686394892) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302683) (lf 136352529449080) (lf 1302683) (lf 1302683)) (node (lf 66524816023607) (lf 9371954882630858309662) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 1130534357481406472) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 129752305074196) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208302727) (lf 3309863) (lf 13959299128) (lf 11208302727)) (node (lf 97318121824421) (lf 13691805772) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115624304816) (lf 138550008840236) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676901) (lf 16845684774) (lf 15906676901) (lf 15906676901))) (node (node (lf 25839664226315) (lf 3408225) (lf 25839664226315) (lf 25839664226315)) (node (lf 26941189316623) (lf 9150404794865009737744) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625468997) (lf 9150593965840568942644) (lf 59929625468997) (lf 59929625468997)) (node (lf 1067481769849749676) (lf 1108016360619688046) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 734173611149213724) (lf 14161191059) (lf 14161191059)) (node (lf 64324987412517) (lf 9298077833243826683932) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879316) (lf 136353133035596) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672231) (lf 9002947933666353479692) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551960982613777399830) (lf 1135001675037114412) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548459) (lf 864786797241565230) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 10403020812) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 936831191234314262) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1062939679261130788) (lf 1204359)) (node (lf 303139) (lf 12080021539) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 14362673238) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 1062934733740933134) (lf 17114587295) (lf 17114587295))) (node (node (lf 110512261111941) (lf 3424567) (lf 135253889826896) (lf 110512261111941)) (node (lf 11745468587) (lf 16643981347) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 9150449847353957941294) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 138001863180344) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 7010555477762724118670) (lf 9150296715071022415900) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 9371954895824997842998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662547) (lf 792708304966385672) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327059) (lf 774708756708950046) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 9371720695450234617886) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 138553498501216) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 107761669537806) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 4630618117) (lf 3408145) (lf 107763280150566) (lf 4630618117)) (node (lf 125905692598437) (lf 1116999922186387510) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592311) (lf 8264952087519248678956) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1130538756333289492) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3195205) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 6420178585559972954128) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 117659421818926) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 1130533261996294212) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090457605750796) (lf 3506559) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783085) (lf 7084333436405832597532) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712209) (lf 9371900858127027437632) (lf 1712209) (lf 1712209)) (node (lf 136905641320629) (lf 7674485122781442850828) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782210711) (lf 95668787241006) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 9150449838557864919070) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056413) (lf 1130500272620437512) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 882786895388934164) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1006706695) (lf 3473695) (lf 9002893910262034235440) (lf 1006706695)) (node (lf 96218610196615) (lf 918844280247222307) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325175) (lf 112161729380396) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3375445) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 9150359758868735950864) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 7822284277342989189172) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 16846274670) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14026940557) (lf 900827137522073616) (lf 14026940557) (lf 14026940557)) (node (lf 3691405331) (lf 7822284264148849655836) (lf 3691405331) (lf 3691405331)) (node (lf 5839167571) (lf 136352864600136) (lf 5839167571) (lf 5839167571)) (node (lf 9150688575524852891828) (lf 6494001588452941152268) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10478020865789331144716) (lf 878297596391964716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1405189058262908980) (lf 9298275992726942973982) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6510321693) (lf 666609718919331852) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703804) (lf 6493992586751244533782) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 747680011046158471) (lf 3440941) (lf 15838576696) (lf 747680011046158471)) (node (lf 128104984289447) (lf 1008922877850550356) (lf 128104984289447) (lf 128104984289447)) (node (lf 1613893) (lf 9150395804158429397038) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 1130533259983028262) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603750411) (lf 3195235) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 7896107262643771342864) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 6493884492663606050824) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 783715955829489692) (lf 1220629) (lf 1220629)) (node (lf 64324987297813) (lf 9298113862040845713436) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319253) (lf 117661971955796) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775440055) (lf 134149814779916) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14966579351) (lf 864786796906020910) (lf 14966579351) (lf 14966579351)) (node (lf 1564843) (lf 12080971828) (lf 1564843) (lf 1564843)) (node (lf 9298167940976408625308) (lf 1130533258238197772) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523817057) (lf 107762206408726) (lf 8523817057) (lf 8523817057)))))) (node (node (node (node (node (lf 155653) (lf 8389402689) (lf 134150485868566) (lf 155653)) (node (lf 1581215) (lf 1008913530592428078) (lf 1581215) (lf 1581215)) (node (lf 2056371) (lf 1116992774421282870) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 698139315632504846) (lf 8523604055) (lf 8523604055))) (node (node (lf 9740205138888510980100) (lf 3457327) (lf 8707800059272789360708) (lf 9740205138888510980100)) (node (lf 128104984289417) (lf 1008923977362178134) (lf 128104984289417) (lf 128104984289417)) (node (lf 46734412128261) (lf 7822239238048180518958) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 138000520904752) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 3342697) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 9371864802941729341456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886871749) (lf 9150449851752004452406) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 8707493781512778776584) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 900827138327379996) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573477) (lf 9371954881531346681884) (lf 134702322573477) (lf 134702322573477)) (node (lf 990909030104334484) (lf 138552693194836) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310323415) (lf 90169483231246) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1597579) (lf 3227913) (lf 129753378816036) (lf 1597579)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 12953559213) (lf 16912810108) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095056) (lf 738675560972320788) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379454313395251101828) (lf 3359035) (lf 135255500439656) (lf 7379454313395251101828)) (node (lf 15771984011) (lf 17046986878) (lf 15771984011) (lf 15771984011)) (node (lf 6912925769) (lf 7822338317239982850094) (lf 6912925769) (lf 6912925769)) (node (lf 1621361843598311524) (lf 138004279394360) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 26939175854093) (lf 3187075) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 11275567132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 9372062982216054931510) (lf 14027415695) (lf 14027415695)) (node (lf 9224480056519836713138) (lf 1098953083654176776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044238822162438) (lf 918823944785068062) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424767508519) (lf 9150368773764572102686) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 139654620758136) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 130851414065166) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 10000343173) (lf 3211543) (lf 134151559610406) (lf 10000343173)) (node (lf 125905692565637) (lf 900827140743299136) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309023) (lf 7527136367765052981292) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1130511268676403222) (lf 1892515) (lf 1892515))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307602444) (lf 819747500822282256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128106595131529) (lf 9150593962542034059310) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020815994978472) (lf 1130538759554515012) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97316511015053) (lf 734173610343907344) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390276241) (lf 9150368772665060474908) (lf 97318390276241) (lf 97318390276241)) (node (lf 1513254010118275088) (lf 9150593972437638709312) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104933028021) (lf 7231790286609372577804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220745) (lf 109964250382408) (lf 1220745) (lf 1220745)) (node (lf 855784546461073558) (lf 116558836432926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826971) (lf 10402988040) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 8560172037099036901396) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 130853695766576) (lf 2617368583)) (node (lf 100617059360903) (lf 1008916278633300040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 116559775957036) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 792724804284579878) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3424599) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 95667175669776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 7527172400960118521908) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900154029) (lf 1062977065811017832) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14027202705) (lf 1008913528579162128) (lf 14027202705) (lf 14027202705)) (node (lf 16308953267) (lf 9371810766343270563868) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 8265096220299510841420) (lf 14430134419) (lf 14430134419)) (node (lf 69827109511223) (lf 8707655913298387664908) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537312397) (lf 918828892922937388) (lf 10537312397) (lf 10537312397)) (node (lf 1007677) (lf 864785697729937452) (lf 1007677) (lf 1007677)) (node (lf 8389369885) (lf 792710503452598284) (lf 8389369885) (lf 8389369885)) (node (lf 8523800687) (lf 91269531746326) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 9518673074317735018500) (lf 3195139) (lf 8707610890496253411364) (lf 9518673074317735018500)) (node (lf 1843357) (lf 1135002774548742190) (lf 1843357) (lf 1843357)) (node (lf 1548349) (lf 954868685393788992) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 85221681070094) (lf 1843423) (lf 1843423))) (node (node (lf 11342520455) (lf 3309873) (lf 130855037943876) (lf 11342520455)) (node (lf 1044928033423917192) (lf 15033172003) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 11953940565911115702276) (lf 9150404811357684154414) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 974951) (lf 11812429872) (lf 974951) (lf 974951))) (node (node (lf 10671497359) (lf 3309933) (lf 10671497359) (lf 10671497359)) (node (lf 131403519221927) (lf 136349106503696) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301325) (lf 112162400469046) (lf 121510062301325) (lf 121510062301325)) (node (lf 140203773452463) (lf 666607515399782408) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147990677) (lf 1008895937198424092) (lf 12147990677) (lf 12147990677)) (node (lf 846776247694688404) (lf 11275583518) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653250196) (lf 9150593984532266614870) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957968363734) (lf 7674638246268285353998) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1089541) (lf 3178765) (lf 792724797640802342) (lf 1089541)) (node (lf 10773132750418740527108) (lf 963870386754863158) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12685058205) (lf 7822203208151649861676) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 882790749048438804) (lf 942183) (lf 942183))) (node (node (lf 11476770955) (lf 3350935) (lf 135256305746036) (lf 11476770955)) (node (lf 26941055131661) (lf 756690508969115664) (lf 26941055131661) (lf 26941055131661)) (node (lf 179227241136134) (lf 9150503890549486485550) (lf 179227241136134) (lf 179227241136134)) (node (lf 1621361843598295112) (lf 936856485035114564) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 44533509398543) (lf 3416479) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 7527046286976412385308) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040681615) (lf 112163071557696) (lf 16040681615) (lf 16040681615)) (node (lf 66528305913909) (lf 8707800026287440527368) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10671546503) (lf 1008913529518686238) (lf 10671546503) (lf 10671546503)) (node (lf 93694038668630720082395158) (lf 9150395795362336374814) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1007711) (lf 698136016694919176) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 90169885884436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 11811618864) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1008911876090232867) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 9371810775139363586092) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851))) (node (node (lf 95118293049483) (lf 3293511) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125901) (lf 11275468816) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249731208) (lf 138550143057966) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1062963871671484496) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059465) (lf 878296495001272336) (lf 114908697059465) (lf 114908697059465)) (node (lf 864788446912544912) (lf 98966515908636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 138551351017536) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461525) (lf 675616913677795340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 1376419) (lf 253979) (lf 253979)) (node (lf 1107989974220062870) (lf 123155906297886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056395) (lf 1062934733338279944) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 114359142055956) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 319495) (lf 3211559) (lf 936856480001851448) (lf 319495)) (node (lf 8486285992611741450374) (lf 954875282128011340) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 9298167914032467279916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241445) (lf 936839992360697894) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980976582788) (lf 3539291) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8707709976289488437388) (lf 98965710602256) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 116560312827956) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130538761970434152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 82814444134824463330082835) (lf 1116982327450206224) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579237) (lf 7896125283639350624284) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 123158993305676) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 7674728317161321299980) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302559) (lf 11544059948) (lf 1302559) (lf 1302559)) (node (lf 94905178124558540946620442) (lf 1008900885806055468) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 882790748511567884) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443678910) (lf 9002803823975835500566) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8781442902787499622436) (lf 1335429)) (node (lf 1843393) (lf 918833290969448500) (lf 1843393) (lf 1843393)) (node (lf 8389140541) (lf 13423149128) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 10403037198) (lf 14967038111) (lf 14967038111))) (node (node (lf 110510650499205) (lf 3522869) (lf 129756331606096) (lf 110510650499205)) (node (lf 3154485291) (lf 1135030264486920288) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 7896071250339426730030) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577798375) (lf 1071953478740197424) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 3285391) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 7084261378811794538524) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 123157516910646) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986913395) (lf 82472499068936) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295670933) (lf 1116982328255512604) (lf 14295670933) (lf 14295670933)) (node (lf 9002857884217955877012) (lf 8264916051025648255006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164759) (lf 138552827412566) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957162926262) (lf 936826793187803150) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 4630585349) (lf 3162383) (lf 9076590809066900946982) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 12215148598) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16980091037) (lf 9297942734051098345516) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 1044920335634071572) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3473729) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 85771570872336) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899512329) (lf 116559910174766) (lf 4899512329) (lf 4899512329)) (node (lf 136904835899593) (lf 1044942876092203076) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430800) (lf 9150359765465805717532) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1071978771065159822) (lf 116561118134336) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 112434676557187076642734132) (lf 134149546344456) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14429642887) (lf 1144003926154002462) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 7527136360068471586846) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827037) (lf 747682759421771784) (lf 1827037) (lf 1827037)) (node (lf 136905708437736) (lf 96766955749396) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 1107982273275691056) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 12886237248) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 17114341567) (lf 7822338316140471222316) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 90170355810340) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 3178833) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 7527046280379342618640) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 9372080992216517935150) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 16846225512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 97316510998665) (lf 819744752043212816) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691421747) (lf 100066027552796) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 117661166649416) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298276040563618513108) (lf 738667308461096972) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269907) (lf 138549740724348) (lf 1269907) (lf 1269907)) (node (lf 66524816023605) (lf 136350046027806) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 1130538755527983112) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 130851816718356) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134610055) (lf 3326247) (lf 1062963868517138488) (lf 10134610055)) (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 1614019) (lf 139649520484396) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1044926383417786406) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204103) (lf 3473761) (lf 17043571204103) (lf 17043571204103)) (node (lf 61026184060967) (lf 7379562399781945344016) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 9298167918430513791028) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1130538762373087342) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013723795) (lf 92369916755996) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 138552156323916) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672215) (lf 127552744914956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613777399822) (lf 1144008874291871788) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548443) (lf 11678318638) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 16845471756) (lf 16980353229) (lf 16980353229)) (node (lf 8523849849) (lf 10066788374) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 107763145932836) (lf 1335431)) (node (lf 319523) (lf 12080930868) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 1117010366607327318) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130533258372415502) (lf 1843297) (lf 1843297))) (node (node (lf 11342585993) (lf 3178809) (lf 9003074071839315427408) (lf 11342585993)) (node (lf 11611234443) (lf 16644333688) (lf 11611234443) (lf 11611234443)) (node (lf 7822338331541218279556) (lf 9298023799943902789678) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 138002668585016) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745353871) (lf 3359091) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 774711505353801756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 136351656640566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662515) (lf 7674638242969750470664) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371475) (lf 783715955963707422) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796951) (lf 7084333437505344225310) (lf 31339772796951) (lf 31339772796951)) (node (lf 135254360342678) (lf 139653010145376) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528440393785) (lf 114358739402766) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 2483200005) (lf 3457297) (lf 8560172046994641551398) (lf 2483200005)) (node (lf 99517145063557) (lf 1135007172595253302) (lf 99517145063557) (lf 99517145063557)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 1876131) (lf 738675561106538518) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3227973) (lf 24740957921293) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 86871082516496) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874309) (lf 9150548926545760272430) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129425608) (lf 1071964473856475204) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10035389090457605750792) (lf 3178881) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524526737) (lf 7822203199355556839452) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395977) (lf 8265105220901695832128) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576213) (lf 78074720927756) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 107214062026798) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968418967) (lf 9371810767442782191646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810587) (lf 85221278416904) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 936830091722686484) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3490079) (lf 114361021104176) (lf 1543577607)) (node (lf 127005338443943) (lf 918844286085726280) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 9150503889449974857772) (lf 12819226783) (lf 12819226783)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3391829) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925323) (lf 8265006135112823734324) (lf 1925323) (lf 1925323)) (node (lf 13429788191944845590572) (lf 16375513115) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114910844559501) (lf 918823943845543952) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282405043) (lf 8265006121918684200988) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 138551887888456) (lf 14430150867) (lf 14430150867)) (node (lf 9298262528114529304756) (lf 8707610877302113878028) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 810742501865848876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1405189058732695606) (lf 9372062969021915398174) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6241820749) (lf 1130484879725854732) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 90170020102166) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1122313) (lf 3457325) (lf 15972810808) (lf 1122313)) (node (lf 128104447402121) (lf 14228414548) (lf 128104447402121) (lf 128104447402121)) (node (lf 46734412161093) (lf 9297969756748374245422) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1071947981182058534) (lf 1892455) (lf 1892455))) (node (node (lf 25840603750407) (lf 3309923) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026049777679) (lf 8265042144118633463824) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 630578718380752904) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465171) (lf 878297595318222876) (lf 29139004465171) (lf 29139004465171)) (node (lf 93089501971846011145191444) (lf 117658213859356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 135249326424076) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12819095695) (lf 918829992434565166) (lf 12819095695) (lf 12819095695)) (node (lf 1564827) (lf 1144013272673927220) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 1071941932861472780) (lf 1826911) (lf 1826911)) (node (lf 8523817025) (lf 8560172038198548529174) (lf 8523817025) (lf 8523817025)))))) (node (node (node (node (node (lf 90119) (lf 8120967233) (lf 135249997512726) (lf 90119)) (node (lf 1843359) (lf 11678277678) (lf 1843359) (lf 1843359)) (node (lf 1400987) (lf 1135007172930797622) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815))) (node (node (lf 1188989884648439812) (lf 3506479) (lf 9002947964452679057476) (lf 1188989884648439812)) (node (lf 792726454291169416) (lf 14362001443) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 11953868503918762827780) (lf 7896026214343152943150) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7986864231) (lf 882802294390292528) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 116557896908816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 9371810780636921724982) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773485231) (lf 6493893499862860808200) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10182981059645083369476) (lf 918823944650850332) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 136349911810076) (lf 134702322573461) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 139652204838996) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323383) (lf 6494001589552452780046) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1335443) (lf 3260681) (lf 130852890460196) (lf 1335443)) (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 12953559197) (lf 17047027838) (lf 12953559197) (lf 12953559197)) (node (lf 843877) (lf 747682760227078164) (lf 843877) (lf 843877))) (node (node (lf 1138699) (lf 3391803) (lf 134156257230956) (lf 1138699)) (node (lf 8633859947400709554314) (lf 17047249022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839069191) (lf 7896125293534955274286) (lf 5839069191) (lf 5839069191)) (node (lf 1621353597059760200) (lf 130852286480440) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450033) (lf 1144006674798854172) (lf 1450033) (lf 1450033)) (node (lf 16040845521) (lf 109964048269376) (lf 16040845521) (lf 16040845521)) (node (lf 2007157) (lf 7674728314962298044424) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 954852741804097566) (lf 10671546515) (lf 10671546515)) (node (lf 65424767508503) (lf 9297942726354516951070) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007709) (lf 139654889193596) (lf 1007709) (lf 1007709)) (node (lf 8121131065) (lf 134149948997646) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 11074084997) (lf 3277079) (lf 135251071254566) (lf 11074084997)) (node (lf 8412526040113757855906) (lf 918839888039215168) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341879) (lf 8265006130714777223212) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 16845553686) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 864783497096069136) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107132035209) (lf 9298167915131978907694) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 13959913552) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 92369916657680) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 9297942725255005323292) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 9298167925027583557696) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205973) (lf 81373255860236) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10067542152) (lf 112161461657676) (lf 10067542152) (lf 10067542152)) (node (lf 1107989974220161190) (lf 9371900839435329765406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728715) (lf 16845438984) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 8781532965983954173972) (lf 2056435) (lf 2056435)))) (node (node (node (lf 122887) (lf 3309861) (lf 134152230699056) (lf 122887)) (node (lf 127005875364007) (lf 13423370312) (lf 127005875364007) (lf 127005875364007)) (node (lf 4362592313) (lf 8265105209906579554348) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 137999849816102) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 9297942718657935556624) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162635) (lf 109963242962996) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590605) (lf 1071984265065775208) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7674638247921714299016) (lf 9663963152) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 7527172387765978988572) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 116561923440716) (lf 16309182611) (lf 16309182611)) (node (lf 66528440148023) (lf 9002803818478277361676) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14832345229) (lf 918841537910636588) (lf 14832345229) (lf 14832345229)) (node (lf 516147) (lf 900814494748966956) (lf 516147) (lf 516147)) (node (lf 15101305045) (lf 792718755963994124) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 792716001547780118) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 792723698129174564) (lf 1106053)) (node (lf 15100780689) (lf 1144009973803499566) (lf 15100780689) (lf 15100780689)) (node (lf 4362575925) (lf 1008911880922333248) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 137998239203342) (lf 17114603743) (lf 17114603743))) (node (node (lf 13490004103) (lf 3326257) (lf 134153572876356) (lf 13490004103)) (node (lf 1044931881915957384) (lf 15033720928) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 117111747322053) (lf 9297978763947629002798) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 16845766704) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745239183) (lf 3162479) (lf 11745239183) (lf 11745239183)) (node (lf 105015240155279) (lf 138548129792016) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323533) (lf 9150503894947532996662) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 81372987424776) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295474325) (lf 1008913529384468508) (lf 14295474325) (lf 14295474325)) (node (lf 1098981675319574692) (lf 1144006674933071902) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 96766553096206) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 872488965) (lf 3195149) (lf 96768163708966) (lf 872488965)) (node (lf 10773348927599370608674) (lf 963877534855512118) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 843811) (lf 1130511268542185492) (lf 843811) (lf 843811))) (node (node (lf 13624254603) (lf 3375425) (lf 9076897093423981297774) (lf 13624254603)) (node (lf 24741897609229) (lf 6420169578360718196752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 9371864819434403758126) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 13154607172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175837705) (lf 3506557) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 7895981168451274506268) (lf 35737416605713) (lf 35737416605713)) (node (lf 130856783577290) (lf 9150503900445091135552) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727329169461) (lf 127552476479496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282224791) (lf 10940039198) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855654) (lf 8264961087021922041886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 680011) (lf 698139315229851656) (lf 680011) (lf 680011)) (node (lf 136905708437736) (lf 7231871355800711905300) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 1062946276330897456) (lf 13221601413)) (node (lf 1368103) (lf 1008911880586788928) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 7527172396562072010796) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1130538756467507222) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3342663) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511141) (lf 6420241635954756255760) (lf 103915728511141) (lf 103915728511141)) (node (lf 127556839309448) (lf 139649654702126) (lf 127556839309448) (lf 127556839309448)) (node (lf 15906726059) (lf 1071971070926241872) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879456911) (lf 783715955024183312) (lf 11879456911) (lf 11879456911)) (node (lf 864788446912512144) (lf 9150395794262824747036) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14027399313) (lf 139650862661696) (lf 14027399313) (lf 14027399313)) (node (lf 139104664461493) (lf 82472767504396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221203) (lf 1597608) (lf 221203) (lf 221203)) (node (lf 35737953558581) (lf 9150593953745941037086) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 1130533257969762312) (lf 1663131) (lf 1663131)) (node (lf 8389500989) (lf 9002947938064399990804) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 9597689991) (lf 3227943) (lf 13153894456) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 1008918477656555596) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575601) (lf 9371954890327439704108) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 1130517866820010022) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 7379517363785671557136) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 117659824472116) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1071986464089030764) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 112160655638556) (lf 31339638579221) (lf 31339638579221)) (node (lf 12544308438262509879364) (lf 9298167931624653324364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905775538391) (lf 107761535320076) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10551816850382935736334) (lf 13087637548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564861) (lf 11544100908) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130511268005314572) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 9076590800270807924758) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 9002803831672416895012) (lf 1597573)) (node (lf 15101075601) (lf 954870335466537012) (lf 15101075601) (lf 15101075601)) (node (lf 4094074925) (lf 13691584588) (lf 4094074925) (lf 4094074925)) (node (lf 2089183) (lf 16845488142) (lf 2089183) (lf 2089183))) (node (node (lf 11342520453) (lf 3359031) (lf 130855843250256) (lf 11342520453)) (node (lf 3020251147) (lf 1144037461594194016) (lf 3020251147) (lf 3020251147)) (node (lf 117111747289221) (lf 8265006131814288850990) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257831) (lf 1130538758212337712) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3309935) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 8264852999531353325596) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 9150593966940080570422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395719213236274) (lf 90169080578056) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7822230220957683957892) (lf 1144003926019784732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098981675319459988) (lf 94568603549726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135254830145746) (lf 139652339056726) (lf 135254830145746) (lf 135254830145746)) (node (lf 9372058511608756486326) (lf 9529917454) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1409392645) (lf 3244303) (lf 11140530214) (lf 1409392645)) (node (lf 99517413531813) (lf 13087719478) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 9371729710346070769708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 1071941933398343700) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3506497) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 9150287701274697891856) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047094345) (lf 9150539919346505515054) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899561) (lf 1130531062973005892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10035244958226898321416) (lf 3408255) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369129474381414416) (lf 9371720694350722990108) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130856783577230) (lf 9150539929242110165056) (lf 130856783577230) (lf 130856783577230)) (node (lf 139104933028083) (lf 135249057988616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429905047) (lf 94569275613228) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730988573316399126) (lf 8265006123018195828766) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810643) (lf 1130494775062216712) (lf 1810643) (lf 1810643)) (node (lf 16712122600) (lf 8707655917696434176020) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 7674728336952530599984) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 13087801408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 7896125292435443646508) (lf 12819292335) (lf 12819292335)) (node (lf 7852597349) (lf 882795697320525860) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479126669) (lf 3211601) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304812916909) (lf 7822194185559232315408) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679563) (lf 8264961099116549947444) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 15838961772) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 864780748316999696) (lf 114908697043081) (lf 114908697043081)) (node (lf 3557187603) (lf 9150404801462079504412) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229187940496) (lf 123158724870216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9298276040563618513076) (lf 8707601870102859120652) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269899) (lf 139649252352126) (lf 1269899) (lf 1269899)) (node (lf 1405158271937331252) (lf 138549069316126) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6510321741) (lf 698136016963354636) (lf 6510321741) (lf 6510321741)) (node (lf 139104127525053) (lf 134150351650836) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3375405) (lf 1098992666072973368) (lf 11208351879)) (node (lf 128104447402149) (lf 1144026466477916236) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 7822230230848925761582) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 1130531060959739942) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226311) (lf 3514795) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060943) (lf 105562780467216) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 9371954894725486215220) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 1130538762775740532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 8265096193911231774748) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 139651667968076) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672183) (lf 129751768203276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 86441664369572064459407374) (lf 810743601377476654) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056381) (lf 864790095776448564) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 1044920335097200652) (lf 14832738461) (lf 14832738461)) (node (lf 8523849825) (lf 1044917583901818902) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8560172045895129923620) (lf 1597575)) (node (lf 1351843) (lf 13087703092) (lf 1351843) (lf 1351843)) (node (lf 8389107757) (lf 15033761888) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348688) (lf 1071941932995690510) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13490069641) (lf 3211577) (lf 129757942218856) (lf 13490069641)) (node (lf 15772000427) (lf 16644595832) (lf 15772000427) (lf 15772000427)) (node (lf 8412634141899923931268) (lf 9371810776238875213870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365787996326) (lf 1269816) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781442908838841073806) (lf 819747501627588636) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 138550679928886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 96766150443016) (lf 16577880275) (lf 16577880275))) (node (node (lf 30238650327047) (lf 810737553727979550) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508531) (lf 7895990176750040891422) (lf 65424767508531) (lf 65424767508531)) (node (lf 135254830145686) (lf 9372063005305799114848) (lf 135254830145686) (lf 135254830145686)) (node (lf 8121147497) (lf 9076734911060837531662) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 4630683653) (lf 3358995) (lf 114360350015526) (lf 4630683653)) (node (lf 125906229469349) (lf 1144014371850010678) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592287) (lf 7084369473998944649260) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 1130494776001740822) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3260741) (lf 42333143965709) (lf 42333143965709)) (node (lf 90673421238059478307651620) (lf 9371657637358869921808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259970569) (lf 9298122879135705120814) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425576) (lf 1098986071620747332) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10035389090457605734408) (lf 107212047671312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751783081) (lf 7895990175650529263644) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535388905489) (lf 117660629778496) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664576181) (lf 6051198665889813790732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237141) (lf 98967322124340) (lf 1237141) (lf 1237141)) (node (lf 135802505322663) (lf 109961766567966) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 882790748243132424) (lf 1827027) (lf 1827027)) (node (lf 1007731) (lf 9932570644) (lf 1007731) (lf 1007731)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 9002947953457562779696) (lf 2617319431)) (node (lf 100616656707719) (lf 918844288233209928) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 9298077842039919706156) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 112711552835717) (lf 3424597) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739076749) (lf 6715398548333900709904) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663115) (lf 105565196386356) (lf 1663115) (lf 1663115)) (node (lf 13429720636300764741676) (lf 16846323828) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11879456905) (lf 918841536031588368) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 105563585773596) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 139651399532616) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040562678857908) (lf 792710503989641228) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1405189058732695604) (lf 9372080983420424912926) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8389369941) (lf 698140415009931276) (lf 8389369941) (lf 8389369941)) (node (lf 1139548160517701820) (lf 8707601875600417259542) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 40133315338245) (lf 3506477) (lf 16375513144) (lf 40133315338245)) (node (lf 97318121808009) (lf 14228676692) (lf 97318121808009) (lf 97318121808009)) (node (lf 55530505183301) (lf 7084369475098456277038) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449944167) (lf 1130538757541249062) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961376916589078724614) (lf 3178857) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 91276186993368266130636814) (lf 109960827043856) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114897932) (lf 9298276004821570879540) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 7231754255613330292744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190509587) (lf 810737553593761820) (lf 46731190509587) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 123155772080156) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 9298167936022699835476) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 6493920524759159963662) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8191210140077751713934) (lf 918841538044854318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056383) (lf 918834390816620598) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 1130537656284774412) (lf 6510338135) (lf 6510338135)) (node (lf 8523620417) (lf 114359276273686) (lf 8523620417) (lf 8523620417)))))))
set_option maxRecDepth 524288 in
private def p38731 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47cc466522d80c2021a915c513093d48a630885d0a3fb47f443a48c580be23148c852278d8e48963448702a4471a24254522183ca012c072521f80c212a290ec76d0ca1486e38e840aa43311ac1ee521787760efc20552158c4e465a47dc92711f618ca909c6950d7d09be110826ea423208c041520fa306020a906c8c72321482e01080eaa32b1a3c8ca52098d961bca903c691232d478e8f186eea40b212c42b52038546102a8c1d183117548060f48196a31308743488254811308741d19189011147fe1798252a3fb22b44679190a3f7014c0e351dba3b621d28fcc905010d167e2cf8086918b23144928821010d241641588ad120a1a9a8fbc2d50592102a8fad0f5118d47ce4778872a3e3170428b51ef8c8e1c4a8f6c6550d5147ae35491e98952479e8b888fea3cb0bd412951e38c8e1d522cfc82b115a233c254459d8b3a16fc2cf51e18aba166a8efc7190cea19428ecd1d90349431e23a90c680bb01740d28005010d477602581e5233d476e45689050d4947661cb88caa3af1a342c884aaa3ab46fc8e9c06123a3240c8e7c087079b23bc41443cb87960fe41e651678436459a8e6c21d074a09548bf86aaa39721bc41bc921106d245610e8253230e021a423c21d02d20e8c12a81a510e20e5e48a884687270e5c1f88392a39318442cb50fd88be43f28e3c4c10cd61af28e2c5bb0b6a116c3f7475f8eee44e23acc4d70a611be63af86390eb11bd637c86370de91fc61fb83ef0fe121f648d887ca3871cac3968d38a38314dc29780b3023d46fe34186a8a37b0a5418245798af217428ddc6cb0e2546e638c8756a36f115c1e251ada35a424a8dac6350c6e1c4a8d9c7ab1f4146c64568904a35f249446284a88463086c01c82bb046146b684c87a920e546ae055811ea35302ac07351a7a1c6102c39083688f2b1c643ad47918f2219043ca51a5844209c634e8270a34711d42f385e90945226e491889aa3431e3c3c683c30b31467e05580e4a33b075c0e880e4a337157c392519984460a740155179895245e4044519780c245ea8cac3a504a9464e00e8650a3231a44254491f922a247a8c7c35d081546361fa840705c5462e110869b0ca1462612a9187a18620828c2c60d0a61218604288612307249c411488b9242222a8c0c6a704a645fe86188fe91132494444517da2e223528bdc4a9010a45e646289251041237e49188dea2ef047c29851758d261afa8b9c00d10be24944054f45807201047a25171924a23128b7c5bd0b9e14628b6c21b046145a63e39168a2d7196425e8488a2d31c6c2e8516786ea196c01e8232a2cb0f6c4358925113902c614d80b1023d458e3a887dca2c306c430a81fe81db186c23087f081d303a400880eca2bf150409d515d8bde123c28c515b8f8a184c3c487eea2b311548abc7c50eda1fba8aac74d0e7a19423efc7c508aa183c3f78699085217ac3ef86cb228d13fe307915089f713ec2d284fea2a71f0c2f887430fc145463e284550fe1453e2c9881910b145366a18d9d0ff2366a8a5c5f50fbd452626e87c90c2e1c143f883fb0da9451e3e187dd0fbe1c643378650a28b014c24e480f90462036006880f1019450e3e2876d0fde16fc392514188be1fca89fc66b093544f633682770d8144ee32d8230a273116c3f6457d8aee15f42e851378c3a086289ac2210d2e09ec13651338fca309a898c67f0d5544be33486bea25b17dc2ab512b86ca102a894c5ef0a39449e83990930f46426a892d115113d23e631988f90d552dc6217843304992cd656d8b7101822cd23f9c7c50fe5228648a88a0a23f11d488f512388ea087c02a802aa24315742e8511f8946151c250511d8ce21444251511b802606f288cc5ef0ba121064938840921f24944874e219c42387c2e851178cf2015424f48c191de230288ac92710c121a60b8840a902f205c43440b583ae02d2889c0bf01822cca888c5e909ae152428c510f8fee31ca881c239005521568818854a21b1f143f8510b8f8a09c434d869d0fe5442634e826ea20f08841385105884a0d0c2395103926a23c20c5c18b032600aa880c11d21ff0a6c19050fd8f8a185c38887f0a1f717a42a98518917b22f4418c921106122fe45f8843922a210a485c9211215225638c8754903f207c44a50f98bd610bc87bc7c30fbd43d649388ba91c724d447148e5909623ca43cc92d10f1206640c88e4a1e70cfc23950f1918223bc43350ef9126248c42650ed8d761eda3f6c7c50fd943ae45d8927120143a614d831c8d8b1a5435e46c38d8618d4362492f903a24ba873c6990f1d43962008324a1c7088c112840aa1c30a6c17450df95fe0cbc62850dd8f8610cc37687e0a1b710ec864481b903620f409d50d99162212e496884aa1af08dc21582e2912324b444850d588ee11e42e8495b92b6256401550d38ab615ca868c55b0b25433e1ae90cd853610ac20550cb839617940ef50c986aa0ec2863c6750941431642f90c3924a21aa442c91b1109220649a888082df05bc01550c18aba161a495c92d125542fe45790bd926a215242ec8f710b924ce49a8932a17710ac17248f991fe249447c481d903a214285cc1cb017a078462ec13b1607212c496883a95b72c0c62e80bf15b52c0e05e80c3160542de0e585db0826077a85ac1cd0c0610fc0f950b389b2145a858c4dd0a5d) (ReplayFast.packedGroup 6 0x19e4124529782d24a5c0d252e585a20922290c6112469146e28d85b90a41498e348806d05ea45fa91fc65924c648fa92cc3170d36441a89dc31722753f7692c8fdca1d743ac91f52e38e6e1942970c16910194b7e16692c98d9e4b22923c4e30ddd235601d84ef11a920fe43e883e91ab151446b88d521ea45c4923523d80ce488c17b923ca5bb0d741c652db8d3a09b296cc2a30ca14b5e48086a2a5ab17142e78530a5a7160425152d18d0647ae32c91eaa59f18fc37752cd8c3207fa965c6d3259302b415348bd8cba02a401d82b7018e22f424452c78d26199c35f52c58cd21a543d686bea58717a431252c189ae145a95fc45b08154af62f587d8a47301a491c52bb9152212295cc5e70b094ade47f92b5a2e24642959c6cb11d545f68be8544a487195c3d486a8a47f00ec92149238cc2122a489d23f24e518a6491886f0c52244a958c61908b207fa408c81102014abe02492ad8cd6127a8e6c2f323994aae25491e70d5549662c8902a95f70e8c92c40af815e0392577caef03462bea954c27d00e60292953c6950f5a4932952caf103462c2241bc6270911204641b8810a547135c28c516384f201cc8b146ad8d22211a355c6ad0c4e1aaa950c671250d431e2c090c6a53f1a4c360529d8c3607fa94dc60f0c494a6626d80b4a52f0e5c0064fe187460e947f05295902a21ca923d24709114a4e33386c0a1d743ac947526980ca49a2948c68504a54a3e32c86a6a4b346448f99188866b11ac19a524389de45aa917c7b90e321eda8bfd17f2321477e338849ea3ab16fc2e38530a39b04048e58252a343019c8c0d1910d220bcc8bfc8cf10eb21d41295163861a44ee34d826ca21712c480e50b98b6a42e286dc60d0eb1210e421800c925b1e8c496491392261c0a85cc5b90a6115fe86a857e926b1a748d0492d8d0a473248ac05f1229249e25d91d4924b107485c49238d0a4602490c68522fd247602f92589237088488548fd88ea4a3a477c05b24d12276349889c91db017c8ff48eb88ea477a474c06d245d239e03692429173086c89d47df8f86458a27fc7df09fd077e0e581de83df07340f741f5839a07d23e8c7bb0fa108be10d822e846b086c11a422d843608b2119c21b046507860e581e083c7072c0f141db8396076a0eec1cb03b922b61e790da83ef07340fb41f3839a07ca0f8c1cd03e1095e10e825684a7087412947e78f7a1f9a429c8b910a5223e456888e905722b4415481591de2052466c8ef119920ce477883291a7246c469483d923620f2449c9231125229e49688a6902724b440948d1925a234238bc9350e2d22a649a88a882db24d40b64897926a225a46cc92111b120be493882e901724944054717923a1c5a319c8fd0c6516ce47685b2915723ac2d948a991ce16ca453c8e90b650fb645583ec907f22a41f64813914e0fb20b6c83f02d90036409800c90232044006480b9016003240ac8150019488e0339222a31301b48c4519b8f8e466a118c65f0461464603691908fe3183c3f84f45807a3d128b0c1d322c1452e3e1914aa28b11d48a24b71843e2dc288ec475223944fe23a913ea27b1a5c89e417983aa05e2392c7c70e490a9e11182a68fd71f143f547ef8f8a1fba136c22104d909ae110826a83d707440f5424d843e0932125c21f0495091e10f82468493087c124449d88ea1272251c47509451b563e486d48fbb1f0c3ee47db8f861f6a3ecc7c30fb10da611283688ad311e42b441ff83a607fa3f0c7c30fc1127e23a849e893711d424d43c380f20f0a930c61724c1456e22d915a81db1f14076511788ea445a86ec5f521b94a3e284849ea21315742cb42ed834e00aa12ac685043a442412a42e785ce0fcc176528d8ffe33f2945c0a902014a2601080e2a4571b2c37750cf8ce248aa47bc457219d214642883ed11ee22aa43ac8ad10e94a1e26b851ca303087417a9180a50b1b2c858528388ca0f7a940c6990d9619428bfc7a3232a44268bf86a8878708841e19108a4ff47a4353527d8c3249ee26b852ea4f323cc46ec92d11b949de0f68218a4eb4364236457fa2d217440bb85688af315fc2bc5273843a095291cc21d0d0a48e2938c42f081549be091808484e301e411083c304e149b634184a8a43304540154829a43220a2935c5e70c49479610e91e4a43323bc4519218a4d31a148ff52678cb219fc35347a58cae1e948df52658d0647a2931d0eb237d46c68d8882aa4c31c448a0525f8caa1a9a92ec081056e20a419988ef1119496e0948080908f01a4423490984f61b0244ec2850d8121ae49389088a6f135c2e845338a66170429b43dd874a46544358925113a0f7292cc3a522ca465241ac9251069244e4908912a4af0adc32e84f524610cd610e8334a4ab1c0c929c875115a2462452c935114a0fb2928c309081547fe10e91fea49f1834312524d8e321e32925c667241149261bc856d030d491e31384a8a48b10bc1c65243874646222c6c77d079516262c485b70b1947f603691fd2329490621282e2894311d4250523fa3e612aa91ec101106e2322906c5c70b82165a45dc8bb124e01b4906433584a60cd4444c88910d548ee1f9831aa4730e8c12a52378b8e165a915c475009e48aa91ac4d70a69465610e9194a3ef47dc1a85233865a2fd2918c6c70dbd1c063f28700a45f0eac8eb918923e7)) (q (ReplayFast.packedGroup 6 0x46bc18d8e1b0b9e07542de81d728160adca0489db005611d428f940da4d213d473482f31c21502e6f18dd71bc20bcc15a89daa8130fd420382e91c360adc4f653ff93de501a989c1d503ae4c4a8d7ce1b07ea101c17489e30b9e16f4295851d0a5607540eb93ff056e49a476684f108ea448c736802b20421a44036863d0462127c42f84af235d4ffe29581d503ae4ffc6f082b524d23b3423a940793da00aa9ffc52b03aa075c10f912300563b3453953138492087c31d802aa4d307540eb89e513ce00aa766cecd09e213b46f64ecd9be213d47564e1b87ea101c17489e303aa075c73c926900563b3475c86911bf2087c72e82b3136e07444bb80390c7a386c4f2849f017e12bc4a591970142373270dcdf9043e397415985cf0b7a14742a5852b1296049470d4ecd87ea101c1748e79043e39746fc82b30b9e16f423d93570a3e217c4f290c309de3b34348806d262549a61fa840705d2278c73c8df90b9e16f423a851f1d7200ec348806d24d23974159866513ce45b4277885f1d9a430c989d1ff0a56386a934ce790d2211d475c803b0c7609249348ee50506373409784b5232d49a673c806d0d2211d475c84b30cb24ffc989806d0d22075c0e98873120649a4129930f1c360bbc7669405829a047a9ffc6a1051d278e2e781d50b7a075c110802b08ea18ec28f93ff1bf23ae401d89e31cba092413a82771b9a3b9409784bf27fb1a0c8cb49e388ea3ae401d81d10566279c4bc80bf13c63b9423a8eb90cca0acc01d89b904fa373425a93fc93c7253423a8eb9096622e44f189b910ce02841e68dcd2807018404253ffa7fe47e2a00d2f511714ffe15a89eea7fb01849a851f98c7611d48fc82b713dd47e66f68de10cba092413a82771b5637dc01a84bf00c21a0c8fc49db83aa075c4ed89d900554fee15a8de0a3a7075c0ea91231bda00b40238dab097e474c35347df8be210bc3ef53f9818607829fbc259051d4fd623c8598a7e719c433785829167226c45953f18f921b4636885d0a7df088c110831aa7db15742c253eb87164f7a9f4c73f0e9e19429f3c6410c6a1d6a2e0c5db27c90b162e385c10b350b0616283e305814f9620e80bd03c12ef6300860317794f8e21a87dca76717e49d953e1831a0e4a9eac41106524f529efc67704994f7612d8286a7b716bc272857086471dd430987ee863f0c8c1fd831ea7b318440d5859aa7af1dd493053d5852a0b0a9e9c25907954f2e3c493caa42f485c14653d18c1e117c88653cf8e5e0dfa0bcc56502f14f3621490f6a79706dc1e453c98c2645429e3c4df01694f1605b82bca3df19048f753c38e3e15a29e0c2ab06f94efe9dc8304a77b185c8a853bb8eee1fba9dcc85d110d4ede12c831ca76b19dc33987e0a76710d487b53b184b600aa9d7c7450fb94eb63379208a757137c08280b4a753093c3b083caa74f09948db539f8d9619bc377538d8bd610cc307845b21ee1fbc88686e327190346068939ea74b0a6c19e810f0e22117c19053a3846e0e329d0c6970d794e7e064802aa73b0d149cdc237050d4e6633884a0903f207c470539788664e562f587dca72706542c343af849e0eba0fbc4450c0e068c3b381f707624e4644d8858a71f19d424f538d8d32451a9c5c85311c14e2617482e30ce6092a9c3c18d07214e1611b838ea70715742cc538187f20e429bfc07700554df68b4875aa6f7100417253798aba160a9bbc3fb05c94dd62d584fca6e71b6c5c453718ed6068c1d8536f86e622929b6c35511494dae20b85dd01864da60c281e2a6cf0b8c9b2c29f0ddd4d8e2ae93618b0e160c9afc05323bd4d7612c831aa6b719b4123515f818203e419581f522be4d6641e885a9e270184036806b1e254d5e332930aa6ab011c1245125a6420ddc892525b80b6496a0b7c07502dd4d4e3488252a4e31d6c3aa835d24e14d46985812f10c1496603b92588b3f1a0c03080330b3d4d3e4418304a523183c3f749238ada248a489c58f0732244a89dd1f324e523be03b913a85f7196c019868500b6208c4109115218622e411988ef252249cc1aa841705f20bec4528877058508b61ba822ca66319e4998534d879a02029a5c27704954d2638e8368a68f185c3f75201809648029a2c26d11ee09ba9a1c0510cee0e2c1255341809e127299fc129232d4cf632d930aa67719e402a84a2a6731a0c25d80330cb64cba99bc617266b116c3f7533382e615a2937c02f00b649ba998c05509414cbe4828084a65b14042e8527f8cfe49fa995c0610b3d4ca68d7885e91fb19ac26088fca18f014c86348fd809e23f2455c8d31155479634591e4a64f02142a288d910494c861bb9320a64b138c991c66509114c863318232a63f12d4254531d8d12167a98dc1950721136626c86d4a6330d741e45125a24a0f6a98bd2b510414c56177917ea6272334254531181520bf4080517b8d120184017813122f54c3e25b86a6a3eb138c25491f509114c360329302a61700e4159916ca61300fc1ba8232a60f163c256530580d20e8c9395303815204948e65301896601ac96852ff8cee092a97ec35d08ae0f2297dc5b50b354be60ca90c0a5ef06ac0bc52ef8506011c03992eea5eb445448086a6a453157491452f3a24a0f7a978c2ef04a54bbe34b866d25db09bc136824b11ee0922975c67904954ba61fd82e8a5cf) (q (ReplayFast.packedGroup 6 0x5842958e110152049403380c515ae05fc4054ad586663712482c863106224144f1c0a9024a031a486c185071a30e2482c52b1b590cce1998df2911b04d42958df08667024c4af802d025e0ccc486888d120a14ac70c490580c2195425d8683265d2236030812f005a24144468eb500aa396c1188917a69a219a446c12f096a2232482c65509761a0c482926e921b173c2de851d06660adc4af83f5080e0ba462d8061025e13c47668ecb00aa4ce481043338666257c32f930b10ce0f3471048bd89723b1a414c7f918e920962358c48866704bc15b895f005a0fd420382e90b9e07542de85cb03ae0ccc412882922460144336823d0a3e22f448684f51d3239a402f80811042430c8ca8ec30e321eb42c2875a921b07445968c390b7a172c4f18e30917b16f42e7851f07ea07442e587e10b1622f461c8b2d18be3154483c72f030a38e245ec4f51d323afc7168379187920a603e8286904b0adc7054333856e0fd420382e917de024c349812f056e01f44af802d002e16f42e58277104a381c19988290152241c411882f018e138c27a8e5700a619ac26091c7227e462c39c8586904b04bc71088250a56236481084f109721512414c8bd01261a4c09782b700fa257c0168e07066602a44838823105e031c27a8e57238e20a43849106920f00b492d48298f320e644148e20917b22f413b8e54917b024c09781d503ae23bc72a9123227a12bc7068e99111b13d445e433387ea101c17485cf0b7a14740b3902109e22b52049c09312be00b4199888d066e0ad432f916d10be243c4838dd100923af2483c2ef244d22361fa840705d20bbc2e785bd08f6147c48689170d8e22346d59257120e243c912488d8b7a173c23d851f008e379c4468de0922f37440238e5e921b197401682b522da217c48792271bfa3744446c4f5012e2fa219bc33700aa01246d943379b7e011c72b433381260bbc4af802d111a379c19b865f22da217c431890f11160ccc177812f244e37f2446c09305de257c0ea81d7224622340978dfd11821b1c34480610e0612a44668916911b075c0ea912305de00b4030888d24ba230625a8dec911b0214412888b06660adc6f94337805a379c6f0812f066622341e68df88127243404988c11be636cc097895f1bce39547108825111611ac19b4e21825e00b46fc4c2b896a395a460c65f1be6024c1fa840705d2257c48688c10d8e379c0eb81d30462218c485888b0dbe30ac2788e211b86386c6d64e219be60fd420382e912be243446086c71bce197c11888631216222c36e812f066e04bc6f385cf0b8a14bc1fa840705d22b642a8880518d5386e0a8811e9c170fd420382e917dd024e1fa840705d2257c48688c11bce024c6f0865f00921b1c016916d10c6242c36f8ecd1b9a375c17b809717c137360eb81d32809024e2de85cf12be012428f83f5080e0ba448688c10d8e379c0eb81d30126197c11888631216222c92b86df1d9a30aca028e1098570bdc0928332812701240eb81d31cae13d46158be905ee024c08f8e069b5f024456a48c19bce173c2de8dfd1cbe23046d78dd10092147c6e68ebc9b5f23046fe802d025e2b04118886310ce20c46d74dcd89ea2fa26d7c3cd1bfa04bc6d7815124b6387a6d7cdcd1bf9230632f8dfd005a08c443383cd118236bc0248dd1025e37e26e6cecf09e237326fcc061010137360638007010136be6fe802d1d7a13d424484b5012e3742486c95f07ea101c17485cf03aa07442de85cb03ae448c028851f121a3af46fe8e3709ea0adc5968be9047a30e44f1c1850b0a3152486c5bd0b9e075c0ea91230a3e257c02383f5080e0ba4363890d1b5e37b46d5865d13c6378c13686971bee12d4030927e9b5f0adc5f7490d80a2011c016823d1b9a24340eb81d522463aba486c2b703a213d432e925718562cb461c890d05ea2304244848d030a389c6d78277097e38d26e6c6c7008e075c0ea91231bda36ac32e89e31bc609dc6fb867f23a5278e17a868b00be262692a825292bf0fd420382e903aa0ff40eb89e31312087c11391232626257c0158e0b1b9a0adc8fc8dfd1bc60c7417a8a089b9b16f42e7851f080e07441fe8df91dde3ae46e6831d1cf20bd44ff80c312f93736344803b04ea09dc6e68ee5025e12d4030808523624a3a705c3f5080e0ba4705498987ea101c17489891bce382e0ea81d727fd379e6f393fb1bf1379e15982b71cb936e66dc82f705e639f26dcc5cf0b8a16f42e58e0905ea38824f3c1d703a6279a4c4c9e307ea101c17485cf03aa0ff42de81d703a63a4c6f38e951ca6262415d851d0a3e11d40158221063a39944ed82fd1c16279e2a5811e93c70fd420382e90b9e07542de81d713c63a4c6f3895f1ca60aec4c4851d0a3e11d401582211cca08c442f869100da430c12981d3133614ac2a58e0b01f2252a4c4ce53057607540eb926909e213d47458e8708ea00ac110863d093e130c260828b136d257e6f38e9307ea101c17485cf03aa07442de81d7043e448c989802b0a3e3a1c27a865d0076279c4c480bd12be386c52f84890142230c6dc882b2805386e25984b51d220a0c6dc49e387ea101c17485cf03aa0ff42de81d713c6386c8d7831b2812448c989851f2816378c6eb8ded00ca460425984b51bee0a0c6d5540b856e50344ed540987fa0fd420382e913c6) (ReplayFast.packedGroup 6 0x31e13b88ee800f12c401d854511aa235c003882f018d121e41b805b0b9e171429783f5080e089c1718dab1d1a0acc049859f00b6020c33381d503ae1b2c349924b0de245bc243847514b61244a034a5b850e1b0241bc05b117a3a3402d8eef106e01840ea81d714b63784891824714d237b252dc06100664c9a41bc05b1d1a20dc777802f00c22b5241bce8d00b6167c0418093080e0fd441b82e300c200bc777866722f6021472f88210d96492c8b88a5a906f016c7468eef22fa016c7468eef0b3e020c03081d703aa448c0178b6715ea464425488371cd12bd60eb81d522462bd25b3c061241d2bd6265913c94b71bc48b7848723223942243c4750d2607541fa85bd03ae08848c5802b0922031435e417fa49614ba041c5cf03aa07442de81d71bee3724765802f1dde12e40308af501060acc72d821f224614642668eb516ce296c52f80bb0056014471a921121ea20340bf8486810737dc6e48ecb1dde2bd403084b9005e173c0ea81d10b7a075c6158e5b043e448c28c84cd1d6a2d9c6278a5f005601441208e3519ca06140419183090d30ae03084b9005e2b5257ac061097200bc0ea81d709de3ad48918e5b15ab48549a849e78e6e1c9249ac2770d7d241e3128ad6918314643794825810a461c8f240c58e6e1f7202dc59f1da6016c0628934866f378c73e8e931c11091e01780351bd9016e0eb83f5080e016c17180c503a20ff40e98151023e0c74412913c80b7024c0628e8d066e091c02d812f1bda37f401a8061096a4c7202dc0c501260cdc123805b0a8e3a3420383fd120e0c7419089e702a244f456a88c118560acc56c4ad5a1be2bd2483c3f507fa11cc48349e787ea0ff423949358b9e171429c490780b63a342a5890595ca2bdc19ac32915b1016e04983f50b7a1bd43ee83f503a20ff40e9805b066a0544412c47318bd1a3e3449196866b101c06283fd0642024c33386f30c7e3a3419a826d1b722fd219ac05b018a0ff42e28093221a075c0ea86670de61924325802b0c8e0cdc2de85cb0d760cd49538935050e014411e93ed0eb50cd620380c507fa0c8404986f503ae075433386f30c92192c015863f066e171420185cb03a6165c19a83c7050e06f402881c6866b0ff42018825220e1a3c02b405b81261bd40eb81d50cce1bcc324864b005618fc19b8247018a3a3420383f507fa100c35e87ad08e6016c4128057066a0c84883868f837e0f2219ad1d302a2437c693405b848e0314746840707fa075c0e9831d1c363b0c6dc83351de639f470f868f00b50cd67618e710d16016c02f83351c19016e02d80a91be5016e02d91cc866f199c2de85cb0a0e13049af849b0de61bd431f8337238d091e0628dd11b56024c746840707fa241437a82471b6a0c7434589e7261a36b2123ce8d018a024c3338dab120a1bd4378863f0a8e1b046d58e8d04ee091a482cdd10cce101c1fe8247104a0c7433388251b6a0bd46de83f507fa11cc2358c98904b0fd4201869704ee1afc9ad93130e8a01441c842479b660acc6de83f507fa11cc41240c59d1a024c36589071cf2031433392090de2138c56a824721f636ac6d98dbf05664d5c01c8904a1f7024c73c91d321f5487e019802f1bc143ee04986672412151c04986cb0cce48243788ad504421a4c1fa85bd0d7a1f74378873714ce1942123c69304ee091a56ac69307ea17141fe85bd1426151c35e87dd0f5a1fba062c093120e39e42cf8e8d1bee372475a802f025e2b540628e5a95ab372490f80610ce648242718e791d6a29a6042882321ea48542444a6180a24faa123c21f07ea16f49898247002e4fa43ee49078b3e3b4c34980930d960fd420382e30ce6087c2e283fd0b7a241c53087ef142644f42a386ef0fba1cdc3a28651002e4d2a530c5c50d2619cc36583fd0d7e09dc3f78a13880e0ff4389852b0635241e3498dc51d1a024c1fa840705c619cc0eb81d5043e241c35f86bd047200ac295854f1d8625aa483c69301261b2c1fa840705c619cc90f81d703aa448c10f85cf03a20ff42de85cb03a61eb423985830fba1bbc56a802b120e435c36090fb0aaa0862483c1d503a2092c0cb86bb14c229a4509890713092b56349823915a9487e0eb81d5224647e66e291d3896a3aba2cfc59f09763712772c0c3159d223625f8eae8103208c040459f9b8a3a342cf888d025e3b92446c1d703aa448c7468ded23a622346fe51d383ae07548918ded236319fc93388ff22e2487a446c035111a4ff273cc6711cf122364468ec28b3f3a346e2859f025e3b1c72c459f8b3e37828d7c3171ca146067638e569ddf04d40978df09dcb00bc9fe4ecd9bc23b1e03093389d8704a40978dd69d73173c2e2852e9d2702a4092923c9cf3141c9044e5d805e48b271cc06109553886365918a9c1719c46d74df98d9644326f3c6590cb63a1c02a8e529b5f141c24f495b82c2256a62fc54d04312cb63a187dc95af11cc10c4ad58a8e1b024afc5cf0b8a2436349852e8def18fc37b43378e86161a049ce8d01263b5a199c39908d60f5a062d35710ce0f3425a922c8127257c1fa840705d2024c1998ad50b9616f402480450b0a173c28f80471be60adc06284f518aa38c40e88b2d07ea100c48640c58b9616f402480450b0a0adc01683371c5a03147568ecd026636ba062c21b056e08c442f88631062)))) (q (q (ReplayFast.packedGroup 6 0x3bac34d918b04c60bbc8a386cb0b9e171438986ef0a62151c3c0877f0a962bbc07f426395aa01640178085104220d494540c7818e011490f8ad527fa001c03e828b04c601e40228059243e3b5c56a8085104245c44119115003a3a4472d8df71c3239249ab93511d26475c75a86631dce3bac9598ee895ab12ec76948d79c0e488c72f467f91ae3a4474a867f232d031e96a918d008a074456680c717de2c94061854b182d2b4e73682f31c252b462a38530866f0cdc7324ab7809a2ada567c197038d2b2e16c850f01d12ade33982df04912ace0a9808b000d2ab6287919c829705040a5800694bf199c3794a4587ea16f437a86f30cde1f724ffc1d503ae1924325802a93b72b440618aea938b01044dcd3231186205c8b64985880e0fd40e881d701ca03a402682e4917722ec991497d82ae010c05248618cca0104430916c92f3173c0e885bd03ae03a4071804f0a2d257e98b808492b718240fa48d789763a42460c87d1169210e56d8ab68b3f167c4218123024e370a421cdab025637c22cfcdad1bae04c4709458b83a2094e0e98218818f3b346fb40939086061a041c7750b2d01160228df280b71a442564045808a3a340978dc4808b3a34003806f1be6049470a400780b6001c04180930136028c02240838106001c02d83f503a20ff40e981610a922b5a041c05b0126001c041809b012e011204aceaf09663b4a041c1d503ae020c31d863d0055020e049800700b6026c022840703aa0fd40eb80c70056192404a8283010502566f981d703aa031c0158093000e016c04d80451d1a0fd41fe80952412162c13a84730b3e094c1598e5b1caa12cc417c46b1489167e0e8897924d202fc0b0894c8b17101c0e883fd063a37346dc897d13b6030c4ff40959be6075c0ea80c70056024c003805b0136011474685cf080e0fd42e283fd05c609d42cf858b1cd21a0c0368095013639a429593031c21167e73a869100da167c29593031c31167e2e784070b8a0ff404a458b896607540e881d7130a297c05f895a818f024c20383f5043e192c041409b8ce201242618dae808b016c0038e8d080e0fd41fe8045043e088417189b701360acc0638dcd0a560c72063c2211bc60ff49f78dd705e626ea04dc1d112ea087c6f080c3017a271c2a58946808b0fd420380070136011c1718e8d018e011471885cb0b7a01142c280470b160acc6f9458b87ea07442018beb163a06141c68be2818f011c72c409b83aa075c4e7802a812b0c746e6853880b7001c02d8eb9105e0254765827d11810256003805b0442026c4178ead1be23ae474681d503ae235c4778e13024a0254023802b0966252404f89c4812b20bc6f88e8d00b63ae446b88ef1c260494003822101363ab404986cb0b9e16f428c840707ea07442e582e30b3e031c5f48045012a2f9c23e86f317d619bc2c548d7800e016c110809b01263ae436585cf0b7a146420381d507ea075c13a82e3012e00ac46ac63b0de520be003805b0442026c746882f11aa09f413a88d71d6a396c277803b056619948b684b121e2122246bc4b711ae1a0c87548d79cae1a0c99e865b25e9235602d88c11d7120be02d8eb9105e230647792d4905f001c02d8221013637b413e82751bee37ac6f080970082196425e81d503a21a0c987890121ea4454245823322ce15ac1b581971bb1167e6f882b32041094e1298dec890f38641798e7482ff39441798e06813707540eb8475009200aa02dc5cf0b8a14c424383f5080e05fc171805b000e3a342e785bd1be63ae42cf88c10a32026c25b84b11d69026e09981d1105e02540a48af91566030c5694095813602545568acb01862b02417c1d503ae20ba460c1d503ae0124417c02b026605244b4459f81261b2c1fa840702fe0b8c00385bd0cce257c925916f0de201242629399165a1af2243c64907ea101c0bf82e3012618ec2e785bd08ea2302129c2b31cad05fe2e785c50a62016c0eb81d52246001c746817f1bda378c25881490d2201b40eb81d3262a047a0bfc1d703aa087c023802b026605244b5405b9cda37c40038e8d0126173c20383f50b8a075c0e9806d0d22016c09081251c26047c297870f05de1b2c0bf82e32042094c4368873222a233499e9357261646447658ead0ca6198c25786bd00924e6437887431da105fe348806d03aa075c89180471d5a094c43988cd232212bc25980a505063b2a02dc05b000e173c2e281490a61031e0ea81d7136e26e4015408385c61bca02dce6d000e07540eb81d300b6047c1778083043e011c4b5802a81071a440368df1000e3a3420381d507ea075c17190210566252c4a68253005621b4024911526ae3ab202dce6d1be2001c746840703aa0fd41fe81d70636384c1798951129e00ac02382e320420acc567400780b6001c6e18061090e3a347778df10b3e020c2e785c50a5e14c40bf92071cda031c56a902082ff016c00388bd1b85001e0498e8d0b3e016c04185cf080e07541fa85c503ae001c271817f1dde121c297853124960b8c89191d3018e20bc2778837a40e39a2417d2071bc5121e0ea81d7243e448c123417f800e138c746859f00b6020c04985cf080e07541fa85c503ae36ac2778dbf22460b8c0bf400781263a342cf805b0106173c0ea85bd03ae20dc6d58133090e36cc89185191b7e3ae492582a9000d) (q (ReplayFast.packedGroup 6 0x433385c50d960ccc37786f109c6143c28982a905be036419b87590d1e208c09a8e6d11760222411c06110c220da347c1d703a60c5c03b811e866f01848108e57026a29a2199c00301fe3b5c19985cf0b8a056c131433383a2075c07286ed01c509ae00f919281ff001c76b80010006208c13580ff00ee01149038e7081ff001c33386930d96173c20385c507fa03fc18d87130a62151c47686ee81ff001c00e86670d26007c36586510806172c19992c701fe1c9439d87372696463437840ff803a199c349801f0d9619441fa85bd0eda03fc8a385470ddd0cce2e785c504ee4634568924a84d701840228085104e2284410917121863a340018ed70002199c20383fd0d1e0c8419b8697232e189c3448dfd26a2235c13b934b04d60dac1998ea69047001c0008ed70c523ae476b8001000e18a40308045010a20848618e8d0006031c347833700c202144109171227a235c41191151be64d5c7574337866e36e49a9468f808a001c03b9207232e1a2473e4629803a007c333840707fa1b2c34986510d821af4314871301fe14ac12d831a8c5317141fe915681ff173c2e280ff0e25098e0a1853083933b5c0e881d701ca038c27182a905be394c33289b881ff046c29840c78982382a001ce8d001e001c026804f005a000c07f81c900c220940638629010e098c410917111ad18a675e86291c21031e0078007009600b471b80c70d1d20967538e0d0c531a2499f426380b2473c43341c99dae000c07f800f000e013401685cf03a217140a1852f0a1e03a41548061010e208c410911522e212a4313868922da397a07fc00f000e013c8e94003801e001c02791d31dae00040e486970b8a173c007800701fe0c5c00b86670a62143c904806105521bec026804b009e00b400181291c29000e76b8085232e208c313868d21ea44548b68e57000638920e4c263001e001c026804f005a3b5c000840703a20ff47348e5100c212d40e486930c5203fc736831b021e04d4042886110460aa487a932501d107260078007009e39a425a802d1cfa0724344933f1c11098e0078007009e000476b824f00be474c1318629039236e4412882121864d4a412c02d010d19fe2e283fd221918a600780070d961a4c509871101fd098e0078007009e474c127804d1dae0004333807d04c6132c3498a5a85f71a448bf4263849e00b400781c904c6498c70f426380be04a44af41c9880e0ff418e800703ae074c75c8147023d03fe00a80170cce0fd42de86cb0e26098c37780df0de10166332930880033b5c02c8001095e433c446800100b23b5c25790cf096a3ad2000c0011da5031e71481291c09000e4918e5f1cc6398436587190cde462a000c05900fa3b5c00186cb018e03fc000802d006a00cc0188683039214ec09a82fb0a26460471682df27d63afc74c91e924850bee0e881d701d60b7c3148e5683933b5c0e881d7011203ac16f8e5881ff3b5c0e881d7039219fc9fe812101ca2ab407180ff05520b7c46182fb204103fe27180ff011119fe09a93fc8c53134486741c99dae013c026867f0392138c31490f501fe022472b81351d8d19fe02682a90c52445445c93fd025204d4703852b204118a603088c724d907260e880e902424ff2063ced700c2031c0e48085104643d488a8629148a138c28785131d1645ac74346299dae0aa416f88b91ca507260e881d70391031e0308ed703a2075c09080c7005a00d407285131d0d031e0908ed703a2075c06380e5155a038c27185131d160aa416f8e8722d6394c46182fb902e22e2063c1210d0607440268e5305f6013c7438de70d0647d2001c0591dae000c09080c71d2a018431485cf0b8a2ab429746299bce49fa17dc0e905520bea063c1211dae074409a80610d06031c767850f155a03a4016804d0552397c17dd3291171031e3418ed703a246c4044919d01d200b4027804d0552395c32d94008007016406382fb00064ff2044c50f0a263ab2001c2211dae07540eb8001005a000c01a8033006218a491e867f00ee00ac23a91811c5a0b7c9f580891d7d18a60e881d71d7a18a472f467f83a2075c70886291c0d0bee02c8ed703a2075c33f81c9805a2092063c0591dae07440eb80c70d0a072417d9197104b00d40198e871ca618a6289854585be03aa0e4c0c70d0a01640e482fb805a465a0e4c5451b52017c05b8ed7039207440eb8eb90a1e2ab4075814705be387c72f803305f602122a2c68500be0bd431491e4818f016403e8ed71d8e39441478ab68113195c93f4059800e031c03b8e71000e031c03b854515aa209403a8059008a1a14464802f1bbe02246f548c98d0a01148cb4825800e01640228e911bee39d4773802f10491516063852b000e031c03b804515ae15146fb8e75005e481a2a2c0c715ae3b5c365800700ea01dc02c801d003e01141fa85bd0d06465c2548247005e23243388df111d2236434c9147248e151256bc4b909763b2a474cdf71bbe378c70084bb11d123b6365801d003e0fd42de8263a28e17141fe87ee818f001c02c8045018e1a0c25d917881ff196424440c7800e01640228e911bee38640178ad5010a208486180c71c9201e473a869111d9031e76b8e911c3237dc0038ad51d263b9c365804500b200bc0428821106a45c405480c70ce6007400f807d07ea16f40cc91d700f6) (ReplayFast.packedGroup 6 0x14441db8c1f049e1aec0518505051a08dc6354ee7a1da307a70dccf11c364532768d259123601e40ff4e1b9da218ec31e86370e92386a768ced10d76307a768c7b90e761edc34c8ecf8e0a3ad2766d0fd22993b2e20083f3080e39f2763c40107e60e3a088c11100553b0e05182909d7f18f431d840107e60a841c8838f00a206240154ebd86c21c9275cc38f072201441244eb5951e2a443284ead86c21cec8a14ea789ba1b5274cc35f00553a5630d8e909d2710ac86690e306c21942748c1bf03fd0ea617f83a903dd3a3685e81f49d1717dc0f54e298f0e38a25f6c32f17d925e618e8e790641173e2de85cf12f21472743c45f0f8a1e1c3c08e7da1c64b642054baf887e10ec5d74c31865a0cbc6184e75887a39d273cc07704dd0cce9c883329ceb10ec6444e7188be43fa736c361081539a607c81f49acb068c0f74b7796ee1a9c6b24e658c7218d43c94e639bbe0e52730c90b10c5397e20590e3053e194272dd0bf08d9396602784a29caf240488a822e9cab1c7c3284e538c2e1faa724c48f0a2d38de1978c6a9b6710ac193832d183e330c11b8db29c6b200c6cc4e318c3611843f94e2d8e1a1942714c7810ca1389687e834c9b931b6c6e44e1f853e136270dc7b90f661ad43474e198c0e07d2709c43f03e938462a3915c9c1b1c1c26c4e0b887a10ec66488f71a35382602692e49c0b068c6fec60703e537de0ca85889beb08fc1484df18bca4f926f6c6511b9a099c1e34de786ba08b26efc40105d5374617382eb05360d3a6e6c7710ef619426e4c0c10585370e29d807d027d36fe1828881115d36f60518db9846e0a426dac6110a6936ce14d82e49b5f11248af45a58b4a4f6a6d6c4b7247d36ae341930e9b5312cc9684a6989ae29a2672c5ff21a1051e3318146866b0cb419a4c5f80c24c7a627c45b279530ae2b293d897d710b49c3422d88564e120e7c03d0459019603291fe82db073c0b647178f7e1c5a57ac33915e92fa620e8aee906f183441b48ed885e23b2464c421119122f630b88bc917717a445d4acb82ba2b2a5f3c04126452ace0369352924700fc49143b58c322aca1c3c673076905c61c38170848f19d41234be380aa4b9a5b3c5f927c52c7626292ae95f311548a892810fdd2bd622f870d04ba43a2577c5e327f12bae2f1927527f12b6e88b90cf05c52b5e21781950ea20e4256ac259236d2b4e307933495a31044197846c959317849f246a78bc61a9a559c45d023a07fa556c74b0b0d29a6950851891b30d7c46c4a5b9bea37cc2e84a4583764ac2509d14f03e527160fa9359027926f629a85b90c49024e0548037012526e607781f492bf115c9ae49518c3611843f749498e964e4a483c1af08b20f12476c7450fb523a620083f1046e0b9246cc31d064202ac9bf48d788564dec1c748c98bca078245ec70b0ee61faa45dc4d70a921472446c7750f65218603b91a4906f17a42a48624904b014c2bc939890471bb48a548218e0a1942353c0bf03c11a3e3b9921c8c53328c693832d15fd1516230929c8a230fac21d848708d9141621d8329052a11b41f6848787360bfa1f3c07304f202921dac04d05be09321d9c5050a22174219bc14323b90cce1da83e7076507a602581e9241648020b8c17126910c5e33982dd0491091e02992d283931a74137417f8bde135c914414b8cde478a0a3c37b046503fe2a38758810b01d40de40018002371455988231dae07540e881d7010a12bc199800701fe4674071882109c6144c15481c902fe08840158317029609f40a3894882ff208c0eb81d10666001c07182a91dae467428984e31042021425781d302fe46ac1778337104a15120bfc333000e208c76b8821010a12bc8ce85130392075c0e880e30552138c07f840703aa0ff418d8147048e05fc4a789510055091e04284af1dae208c1998007233a144c3534147848e20940a34333811e0216746868f000e01141fe8073080e01bc18d8629010a3b5c2438333011a2b22199c095013612dc1994629811a2b0a042c68f000e3b5c31480848d4f075c0e880e3055246742718ed71042072441286a6862f467476b81d703a2038c15484e3104202540e483171cb63ad4412c66513891a3e76b882301fe0fd40e885c507fa16f40e989068297173c2e2814b0d1e14ba411c00f0086001a410c1d103ae0b7c07146a79cd24684708431783a2075c07284e301c60aa42e781d50b8a074c410802b062e19644e290210d064c3c47f896b028e46ac95a91af0a5d0c5e2e785c503a6395c341865b0d4e25ac47f8247256a46ac73483170a5d20860e9822125aa46ac17783370cb627142a2c2fb1cd10cde72882fb80da0bea0e4ce531d0e01040e4433395a63a2a131c46b14ad091e756812d1c21051e810812d1c0d03fe0ab8aac81130104332916c810b173c2e2806f0a71000e0ea81d7137626f401540019dae0004001808523a6031c45e4085810a00bc6f98ed70002000c0428089006600d42e785c501fe395c2898263233903fe76b80010006021401a8e8d03a2075c16f833301d6038c2898e692342050c7084089806600d40e881d7018e091c72b850f0a890216030800300023b5c0e881d701fe022419b80c70a1e2ab40a380eb02420aa416f8085104245c446b88611c22488c75e433781123ae2199c277156d022607f8e8d1dae))) (q (ReplayFast.packedGroup 6 0x1a9c424884b217a24cc458846d19922f3430482ed12b607cc66180ef05361b4c68a83a7183e1f9c11683390df60fe41904cc995222a3c8b58c1f046e08b41c983f906be04647484c21a3160c6a5f5ca9902252e862f081de972b2d4c2098d0a970b48fc5bf4a998ffa366254ac74b032a0e4a542c76114f71bec3f34a058856377c1c6490d80fa071a46ac6d70fb5230612d808d064a492c1464113822621ee87e8d9c8a23492c3dc42a78eee47143ee411382260a9c91183158e8a2d9a153c11324461d1421782a7170a332418a8c6f017a23b43ee86d722ba38c218aca99152e1d1461088ed045a1ba437183610ca21ac43dc42a7a44610bc08987450a22486409088ed0fba16d42de85f5054e0c540c48191043203b42308e950d96438c46a8118862b0e4c1c8867307f237e437942a7a446044c47681210dd21b8c10c80ed12a21a643b68eb484931d2411f83928227144490c811303a210b40c682a706ba2fac1c68677043e21ec22b88f708160a8418a85f915ae07ac100804d0492096456a83c7033206cc0db81a90ec200ac53d90d5135a2a142ad85fd087e284a18ac35d03a210b490c8457081623dc0c6838d17d619dc6d08a951d0e0f1c12c831521f521ee153835d02262fac393818d085a0e340e885112432366c2fc8ad703d6080405b8ef327661b5c16f8c312592102c22d8cc917a6360463793d501f20a5443b887b10f242f444088df116207d40f7915f060a0bfc56885a30b521a2c4238572854f367487e82a686270a8c75342a79986489c73a8113031a488c100842d0bf207ac05b93b30dae28141898121069a2d9c77380f91f1623048d582a700ee01bc10f8ab71b3a2a4430b84d70dc2143c147890d27d12816911811327660634100842d0bf207ac16c82df244e330c7738121179a03e4460cf8b235601dc0378287183d0c4e5d08b9515a223049ea4253875216b40fa41138a2248641298113242236741ae842f02420c4a369c121235d0c4e10c845703a606bc483840b06261512089c2530a2248649118a051b3a04841ae842f0432116c0e981af01da102c2a286d302252816288921904a6488c6ce842f06ba048422d8a05131e26342c5840b053e08641ae81af120e03b44a885450d3a23bc9f4822c940b3b9c09082190826116c217835d03a606bc48380ed12a2186c871840b0a8a093c34e86fb0da60a4c4778e0b046e08b42e9838d27d205ec50281df087a43fc1804e0ba1aa451a6cfd26112f21a7418e4253a40e367c288920704a648443ef8e3721fa346c5c28c6f1b0210ec209846d21b22b226b8c23d07252bd60bd819503be076c2f080bd18c5094e9038511243204849118d71183e36cc6ce8a9115ea1b8c374845f04a63a4a6b8d2071b3e35c45bf4d9fa1fa346c1e98d9e9ae310ac2889219240e488c411812104a643f42098d711c1648f291fc4131a2a35b421d923da4ea1a9a911c5111b35481e91185111dce39d46cd8b7f0826481c42588b1244e11b2903c7df1da331ac5648d7c9c6317d42f892069237246c7688e30a447488c5bf522d817e3172911c42b0a22366c4119223244f34541e98d98a447104c7738e7508da22c490fc84b243b1a9c6b652198f8a1f0c6d05215a1fa346a908d0fd1b41483e0c8838ca41711b456884131661481e2098b770d4e2b2462c51ff88261a9a8fac5e103c1478e0de81c69d9b1aec3dc45118a221f2c76651dd836a16728ebc53f08fa13ea46cc3f9080223628e7c5b70b8e147a8e6c2bd044e0e4a8d8c1b1076946be2c588f68a231f2c288914ca32f03bc96651878f920a7c2054e698856090c3a4838e8753073485e888107522292176c6091cd106b60d682eca19b01bc0524511a32e1442767c777268d14460908511069a3b9c20a8e751d9e38d46618d15179a31ac70d81cd052a46c48d7818d230e215c4418ee90eea43328c3c42d0f7621e44098dc906a6461c6b651b1882a1eec424884b103a220445885049d9f0484288834d08c2186c71a80ed12a23ab47688699183e3b3c11f86b7051146be6358df116fd465e22d8617277638d270dce1b19853a2e0708e8a8a23185c09087cb06d6144471a88bd232e06348d7870522921b942ab90b0a35f10ac8c891931d69465e8bd80ed0e161c14230842b03a61f148718e35232e06240c88e95152204628cbd1911d5a3ad28c9c3610e760e428c8c2430e920e4a8c6c6172219461e1c685f7044e4f140f5481b9036216a8c1c6d70fa13bae36b9148823304647755181900633128bfd1490d1d45f611b8288a2f7048410c5179889207d2866c44301f207bc17f83ab0746415208dc11b2431045e0ea835f2199044608b8110a2d709040c88392a1f70d740e8842d031a2fac1c686771d0e09248a0804d21f5457e07c84491c3145769ea915790fa213a8a7c0ef0a89342e5a986a71a1544f65a086a719510a9e8d5800f2351044e08982a684db01e413651238eaa0e4287fc881109143ee2da81eaa1d706bc1da4e498bde3922288c5111c693bce21e843f1741386e07c8bcc8a233b34678914d1c361442777c0b727a93bae089802a923709c448d80770a893ba66618bcd1a2a362c07c8d649dcf0cb466145118ebe39d407684150f76330c5e68d15065a073407c8ee70ec21dd46c58607034607d442d8859217a2174442889b115e) (q (ReplayFast.packedGroup 6 0x33c2a07c7470ca150362e485c30b3124c62f2842112622322a05c2e905ca013497f5409814a071a39ac023002a0392399c47908ea160a315c7350c561cca7adc411057d38b63838e2c9e3b1b3429c411382263c727a5cf5b07463d2aa02d0e3023a186486a94051cf94cd699a87daa80f009400b80e2a41f08f49075405a77e4f2aa01c609089a07caa00c04307cd256e226895a97cf12bc5f353ff81de14e2928c1d30f8a494407653fd8db635b29fdc61b023a1c4492353a7887611b2089d3a702260cfc60f53f98cda19a41c94beb8c222faa71bce371a852fb65f68c0ea7d7191c31f8792a78f0a849e353e389ba48a29edd04f201e0aec7af53b182360c6c9e393b0a7b319cc37853cb84ba0c7a9e2c76b0fcd37b61ae87490e7637b2901c7c924054efe384870f0ca14eee08e83b5272601e418d53a79e3a044c95ac423256939b63e38e6ca733012c0268392a7270c8418d869b04dd4e1e21793aea70b246c6a151218bde44828c0d181198d4dfe871937a9df714ec91f41319df604c4091812b1ec14dee2fc81d127664b1c36580eca6bf17d48a586e1258d4d760cc914ea303460464b535b8aca17429abd0bd110207bc17f8199049e0f129a9c673071d332622c8cc8a6a3116c9dd498f871a19dc1c8490d83322432089c98f0226263c6a1534d91a2237427c85af0add30c69a482ec95eb30c457a8c96931f082c4c7534ba2b632229a4c85d07d94cd61c786731d714b4e144829100e6441a783c6fb277d263e4c78b7e95eb0cb41958c46931f3c1c6618af5085e263c3ef87db0fba1b5c2fa8c6b083a02f419582952692455e8ab82c29b67093c1e34af595ea2dfa6b8c1911ae12bd66d98af4a39b0a5415e4af58396263c7838af51a8e325c62387bb083e37c405e832b052a2124427887d057a089c1c98191031247341c783ef149e294409092d2a65f1ddc1e451cd86a60d7445284431a012bd61028f0719864c9c8e684550846263c997829526962bd41ae932917a203e487f5329a66a2f328e6ccc3040a4ca257ac0bd083a3c1c424887715ea47329a5c0bd083a3c1c1c78391044e4c9457a5339a612350a4c7c98f1e3930861ae8c208a2f17bc28b49ad851a1aec6ab41bb8c2a06ec0ff498f840a4ce49978cc32696263c4d589ad267d263e22a829506561d4421180f921fe4d344c6898f267d4d3643b8849083a02f49a482c30dae452a87fc449217a22040fa83050bfa43fa9a5ccc30ea23c1c5e98bcd16fe3674176885710963b429a4c41d15922dda99fd28127794ce6102932f179a330c9948d9b26720d746278b7f267b37c442490bd22be362a99ccf07264e2dfc99ac41f0f76112407c82951be221241d48d14a65f3c1c635480f901e021a994cf071b3649be6358bd3179a2dfc6f88849217a49ba993c32b18d54c968ab82bc890f215c42d8813110a121a991c7610f6d4c7e0df838c9263214c498531d88aa11ca5e9c44908962f4a98bc1cb10a10e761ce88a4a62b17242dd8584a627212422590bd05d94c3e05e8f38a6132a646ce53038ece4bd62ad8a138c0e284a973c29b06720b92940c70525014b4e9698218a5cb2c0c09f51f5882647d296dd1ab001e467a96cc3fb04463ab490c50bfa17e0bb2969c1bf1f194b46037807306354b260d993a6a58f1f0c4a880ed0c361a647054f079e3a10ac60f83431e0e4ad62288472a567071414352b1a6ee11ca957c4a32676013c17152a188a20cec239529da05a0bf4828528b8c2e44343f787051c514a0638593e8a4ff10ac3a786e90fb549a605f81dc8393167403981c8a4c3108435352218842432a783cf07089e0fec1fc842b024249849348c1f046e435c11682e5071a19bc11b92210dca143c28981c50522132c34b91070d7a1cec1355221a442006488381c50d2e0a4293ac5630ede1cec75e5269a4c23c1c1fc9269183d49be1768d9ca4d310ac11b828724cf07141c6526188de3c1a92ec7110649496e215818d1d15495e1ae83c4926324c43e8520783860a1a7c6c11925993c1e7838f1d9b66350a783d207085611ca098cf071e7204c47c64efb9e0e3bec0938f1ca48f135c29c523f8c2214ba91ec40105c5489e37d93bca44723245818136a40f481c60f52198c2e22f4410910ca2ff45fc4a8521186c20e3a903cdb30686350a8e2c6b70f7146be1ae8777078d43fe37d910ca1f71aec1464ef38d3247bc3c74333849e0cca753c04305c53a563b087e69d2701cc96d4e9186420c6c34d8e8780e609ba71ad391076d38c67b18f1f02463e3a6fcc4af0d51377e148828900e646926d9c4650225368648d8d0b8eee2542664c77d184306ec1e44beba3aa166248dce351b35230630d846112351fce0768e950df603bc18246d38f121fca089c6d3244617e45f581128da71b4c71b86d311b2488c21781130242308466480e915322fac3ef88ed18d62a3c5488b7f0e8a16e436b80bd1da2213c43e82c305820a4c1138393071e06240c883f9023602d401588c1183d332608992230bea2faa610cbeb0be22a644768c6b16fe330c36b80bd22ba3b425f5c42f275e2a6246cc41308222cc2369c6d3064e488c08981211dce307c6d98a8f15220a6c37486e30dda435c54c874522d608b48cf83f906c2308446c46d3a44610bc3e1811308822fac3a290dd0fba2dfc6b685b50826) (ReplayFast.packedGroup 6 0x2c8c90e8c0f17da044c5fc82c3024211741a89327180210ec1e78ad111624eec441417d82fa2dfa44cc3cf28290ede0c0868e82fb4874161934f02fa38dc6a1811319e20edc43fc3cf17090ede0898cd7172a212c45883b7242905f690e917b243a0b0c0be81a7269e044c87e9339076a074c3e185f509ae18642e8817708ba04749f790d5030221fc9df836906420fcca02487f8e6e1c7c3d9417da43a048410c817d0586487487e933882fb4d3c0be43b788820eda0bec2c321fa05f20c0c5f5229d05f690e82c308ba0c9c0d381130c320ed408e91b1033250ec0be8d1b19ee35241e7843b15a222bc4588897109622b4564876127f636020bec11319e21ef490e82c302fa11047688293064a1bec0c083b7a4160a5e1e78d148303110445788b11266212c9f285a30fce34543b58d8a82fb1ef405e841d05de29346808d3d06aa111c3b5860511320ec41db887f05260a5c19286fb0fce24dc42581db02fa0604542487f817a072c43f48999132226c441893905264cf699e87e6a8770c349235435851250ec14753fb8e861eca9a7d21d02424c9c10c533d8df60c92993d0eb05854b8e0d78544a5131dec864526f844e0e0290ec2c3034e10a48798c1ea40317c43ee416d82fa05b2879c45121e5099e133832485870b0c6354af588521f72161c2c302422bd410c4ed1817a072c768514f8dce1d043ec46d388b61b4a864c5f522961f7437086e725c53b4693788b115a221fe994887e9d07113c2394af59d062bd45bf4e83a64e330a57ac11319e22bd46614e81830a1cb41bf4af585863a0422a8617221a1bec70d8af508922f32740cd9d052a0b0c5e9888310ae2e061768bcc85870b0c6354b538e861ee25a5c7430fb12d06475851a95eb0a54441934e8fe715dc3ec42c3840a2bd40898121069a0b0c3f98b4b16822d7474083d5079e2e046858b529d032d7421e829502262d2c20b8e811d062b4445788b1110222941aa8b53035e453ca2147f3822633c43f98cc29c5711b4644c3d5079e33146858c88910702f4425926f0b4e4f923f9c2c3040a04841a68af50fe521fe05e841d03964f940ed85a7107d1fce3f9843d1a851fce4a8876101da1bec14a80bd083a072c3f993e503b6169c9378883113222c418280ef0a8a06640d7883f08da432468047f3852a1184424884f110221f43f982bd1c560dd41b88e8311490b0e0898cf1040a069c5bf8cc3017a072c090834d15ea0a54768921d0bea21fc90082c31bd24ca47af52019da20a5405e81cb082e4f940ed85a724de22c4900883f86ea0dbc41f82bca4033b445688d42858702f40e5841702260484427884b10fa22c416182bd0dae1f6499c8743240238ac0c2837515a234ca715cfb31c564ca2900c04b2512480290eced1052a02f40e58417024203a46f48f5f243a4ca620b943c9da310f42258d4890ff0a5405e841715ea17d48a587dd0dae0b0c43f881d1da21d0c99c4aef86aa214457752958be21d6a937c41d0396212c43c881303b633d61b882bc834f069c6cd4a8580da4a54559493b889a182419f845104b233d442e893b08e60fc41f983c7150a0c720d3c1a716fd364635d828e99eb0cfc226860912b607cc0778c6d833229ee6c8895e834f31ac0d38c1f18da29ec87e8cc306564ca253dd26f179a4534661833f08a211cc1f98d1519ea11146f88849126642f46ce860912b607cc07783a714f60c8267acdf1109242f47028d8b0c2250441aa884d112610849e78d9d19ea06642228897217a256c0778d7d063650d48f04cf5888a225c85e83ad03de093c077831a98db069c67a8c6c9d9f0c746c8c40115a933d68ad8cf521fa330a6b7c45b1d9d33d699e8bcc98db37c442481a7183e49bc5e68cc3229a115c85e833f08e60fc41f98ad512be066407781f112b6181c0db8d90834f069c63682051a8e2e0c8a6891b065e10740e5811319ea342c68c8355079e10eca0a8aeb115e22c46b7884b27ca169c452829527f6331aa21c295087a0bfc409824f06a6241aa20cc41079e311aa1fc36315a9069e1028c1f034e2dfa965c3110699069e9c281a7282110de2b0855f06d1069ea1f8113086e074c090914d08c203b44a8876d034e4b2c68a83cf1a854b2e3e290e31c6e4b2c6618d1518d60d542108121017a37c47af884d1096501c44988b11c5a1adc9e794151a66508c3dc541588762b420d3c1a706994b2e71b812105de0d3463582ef017a3d7c965840b06a6505468a543f9a1645329e0c849109a229444993c085570aac452543d9092213c452887d287150ee02393dea8730fac1b682bca86f225c4528293076a04740cc831b049e0eb2a1ac761075d0fb615583eca7770a4c9dd43b987720c6aa19c29b21c20b9402694318cda092a738c739233524363888e70860f05ec4864303860e0fa4181542f8efa06dc2ce542d809a092aa15c2e90526204aa14c66d05cd509e36b851aa6af11249ab5425836e18448f048b3916622b29e7c185279d508e3a387391c595086334875c9cf31a5c73c48b3916611b2a0fc7470f71507620c85e1030a077a702c4451c09494631a8756834f117492880ed12a20c443908545034e0da2a0dc6950f2d50660ba8368a5d701549755417909a224c1be53918346181c1d8939103e5505614a841f1be2110c3dd9316a82743bc1bf54118226))))) (q (q (q (ReplayFast.packedGroup 6 0xeba160cb670e6e1d043938339064e10d42fc844102262a3c6788a911a2a31ac207835515a222bc45888b5217a224441e837f02f607ac05b8201179a18244ad81f3277e03bc0cc81c71b8614ca09bc87f02fa28cc5b387370e82115c0e887c3086a438c9d98113152231bc09b8d8108ae096452694351d96492c18e41379ada1b5c22b8259064e0ce463586f301821b2c151832501de08045e6895b10ae216c43c883d058204ec09b82270a7e01f44d6487f9912044c43f829702fa32247738441022631646784297852e33c243fcc8908ca05f40908a3310fe2d9c39b874127662a445478cc31a3636063718eb51b9a2d0268dca8f27661b5c5b38741086a11040898a4d18d643246b680c127aa21dc85e82ed04022f3262cc201081e330c5e690bf08d921fe9d98b67086a17e43e181d1069a0b4c16582d903d607140df887f18b24a9c90b487f837e21fc3db4d018ede158c2cb4cc98be648a2662c2f1075932e629f847d20d932ce14a8417102532a620d87d099130ec46a14c6f886a43249448b418d621eda528c6110a71293e06d81ea949b1ac4130828f0512011c1264a3387624532459c87910260dcc15f487f84f60f2a1d8c20b02f90b5e6cd93fd18d50b5611c8cc8818b10cc06242cf879e396a0ddc433081505f60dd90fd02f90a4e0e1854482fb307c5bf8d0102420864a08817d0376340414982cf1a8610cc7738da11a2a0f3c82642cf822633c41938d0111660b3c43f8d42859f0a4c0be82d7059e0b5419381bb07de10cc2068a4d0762246a459c17d052610cc6c043b19a16230473a83b0915b0f3c45943b19a160ec45198a3111590ec630d87ef0ec244341aa83cf08da22bc458889710960ec4a0e819917f24a1c28d85ef08ea29e44564a4d852605f416b82cf05aa06ec1f784331a0236044609385149e2944456c61b221a1fbc34c870522fe1adc14681c30f722fe45a0429385262dfa411c23b05110a4e6808121043222b468081bb02fa044c1498cf10826208c526913d109a212c46f88b11952178c64484131a3631bc2f88cc5196606143968b2321a60d549a58cb8949b0cb421e88230826044c68d85f1149a212c458846d1c56432c4414e2b882610f4196884b116211b41ea8d0b1b31208e2098823227a212c458918118df342c73a8ee71c55208e6d08c6e8527504466181bb115a208c089832d1cea104c68a8ed1115e22c44408897109650741498d7c904722b40dd817d1a16208c48d50ef85c61b2c33986ee9647106459150e981de4b8a591cb2328394366011801d023d432e73a841908c21f140e990e312a22cb43b68a4d109622c423683cf146648643a091c49a3711843e281d321c6346c87b48ad9a02350a21bc77523c10a4e2f784430c3611840e987c501da254437d8761115a06642a280ef060a0a4c20584370a6d3b461e7846c9b0306ec6808d0b270935163888bd29a371b8c9634d01983e06ec0be8cf7884a0d0c98e4cf388864db266bc78923c1332606f82e2837706ec6ce4b778832507487793ce8e471c8c2b28368926f502c3ed41bb983e2ddc0dd917a9107220c66e893719ad220e6648937110533266a283d11a012f4e19c825908ae43a22b3c5670e4906ee0be8b77037610cc8a64b8188ba04749f741bb83762ddc99c41bb82fa06ec5bb8b7f21d611740e983390f7a0a6c08981cb229a1f0c59688230816438c5c082e3047233c468a8419149a111c5e9884897034534875811317012f4e1a9845d076a50dc0ba83cf14a24ec25c0c1d308ba0a6c3e1840b104604845c08369170b008400980e497031cdc39087b296ef06ec0be842521e50dbe38e92948377307c6ce8b7f19860dbc0dd817d16ee2f4c17688571096044c6238d6d0d4e10646784b7783762f32526c419283a2dda302c60527890dbe6ce9411037605f46618121149a08645bf841906de2f4c5e682ed243e215a1b7c343084a11cc1fd8b81283a35f42f78d9b283a35f45e98bcd05da215c49584190f7a179446490cb06de02dc0bd8b8505d24304631c6d70e4e1f421b7c92b08321794865836f06f2460a5c2cbd3179a0bb442c889b1a2a362c1aa937097032f4c42490bd170129360908a4d043106ee60f82052672330c63181bb02fa2e142198823022633c4637c32d10fd319e425941c90ff21fc68a4c63840a350a0ddc1bb1b39311e219882297db4364a0e41bb82fa2e142198b2d1046318c10284590f86074c8718b951a8606bc22c8c47152206ec664858d17da10041b1827d04ee04640e3804b05c5318e0be8327040a2e142198823165a350c0d78c59188f044c678840f16fe35b46be8d8b0396178c05f86a7030a2124427884d107a237c6234c598b1a2fb412f9134988f06bc3de84590c0a156c45492cd01de04ec29f84e51aae31062ba87271d9930ee0d792cc9803087c110828886df072c20d884b1192432c05b836f28552fe629592cc97db1df43db4b959dce350a5c2c20522992cb62f88b2c96631c9c3ed4b23830a504a526c42506863a0a49cc04301c90b0e31a8712834f0d8c1e4417d858643f40be82c3034e48748bd8c6f188e044c61d90eb1882510471b8441022630ec59884190f8611b445788b1112e212c353941d18b2318c0e983b502fe0664633876b115924de1e783d319e5220e1ea8d1682fb4874090821902fa) (q (ReplayFast.packedGroup 6 0x4e648cf52f78b8617342974c4b8842312a971c56103794b4e2ed89249cc30b7c9f046dd9cc21b72966c41303c14b1e25d84b521114afe11182e4a52b12ec2598f28a513175c2ea8d2aa43f1b5c000435f8aca0d7a90ed1170936451433a8392a42f19ac2504d398bb2175469c50819fea42041d5903696d7176c2eb85d516d5398e02a8e62a42b26dc19789c2a41710bc9f487e09f4f16d47d34293852608628e2c21f04420a3289ec21f227946ce24f80150ca1460e832902f1fd23ed4345904c949738145254b9397262fa458a40d381a600aa8c0c35d08b60f128bfc67326a90d7e1af92f68def18d437b517b8092127a5b9c5d90bb6175c5b9514f8022003c08f4e5f8856397a5bdc5d90bb617545bd513d84420a1a89ad09309763caa894c671093539663388e58a24f41041d19000a24721540f950cb808e43327f8c7c506ba4afa7dcce6511293d2e0c8818902313a6633a87549cc710ac02780531cc523a6474822c97e7090c33488d696573d2c7af4ac7817e2caa560cac1158d2f968718e9908152f86094812d1e552b1e5f98ac717c92b065f08ac09f4f16e4297406f80ea01bc0e34f9fa05e0e8c7f4468b8d16211a563c32b158d3e4e2e385389587263c8914ac195822b0a5f0c32f065a2f82560c32915813e2632686430f25049e04e86b1024d3d362db87249d175074715d2051c090be622481cd05f1389639c940e9c37135c06c854b225136362308e2a9a2f17c430b91490fb243dc8aa83ef0e1644325a5c5f116950ede45e8617076e1b848a44bcf8c1242f4499888103e61f9c180819927510ede86483b707de1fba5cac1cb030a4f04a0e4b2396ce4eb49d94af98cde1bca44bc5f122aa1f72441c185282e50721d6c72d16450be685e8897114a07bc17c83ac8e3b06cc585452d8366084458543bd84b2043c18d426586aa32ca0d9c079183d05f60d98265079504de0d983ca80f301e4193817d026e43f47a68b948583109c239412784c20a3a03cc1131fe201e40938af9058205f47458b67276619bc0e881370c2e17e487e812111060ef43f587050e1614b47f88e1b1f1514b6296916904d50ef633785f9086a1c643ad818f03d60e1c6ef86950d7a39d40518271038d0b0609b861702fa07443e2845b0fde44343c387051d1610d42fc90e31c15049e0898e8b00f204dc57c8e2521fa05f45b393b30cde10d40e881370f8a04841a68c4705820b641658f89048e06fc0e2875b27ce1c74205845b110605f45b3871b276619bc2fc8ff103a204dc30b87eb22d2166c296852309961af41de8f69052e049c89343bd979e363468b81a30779389657c817d1d162d9c9d9866f00f204dc09087190eb638947c4c18f05812be6745813708aa4d1c09b817d03a217e49d98b670cde1f1421a845521c61c6430b87c521aa2be2774c455268d3a2e03c817d04164e12410d07307c71e9c84c43b19f2e1e9c7d34297a3663e5a135d0d91f72194203cc13721fa01e4089813702fa0a5c2fc8b6727661d0439b826b1d161edc090813702fa07447f88821052e1f143588ee90762185c1f14ee982fa074409b87c51f163e4c30b87eb21aa1c1471086511f0e0e9451848218f8a436430b88bd07c71fac86a882084d71cdc3a085f9086a1ddc3b987ad25a60e1c0f581c514c20a3c371826b234901e614b8ff11c363ba47458d1507c63e2c7c983a5074e3e1c7c080791682441a1f1c1371dd204847f886170fd605f414b8f4d1c363a2c38286fb117a436468a8cc308862a4408987b70d6e0f8a774cff1052e04dc0be8f4d0eee1dd468a81130ec23ba27a6c42726390a5e09b90fd052d3ba689a8f4c9b5b3e7c7c48f94852f0a5c7f88e1a876326ac07c8a02852f36b486581370f6e1ac435b82970c261c146808eb4852f3fc41d88e8b1a2a330c22190cb0df6044c14b43e38ca244f42ce82979dd2216c85e8885115e0c141f18296a27b340404242979a860a5c2364ee99a2a330c2218ee8a26b2f340d18d8a810b414404250cb826e36b47294f89874a3e226d6c3b102420d34745817d026e1db43b98dad08623b9c5b393b30dc60b0413587ad05a607148d2828c9b5b04dc3ba8e8b1fe234546c58dad03462f326d6c3b11d1634543b081131b590b0621885f905824eca7fbc46103a21f1421a937e9fe308040be4f4d9a2a36b66a18d9b082a432a1decff11e9a3fdc6d68ff282eb0ef40ba50cb9a8633c4456c43b115942fe97f824b0ce61f6a828c0210036047a72ad0d51caa17427dcc26b004a047a773c6e90e821f6a745cd6f026d39d6144828701461af271bc37706ea3ee2715c1d30f8a438c9af417582ea370a11ec23d012e0a1a6e1c72106d136861aa8d81888a4e4268dc4190bc24da258bc1cb039a2c5a65cc5f10b0532262db91c898df06a4a1f483f8e964c6a0f1c1cb265220fc0f14c5988623a2a526c1bf03d518162238604946703e44e242ed88960bb209bc137183d26b62148e8290ff0d5459143af88522cb209bc13726123222160c2d903d504de6ce8c89022604dc14b817d146604dc43f8c8905822d9c39b8741086a2cb49d98465024234546be83af1c6e311c14d86e3255e35b475a86b104ba0a3c0518d570aae32e21d7c11319e20d542078a91151e2d9c39b8741088211b445790bd112e08045e6895b277e03bc828831f0fca) (ReplayFast.packedGroup 6 0x29063e287910cfa49cc86188ff050236ac5208a6b8f3236c47258e4d097644c2520ca41095e2bea520cd091daa289e25d8dc6895b10141ff83c51b5610242e187c30f8a172410f828f0cda39bc513867d0d621a4c18e85a1095a3aac73f8e971c9e3bd41d182f5191a323c3fa8c90895b3c4c1ff8405078a290420483ff063a12b471f83a70b22344a256c7c5232a0e9443988cd095a393453182f51c81298e6468c870ec63242520c40907fe0c7420283c51d0a399c7218ea9075616449474a2f874a1f0c3e287a11a0a348c3fc8d24944f087c20283ff078a36ac147866d1cde1f243e38e0f0ca210141ff83c51d4a289c35d8ea31ce6170c2e485a11c8e1f141d18a41145e28ec3b18ee2944f170c2e485a1080a0ffc1e287c5144e298c535876b1d5639fc1d18e4e9d4b371c25a8eb29cdf1f243e385c30f8a1a543cb93f50ca136ae13a827f1b5639bc0e191a1080a0ffc1e287c70b861f142e486830b323a743c887970f321a6475184b71ce6026c752806d11ce39048f28e4ca34339bc6d582750d06468474e528f85ea321a8fecc7119960ca46a551a1896e39cc7518ee3013601b43d191951d4b19548ed4e9d89663aca6d5c28304ea3a746d590c31d4a39dc47381c31c953a766d590c303863a743428e47260a3a8a74ec275038636ac8b88e3f0d0601ac2544e9b8f463a8a6d5c27f1d1e09d413f88ff1b5639be1418ed49c1f1f243e3821f08ea19e432846ab8d561e8c7714dab88120ffca1e94411c1e0bbc18d82fb1cd619646d5852b1cdd383e34191fd1cce3a6c32c8dab1d3a14ac8d08e0ea3fb1f243e291fd0d321c4a8fed44323fa4a3c76254439cd639fc3d191bea8831f243e3821f08ea19e43288699125a399c73f87a30d5524b60368ea3125a3b8aa1ed43d1db550fe3d591bea87b498c739409b9db2026c764543b8d2201948628088a86f0ad48b6543589663dbaa15c073008e09d405254178cea4fba8dfc659096646fa354c6850d5112b603585910959503e3d691b885f310fc207835508da0be445743b988020ee2a00c6c302ba1a5436053af885e17ac9d753f988aa1fba88cc4d72231474601a868323a24a3a508c3a314214c2e01c82b313c620c4419862710ce4c2a418c06513c620c4437415182a207e40425165a2ca46220fdc1c703f606f2444c06d05ea47944448330a5e727044e183cf137d145e020932083d30ddc843415d8d6e1ad460a87ad0cd61adc35a866703d24bcca09851708fa1eb435a86670cd61adc0ae81e925e6304460b8805106e307a28bc66d0d6e145c54a8c188a2f1adc5fd87ad0d6a199c33586b702ba07a49798c1127f2300c1e787ad0cce1ad433586b703d2145c97953f98eee1fe461345178a2e41ea0f4d3b311da2d2c70687db030230545928bfb18322fbc60b8185018611f47e181e91edd4bce35b8c2497db2fb423652b18b8e16e42c150f198ca1b6c6b350298c164e0a76ec5e70b06354e2df86249187230c57f853d1601230e2a185411aa5205e3fb8d868f9f07142c446df88464d2c23946c98f9a40a228bc7cd20fd0ac63e6904482bb1adc33586670cda1ad43d6940f02ba20dc15843a1884a4ac21cec16502b2146a158c7ad0d6a19b4333866b0d6e503c0ae8653183e145c60c87ad0cce19aca0786b70d6a19b40ae8c152826120c27184650ca61d843cc87f7184e1ddc3ba8c0318360ac439787cd204a41ec97982328563156c2ff85d90f76199c3368653214e3b74814907f0f9e205c431890b074215cc46d88a9073a1b2415886de874305ec1ba93f917f50e764718ce507420e7240bc55b00b208cc044857306aa0ac446d88e3114a0e846724517983e504c271856b0bde160c2e385170fee309c87890a72052010424688c3102e022415482b52802419a878c7cd204a41ec020932121e212320aec215182e505c60c9413182a307c29e87f7184e1154a1586db0f9a13d45f790991ef610942ab815d08e550ae853902520f60ddc54a8bfaa82f305c60a847d2827423c3e6908aa8233cc43e68f34a81f1adc3d6866727fa3092a02c8e50c3d47c62f491f10c49500687e854b06954ff621487daa7df179c86053e1a44248140f953cf86ba4c6a9e3c745269d395626b861b03a61f0c68b80ed12a21b9c370870b1ca94f162ed8ab4a783117c3f653bb8e16185c29744d98dc213629d8c61d24ed4dee20c81dea4d310d49bd4ee78bc649a254cc7ff1531312e2098c4a9c1b10cc7734d65888a35920aac15528011c261518e0c828f00f40a34567822a4f1a1b3c3670acd0c4e3848312880f101c00086d707ea0ba2443c03320411416443850495d710745754c7f888e31fa9d6c445089a32429d4c441087a10ec6485399a58e44d479484bd1e5d4e4620e81e0a6ff18043018b8ea6e30fbc1e44c4b883a312a8f1c013001e478a61fcbe9187d0d7e0c4835e9797180430185ff17954d7e33a84a2957f18043018abea2f303e48bc4f01826204a4092812d1e013be63088598826704d40998ef89f2716fc7c94be197c24172718ce3126be3c2c0978f3c9cb3144c72c536d854a1b52731ce6309392f865f08f9ca6d34b1c79484b31e5d4d7e09281291e054d562e385b90b0d4d3e21787e09877116461d534b87f20fbc1c75237a46e14e2994c0210026039a95fc21f257d4c9e2fc87e0a5ff))) (q (ReplayFast.packedGroup 6 0xfdc3e1840526624cec56184c30982142428387991b8e3b5476c82fb0d01015602e85c300aa19e488f45c3805a017497583f7080a4c6a1e1cc270fee30920eec53b00ba19e423a87c90f8e077429d92f700ba0f0c707809b0d3224b473943c3878601742e184c51da9170e02e802d25d64cc40ca83f7080a0e443a586c31da912b625686c28a272c34244c5411ae50f0e29d805d1c1e122434983c28913134428943c38a764bda02ec09b005a3054355805c83bb462c97b405d8992026c016868d00ba1d8c7598ea30f523b8c3419243120223fc87a90c322e207742448e331b8e170c73983c32602391a2e1d2390e2901763558ed500ba1964759405d8d46240487a805c89131a0c62f405d813600b41fb83ff1d663a8c76f8677268638cc01f848900ba3a3c239846b1821017601685cd0b8616ec2e4805d0d3d1a8e341809b1dbe19dc35487990d451a7e76c8e090d3d1c560e08e468d1b1aac76a87151db61e7c346809b0a561e8c46689030f361a8c32a879c8f47026c93680671c2d1e7670e8ebb00ce47aa3cdc09b005a1f243e187c5156e19cc37791110a8e357c6ae87f71aad1da60a690ca8e2b1aac38a86350ec61d843e287690fca1edc6d247698f321e6c3548ede8ec71aac76a47158d1a1d84355809b0b86172476a8eb30b2e19643b186730cee3b6476f86c70e2a1e6c351890111f61ed454d47638cb2026c01687c90b9a1f1c2e185bb0f861f142e4821f0ca21da476c8ab70dde296c271803b09122a9c54590f50ec64b5a3b4c6c712822a9c54587630ed223e237bc7e5154d1aae289866d005a1f243e385c307fe1f1420285c9043e1aac3b085970dee1aa476f8ea30f3a30a460e89d30ed619446028697078d1bde336802d0f921f1c10f86f68d57144c336802d0f921f1c10f86ab0def1abc4e786508d5719b401692131dc51aa601687c70f864d0c98a87548d3f13d452d46579aba1fe46934513813600b460a44a98f921f0c377409b813612bc25493311d4912a628984a9005a01440ca94308a2712a4257802d0d86026c01684ad25d63a92256c5bb0b922ab2254ced5144e026e016809b25d6011ca18827784ee12cc76a42779d3a3ada04dc09b06d60ffc0388073005a1f0c3e284051d460f147398e470746459460387f51811026e0168047095e02940b0809a84ab0874542409b895e00b402380a50b9a16ec2e4825517c64bac88b933101b2252428e86c30dae3b5425b809a84ab3acc2588ec8805b36ac6e38255005a09dc76a4255805a12ec12a8e0f0d3a12a432b86aa895300b412a8e0f0d3a12ec34180611d563a6c955425584aa12ec03091d084ab095476084bb0d06018425488cf119a20ac48180871cba497c0188def1d7638bc1c5838684ab12ec341806123d21e920eec4b31245017e42981dc805b09540168ed4806b017c0919310805b3a8c140802d0d621a5420283ff078e0fdc2398ee3145e39ca016c21f0cda0a0434f8ea3005a36ac3e487c71c1e194428984b50d5200d437b87c5095a2a9c3b28a9e895b10141ff83c7095900d674b8e7f006a498c77a46a98a2612d435486f78d76299a354c7c70f8a1e340db878e8a271f1c3e28e6b0d22144c76286a90f1a1e3c2c783991d4a46248f98e388d533a241fb83ff0d7611cc752882e8a27144c735469f84aa3a8c6d5821f1b960a0433686a91c1e1a7a354cdb70d2201b46dd840907fe1f1420286b10d2a1a4c1e38dd5063a374c8ca83a505ea21cc53188cd260d1a7e6db87c90f8e194434f8dd51d4a1a4403687c70f8a1aa43c689130f1d1aa66dd83f707fe1aec239882e8d3f36dc289c3ff080a1d841d283c7146d12b63d08a3a84ab3a8c6d58255095a36dc2898dc0828b05148d44513a87e12cc0369264895b09546d586a1051e12b40308da909761a0c2898657897601849324513a3da017475d44ad8f563a8a12acdab0d420a3c7518255095a144c3d48ede8a273a8c6d586a1051e095425685130d3e195432b805d1de11a7e0178926895b12b42c0869e8a2736ac350828f0d52383c3e186550cae37fc77882d10a261bda354c2551ce612ec95b86a8895b39cc25680311c651a7e25d80611c1e19f433c80550d4236ac3e387c309464cc43aa875d09a21e641b5823707161424283855505f61a7c0438915104e0bbc450928306991a7e73d86818caa249a256c4bb11890bee01780311bb900d63e487c50e260bbc17d402d9d4612b401682811da900b601a84ad04aa01743408655005a39ea340c4bb1ce6017c490405d8f921f0c02e402d80be465486188ff10e60f343d18681123a0dac25d8921010e39748f68653005a093416982d11bf509566d58dc680bb0b4c9ec4035895a0a0420283ff078a36ac34f8e0f1d4a3c4c3e387c500ba00d46e58db71baa37041d1878f0cb21e6412a403580ba00d4520405d8f8e1f147258e4f1c8a1a0c3cb878f0b1e1e6425591e7237d00d61d188e70f8e1f144388873072e0f3402e80870b1e00d43cb8ec494831f1c3e28e771cfe39ac3c78659006a1e64493469f9ce619f46d58f13095a0a0434f86991dda375472784bb247221cc86183cd11fe397404392431c0600c477b82d114c238ea34fcdab1e2612b4140840507fe0f143e2869f14820e8c6d88e4b097650343c8926514d529062e185c90b32290257dc6550d49) (q (ReplayFast.packedGroup 6 0x9434184b32116143c08f85290a564354846896b14121a8481d82f520b209fc837901d040a0d3452b82a90dee28dc10389070aae0fc4200850d05d51bde32a83d3079e395c57d46a1941211d413c9059040a0cb452b450f896611d4287852b2119143e177803908ea12cc8458683005207ec363850f20761a0603689888a1f11d4845827904ea09648379059203a28dc15a89ef25ce10942158a57079e287a285c33107aa1a92254d09f0d8e058c3819041122209d443580832461058e3448714807307ec01484af0dae1e6c01c81570a1e12a201cc1630dee142c27181fb0dae1e6c01484af002e11dc23a84790d42174434086270a4e42847bc828505064aa48329027007214a47d2462782c200a201cc0390566278c419886722da0224313883120751a06014816108ee1bdc285847903f61b5c3cd802902c61a842e884e30d02185c30686110a5218643ce8f751f4200ec03380a90f3e40040e28fd102d2209c830812505ee24fc408482783f600a4257801704fe0f9c811904104360bf4542479f838600a23cec017095e00a437d81fb050a0a0c954879f0dda190c32681c3038a1e74953879716ce26b410c479d8f3a2a2c7ee87a3056627ba3d1cf7d0b223d3a3cec5c323051a86324863b0f860fdc204802d1daa1bc414282e28d0307ec01484af002e11d48448f6f0d020a1414192a920b2407481d930b0f39058e37b850b03f600a4257801708ea1a8425994350d021e8c0b1905904fe0f9c837901d2076149c84685291f360bf4559886d222a459c3d2c1c51f851e8e28584b30d02152c23a896b024a1e762948f9a8def00a40b081fb0dae1e6c25784a884ef11d413b44a98c7612a437b479b805211d404a828500011d8e86291668def1ccc2ab45fd8f561a920b1c07902c64184259905889074174258905883f712bc321863b0d8207ea131c475221640820fdc017003e00a425780a508ea058403c4083a0460ad484f407980f2420c259909280f312dc2589088805312bc321863b08ea01e496386c1095e11d4752879d0f3601e48e992c709061bdc041863b0c861af43b1826314fe17f436e842921e6098c014801f002e009410882050416155c08f85f5248e1f7430881fb0e8a065a2fec5d50ec614ec23b8479135a05941a185570bea17442fe861f11e6212c10589ef13262b244b540838c7611d403c92c70c8612bc35e8d6f146e18ec23a8079258e190c25786bd01061bdc014801f073208140de87a31516068c4d846f788ea1bdc241863b00f24b1c32184af0d7a1e6c29d879d14ae1ffc4028aa71546020c1318a8b14fe17fc2ea861f11e242f43d28d6f146d1e961e78e05143e26c447693870406142c2ab47a380f211d425a8ffa890718ec321879d0c92120a37bc07908ea12d483746dd8c92190c3cf8713085243ca351c6130ba10e2632e8041056a1b74a1b42638e860e2203cc79d095e190c31d847504c64a543cd8f2f0d7a1b043d68f210d461bdc3cf8079154620147748a568f3f1924321863b0c9a3ad43b1caa70fee2a8a37bcf370c92190c2ab879f1516164478a87630dee3ccc38983411e3e11ac1088a568ec700a400f89511ade06f2351c475252a3cbc131863b0c8612bc35e8f210f5a1e8c3a1874510e218ec00b8c47049a3c5c3518f0f06ea287a351cf37037e167478a85911515120e3268eb484c7098c24186a314fd120e1318483071229fa241c6490c76209a1c4c47508f232e2131c7631e6a1e8c2b68f0f090615ac257863b0c8611d494a8f2f0d821af43cc882b0b1e00a400b864d0712065c79087b30f2e0e648928f1705023c7c105826287131e64321864d1e421ecc3cb83990f4a0a041c48f1f1d06098a3d2cf211e6a449478b47639e6a1e8c2b68f0f0ad612bc31d864308ea4a5479786c10d7a1e6c3b1879d1d4a2314417861721aa142c3d2482f8c76190c2578475252a3cbc35e87a30c921bbc41748c58c92190c31d8029003e005c5b3819711da4e1c21785f5054e155c37993a5220e4e72415ca8b08f247243ce87a30f3611d494a8f2f105621c4257863b0c861b0435e8775118a01e62a58078918b2a9c3ff87f714ae2a8c21485f50fb921c653f847d14e520be79a863b0052005ca08882f16ce23b43ed819716e23c3c78b856d06f6285a417ca8108fa29d2415c63b08ea192423c86a30b0617c4413c6ef0f4b504455147a388ea3ca23cfc4792391020e30b808280f301e44b2479d88ea3a943b1879b0e6711dc23c87328f3711d43cd8f2909623caa3cdc4b908ea12d4841476388ea47e2399c6230c421742340c4750d011c5603682f524aa4792355c35d08564e8a354c345046e0b9a041c47901051a8e2f787328d3f11d4346c6bb0146133a340ceb31d5e435233cc17b2441173642688df0ae112362b6848c8b8741a42c88fe8895b18d431f86f2891f44f44e142fb8ea24f3a161c585271e161a0eec6cb05861bba04dc5eb15e900b60ee802d1d9101766c38d850ff234d202ac7790b2d00b6016805d25d601549a1809b1d460bec3a5848f0b86154c2568ed50f56356a247c055005a017497582fb0e963a8c707809b091e170e0168055268638cc02e8e0f0cfa026c88b84c31b8e00c4995448f8f861f1424785c30f421eac77186951da9170e6ac8d630fee358217dc02d00ba4bac02a93430f8e) (ReplayFast.packedGroup 6 0x1d1436f4067829e050c0034025a80a078200fc42908e5005e05081210dba005c15884750106132426580291522190c31d879b0d7e09f41428aa708ee11e400f861708aa2544298847303f20fc477c83c51f11005e0148a9105621e6c1058993014204840418547004a005c072879d14e614ac38880bf1e7a0814033479f903607d23cecaa70dbb00a454887e30ffe295c36e89ce8143020c050854f12d50286321863b08ea132c26482b10d7e02844b540678106153c033896a8f37295c4038a9e8e67108c2394715a80a5072131c1a325e9007e30b801f08ee0094131470391a623d237bc43321ed1b2623083228d43481c1e2469f90aa187a340c4491465198e01692ec8cbb178439690d28c9b5074324d38b0ae518c629d84fa8c4f07cc902941c8bfb115419145298bee035c0f545278bf2056c28bc43503d50f7e21183de899b027c26645158bea4e1a287c8d309f5142e217839089530d7422d932e89070d541e887671b010f9e3ad8b6687bf0d741c843dd889e0f121c4c23707250cc607781f08563020c34f89ce84ef1d2c6fb4263a1fa45da125c45b235d07ee7bd856d1dcd058e2f5924e823b0a0c12540298052183400f8477004a020c2a68531023a43f4103811e823b020c2a6860d0c4a17ac08e8aa280531834014847708ea154429881490996299a0a6c5eb2535047655387f9042a295a04ac54d0991020e0148a6680f31d743dc4067936203e450440658c16166201dc60b0c4900e61d18162805311d401481fb007201e413e8065207601b401d828304c60a1425786430c761af43cc806714ae020c3d683dd2121020e23a908f0dbe0ddc50f406788ea00a40fd803900f200ec142846b0905019623a803903f600a403c803b0506098c1428483095e190c31d84b100ca425435e846b04fa40fc142869100da19243218a5700ce022444489ef10be425c67b90c325e21c4a033c6490c760aa415986f30de23dc428a8429135a1f7451b87ad074a426a032c039005207ec23a807904fa12c481f803b0506098c14284830106217c86188e703863ffa01dd06f096241ca01cc1fb005211d401c803b050609f404a806520de40dc83d90190106019c036885f1f2e430c8f2827680cb01940fd8029007609f414184af023a0534321863b0d7a1eb419881c31fc1053604a81fb005200ec1418285007211ac0a682b514ae0e844f7414d829a0254235811d00da019401d8039095e0ac43d683dd21510cc651b81c307950ac6321863b0d79053601d84af0c8618ec0a6411d812a00a40fd803b04fa0a0c01c84af0c8618ec23a903b2016410c041846b10ca228408e814d8f321af208ec28304fa402c1ef8375038a3ec2032c09503f600a401d827d050600e423a8065207640dc8059043208a0ac432e83770f4e04744328389123e18c43984065812a07ec014803b007205344368064829b0a0c23a9115066204760a6811d0cc60ad4041822f06ee41ba198d02520321b242358aa327fa295a08ed08b0a2e41ea032c03b095e190c31d86bd0d220254032806d23ca1e6408e8f9704ef14ac83e411d8d2207ec04a806500da4794014803b050600e423a846b11ce04747c2852b204d047608e83df113e44540a68663264208bc02082b5211505368478083214d04761ba83771fae0704802409583f600a401d827d050a4134817809510be430c8c481c31f3d025623a81fb005200ec142905905064044020803920c61974826863b0c9a022402c8231264208cc1548fb51ec6419c1b58157280e4ecc0c7875c81070ad40444067856a50ea01dc08303f600a425784750c4e00ec34184b31f36019c1548095203a09fca15905920764c34a1a896b280e0cbc1058a56812b019c154803908ea00ec259908b01063e6c3138277012a00a4257801708ee11e401282b505764164a1a83e701ce40ec28685d10a4e423436382fd244a494c559406788ea020c01d84b31f3600e484580290c4e047480e814d117200e423a84b300ce422a0b1c1c31ff5053623a803d0f49047632a84b30d0612bc01481fb08ea09fca15906f20b240ec179806513de21bc861917d111623fc2858a1e80cf19543418475222a24042fe906e8077189c041827708ea025401c81fb005212bc00b90891f42427c32e803b20c209fc1f3907920464104020869100ce45b442f90c3260a04060e1900080cf1a4400b847708f2009415482bb1eea039c28685d10a4e428436382fd0d0100ee01c909f01063e8431380671eea0adc01d406788ea422401c909f0cba020c7d084af0052189c13b809503f611dc23c81c30e663be42ab8a8b09c6143425285d10a4e428417b84a880770c9c033909f08ea422401484af1eea00ec27a80a9024a278c4a6882d05ce20d4a15810105e64102041c50f010614ac85040838072143c84f86c70d1200a40a681fb003e009408e8a570a52047c177833f0e06418448c8163111e41041988275010514a608e820514ad0476014814d0072143c84f86c70df612bc13b8475012a07ec3508529023a28dc321801f0c9a441c8209079224e0e940d890a501da1e5a294c4650a524354399912d04311a86344801f004a14a486a86a1023e0bbc12c87032082246403688748d431924321863b0c9a081c2ab8eb50bea2014551450f895e007c014814d04ee11d404a803903f6)))) (q (q (ReplayFast.packedGroup 6 0x29f42f085b312e229dc05f84fc8b6707343de86090b66156c5444cb9948e26c422b8991283a2a0c4b082ed1401292642b884b14fa50744c84a438bd60fbc59682210c16189410a858d148e212485e8a42948f291c1e78981283a28aa523c983283a2922521c2210b1a085421c863d002a32e451a83cf130629645248609030a07cc1d188370a9a447c7d78a4708fa290a2c6c1b70b1932e610a915b18bf13641e78a5498631d0c86040c78bd62d2c3a185890f72161c0638d529853088410f828d12e910de3098436983b088410f8c1d06ea38f41d18e50983b389c1d18e22981307443e1843521c5301e1ba9164980b267c07c89f697cb1ffc3fc8a9296e326dc05e8974932b265405e89f0966f0f3c6d04afb8b721b5257cc86722712bd63c28a6690ff0f3c43f4ad3812e08e414341338ea24be2098c1311e0204cc784812f1e752b0e06080bf166d2ab6190885506352a9e14489b69547006400780e4953f184407f4a9b84ee445c54a4a918f76177c4534a639a0620144018d151a3a136606a8b551a0613646898bb104262bc4548915f14c52a4642b884b23fe20dc68644d98c1e1dd49fc8d0301aa2d544a88bb108260c8c22f8c8b0872084c57880f901aa2d5441b859d1a1a0664353920503dd0c0e51a89cf10662a4468e42a3854613620f3c54b250d035606a8a9f176103561058d03041a345406a8a3503ce347c2fc843503d6063c68887ff100e2d9c9d98d211a3a19bc39b90fd14e6185c51d8c8b1a260c0c3f541e78416340c10688051a2903561068d150416340c06a815b900a347a06ac20d1a2a02dc54f8bb10416340c06a8af10c061ffc690815b188643f46458a9b22f1056e1058d03041a34544038d1d0ffe34840f38a35117a273a06ac20b1a06083468a80d501ae201468f814302b61ffc5b393b31a4219bc4b286f2953f083468a820b1a0628d43ff88051a4249a468f4a9b8416340c1068d1510ae21e49ea86d7100a4ecc68f4a9187aa3362545c0f9033207ba44ac66911292a1641387ee95031e143bf865094ff180c8bc4a75817a455c2e04a738eea1cdc51d8a6694d7156c30f92790ae5299e30987ea94c743f46454a5b8bf24ecc5b389cf15f1295e2f58a418a9a493a324c64903bd19e621787dc8c9b183c2f587ef104e443228fc5e10c990c0e28f83031a29147e3d687270c0e156c2ea851f22be2bc433c8d1f100a084468146798e4e1d1466c864d04122d52326c1850c99147e2ea855b10ae42f446e88f10ade187c23d853b0962132468443038c0e0c0c33c93af19b2084c5788a5b22f10c0e38c86070ab6163c1778a350d321e5c181874114750c0e30686fb1916347c3d687190e4e0854681821315e245e418188570c4a212c2f68a4116aa507466c43038a76105422481cd0bbe15ac3dd832d01f245e44e2885710b601f449588a7107a22143e884d502760c0c36b80b709d6093c6868c030bd2154c14693310a3d19e633c82151a0519e6303843d1a3e1d8497a819914ae19e4530c7f91a4119e61068b55087a1c64520860f0c4a14ec1098af1065a03e48bc89c510ae01f44258679038d295e2c78d1f0ad61c643938cd90eba18d452b879694b7215c425941d041a2d5252bcd1301da2ec430385df0ab643f49de86171916340c4028d15106e295c68686250a9a15446848af108fa45e42b788df10b1295e21e8d130c0e17b45aa818527c2507442490bd0426457c9524a418bd234342f68b550e4e28d42dc85b50e921a3c520910d07f61b5436b8931017e084c5784a41946a28ee38587050ca128de6088c270ff23092519c6950e421942517c3a7074640d2513cfef074a3f8a50fc1b312c5285e30b9158811f0264047802a94131f742da85bd0fde438c34749efa3aa472200bc0ab0096005a4f1cc1f1822201461249d3885e1d1499a49cf8866031470690f70dc61942413c69921ee1b2c41349b18eee2b4a4c9c6932525024e91080931191037624880dd0a312626305910892d7180c891861e92cb185c26e87050a6925363c98ff10f1905be0278e59094619d43f04017802e05ba4a0c0171ca924fe00b91b2925b005c72f4927802e482a491c0171e95248600b8be4912f005c44b43b7802e0eda48cc0171a2d245600b8e24835b005c0d64913802e4322488c0171bd923fe00b93be91f3005c71648cf802e508a462c017250122e600b9218911f005c7c6488b802e4cfa43ac01725b121c600b928a8237005c08d4119802e0462088c017022121be00b8e7c90d7005c7654867802e38a2347c0170d1d215600b8e20906b005c6e6418b802e062a419c01727d1034600b80d09063005c9c6482f802e4662416c017231520ae00b915489ff005c27f4827802e451a328c0170ca100ae00b802a828b0b640a248118c261dd43f5411d808e04723d2c04909391e7619c833d01491e6e33386ee8dbf32cc45846dd82b603a2321c01705d20b9405591028c7710041f9838c81a7057436040cb802e032c06944ed8c76190c7b884ed1edd190e27884f5210518ee84a8f7709de422a23ac54f09a50ac60778e8c802f11d400b82b10f35169630787ea88ef116c88642f5889e4c6200fc455003d00a6857904905ea41aa00bc02915220ac423b8017277911e60e687bd089a30c223bca9f0ff62a9a23ac029152102862d288a88107) (q (ReplayFast.packedGroup 6 0x3e41958f831f0e3e2c1d18f8106ea07047bf40eb800e114400e802308a6084408f81cd089e10e41558943042a082c4a780eb0d420bb44b687fb12c51a861aa87bd10ae32cc3504943839a0844155800708a200740118453023e113c00a820b01c6253c4a189df12aa252c4c0494f802a008c07189dd12a625fc4a5c32b01f24c3a4a1c2110f7a0734003843906aa253c42b82ed12de252c1d7894312c1253e003844f0872265c65983af13d10aae003845100461ef42278439002a009c10f89d9141a27dc4fc894f082e0d544d283af041628040cb897b01c62b2405e8185055526962288a0b0ff608545014997947a27cc1328a2081d728e43fd8a308137001c228844f08aa114c21c80eb013627cc5558a21136628f450682950f7a105c0e683551026215c176821112dd026e04d800708a2113c22a84390f76265c0e689a5144627d451f8a0f08360a541aa881310ae29fc1088970934b1fdc04d49978136001c22a84530fee26d204dc0eb0136031c0038451089e1154229843913d62a5c4d58a3114062864549829506aa106c0e687bd114a21244cb820b1319265e6f8821112c503ae04d80c70e4e001c228844f08aa114c21c83ef075e1f745b385f501d627ac54b8a31140628644c68b1714f229bc3de8355052a105c4c5c85126d503ae393809b16ce0054011800707de1f742fa80eb004e0ebc0cb8451089e1154229843913d2262c5118a3f136a283c53b89971506105c1aa81cd052a4dac06181851092376c452498b804e00540cb86011316267c4fb8a151b5e2dc24c5c7bd082e262c4d289a7134226744b9936b06aa0a5498b498b882e1ef40e689f1131628045158a6d052a2bba4f8c1cd082e1ef410f89f113f228a44c0829526d6030c0c2884926de3cfa4f8c1cd082e1ef410f8355128625ec4fe941d030a030c155c8491e7e0aac7a0494386aa073420b87bd052a32cc452885710920bb4a0e8211128527a6003845108aa114c4fa89dd133627644f48977283a212485e82ed0422252a350c9f10ff627aa04dca7d000e2a74393809b08aa0fbc35087dd0be21fec511872d15051a863938a190e5a480453c42b78fee272a003c00707ee11ca0a9c2b713d9001e00a8223003a08940118153085230242058001000e1b5c8a580ea82a7054c4f642b38442087c55341538d420acc0a942b795421b6c538415384460074112840b03a2054c00342b3884e108c35082b30c7a08843278225043e054c15b89cd18022aa4508875d0f5a0f1c51a8aa1084e0fd436d899114e208441028969135e05fc6f88e2b15112aa63e68aa0856f18f4327821f0eae284415b8c29056a2aa47aa4c298dae087c55493da856f087c15d82b7201e2aa63e687a71551284650882bb056e405a0a9c0150046054c0714a119eb20ad47b342b3856628425b8c21112a528465088947013a25a2508c221043e0a1c4a3c211128d0ace00090e305661a8689e89cc856727345b88427002a008c09080e308460884112821f1852070c0e286a105663d5c7ae8f6b1ea228447a442b38442087c4f682b3017a403480d8fdf07462602614c64b0c7a1bc25b8c64b0c7a1bc421380150046048407184231eca2dc410f8221050e413c8189013044a07140e186a11f6e3fac508c37514212dde1118225084a4afc90f840a94fb287454e872b154129663768433257d292e229842921c529264df818512e9291e4ae8aa094870cbc4f644d9813a44f2063c215018e2a8450e8213040e26bc52a895d0f7626c487e896909b2281c1068355079e268c4c88b770332068c53e8437151128b64b480f9140d27ee3b58d8087bb088411283dc93c30d545bb49a3865a0be24aec7f91549031e10680c692b325dc0608986927f154c31240c7842617ac10380c7143a192c322863d002a009c32789a3128620dc520895d127e25644ab819712c2061423e8fba9353005401180e3188e1cd24d1ca1d040e031c1098015004e008c41b80e51322255c0cb8a71017e3d0c0c28a7c92af192c31e8b2d169610cc3794503842a2952063ca1d0bd6088406389730a060fbc59687dd134e1c9c10a89a3079e26842c689a90f3b156c28f45b3814643ea281c21513460f3c4d08999044a08841e383c50386088410f828d0f3a1eb49cb40c7943a031c4d8821518bd031e10a8503042628743e18015004e087c01185b3018e4e5c62384330e860394871819714aa0f3c52483a712ae02fc4c84957844208945148a77078a214e0cc9402874f37641ba8de0818f16cc10a82210446214c4ab8609089a28b44c189e1144a106405e80c7109242f4499940312b60bb41d380ef267a27ea516c3cf1469031e00a8a4703b605ec063495794b20f3c51f4853802a16cc10a8221044a0f141e381bf0386031c3ce80150046038c1a888531852270c4db8b7113920cbc0c28f4090a717ac322863d14821b023cec5eb0c9618f4110821f051a1eb43ec88370de516ce10a8221002a08944ab8971079e10fc3048955078a06640df81f3018e2922281ca1d004e00541f78b2d032e17ac9278213042a0fbc596864f004e290c2b485eb21ee1b5c1fe87c30c9618f400a8223003a087c011853b0c42174426a850301ca153437982e3149232e4427885311a616cc0de81c70f3a292c1e78a2d12aa457c4fc4a4b949628922d9c9b11322) (ReplayFast.packedGroup 6 0x287c4d289c7133225d419d8997017e25c4001402782420054011802701c63024075846f000d07f600e802303fa047a075c02712a60c0c0d98121002a008c1d380e2804f0c0c09087c3056617d415b858b01d6186426b85d103660eac8e783dd0faa2554013864f076a46c40df85890ad10f76350876487570acc2fa80eb0c32048418182b70b161f0c26b85d10c7a00541d585070fe6447a1d5c2b302420adc07586190eb249f4965895281d70c0c09082b70432026c0c681bf038a30240d980eb07ba00a41d583e78eca116c06a43ab824208841cc83ab0eca117c3f4848f25e6436428189ba87bb048418181b3074f30241a6845f0ec90ade4d082b7067e273215bc121133e26842378c090f8610a487182b3064e22d431e801506960f9c0e281c3050a028c15b83dd074e22641d784a122de14ec4838e9f183a27744bf8c0525a5241e4c080bd13bd226609090d9132a0a5c2cfca2d135d0e9e09090d9043e37ac6eb83a718090f9e09089a10696267c86c84290bea1f746e2859f238a151c322863d002a009c35e8799075e1d143d6819707ce048c70a43e78442087c6f58de31c020e9c48e42b38f86192c31e82b307ce10a423790e30b7a1bcc9e643e782420f9c4b086a1086a2564217846112ba22d415983270442088c44c8997027603bc92e834c87cf25741f383030242086448391c492c322d43b2c76514a92576159812106a1241e3258a5f276522d61818121143d0f9e0e283e7056601f41938303056e026c4ac8899027e22d453785430146297245ac5410a7e028c532489992b20c0c41d884b116a226450c89dd0b8225fa45aca6f130e27942ed9390913320f445a883b10960c0c28b8977113225744c648998242088411282191306241c44c898092bb10a44cf90f312e625ec3ebc6031b5d145e20c86a687cf0acc03e83270606071415b809b12ea272c4e389bf0bb610642a08962856700a415981c5056e001c90a821f136e271c4df80c11ea63d041ba8f5e856f089410f9244856700a400392150606048400a8027043e0acc2fc85f1043226dc4e483e7085e1f5c0cb8a49056d0ace0148007242a0c0c09082210446087c159851712b208647a08f531396270c4db89c712ea150496980ef07ce0fbc217831b137e26ec1ba877687cf1a844ae42b385660f9a4aec9cb13861ffc4eb43e78052001c90a8221037e27044db89c701822caa159c0070606048411082250566241c10c42b380520c0c09082211812115c22c90d9026206340c781bf0a760f2c1f382b30f5a2d9a159c121000e2b0415989cb133226ec4e380c112e10f9e31e864f07cd140e196929d1f150c0e10683030a0525664b089588607269c4ce90fd040e04842328303188e2552181c12108ca257486c89a71322104c4ce89a9134a17ac3e1864b0c8a088c1128a9d135e29c451691ff017e375c79c884b069a22c4219846d0fba102c1e9845b060526ae91691fe934f4ebc06349a58446087c19389a101d610cc17149a18446087c21482e3000d267e0e987c31495267655287fd1539266e05b8970932f1504538497194fe03e440d496f8826178c0ef496d844a087c215838c929f1d5c4a780c7148e089410f877506460fbc98f859c92c7258497281e092c302f405f89e4929f253c3ab495d887e10f4103899c929f291c30789911542081c23280c726a2253c215821321fa25561a68953805227324a7c21f044a0e340bd9221109242f451a89af1c0a2a224a5c1cb115e22c4452884b055e4e424a3c32908d91a860e986a0928b068c981494386522baa3bbc43d15d51d963ff8aa48eaf2a844018a9c8d431f1423090e288a7201c54e42b79f563d0415d8fb68053191431e8221043e00a473a409b8bf2145a014cc01227a001c11084d9038a070c075802901360adc1e583ab14490ade1108777144a0aae7cf904c8137087c04d87ad0eee0e4c51a8a1d079e0aaa014c0290f5a001c04d80eb94aa290c4b4409b84420f2c1d58a348053001c32586450442193c112821f07261ecc063809b16ce08644838b810f2e00a4389858f143a03ac155d053201e0dec7d940eb9c6e088410f90091fb640543458faa813729545f2895d155500a650389ed06522952003c225043e001c1f78029071a0aac04d800708a21a8204dc0070052026c1f78225043e0e3c1c681bf0e8a03ac22a822107561eb460089d713aa085415b409b81d600a40038451089e11541f786450c9e089410f878f08a627d4507809b263e08841d5409b8656026c4eb44538c9e001c22a844f0c8a1e3c075802907de0884112821f071a114c3ab913d03820eae3b283ab144e3f9a1d5c3ab145e40b23b2d055145e3fba3abc22113a21d9482a8a2f037e3fba229c00708a2114c350c9bb136e0cac4a34453a27a00a410f800707de089493340eb81d6001a155c1c5227903ae2278a348053001c22780291469026e26c8970805303ac3e5809b000e114422784550c96191431e864f0e260aac3c78757154a281c11080290eca2a72155c0eb000e115455280c70c96191431e864f0fee3ad2075c00708a603ac228899d1336267c14a8417089e26844cc843906aa11544da87bd09b2251410a820b135625cc0e588510b8103ae0038451089e11542298221003a087c01180eb144627d451f8a0f13ae44f426c811f12e2))) (q (ReplayFast.packedGroup 6 0x4722491c775239124662f4893e922b1e242ce491388b61932488c423231d23fe2178745054d23e61ae898f02ca4c620ffc11103fd142e1ae850a91d708dc6ef48d78a92436a467c5eb0fc123169a5925691730ce44af48998d6208dc85d887111ae0a7c39d801c8f2b17ac44b90f70fb20fbc21786750f2a4a4244bc5072251223e3008603178d222e2f18924891f115421485f5091d21ae975874b2661219e15080b4906b0fe487248338c1a152493d48318d963c720abc157008608348cf476985061da2331c66f0d9a0072001c0030cc5123e001848e8b3f000c2cf47d580061f52415c00311310a8e00182a2802f000c00b482780062be2047c003011d1d960018a3a8eaf000c54047358006209a378c003139d1a860018a5a8d1f000c539464d80061932321c0030c85032e00180ca8ca3000c4a0464f8006249a325c003124519160018896876f000c1db463d8006246227fc003122906b600181ac89b3000c489447180062442229c00311fd109e00188f8873b000c46743038006231215bc003117109ae001888e8447000c4454221800621aa08dc0030235046600181188223000c088421f8006219a10bc00312b9062e001868e82cb000c41a41598006062a0a9c0031065034600180d0818f000c418402b800623aa014c0031055008e00184fe803b000c3284015800600aa003d21b0fb9000e00e89cd09b226dc00380030ead001e001801d139a00a400a8023000e1094105821101ca296498e826a8007031c0018153041e25a20a9c01d139a00a40638a59043e088c21982e304261cd2075c1c51c6d031e350801d139a00a4110821f018e4acc4b64007803a088c10f9241000d038e217875a804f103c075401d81c6192c31e801d004e1bbc3788347106e1d5a013c0e30f86054c0138165042605620b2c46f08e2438a0acc64b0c8a18f43278764804f054c01380e3029e059432586450b8a48d438983411399054e30b80e3029e05943ac8027803a009c071864b0c7a0054379849f0946255c1a3898d08a5007610b80e302b200740f385bd0bea1d5c13584710605007610b80270c7a0054251801d0be2054a00ec217003a054e0a98756803b4f3400e4217804e038c31e80150aa2468c0ac9287056e127a013c9af01c6085c1ce801d08de11c421393cc803b038c0ac8027064e253c00e40278446087c013401da766114c4768a5508a6192c322863d0c9e29c400e90fd0ecb1d9475a401d940e2a3c21e87651ade27b44c88a1d003a28d2229ca5508a627024a7c21301c5085e4d780e3073a054c3ab820f129e29520a9c0e308e20d1c10b815304d63b5c181426b84d627023abc64b0c8a18f43278756935f038c0b280e3135e0d144e649c18c7a192c322864f1d691d5e3ab8eb4935f038c0ac864b0c7a26bc37949bf818645745f449af8c9618f495185f50de10ade4c684a281c70adc4db80e304d525ce0bd8586856f0adc071d0fd01c50ade50f89b7056d038e0718973136e26fc52a497381c626dc50f87579542201452a40e381c60d0c4e642b7842a0ada350c2150eae2952135c6a11541038e4db8aa101c625a413581b30d431fdc55244278b7616f4871426b842a0d32071ca07069a11c4181864f0c7a192c32286a104d60054011842701c625a44db89ed0c9618f410f89af12e603e47038dd705761bc476b49af817a375c07c89ae937f08344a749bba17a29fa213c1d1084e0c0a4dbc00312d126d622e81ba93671574405c61100a9198e214891286c701cc02386770cc5018e0b48063101505e61b1817893531a4c8e349a78ee20d941e449a58bc206142b949a18abe44624cfc15d283d26762f882fc933310d499342fd8cd2199c3ec403585fa00d48e58ab2932b184c4ca49978efa509245ac6fb116903762fb80dc928b11144a2465d830a1972246c03f09190ee61fc83b8932b06dc66b43bd88ae0ef201dc5e7007526362f38a40844b089451949878be230c24c1c425254126062f3937885f710bc17d497f8cd2503a204c3fb081125ee01692ee92ef03545aa411d8cda04724bac6e51c3d258e20e8b9492c3112c5e748b3882e22ca0f1c41d03c5121e22184868753110c1d4495d8f86382a282c8b70a09244622b891092b344a473143bd86820ef2456c40f115925561f0943892a7107c6e448718cce2fca160c44f058121ae22d8870881310244354475813e11d2483c54b25aa05fa151c61322820a8c54048b589ae152c6da48998c262a043f747f38ff6309a3eac6130b3f10a422a848e8b17157477c450383323be2247ca8522a10f9e0c78c5887bb0cac4b843b58ec23ba21d5ca9517c609da1d3c363035246da181c223044a1f1422a840a83771f0c0dd42b7948e2952075c43f059e3812013c43305d500761e78aea80070c0c09087c3002a0074013843301d6302487181d30b162ddc19388b506860cec6238003132e271c4cc897503fb02fc4b840eb824203ac23789a1041626a2075c961004e10cc18181210d42311c075845508be287c4cb81fd016e29544d78a0705670cb44b841fd804e311c21986a102420c0c07584550432287c4cb8b6708be07f431e82230c9e087c171809b069e07140c7818d238a1d6c35d87ad0aae08841f3859f1b5903ae0138c4708661a8418181210f86005400e8c0921c608644d48045220a) (q (ReplayFast.packedGroup 6 0x72577c6eb0dca007254bca97002920963a290dc8a3b1464412851c9583158c8734aab8882112c63f4aa98aca3be2553c6af0d6a0072552c7790b3907fe22e81fe9543158c2cd4a9d8ede295254bc82f25312a4e7c98ef8951f06dc97e4a87867208dc04693dc81b706d454340cd819a036a3adc6e90eb52a266bc8d6108fa3622543c1ab00292a16587880116192a0e5eb880117a92a065ec8a798fee2f5a537ca6f17ba20045ef4a6f8fee1fec5ed4a3f96221fdc5874a3185c60b9c33393648107020c5378a3f02e1020e0cf817108524a84584817114f2067c6238a7d16fa2f241d78a311af632ec1938c1b14fe215c425941d19de08dc0414a7d840a05c253cc20b02e129de4d78a6e94e7115415b4a718d260a3a537cd930ff6365a407cb4b27f61b840b2461b82ca1eca0b8c61b106e05c230dcd3f02e2067c584880f21fa365c6b5861b0ffa364a30dd0fd1b2e11042f593af19de08345be91ff1092212c85e88b1040e2f244ad940301de066453783271836186c378870f279529be207846d079e306c6898a6d88ae4f4c56a825907e2100439a832494cb10cc596499188f6234427d480f9a7e05c40cf8b09101e35ac65d843d041a2df420991ff1092212c85e88b108da29946c987fd07aa0f4c6cb8cef1322344a532d3af19de0f3c689820713622f241768d9681cf10d459680e694bf38340c547038bae11f430f870309f505c658481710365297643c840f087a0a5467a8cb281b7036c00a417182e2291a115c229045618ca52dc5f9031a1d149e38e61013505c60cf8b0902e243f44078d3f100e2df465d8d930826296c63485c1052a212c53a8d6f11621b5c689941511da0f3c6774a5b988e38345188a2788c20ada0b8c19f161205c450b8d3f076e289a0b8c19f0bf22c2469f88071b26296c52e817094b72d9c3a18d7b0baa08045e48603197621be34f8a7e82e3117c21a81d10f860c5452d8b6727661cdc3a084ad084e21bc3af817106d24ca404d4a5b886a2d9c0c084d90e6e296a52ece0d0de2031452dc4270ee64f0252cc76d084d05de38f81770ad1295637486e30039291e5238d3e94931d146f34a478ffe365a518ccbb16fa35ac0fe8bc8945f34fc513c8071b25067e0cf8d94937b115c9db49538d3a1e5a30dc95318d1067e4de8215033e2c24407861a937b362c584861b137a291c50a4a21933e062a50accbb065631a24decd8b0c3626f42128327263a28524deca1d1b15254e1978d3e901f32ec1968d3e8c37066c6ca4485883207820fec54103f9066e30d821503350ea63d994010f71066e0cd819fa1fa067a14cc0ef1379066e0cd819f946234fa0cdca490c362c2469f8a2f16fa20dc4d88d13144232ec20a8d6b24c2213c425887d1162254c2368c69079e33bc60d8237152a35ec0cd82071791066e60d9261109a237c42490bd017e179454387bb01f245e40f783a9144e488c2d481990336067c14c853f00fa071c4078d5502f612146204a4b8e4e15d2524c20d0c3528f629393f68c37186c0d98b08944310f4510461b900a28f224ac5890f8a186c4d08494947b28f45848a47036518ce40a8632948f43f450a48f98856074c1ae81af08b230ec8c3864b11f128f651e8d8b040a2854584820b03662df451f8bc90c0632ec6349179148748142e04a3f99ee306a51eca1d1a7928ee0d784a894734c4c9304a35946a030405f8b2e946b315c05e8b6c94671f1c8954a318ff2365a517c8031b2528b605f8a228bbf177c3978ca894572324581813892a70cac14a8952945317a42a9929a944f31744644a2592b64d6409c481b9036256a511c0f9027620e441d90bd11a24dd48bc4a218876321a50fc32d087a0a546df8ad0943b201469f4a1986764ad24a6ce6d1299285e2a08d6a942b1fdc6cb4a11827e0bdc09c4a0f94fe03e4224829510b622149138304941b1fdc6ca4a0b8dae26fa44dc85710b2204c44d8cc4940f10cc3264a039c1a0ade30b87ef0eda0ada500c45d220127f645e86f093f3158c00e49f7813a059a4fac66b0ec927ce5338af5139127c639a859693db184c1f783f5221a4fc441546d18c2615742f887c30fb243dc3a683ef07ea20ac368910c93d719d424d49e98be200a43ec49e58d1e3d343b249df88aa185c50b82b7133e1fba1b2c36513cd27763bc87b293b31de43b7801c93af02dc36b81e693ab152c91a49d18e8a1eca4e7c5f10fba1f641f886e70dc2087c413919b084d273626b8e109397158c75e49c98f8a443433f83ef042e17444dbc6cd21ed0eb61aa83d1075925b637487e0892b125424b8765136e491a2aac5ef12d9151e26b8547247d03762fb855503a2135c3088a9f01ba174408281090aca0052293c09718de023400a41738a8e39220a1c1bf0135039e30b85f90f8607441db8b67276622f437887370e82198c3b2868f0ba215a4010801302e6026c0738527028614ca4e3c5f9135d1e2623087891841270e230916093830cbc01349b7a232158408c459f8be2167a4d7c6170b3d05be21a85f902de026c0298247094619c44cc4991885e244a4b6c4d7245215740eb81d50b0a06d49c1458582b2005424b858492870f4c4a14969893644a433a87d892bf0ff41fa864c92bb117c32649578bd618924a7c72d0a3d25061ae8c4e915722ac27c493f8c121f9a493c7550e36) (ReplayFast.packedGroup 6 0xfec1fc8d811af249d411b90d721760e3400b8d2e9af300a400d842518be08146c0905108e60fec65482d51d0617f454e819700de46ac171811d1af23cac7b8812f20b9360665486110eb135e62a18d639aba1fdc6af4ca98052109400d847307f6317c1028e830bfa0f0c3088ca925b6453c82882e921ae065c0ee806f238132a665c8d63046e32a485d4d639546184454e86b1220e2b4c07284df0a612a763db87b900f219dc6ef4723a5b6453c9c4446f8fb62a743d9401b9af2311c01484250c3a184400d85571a02358c0148d790c3a311c00d85570c22109457d87b70e6a16f4237872295eb13246c084d0803735e4014861106861094237942f003621a439186af0b7a1bc2434cda91b41006e3088e0d0f862bec3db87b90e6a27643a285bd053e2bd43918013003606ac43494089b5f27646d6c4ff0f6533863db8ce10f7136ae3fb8d749b531de40694da18f66472433485c70d821a4c91f4d8983863be26c0c04926bd35ee2fe83c29af300a42fe834307850e161c2840a8e4734043918d638d5e1bc452a85b70fb61eb48e447239c1a1edc3dc877d0ef227643a291870e4605d477c4817902e36126b0c20500512bee70687b7245e1de44ec8a550de20a7c57d4d598c6a4b3a31cc6390c821b026aac29b25a202940238ea69a5f2a94577486983aa21a2695d36705cd34968d2859c90df180c4374079a45e01e2691cccd1a2f1fdc6674cf5a1da3b3435d8ddf19c319dc4ec4cdb89a2132c0ae84a299af2f6c1748cc590621bba65cc2e9195307742994c87a7e21c4a62fc20b005131664ec87b697b70ba433982e296c745a4a104a4da3de1c4c5778a4c8e47158c391918700392cc62a08caa95eb27646e19186948b150460b49e5883610645b149998bb61c5234fc43f065a321a014c0290d3e1ca657b86a1900e2c3234fc02900aa2bdc3ff8b11059f0c8c1fc88110eea279202acaf7100a2c3a014c029188e015410bc72901c3201c4028da281bf3314066c7ff100a369a02ac029188e015466287c50d921dd419183ef07fa033406f817f16f6316459840df8eea4f5c3648a9f0b3a01d482891ab01bd033607085f70d4101560148c470ffe20146d3915b0d924f5c1918d1f17ae333421c832d14fe315c85e8cfb115e103c768402980aa1574066821718fe1ca430984330be21b443ee86e3005227c457a4217819a01542ae8a6512463312066c055100e1ffc40280cd1b4a368c21985f10da21f74371802902871c2c57a40cd900a1ffc02a8a651b4e1b2406689991951033636482cf195101565228b552512033402a8c7f0e5243f493f8c5f0d3d01560668a450c2249d40a180551989050e62b80cd948a033463f915b0e52050c66f8d4b1a6a2d7c1d68d0282872fcc3e2861103a210c42fc8b670ba24f9c10b81430b411ca66a588011a9903363948a4525122d540668b31198a353c66f8b5f17722f6c42490bd1972500a598d0fd0d3d033652280cd166233166a787f71a991a7e5dc8c5d0c061a7a394ca4516aa331463f81b10e522fcc77c472981da270c29586f90e524262662ca45198a1fdc6a681b1152d33163648d4e98ff353c3fd8d4a948b201c3ff8805148a336c4cc8cd70c2249d46548cc4933320143ff880718fe368c6d2899916ce4ecc57a86e302a531fe40287ff18ae31fa66dccdb1b46369493f8c5e99b7184493a86c9198b369c02ad387189e16dc02a4c7f862a369a522c8050ffe201c5228c7f198a335e6b9848917aa2e1c6d280bf21fa0acc6654cc5995233f46c38bd91716369ca0e8849217a42d465cc199152f2a9454b4ca9a1fa1dd4191881107f232a44f2ce0d13ca27f2654cb89199a35d45eb832d03f931fe52287ff100e31fc67c8bd51b4a103c21f915b21fa03545b88ccb079e321e72d8a7e98ff291440287ff059e369c598cb2f02861672350c1eb037e1672167d15b21fa22f4191881101aa10e438286a1199a33ec5eb832d14fe103c1674a45900a1ffc4038201236229148ad86c918be34746c18cf91b462e1c374887f08662cc2522ccfd1b0e35dc5c58ccf081e50742a080bf065a10f4427884b107a22c409d846d01de0f3c5228d2098bf03b44a8877f0ec9317664c8a7f177104ce2f8813298b3150c6934c578c2249d43ba8a670fde0fe47348764989f29544764c4182ba1ee24acc49b0cea2562618caa305d130ae3ab8a6698531aec6de4c21865a2d0a60ec23725cd30262a08b6e8c9f17d432749b7884e0a8a10bc9b7042d30162ec85db16c52d6e2ed85d516b5208e35b882298033ed42b6905897e710cc2db85630fba1d6c87b4be58cda1af24dac29b13692f7e69780bf16c12f6e28b937b030a34aa5e7c04923bd2a5e77c85b70de1037e30885970b6e34043f580df152d2f1e0ea935a952f135c2978a690ec927861f782e292db10cc3a0896c89330f3c4f040df8a56037c54b80cf0029037e06f870b0eea184468085970eca2bbc24c91ce972b1344265866b0945293614f82e893eb48fc26589f509a103363ba8c2b086247742ce8923019a16dc5264143836a06ac0668142933317e421883030e16266452a873513952e06146933b099d2dde1968ba296e30cb46654b6d900a35d2394c72919c235443978d368e53470c671872919b52d562a08d2c965f17e43bc86f0965716dc97d4af98daa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e41fd93c5019e453c0778343084a2a1455e8c4703ea4b6c85e90d717b623c45f984a307fe028c77c84cb033214ec4b543ff9186187a00dc02904160814882845507f6005c0678343084a28fc62392db05d20b8c3718ce10d621c4c00d427196221fec58640cf819e0ffc014842506863a0c00b8a9f0146082c882827107f611548da91ef1de621548e4939b0aba2fcc51f47d5802e28fa067c3ff005210941a18e830d7643b467a8473245e1f2431b829f07fa2a7c26e8a51019e21540bf40cf965e332406747238f924f8a1ffc01707fe311c54283ff0052005c62385fd147d0ffe30e855707fe18ee0e18bea87ff00a421283430c3a11cc1fe84550aae184454e90b923aa46d48f78c8727e220b453841dda5aa07721b7c07303863492121d11715b60b920eec6110a6642e48ea8c86802f00a44c1801680eb07741b74017802e01d41218c47130907763fd88011b4d01d6014842506863a0c121861109ae1f54102820b229e414423983fd07fe1154890863b0a8e028c92c828f0e461c4c03a81dc8c77090c014820b188e135c212834308e60ff430883ff22422dec22a8205002e18ea3eac243188e00a467b80171ac22a7c26b8611084a0d0c105847307fa0ffc8908b7b0c7729bc6b185430faa21bc31d47d58ff620044378cd484871f54014824314f11f56567802904160814882843907f61f544ba82432792005c96d914f21ae03bc5608af517aa180c0fa885710962be4059c58b11d602cc06d4af9970e33e4a0e85171acd2bd63fd8ca8958332a43fd8ac0959f090c3ea82708c7718ec669427194a2171c26f8ef9241a09c406d4a9d8aae14ca138c27115a518ee3fb8cd0870b21bc9d6896a85d70bac665436f9b461fdc6d242c78c761672122c7c30686109416982c7070a4f343ed840b048a09041b74a79a77a29e21c2c7c305a60b1c1c290be8fc31f8435f482b81b63be23eac02904864ef41a18a78848720ac01480170faa090c3f984251d064964102914f08e6082c1fd8455233e0ba4389828f03862a72389c6cb0d261c4a1cac66f07290e161c287da8fab00a4212824308e6115421c820b0faa1a4c7418205002e47bc38990e70d9647244f7859d0b6e157429d8199279a2dac4b58a8295831fdc6d147d5805210941218e830fa9215634d88551862441a54ec59d15823be253cc0170fe51f5600b882b0fe600a41058243105618441028017236a47bc87387d522fa0a3c03e80a30386230c8f0859b17e629e23eac69b10aa441c55187d4905700a41218425263920563fd8cce8fab109417483fb2209167e222896a85d7200466642c981ea03c440a4243802e00a41a187f30c2200a410282c9064e005c22a87ef0e0a1d5c1058243170a2a748ad84550f8a10943ea927f0b7a469a121c029068610941758245048642fc2cf42eb8052109417586e90b3f005c1938029040a2a72164c029064e005c212829f0596184410282c90e261a641058a9d21ee16dc2cb42c980520fec14f8205058e0b2c164829d064e005c415870b0416167c93f8a9c8b3f18442cf87ee953b2a0c54e8801171233340fe8d74953b35cc66581fd170d29366c188011b09167e01486110686005c21289850b3e1f6c5f9802b1df206fc0e1805701b51fce3f98c22930b308c4008c2492eb000402289378dae2612475c7c30be248a2351c7c50d4521a62eb85d51ad1218633394288fc31a542ce46d38c261b4a3c7c4d1099619ac8ba44898a8212243fd8d768e47071c2ce819710c24e6a31dc5630f1d155631d90d68a1b477c86387e0874318442aa41b9847619ea0bcc1b902f10b561478be5050d07764178642802f00a421292a1002d05fe0518d908037383437885b908de1cdc3e98af8802f00a4212801b08e60fec00b8c470c3a18440bf81dd05aa1abc6808c4f14aa24da16ac55710d107760bf8029084a006c23983fb0c3a317c10280171c1a311c35d86b10aae1bc40ee92db05d21b8c3e989d90f65077685c86f082ff00a400b83af188e383400d842508e60fec957861d18be081457d87b70f7248bc3bc87350e8a2954a0582e90d1a4b6c2ab90b8802f00a4212801b08e60ffc1fd83f918be0814308801702fe15744d98555107e4e0c8e482710386267c6d78d910e46335c418942d074105fe014842500363a0c00b80cf1af5047657a87b8819f1aec0ee40178052006c30e8c5f002e155c6bd842508e60ffc1fe817f0c220fec74182d503ba1adc358811d019e340411b8aef21750476308852b12ea340400e40cf884a11cc1ff83fd02fe135c30885fd248e34045268aef019e14341d080db178e047456741dd8f6e23ac54e40178c2200a4212801b08e60ffc1fd83f918be081400b89b30aaa20fc0ee88690e461ee427f940b0d9614ca0eec029084a006c23983ff18be184400b855513660fec10285fd17c24b6c5ed82e91b5e07748584a79995229e43fb8d75017e2e225f0c029084a006c23983ff18be184400b855511860fe441f89b307f6081474185fd197202dc551910715a6039426f853503ba0e84697811d17c134be461828f00fa29e66548a790fee289407c8ccc995335dc67e8bd9199e2e2c53f92050a2d005e0148425003611cc1fd8ca9002e21a43db922f0ef22bbc1d082e92662013406792c101b616dc77c4017995200a4212801b08e6) (ReplayFast.packedGroup 6 0xe065328d7d08663a2c43f8d8b0e4e11ba093c413013a0d1411d8433024e2924678896f109221344498a650de235f42db85b9030a0d9400e8a55053e1f6c36a82e50e4e1bec1138383070211ac1f5896092df10cc4b7941d02f635f42f8874322a6161c2af8a5494bf11043de8c6b16fe330c14a8329137e078c36b8a5e84771adc11d829093bb106474048999a364e2c32e433d868a027444c4103867a096463781031129226644c8db8820f022c00a4103820e040c569801488df277423740d1867a0a6c0684a5f91da33c24fec54f0995250e31e8b2d16a60fbc925918c81032034040487b8312064400a4253a17a094a3e9c8ed0e8a1b8c52f87b281a32a1c06846a38aba36ea167c2cf1a850e566b789e4859f082416787d316fe22e41018209162e4e945e68b2f1986366c43d8d15072a362c0a189e506461dd440883f907fa1c14906891b1afa17ec35185630eca12647348cf092371dd46d643959b361eec20986071c0a068c42b93e1109605ec69580b7183e0e54678802706aa0f3c44d42f988260f3c23688af116242f442582f890f735bc48d42f9a83a35fc17c84368fa7350c16b8b7f10f631ac4df8cc2859f350c3e989fd1bf6250c1678d9c9c0749d43a289dd189d15561a28554859f18441678143175e35f46cc8d15075a33c493f8dff0fd638063bf875714aa45226ffc70506061d94626c7571395155611b8554975f10cc36886e30c890a7614e93aa928737ec3e989fd1b3a080c5d790fd1406250a2d6c7ef06064e0217cc19903e616b417c4a0386461dd4408868f07de1ebc92587da93fb456c6ce47d39bfe08241018b7f1c02380c6ce87259c1a10cc45e8a0313fa0fe43929149189a1f6a392c5b70dc629543e98a5f0e49380e6c582031b322f3468a8945090635f43ef8cf09c03362c6358bcd1bee34524a1cc6b1b3234544a18cc29bff37fc6b78d9c9bff350c6fd8d8b040637fc2198d991b3a088431a863724fe1914678894f1af937fe99c90fd044236646358b2f19860ca44df8aeb0dae0f5449b8cf09bf708245bf4df79c562fa24a7c55b129d37be0c28fc88483090400a464d885e19326f6c5e70b0d2be63048af893f70d544fd4deb88fa3db26f3c76b166d378e061932517d11b7e21e83cf06aa1b7c4a341e38bc6030c0f18aea9bc30ca40134d2b8bc64b32516c4dd0ba11aa62f18a2c8803168c3cf439588560d1411b90d70d5234ac20083949bbb1dd42ce4ddb8eea06642ce45a58eea16925b6cb6d1a592b865988ae09a831ffc6964d139ade344a67acc8b143b26fc6214947882210f44a347fb99f21fec67e475f99ea2e2a254d0fd18f109b650e8d4084971d7c125826d095137665c388011711375e87e82ea9b2f1dac97a4a0d97161fdc5c448e1941a365a02fc05f11c137561968b0e920b09344824dd3a1e23612504c42b0f8a1d144768e0d0dc628226e6c14f0a8932f61508d7892ab2554659450b8e8a142a658ccbf19620ebc65e49ef93de34b26e5cb0127ca316a6e4c7fb1ae5371e6bd8af69b8743f45b24dc191721b244f24dbf96be201c5c34dbd9892201c6384dbb8be24fcc3684db7936613fa4f3c56313cd34966928bd89b6b31d46d8c7ff189136a68878c749b4331d43fd8c709b0348149f24d7b8ffe2c421e3cb970db62f5a1dcc25905190cc612c93d3078e066419883b89af3115c8c74bdd88822f726b4cbb90ffe2f626b0cbd5100e2ee2697cd03100e34725b2c61d18fe2a644038da495832b045b24d258ff62f5267ac7fb170d33862a08ae499af23943804cd397d214f4a024815902a332a668cc65075a310a62fc6d718bd33264008d7299732fa4061915685d310849f088c902f602dc1c88c6305d132a6639880118e1321e0e5885127c92dce29e899896d72dac5b94c5f8e4e4ff25b5c3af16d51a6e2a78bea84db1a6c1364c4d8e6e007261fc109220d30c629e8d5e96532ad45f48ad895bb15045884ac3958602fc0608b2895873b945574ab995862ae40618adc8a1b014c2864bf38aba2fca445c32f111529ae01f92488fab17fc535424d8faa048412649119b521b0a1b1c44f122109d613a836293431f1c4d049e5842e4e1245cc0df22991dc620789e48107005c04143658ee20d923b4c4c70ed1225614d88b88cc31eb444a448d8cc212324bac12112e92f963089236929710744a549a3879e268a17cc3cf05f11416208850494d717545354a75883a29d2380c5db0c3d1a1e34387008ca317c432849ef900e35ca0eec53303ba1a644f74be1887a10fc5d24b2f887a10fc5d14afb8dae3bba57cc44d0c2242f449981f503e603bc0cc853323aa1bec74a85a095eb10bc0a987dc95b726fc5c54acf8bae17546b34ac197d23132347c7410d1d2a762a7853294f316e491f4a71900e332a537c7df19bd262e61f8b50926f10bc3a787da91eb054c3ed40d181a2435a475c41d03960d544c548c38a9e48fa42ac5d7107620f446888f5105b13f42d5861e8fab32641958c4889c349d43a4801c866b13849b6424d866a0cbc6194051849a0144026809a87ff1844475937c8053312c0f04017805210949508016803706fc2c54001800224dc20340178036005c56640cf88922ba2059c0490945006e0678029040a453c88283fd08aa006c05987d48037006c00b8029040a082c8828455157e)) (q (ReplayFast.packedGroup 6 0x3682237c32b08dd18662a1861e8b8b0a542d3c6d714e90fb621583ec8b0b4e1c06f452986522cca070c41106524732066c20301c2033453840e1819a0384289c80719f1038606680e10d410d662178d8c81c3038421780cd08ca161404183590fbe080440388690bfe11944f785130a522e1a2c2c0e1019a201c100832d085e11945b28dbd170e03b4237830311a90d666c68b6481c3033407042f7869a377a066c0cd06b2161457682f71af516161ac8585019909ae0df826a8b0b16143ff872519f916160418a5b104a0bdc2c287ff171516163ff85db0bfe35dc2a08529a80a47fa1acc35915ca0d640668aed04022ad42178ad91af636344768a0b16010d66066835918f208045a184650bb614a40b885ff1866170442588f3270e17d4598861e8a531b2428ec7ff199d0d66066851d06b2033428e87ff065a10f4232852902e230f467e82950b8211bc68580ed12a2212442586d719b21bec38587050ec2220447188b113d20c044a38ced07463392294c6c919f9147610087450ffe4e1c47685f50a3a14445c5451da70e17d447686d70ffe1d14196846f18ea144628880ec88df0a5453a4441900a33321f6c74b107e4f3c3dc87b306c2506a066c0cd07d7201467d435984022d32066c0cd06af254423082b705f31d2462042f788c228220d4c0ef25a503ee30487bd08920a5420b8be9109242f449988a52806256c1a9835906ae06641e487610fce1bfc37e82f701f5069e2f78584804314b401041279c36268457740d78352069a010cd4319e2042c4f288b9064e11041f583410216279445c8021064e049c5e88cc707da10fc3e2810b004e363c19182f907de2e0c2fb80d6824f042c4f288b91ade0fac1a28341179a07343dd8126888337344a88d0b03321d844568d1487db35bc68c43eb8216278a1b9c10b117106f6009800f03790dc6029849e86db1a6400e42fb8b7a17141f6867e8453153c0ee40db8c22036c2d0410b821608a4010c211004108a606c86ed0bea079a07dc295082e32e46f1895b0db208a407e80fb0c65042e08582111a850abe2f0835d25ba0e3c0bd87270c910ab60d18e351c09035e06b8528821b1c143ed8e650de5042e17d810b1a2a0db46ce846f1ada17d4635820916fe18640e684410f7a10441e7835513f6362c3fe8d990302043423689631afa1d0c5a587b30dc22762086c8af11622294425941d1afa261c0bd81db055a0aba085c10d08de35b4085836d08de35b42fa880f179a11bc6b6810d06da3674678820916fe1ff46cc864f1afa507442490bd12b6500c0778199059e307a1b6c10d08de186c6b6415f8e12273c37086e70e7a109c413410d88de35b40af810d1799057e1b68d9d0f7a057c2378d6d0bea0734407812686db11bc6b68c6b19860fac0af8d1505f60a5421e8411076e36641e98947115e42f41298e0501de22846c5415f82be0bee1018bcc82bf31ac661829507d610f4208846f1ada17d40e6851d1b3a1ef41048b7f02be11b4984880f0c9e33c46be941d1092213c452887d06da1fb20afcc6b07d611bc6b6820916fe1ef40e68295087a10442fa88af116242f4452884b10f2256ca01816b0fda03ec07e822702be10bc17d92dd0e1a35f20afcc6b08220fac14a88790fda212c2a58a8d024233c460f85a706e60dc4114836d283a027405b80811afa4a8c0af85811e4918664078cf08a3b31ac661829507d610442378d6d0bea08245bf8619085e0bec6be85e10a3a212443b81df02f64b7487b82270e99147630c835d08de35b422d8c6b19860a541f5851d26ad18662378d6d19860fac63583b71b3210f42088cf10c320f54236461988de35b46358cc307d6116c14a88af21fe1476077851c821b043430c410b8216186630c8852903f125c28c47ed9eb6275c15e465d8cba207c4ee474d8dae3d6a386c17b17411c2638489cf13d21d3438688268f5f0604596874316960fc41f791430dc2062c00e87ed0d261eba407d3872611193e0c0880e8b4f212c9c881db0b4e29721bfc5f50dc242cc3ec847b14950a8e15186e10dce26dc3ab873f13950a8e2fa934f0e12193c3a7870d05450df630985f50f86135c2a588a1178e0424065928714d21b846ff8c2a855f224442581df03b60df41bf85a705760abc45948a18c26214e2a58758903b359436fd3b92379186e30b810f0c35057e7d9815f1e19087e37086e7043d18c63ee90f70cde088228ec54b01bb185c3ac40d78c22035c0e884d70a96037428e461b8e222752237c46509c600821f6c7350fdd014621a85f9276a01421f5c32918d50e0e85e885315a90e0650588ec804300846b642cf868229ea11dc1090029008616787e3004222e2006c8a10019049e6618c6b19e21b7c68a40218042350a081c6e301a100860108c1e81a31d1430d40218412080c16781270476040c5e68b7f1a2a2a64010838119e100863a28a8701a20e24010887a84770d0404e84410406082458b87bd11b22a646358bcd16fe030c30485e32722212442790bd11a6500c0fa819901de29ec68a81a31b16071c0bd823b19e21d1447687b924961b5c34d8d57153635f423e86310a6508ee2f180c327222134449881d079e0d541be83ed15d5049e04e820904060b3c54c8a5f068a08ec5e68b7f1986049c68a838119e21d1419e8db9045a1b8c35883610039) (q (ReplayFast.packedGroup 6 0x1e1433f81fd15b20a5420e84e90dae32e233fcab50fae2cca249c211002d123e0a9819b004a123c2498a82891f082c2478d25042223b47018abd0dae2c642378b96891f082c22a8613003e08443f78abd064e005c3c28b97052a2c6453a86d709d1041e083815303360844247464b9b5635da324cdc91aed169e1388da101f212241958924891f123c00b820b0b4e212485e8a7f1601169e5b785db1b95123e00b86030416123c2d38a3f22f236a442b884b0b8228322d3c4230c66192428a914b052a0cac2d3875e8a9f0cac8de448f8c26123c28ec5fd002e11243018a8519524f248bc80f9052a0cac783410782a6009428e854e81230244083451d8a3a2f022a7cbc11a4a184c2478a828a3b1454249c5fd150107862a1886e82a7066c012815303c2291c69f88051b2a145447683151ad61b5c5be89bf0fa631a20f0d275092614742a7844924ea1f0c2178745270e23b4701942f111a2d9c3dc85bd0ba61b5c25684631b6a199c00e82950d9e102c1a981e10ffe2b6c6bb41e1839a34b46a78b5f01861ef420e885103c1153e6b4854f0aad1816408927507c9155e5dc880517ad124e24980de8a9f1d14446451da4ea1714249c81107cb181444642f58a960bd21efc4d70a9648fa1bec9230a9e171c1ef415383360094517861d13ca2d946b0849307ca201c1048b8706fa27bc0a184e90dae26fc6de927f0dc629540a98c4c89d310bc8a488f487cb11245b2861d13ca1f7c69a85d504122d7c1be89ef028613a45f483e51b7913a63018849109642f447981f503e6187c07781990a7a1a6c693437d8c3a27941be8b648927187410c80171b7a35845b2861d13ca17e49d984e909261a82274c61d13ca4ecc2fc80171b7a2d9457b84938fae27bc370814315e90f9693f8dff1c02299a1dac0d905cd0e162ae86110a9e027c26584931056137c082853085eb027c54f84cb021204141f242938bb617545bc425f8c22214a125cbb906522e5a0cdcc7904be009417a819b0495098e3b582628497345c12583b50bb60e145d182110106113469188ed1c1a2b94371829312d603440d18c8a870b0ed42ed824b1752335447685151c1a380c3718caf042233040688add15d232440d18384876b348c18a8b4286073384570429396621454666424b84222e8c1258d2311da4e1c28a84ad0b6a16e48dd8ae527fe176c6678c331b02256a125c20b1685066e17a825f004a11541058211033633dc1818ba31686020c1258c8b0bfe11140d193e102f60a4a181c25f03361f4c6664293a3220ada0cdc2f504be0844105802505262e8c2fe84550e660c9c0cd8b4318662b946f88849217a38146b78c8a85270bd412f8211041617f43cc80250c960c0c2ed83b5196213a42ab93e5109242f4702851d0525155e57383af15c513a661a83af18590ed612f82f504160844012864b06061154399834b0c0613a41da829311fe2b7c2b584550e6608441a5820b0c3a23b49c387450a2a23fc6b88ecd01d2320c598911d1902155c5618dea876b11140d183b525e913a610885fd197e2c2461788ed0e8a145405e86d71d9a329c1ab8ca0860717f45a38aaf167e0c0c2748515181211140d185d512d5192e2fe8ba717222e7c5898abb0a2a17fc2ed93e51662335a28ec3af11fe3212274cb47075e2cf2181cb4711fe2ce217ac30305e9124607789f686b302749ce4303900a326217ac25f06060d6417a43e5892200521efc09f13e90d663e9851d19310c0e12f802506062e8c17a88ed0dae10bc3a287dd0bea326428e8c33168632ac47f888d17d233d47158cba86af14f43814307885a2cb2181c25f062a0bd62208c9c84bf00940668ba305d60c0c40a8ccb08aa084421182fb003e1f7c3e18cb519762514645835d060e0bd412f87870f020d2c93f892c860f06fc11183de84bf108c22a82fb0f860d8c1ae801f05ea46043c3825f04e64b741c7887b054a054a181c20b0c0604cc18188151686184c108848f002e32ac670861f11e6212c5f48c328607176c2ea8b3c8557212c27a84e903c20f9445342939ade323a066ca711931009601280cd040a326213bc8e50b8107ee3209250804b0094066820519bd07e62a08ce882ff02fc05e8c38823333f43fb8cfa821b0cac61e40258406081401280cd060e04343ef861d06ae2792086caf7023205c408687990bfe10ac23081d30c3a19fc4f2835901da25444f78b551a6a1c2c18180bf0e0225343ed88f30dae4b7c42588d103f613ea086c3571a950096102861d060e0334012810d06ba30ec32589e5085e263c110410d8c3a04640128217085e0d64076895106060432012c905069a04642308a3b118208040bf80250e8a254462082b682ff074c0ca874b152a09dc24a911702fe2f8a012ca3b02e22d7c02a8c4b16b617fc01281f90556340a012c61d052638c47c78f1f016e04ac01246d986b6024a08cc017040a0d343c488c113860d7c08c823d182118163a4876486b30d644f2430784060c1a2e2c0df0bea1612183c0cd060e081463f4307840a03346a786d90bb618042e2801711f205c406f87df11da209457b8d031a6a1b5c6a08b550ed602fc30f885511e223cc49988e310960c1a2e2c6d9120a037c6d888ed0b8a2bda183c60519ca3b9c1838a108db3081433fc20116bd19262fa938704e118ce2fa8c47270e) (ReplayFast.packedGroup 6 0x2874686438198ca26fc6b3426999d233646fb8c3c81c309a4424884f109642f443e88b11c0a34346218d110186251c3ce837701c105f60be8bc107022e5a238cb2f12ee2de458c84710346009c97a8b4d0ec223b43a2878688eb2f143ce8baa880725dc58c8b3716990d965d18c8b03363a2c65a4269a83a34446f08c6482fb104c5978bb1178a05f45d583cf17d909963b089d0826f037410485ff0c3a2d7c64c82651a06100c3678203177211d44348cdf1a5a1614285835d0b6e0d9424880c9189e21ec3bd8269026d12463a28c4913a6226c7668d2688eb353c225861d0d9e072c529837f14ca2cb43278c4907de03ec696437f9a9e1ef430e86cf0bb6072c2ff8d350ab65074313879d030a2124426884b03321c9c45488df11e615c430f853b09ca35042fa818106fe1f740b283f126e1100e1328d0304122d7c06e85ff08b635bc6a5861704421fbc31a863705d2337c4a78d3513d2267410f86711a5a11d40d58d2711363122174c35d085e24dc3a7935284cb08245af81cb193203742218203177238140d1885710b220641e482e91a9e1ef43b58ce51a6a1f7c5328cdf04ca3122174c85710960ba4696872509d10f2670288591032068c2ff8d4b0ece43442418a6f1a690ba63d785151a6a507466f426187920f2c1f8826109b1085e224881c81bb187445c83950406155c45f8e0510ae212c06e82091166176c30e82171a9a42dc9668ccd02f602dc4f1855519f6203c1e78ea0842f080c2ab88bf0346082445985db088a25ac29d8e0510b2206442b892b1096037410b861d117217fc40293e102f622f4248870510ee0ba466f8e8b1a6a278c20184ff1d9a0bd2174d3e102f6464421582b710ea0fe41744877868a278a248c2170c3a22e445e86170fd61d8467288771a69037630e88b9072a082430e82030aae22cc2ed88bf1c0a215c4258029016e068c22280dd11aa072c4b5853b1122353466688830922278a448c2090c3a22e41018557117e068c45985db088a25ac29d8c4b1c0a215c42581df02f6235401480b701ba072c10b87bb100a326414a881306a60d5466f88bd13c602741248167056e04241f79107107e364469a88911a4d037630e88b9072a2354104861d1172080c45f85571166176c70290bd11e223645b685ff0c3e14ec0a780dc91b3155c30e88b917d2212485e8e05072a22fa46acc49100a31ca45fc61d1172298c68f48b396be20145c448a78f7632ca44dc5db19a522462ad85ff038e06640f992f510ae1d8446e87b30e4e12c42b742bf844e4cc4a1382be901f38140d181cd081e009c1e78355101d220e70290bd115e216c442885d034610fc1948295128e141417f85b1074a284a43bd0b10a5e13fc9aa48698b8a337a42acd351332337a17acd2d0a7a349a009c01305e9214e6c3818519f9100e30b80d90a9617bc70d849714d21b9426d818b246a1c2c3b28127080639c20dacaab193e110c6834013802606d2428c445087e3412415c53d1ae5092e54d89588477032411d41b58aca20aa0d5c4330be218c20d3c7c50c26157421b81ab036a092c0d348438baa18622e2c5c516c916162c28b64904f10644414825883a378a40fcc311aed1b3e5b29338892f17bc36743f5887e125a083c58f020d097e084825e85f70fd417d41d383a626d214ec76f13cd054e1b581528193032414e480f8886226a400c9c90fd5001e3e380068fef046c41a47ed8852000c0c0914b0dc21abc62c456d8ada3efa3edc35512ed189e30186268b5316a44d246db9a6e11f469446158db635321bec6131a020df2045c08b13f90ffe26b83fe8ac31aec76140d782ca035a274cbe91891136e2a584e8892f11342248c9e892b0d549a48e048497075c26d417d84962e8a06bc17d08ae035c00a448f966a210a135c46104d61d1c15b426b83a617bc247856108c2125424b826a89b717bc2e884db034d06c653e861503624e0a3d8cab916091e2683a82b52095125e0c984970b1119761aa8443190d14a61aa83d10cb911c62948b42851f0d74964920308e23ae475f828e8f0f1ec492587ea8d9f07542b0848e8c8f0c5410c4363a70e16f42da851511da1d143e187b30f7205749259151095a1bcc32386cf06c61e5a384c70916f51c36521915e860f0c1c386474d81d2159a386c3af04311c261058d388e0710bc3e186b30a151bfe35b8df48dfb1df454740ff8c220264047811b0ace03fc07446b386ba4b2443d85bf83ae32f22c3c5bf0b6a161a246c48d117e29aa12dc25b05191a865608d308a8f356c4008d5c82e7135c0b9438f953e0c442a3427784ee1c02147c35d1af200b41c7425d84ba1ac414745919e6e164478a467f865e2fba2d3c5911ffd166635986b9003914de84885911ff50b1e16385988a3b108c87944938926347a274c5ef09ae042408280cb103e0052249c7f71a41123e3e286170a6d0ac635d829082a7054c158821101050ac60cd802502a6041c5e482b118d21f5c24742b182a6041c24982b11ad5124e108819e891f084458442b18a2a17d453b410782a6041c0cd848f09260ac4108851d147e1f5c6d442b1842213a427181330416180c2eb867f0b4e274447693870e8a1de436b85b923760ac456c8c65017e0d5c6288ecd17dd0ac6224860317d221241588a5089d3082c22a8613003e08443f78327002e)))) (q (q (ReplayFast.packedGroup 6 0x3a0c19389af0be217d41de8b9709ca09dc2ff8bc889cb15045e043bd83b20e1451a8a1712e232ea1c2c603070a0ef45988cd70a2d124617580cb0922271c55a449185d6032c4d785f109222c248ad8b0d0196133658383ad15e112460658b0d0823032c4a78b0685830d0c16042eb81962a14541860321fa0bac53f841110ae212c0658a850bb6507424884850a2e29342a180b70a8e27346648d74892342f4478870088e332a46eb80cb150a29fc07c844910b62214913854e8823082c6ec4385a2f248141c243bd995a253c652438588321a9c3868381a83a3152156c355088a0ab217ac2950cb90a8e393879c84cb0f3c34f425f8eea1eda114c0cb226d069e30e839481bb103c9d340cb8422187406586cf0196037430e89e5034e201c6c9822904ca097c1744265834e032c06e88071b26456c69783cf0c3a27941148c471b7a104421d82031ac2186c4508ccb23fa03bc4a3829504a622ba114c0cb01ba08a40d380cb0c3a27941048dbf01ba201c6c982031ac227bc2eb915b1a5e10ec309814304ca17c42ae86d10d462ebc904880084cb180c6c18627283a0664424884b217a23cc0fa80ef0d36356c415861e84bf0a8c0a941a7834e0374065822985d2079e6e18152834f03740658d3f22b6184c30e89e50412069c6df8d2f075a34d42f8855d0d4627b44f889f2834f352c065c1a704ca08a43ff838101964a3418a85850b8a1f7c3a288ed0406380c1f585b91aee361c36b8d691b6a1ee430180c324960d5c4618d5e8197069c17a85f503020dac1c082290ffe09943e1820904060fac6b485db087e152c26b825f0c220e845e38d8710a6032ca0e862703ce4a8c42681990dc211ec46f89d90ae215642cd42f5870208a43ff8265034e35dc1018d69087e08241f5838505ea361a1c2c603283a189c4248199217a07d4077869b18622662136c3b704d908a613281a701ba08a41c088691a5a337c0a983150fbe1d1447682031c062d7c69a86d71b6a1ee4061810f177a492c1ab8a9d1a4d08a61c08265034e1f0c11481810bea08245af820309ae097c30883a11ad22ef45e38d35019650740f388490dc242f44ec83850b362a944fc422984ca0e040d3820916be08a45328d35040635a45de941d109242f454b8385833206dc0f984451a0508a613281a704520bd62f88743169615741c29360845308a41c08d2d04122d7c6da826504062ef46b4810f17d2212485e836b1a9e500c0cc869b05ea2152114c3811b6a0824696826506d6069c5af82031ad20fd45f48849217a2ef40fa80ef04520bd442a85f10e864d8c5a5438184ca0c8c1f78775034e20441c084d90d261eda1c0c265034e09b63928a0284cb0374523826519de43f40a9426581ba291c0d3826504da0b3e1db8d6a84db09b487e8cba84db08245be826d0e4a31a2136c43d06522bac1e78d1284cb037469f41a781ba187445c826527ae069c0a98268834f0b3c30e88b901ba09941368dc122b622fc0d3820902fa22cc43f872711190b3e30e88b901ba099413688051b82155c301881116da22f41be87051aba14f410488b31332246c6c2426d84da187445c80dd04ca0c8c21c8dc10aae20443ba8613034e34d410488b30c4e0664595859b0ac615943b2854b04be032c534426d8c3a22e406e82651b82155c3018811041222cc45e837d0e0a0bd44cc891b1a69099613688051b29037630e838101ba084436740dd84220e0406f80dd059e0dfc38187df04120e041f580df040635a413187ff087e361c1328d2084c7353c69a8d03089a098a1bfd28d19bd0b3e104838107d6037c1678743040635a41bf864f077a1ffc6908b370ec24fea1dec0df0be2176c6a78d03089a38140d1876b10ae284c425855912e64dea1bfc38101ba0b3c06f85f114ca1d0c5a5837f0ffe309c7668b5326c2043c9258f9286ff0e0406e82cf01be299459683f3040635a46da820907d634b45f48849217a381468183bd18210b3e104838107d6037c06e85ff040635a41bf87ff087e361c3138265283a06646908849217a07d407782cf184d0dfe06f8d4f1a6a1134745837f1a050fae5c587ff16bd0e0687e80dc85d3144c66f426987d6337a0adc15b1a0505f669a88051b09037610880dc826f120c61141038e5e1e7206ec0dd0412187409b87ff02fa1b3c6678b8b087a09a46c382031ad209946908381251a171447682e91aee1b5c4df81031b690e062ad85db0c3a1b3c3ff85ff283a06143ce884f109a212c393887d11be23cc2b8861f08f614ec1c085f5188e4a8c9608afb1b690e0640f8ecd184d09962ad861d0d9e3a2c0d1928d04ca284a134c2090ffe2e2c30e86cf0fbe29945a5928d1b6a1b5c19489bf1aee193c6908027040635a20bec137100e0374104817d19962e1c101843d17aa09a468e822105d233e41c08d830c7a06ac36b86e718e226fc4f743818bb617fc2ad941d030a2124426884b217a237c47981f50ae2187c077847b096214ec85c8d5b05fa1332134c137100e05f41018bd504122e1c06e8e0510ae212c85b817b0c2e09a46c187df0c7a33e459b80270ec247f43f584330dc61c2c32242698c2e381442c881903463a2c6728cf90ec210bc2d687ea82fb04dc06e82090406185c1db8d6f0e4a250c070cb2f08e20d940be80e104d223b43a286d707021e1c3b092f50346) (q (ReplayFast.packedGroup 6 0x2af455a83af04ca507442588f3109a237c4248185278a073455f80f3019e2c040be8083035602843de8adc82fb032c56c40cf819a032c55a810304e2081455e83af04ca033c0cc826a81e703cc06580cd020609c41028abd075e0994a0e88490832073458887bd15ca05f4578426b820603340658271075e099421480030bea1f74393879d154a2c22067d41d109242f43139403019d09960658b0681e70aa406580cd020609c41028abd089e26b4193834b04ca2c0458880cb01e62b92132c003030218fc0b9c6b102d9040e10580cd141a032c51f8075040a2a043018265130636a42e08849217a040c32586f502e6124c7028445033e07cc308819906262a94135881716e6358c1e1859d1d9a1a3433a89d884d736bc4cf91e082e703340658a3f040a040c325854100ea09944c18da9043e50bc0cf4103819a032c51f8265130636a42e0884b11e6212485e8a810c06040c2498e05088a067c0fa80ef153e358c421881707860e841fb90f28207033403a8265150205cc40b942f11c2040c6d3893b184905ce06680cb147e01d44c18da90b82212c47985db06d6265c47081a71ac627340b9838707860cfc2b04265819a2a0430185db019628fc691917910ae42f442588f10a2e1704242941d0c9636a405b88170106069c4e68d6284572b1c6224229a36205c206ec3cf01b9087e2ff8276842f145c2e08380834f17fc30c417d852a33ca050c55b0142187a0b6c1650f6d03ce0e6829501f6086c41240cd81e603340b6895108c20adc0ae87410f7105b6079816d019a056e065861d01ce086209bc0cb15ed03ce87e81370402033409b816d08c2254406580f3010622cc0ad8805020634d44cf82b682b705b44598771019a04dc685815b019601546a68ccd065a10ec1e7846d1162212ca0e851702fa09ac5b64137a1fa04da0c7c0cb043104de0b68557019603cc0418055019a187410b87bb0bb2201420d8c5d193221642248819034e22fc09b89e3043e063c3b081e121da349a0c7c0f30862032c04181a302da01541568ce505e234d41f385f3031e2d544cd81ea843f032c0b69136842f05b42ab80cb01e6020c02a861d1a9a33341968027072a056a079d0fd019a085c685816d02b603b437d89510ec223540658055120a087c4028c9901e60804459421f9a9a33341e788ad26ba287a10bc16d0aae085c45f90fd02da23540658055019a2414114819f10221bec0fe821e845311141aa81cd02da381401388571a9a229c64c421f8882326210bc1a702db0814105816c83fb29fc07c84490dbd07c609d935903e105b606681fd0e4a07f4212931d19ee085c59280cd0196020c0b68bd70206277c5e2416d819a0cec065808319ee05b44ef836514fe215c425941d1831085e6b780cc83fb43f40668d6f019a087c214931d064e0ebc3e5816d0bfa11943cc87e3101224f448781fd16fa2ccc58c8b4312ee2de411480f90892068c3e082170d0e4bd20fec3af0bfa08ac5e48cbb03fa0b3a115c36b06ca08ac5cb847518be11ba115c70d0455087e87e821e84a31c1c1ce8a210f65087e06580cd0bfa067c0b6821f0f76176420d8d6f04a22ec458c8b9705ea2e8a128c7bb13be08ac1148365168508ae6218c651d162cca114ca7f10ae11240e6870d0fb632ca10fcc7317ae2e243868ccc835717fc38a416d819605b467b8acc82db43f410580cb157a03342fe8b09156a05b421483af160e3a2c3ce8af10e4e0a9a0b6c0cb15ca2af406685fd16122b6414a8449082e2c3c3dd81371ade2bc209bc1cd092903360b680cb0c3a04dc4f28ff7035605c48ad80f71b7e020c07686fb1b7a34bc0798dc3019906ae87e85ff026e18744f2816d1fee36fc2ed80f70356311c4f78541280a145a0d5c1370c3a27940b68ff71b7e03b437d80f7019624146de85c1109222040d58ccb1a9603cc14a843d1a5e43a418241ab8bfe04dc07b861d13ca05b47fb8dbf100e253c13b8d350ca22d520b6d0fd0c3a04dc4f2816d16ce4ecc33785f903a207646b080f7019606ac0b8808322b6087c6a58ccb12ee103c132421f9ac203dc30e89e506d6201c6de8c990fae0ffc4f741ab826e358407b861d13ca06ac62389ef0a82175c10f886f1995087e403886f193106ae0d581370196241430e89e502da10d42fc8d611a96009c3188d2e8357187409b89e502da4ecc6b080f7100e120c6de8c5d1932340c3eb885b01f211244f78885043e153c37d913882db04dc11440f781961ca2079c44306aa10640e585c1017a0a541958849109e33cc440887d0b621efc3e0854f06020af407780f301ee08741288545045606640b64137840a0bac4e38455070a44145c681ab08aa0e14065910501060eb409b8d1c875b120c60141ab870a260c1d68b1901960bac1c2808317aa253c0d58bc4875b11541c2910518460eb417583850196311c0418429135e06ac2e98411077a0c9c7414411981221bc5a143bd929e32d40fe8d66875b032c1c282eb156a032c0418b0d035610421c2d0fd070a124417589c7135e2c645a185d30bea30244374385a1fa124417584e9135e16dc2f885f5070a2ec45ea83ad17890e162ed81d901960e141de848f090a212485e8a7f191a32dc22285030c4d0ef60658cd10b820ef442489bb06050ef63018276870b0e1450a83bc89d3456c24882eb0852) (ReplayFast.packedGroup 6 0x185c9de82230bea1fbc382870b27fa2534379823f1d8d01d60768075040a2a0203ac08301da01d40658a3f08ca000c079801714320fb40cd870903c2358c07f8343185103fe07683c281e7032c04180ed147e180c03a84231b5203cc28e845107561ccc1058817141a2b24424884b217a23cc4218d630206067c1af86fd092611140fa81f301de06641c780ff1df2071c0748a930b92172c0c88567061a0c2403d89208207032c04180ed147e01d46d480f30a3a0eac40b8451041628345648849217a02f420e84230ab6087c702853b0a82124c325828f055e37cc55b85ce81e7032c04180ed147e000c0a9819b0e1a082c50640ed81da08140798a8281db020c076810308aa44144c2410d95e24a942cf410388e203ce04180ed88aa185c15b82f927f1020e0418003040a2eaa06acbab019f03b438880248107000c067842900a2020c06a8c4703f2082c0018b6b10de4a840cd40d581aa033c001842921e62fea06ac20b00a2000c0cd8a7f10ae212c0018b4d0b8230f2041c0030ff643f402880cf0006066c0418c4719d215042eb886e81070144001819b14fe215c42587fb019e020c2e089c71699033e0018119019e33dc5fd40cf8006046406680030232020c028810d141d033687e819a8107000c61e40518006032c57640038006033406580511b6a005c52385ff01be311c30e86cf14ca38340418acf019e156c06a87ff1aee15044cc861f07d623c447985f916ce4ecc85e88dd0de21c9c371856f08fa08046af8d690d5e38140b6897681ab033400180df019601446da8017148e17fc041861d0d9e29940678c4716aa26641f58b670e4e17e406293b31a9e2b3c70687d50c3e05ec4788201013642f46b48c5d05b20b344ad826308ae03bc5564051819a000c0288d6901aa03cc04180cd000601446b484170bb61704426884b112623cc0b787bd0ffe18040818d0306aa111c6438295193205cc5aa827682e7000c0668d0306aa176c041861d0d9e063c06781851086349c766872724de033430e80030d9e020c2ed818f019e210c69386bb0f6e48bc06f85f5030205cc37085b318b2254a0c7c083019a187400186cf01be032c3a181b11d9a069c693417388ba020c066861d00061b3c06f80cb16961f64067872710861e746938171014616cc8b0830b0561040e0b787ff010603cc066800300a235a415480cb035e11640818b5521d630ec48281a882df020c2e0884b116203cc066800300a235a46a7832f01ba34840d78459020635dc2a091971115040e066861d00061b3c06f81810bea193c13080cf02ca1df43708a4705461f6206ac20107d5028634b83ca80a3180c066861d00061b3c06f8083014210d45b393b3165a19bc36b80cf01e601443ff80d51a5a05bc06083570d1a349a06ac0cd0c3a000c36780df165a032c37084d90d6205cc131810280a3033430e80030d9e03cc06f80a1086a2cb406793b30dae2d9c39b836b0552014404186030196353c197843f01aa2c8c2568d770cc6150406083570fae1e7c6af8ccf01de028c35d85b314a21edc1dc895281ab4ecc5b3866f086a1b8426c86b102e603544e0810398b205c2079c0cd0006309c3ff8c10819f000c0668d350ffe361a050c1ed0c3a000c0c74083800603340658dc68007082c00181030852020c8798b248007040c214808321e6114406780f3075e08142398983064e000c0d58b9718ca061410b884b11e6213446f8849217a176c0e580cd0c062fc43de940312b6316c0cc80ef01420af463441ab819e03cc4c18103075e10a48798003042e212485e8205171a099460d81ab28060b3c4ad4265948a087a0d5c0cd184d000e0818205075e033c21480cd000617d43ee872703563194a0e879d1092212c63490bd11e61fb43bc859d03322e5c30194031086314a0d5c103085217d43ee872722961b5c0018205075e033c06685c114ea21241f490bd171a4dfc0f9819918321e745528c1a81e7040c21490f3019a1fca041c0cf02060334041875f075e08145bc85d501e630245a1886f163103ce08180cd01061d7c10280cf0852311c8a581810dc203cc5a18b1914fe216c4428b3301f2112c20b832b052a11e41a9835512ee0bfc22781651b6503ce0668b8a8107033c0818429019a032c0e585db01e60ebc1028265054e09ac0c2941d1092213442588df11e60ab43de860103562e5c5e080a1010506aea0e8849217a176c53f8303035630ca156d41d109623cc2ed82ad09ca2e6c00b8bcb0c3d0ab6a0e8849217a176c53f8303186e06ae0d5808284d703344478cb51ace145c42490bd04d50a9e06682a7055a139410f8bd90f7a2e8c5e08bc9052a112c475942f17610ab62e08849217a032c53f8303043e0ab44ad940319760b3e0778199057b167477c8a930b6e1cd2156c0cd199d0a9e2e08849217a03344478cb504d745e45e24265820603cc10283af0852032c6238003229606042fa86e10fba1c9c1328c650f3a31a44ec8b41069611cc2ce84390332189c5c64265820610a42fa87dd0e4e452c36b80f3075e033c23785c1109a212c46f88f3196a1e7413285a91085099665187ed197503ce06781030852033440a80f30c92145c42490bd14fe05f61028d2481e703348a58c470dae11bc6d040cf8416040c0658429019e43cc56640cf819603340818271040a))) (q (ReplayFast.packedGroup 6 0x31bc08d414197a6050419c825904720b9c9158667012e0a2a0a0c1411a8a115c218829b03a228cc19c8bd304b206cc41184528367050416080de83632e244018b86828322540d882db06720964055828681bf0384068c0df01a102ae0558141127106c619c8bd3112a096414d810f01562a8c5c2919f1272190c11c922b0cce0a2a0d7c29b21de43820d6caa312f906ae333922a8353000c1098d4683371f1c3e4801c8233084c08c86bb1599046652b86b5144e066c35a8181023206a45398b9c835304640d4819b0d6a06045148a41056e16dc2f6845512462cec64a8c93193a38ac93041198352066c35a8a29088606ac07c8a41056e16dc2f68455124634b46a68d3f16be046493041ab94e62ee20d4c6b5033626c45398d02834f1eb43f5419b8a9a1aec35a818117ea28a460b846502424a6c0a685b70bda30945929261109242f4491820702e2457c5c64181830206320c7c5eb0de1063622f9290830329649e8417d8cda24d20b9c3ef25d105be33682830d81056e0018d4282a7000c6a181138006084c0858d9b0006054c109810b0226080c5bf8d8b19e22f340ad83951a29056e0018607087e1eec0d18499101e2cdc9f08d7d19861d840bd845f27821fbc1ce858682a7000c1098372826f1d0c9b08b4a8227044c10989e48233481470c41138006084c08541118e4636da086c003041a06ca083c32714f62412067c0cf1a95040e284934081ff0b148b440f78bba4d32079d0610f524132073cdd515cd03866d18d4b0ff2369206fc8030fea353a06acc2510063042068cda70ffa3532067c32f18e1033612c8ece8197000c0898b0a8183000c5854087895e021a05ac7f917b1026e0bd857481070cb421e8e5b22bd01d6106805580061c72028c003036500968ff8ce8803f1c4422f8d9e802f10ac2df86b306ba4b74964824080071874001801700a2037c367801f062a0dfa00fc003002e014430e86cf01be032c00f87ff1af64a341f585c511da176c2098d770dae1a9c56e80bf109e212c46988f31059007e001801f002e01446b4802508ba037c3e1861d0d9e337c2c2874511da16d42dc80551c1a074c14d811722d60d840ff8111155a06b416c80b480ab005c0288b5f0006015406f861d0d9e01d400f8d69004a032c6da821f0451015600b813680a3007c001805100aa026c7fb831517550146041809b0182145447687450fa6144406580170136020c060874500a222340b887d3270e16d447f87df0a2a43f407040c1803e000c06a409b803e005c00180cf0aad020e00f8017000635846e1802480ab007c00b861d13ca3fdc6b04051803e005c00180cf1771007e00b8003019618740f6801f01be1b3c028864725190146001801f002e337c30e86cf01be0c54041401fa1fa026c00f805100aa01d40f680170006032c30e861701ce0edc6b7872504da07e418380e102e101d600b800316aa145466f4055803e01442a0853b03da005c00180cb0c3a09a45b6821924b6235430b90fd09ae066c29786fb00e9014604d81ed002e032c30e80550c8e014200fc09b03da005c065861d019a191c060801f002e2db42eb90fd000621bc0cd40cd802e000c134809b03da056a060c09b002e032c02a8051270e23fc3a285d3111a043200fc09b002e000c06580d10a2a0154060801f085a17dc0c681eb016e0acc06640c18196034400b809b0a2a015400180c1085a496c2fb818d11aa07ac05b80f28183032c06880170136145402a8003180a0302079c3dd0199034604d801700060edc134409b839a005c001861d01ee2794174842f013615046e189ef0336054c62385f501f236f43188d2f11060f2204dc017013627bc2eb800301ee030643780cc8137005c07b800305d218744f28c471b7a03046df818d013602dc1ee8dc30335030600b8dbd00060ba407b821f03cd020e065927680eb0cac0fe401f81964ec400bc075010603cc28a80c101a208144768745062a007c3ef80cb01fe005c5e586d716322f145e080bf06ae2efc7668b8c81ff01d404180f30a2a0304068820511da4e1c2dc85b50e8a0c5407f84510e660c9c3dc924b09ca2c645cb93ff25a503fe07980750106000c083836281e7030400f817c81a3030406582051579030603a808301e64e1c47687450a2a16e40688a1906c61ee49258efb00ea020c07988ed0a2a03fc0688a190e8a007c1b187b92496108c2288473064e0c549c385b90b6a16dc301810317162ccc5b7844d01824ffc3cf41038c063be429c819901de4b4c0f8911318b5034604180ff00ea03cc9c385d30a2a23b4301801f0fbe000c0a98107033629fc42c881906c649fc37180d110de15046bb8d671a1a156c0d1876b0b2503fe04180f301fe01d40658315003e286428a88ed16024e1c2dc85b50e8a1ee4925860316222ca42268849217a26e429c40ff8196020c03a80f3003e23b43ef800302a6041c0cd844906c649fc37180d116222c1c57892a51b2d03ce00f808300ea1f7c00180cb04e2082c07f8da10c66260c24480f3033503fe00f8083019609c4105875f0006170442490bd14fe066c28e87f281db1844549870f058d007e03a80830846115417d801f01da115450485fd06c503ce149886e81db03b493f8245277a088c908876481db43f404180750196007c00181070696115417d8423135e) (q (ReplayFast.packedGroup 6 0x10541068ab50bca1fe458889b115e2058442b884b1192054c584860703521ecc3dc877303a6046406941d3818200340a7820d275e2c3c55a81cd15ee10542f287f9162226c4578816110ae212c464815316124a9430381a90f661d840ef817b10ba10fc3dd896704920604572838915b20a5428292f5102603f436c41a9925603049d78b0f0e4e1d2c3e88b070ab62a4427581a7906e2c020a9c0c1275e2c3c0a78af70ff2054c588419187ca16920c4c0c10ff21ff458793af161905860a78af71c0a2c240608803161a054e93a85a50eea1edc3d986690ec9053e10a80c082930854696412788ca126440187f91a4234743648a62821f09140878207172d043e0a48c49087e049c599841318d2181c122821315b2054c62189b1029e31d41a8834d021e115c12c87f9001a31cc2f58161109242f470c81f302cf03bc0cc93d3078a0fc439a883482c31a9ca0e816082a7104c1228e0510ae212c353883718b5053e56c8c49087e09144d88c75029e31cc9d7800d17de054c42b884b283a145c0b0cc650c9e316a0a9c6071c320bb40f980ef18da30ca0a7c7f91891043e12293af18e6053c0878c42829f09149d78c73087e181c0d193e102f61fe4124818118e9052610a8244824f01d41078244821f26c441440f18d664b72064c13f1606076a04fc44901f21b7c8af4091957202f45ba408b878e2f0203fcb3326e62dba016c405005a0e32009c10b04222794108810b1172027c06c842b0412004c08587c50c2e22f462b82b707f20ff441f85fb011601fc0c4922f0ad228b400e407f8856036415b83f9107e0ff462b88bd0c2e1f148c9807f072200743f5809109ba071c2e8816102924752045c42b01b20adc1fc883f117a185c045807f034e0e42045c0c910f6064408484a301161b04662833c81b31d2462087b2813f0824108810b02a609dc10b815b001a200c10088b9117a456c408888d040a1c1424c84ff0415024630b818b09ba15fa033cd592525004e009809d045100961f8923c8027004c04880f101b208242a5810b02ce084408781530c220094033809f13c9019e06c84070a96049c5778066813f152c26b863513661de43ae8067277648fc38987b480cf0364033851a804b084408589e50122082410881530ac618443b785968027024407880d90412152c064809f002608440b381130049024606c80f10a9602442aa8228812303240c88189012208ec0b340f5821622e2078c345068e042c4f14067a6620ed2012c10b004a136c24b88b8804b0424033814f021604140778271004a03c445c4025840609a4087821f0892042c0d48209047210842f280d90a96135c28d85190dae1bac37285b70b6a074c42b884b01ea077c16e817b004a22e44f29193117a2bba0e9c0ef12b638640f781ff04da06643ab85a081e309c410182690c36087c22482090472036408581a90c2e1f1407882e70dae19c41d980f510ae386413685630eca0f7a07ac4210bca212c49581df283a1f440bd82630e4e0e4a078c2092662004c0a98237048101fe215919123261d92012c23902f6098c0a9818504e217bc9f64021898a0124250400d801a07845d5400d83e2337c130800d19de008467c807f19f6009467681eb013715742f587c30c16257c36886a30ba21b343ab9108804b098403f8cfb0bd6008467c800d19de182c1538aed03a62d340f88cdf082610fc2f0809b19fa456c66c83d30c4a14ec0788c79065a03e42368925116230f44258c47004903c60f88021013643f467e409b99f21ff466f407f804233e40f8880319bd008613082a715da074c5a681f119be008442b884b23fe0a8a010c261001a33bc0f88cdf00fe30f404d8cfd28060664552818f0041026e0f88cdf054e2bb40068cef087e4f5c6ee8a8b18f101fe1538aed03e2337c0e98b4d04c20034677883719d247fc4248881087e01fc67e93d70b4a31e437d81f480ff0a9c57681f119be074c5a68261001a33bc41b8ce923fe0cbc42688df109e234c41e80bf0bc6182ca0187f9033233ec2f5902912ae2904676853b19ce11f48eb813f09f21b5c03e85af0fb2071c393809a801b0a9c57681f119be10fc0e98b4d04c2286c30382ad19fa0ac41768e191c0a07cc63c80ef01e203d466c8199033a183422b883719d247fc05f884f109620f445887fd19f2269c1338c3d065e2b443fc8cfb0bd6255c520853b19ce04fc03f800d07b5099e63c845704c20a6c3fc8cfb1c1a063c2298266856307c466f82a715da074c5a68857109647fc674883704c10ab630382a715da07c466f81d3169a098430782ad10ae212c8ff8ce92586074c5a68857109647fc674854904c10ab61538aed22f212a2153c21304c10a8e41b8ce880431fe467d400380060082085c00302150a4e001852c851f000c16b428b80062a3213bc0031b3509c60018d3284db000c69e426b8006362a134c003176d09960018bcc84c7000c66e4261800633c2122c00318d509060018c0e8473000c5ae42298006307a111c0031985087e0018c968433000c6b6421780062dfa105c0031af908160018d148403000c6cc41ff800635220fec0031aad07e60018afc83eb03e42a741f18006085467841eb8ffa33f20f3c11121810786001820719e1074e001820d19e106ce8448089204505060a081b283a31fe46c241b3912a) (ReplayFast.packedGroup 6 0x10cc0fd41eb96be2e2c3fc8b8883c7179c91441e1865a1ff466740078fba43dc003875a83bf10c452741db809247ea0e9d145093a01240e34055840e080c02a40798cee01e20d3c0d51845064625b8f2e831b1f1406f4189872a22e205ac0b517ad05b633a88ce82bf30944018c22829f2f540a4c80317ad050e1098012820f08640e98213020e003469681431ad605240a781df1a19053e10c80c1028635ac0a48d2d02be0864083800d041a2dbc60b843b275e35d42f284131c0a181c0d1885727c2212c495817b27ca232462d80b7046e0e246318a0482930864083800d1a5a35cc3fe8d77029234340c48d67100625146ba8bc108c219320a4c219020e003422d864d02d9050e0608d2d029235cc0f18d730432041c006820d16de34b44a081891ace17844018d750bd610bc0a68153040e257487b853b0e7e2f0465580f9065a24940a18c5a82930864083800d24ea05240c88d768293086408381a70019041e1b5810702920862083c00d0432084c10c80c1041a2dbc0a78d6b03c2081c5e0843f03d635cc0838c1703e2359ca0e8849217a457c70c8cab01de063444a81da83e308644d88d7703ea32ac19681f083eb063453281da83e31ef421f81cb0ff20bb46ba885714ca21e462d80bd12a907ae0a78d6b0432081c5e080c1081e0f543fe80831aee43f465541e1829e35ac10c8465041a2dbc68683cf020e35cc0c485291acd053e10c815f03c2053c6b983d5043211941068b6f081e10fc23688b1109650746b38189132a078e3fe8d7683c3053c6b9821901820cbc1968c5b195607846bb845f140e05b20f0c7fd1ae5053e08383cf029e34320edcc5b082608640ec8121017a0cbc07482071782305c10c85eb136235dc083816710ae212ca0e81db1ace0de41ba8b530e863d9c1408f5882cf096422b940302ce256a0c6c219136206346bb41df843226c46bb81a7a75e06363fc8d74829f08640ef8219136235dc0a7800d275e074c6ba87f91a59053e0db82190c161df48f08d670b1a081c5e089b11aee507442490bd12b608641038bc1182e096465580f90399041e10c8107001a053c6ba85eb040e2f040e98d2d087e069c0d4820d0426359c5b780c1283a06344258d0d116206dc56881e2834f069c0f08d0c834f08641068b6f1ad6074c1038bc1020e00340d38e8b1acd07860e98d2d020e00342078219029e35d41038bc11ad6084c0608083195608345b7843f0bd626c46bb81e11ace5074424884b217a22c4a018ad10332078e0b08c5a83c308644d88d77087e2cb453283f118b62b444578383182d053e10c8215020e003410c8d2d029e26c41068d0d16de069c0c68d6683bf08345b7414f829e34b2083c219041a2dbc0e981071a59074e10a8218829f1fe46bb410784324ebc6ba84130426081c0608bc1087e053c23688af116242f44258df118b608641038bc1275e35d43fc8d771362315c0838d0c831b086424c941d10fe35d4425872711624e5c62d94150399053e1938219275e35d40a780c1065e0cb462d8cab182e08dc215829b05c642ec05b86d70ff224c46bb8727030231040c641a79a5a2dbc0f081a703a5073610980c0834f08640ef800d034e2f0410981cd018235ac1968de7195635dc12893d083c30f3c00681df982e2a6c3a58ecc83a710ec209846d115e074c6b581a7039a2f020e9d0bd043238140af41cd8432084c06085e70aba252400681a91aea1eec3fc8d7727ae10dc6558199134506a681481bf130d069e1038218831334b46868d73031200344018d750432081c5e087fd090635dc04d8d6a831334b46b987df02db200c6ba415f840e2f020a7c2130431041e7028d6a81f7082410b40d3821609da060c0d3157a081c06040d38182085457b814f1622034c3fe8b0c81a7057c5878075156a053c58887bd15ee10fc06980c101f62bc41e789fb1612041c8148b0710fe1c9c0b6939715b105b61e78355104e17844b1894b01b9041e0af8b0f01a6053c58880fb15e22bdc1e789fb161201d455a8609087e06640df81f3130e215c6338b0681f7057c5878075156a053c58880d3039a259c0838b07165a299432783f107de2b645808b2901f62124566838315c9041e060815f161e17ac03a8ab5029e2c44069941d109242f4a01895b033203bc0b08ad9159a041c0b68a6d15c905b603a8ab5029e2c443de8af7087e034c060829503c6069a0b0c6f112da18fc3bd80a102d9057e0a78b110ff22bda0a7caf701a60304307814f1612057c58689b127ae1dd41068af1156a0f3c0b08189161e049c8848b068313030419183ef07f217ac14e814321ed057e0a78b0915ee034c0608075156a200c587915b013613320a7c0c10c1e2bdc0698075156a053c586880307aa120c4a78b0f15e22c1c2f580c70c4a2b640b0815f16021b740618f6882c32b6457b843f03a603020a7c075156a030430780d313622bc459b8e8b0ec22c1c3f7818d07de2b94596880f0f762c3a069c14f01a62c440c4800c81a7034c58680c1042a2bdc0d480c1001a085457b843f041a2ad40b080d3161a17ac217895d21ee1d4439f8913160e2bc44a283d31612050c56c81d3920a2bac0d34143828629520d4c803161d05860b0814f829e2bda0b0c0c1001a054c58780d310062c320a9c5eb0cf1034e00681cd01824ebc587814f15ee))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc48690f7146d0a561488051041a09c41938277024220dc299870f0536183455182952726045c1f7895700ce1b044389432852b013c057413580a20a441068f0b026a0484193827104ee3e7414a829d84563e6a14ac29b0a12090c55183ef27250a4e7ba82291edd0a4610a8050851f4fbc9718dec8517003460c872d184502be3068759015e4612143d0a504524242140cb711a9509de9198c1084e319fc608426d9176000a135c54d000501960898064802f115c00b42698e320db2133c2fd0d8909962f580de84c72c5405f8bb483ab075c0ea808e84c30124069425f809212742f382c284a712bc2454251895e12aa066c4bf0199093e29f80cc849312f4066424589020332120c47f019908f625d80cc847712e40664239896e0332115c4b5019908a625980cc844f12c40664223894e0332109c4a5019907f6279821281232ae404841b583fa06aa061c6850185027e195809e82fb1a5c0be4177a75206d20a9c59502ed00b61fb802c804319ac01040cb82a6032a10fc64d019508669d780ca842f115c198421383960aaa0f1c66b06e1008e0b88023033d056e001832307fa181430987750f8a483444681e30d1e32240ad41438692050c1a74211801a23a462440e3a1ee038c3ec420f8ede2a82105c54d21722902104cc2116bd081e3128002840b17a400142038ba208063068002821b0b7c379409181223182084c109021907f6349924b0866295438d87dc83f73034590818517ed06462be89ea82db16641484117a732134c066410ba3be05b424f40cb8216032a07ec4d10322033207dd369019903d623e80cc802f045c00b40cd81ea349c10a8211019903d60018837000603ec0bf80c103f6342408380fd01ea356c4018d5c81fb03f400181fd018e357a0fec0fd1abe03d46ad817f03fa000c232845b0c9a00343148ca318a20f543bb41fb882610ec07a8d5b07a607ec196846d1162212c8ff810683f707f465140f583f206245b481fd000607ec4d88d0902fe11943148ca315fe041c8ff884b1162037467393af01e907f687e81fb9abe03f607e84650cad03f600180fd03f320dc0014189841a000a07ec0fd0ffa356a0bfc2130005056e3d98b630f6d049e05f810681fb1f8c1038213177e03f406041138b6e354a086cab122262d22084c17f13b504167e387e51f9503f60838d5f021a4ebc006812116d247fc424884b217a22c41768ca3182a500c0cc85eb08ca059c6848e0501ba05c486f8aa5031d03ee1068b6881eb081c106883716d210f41098107177e03048ff80f9109242f48af81ef1bb6067a069c49f282e1272066c05103f1030e8ed92388177115c06640938536007a040d41d125e177a009c00d03f6368c3978d828007004c02880c10006088c1a0822880070144060820304ca03ec0e580bb00a20304009829302860bbc1a4809d048a0a540c4820502b610ec069841f00060dac3dd810b064e03d414580c307a60804084808110920414140825f04d6068c7028857090e204c07e835b073e4bd40494105831208141e9820101a6107c21d82ef052a072c0408849244205ec124828d0d620412084c245020e0a3c4df4105831208141e9820101a617940e5829505de10ec20f8081109224a4910817b07261c9c39d87d11dd60072040c0d30f76062410288a507360202061c2950312081421d80d3083e1f14575846d020e22bc458854b217a094c42588791c0a03bc91088c904d614844838a9f12ca05ec05b870b057e200c1c984e1040102ee02880c100260a4c0a182ef048a0a540c4820502b610ec069841f064e03d412788c104ca082410b80bb15d611b40838081115d02ee149818905de03d446080510182004c0018143069202741398209040a09940618e0504d6085c13d824f048a0a540ad843b01a6107c19383d3017608044248a9506fa02040fe921d26d1030e149818901ea014406080130006050c1a48209042e08140ad843b01a6091420f832710ba215c45b884b017611b2009c051052603d4060810b022600344f2801308be08a404e86ff056d004e060829302b6082410b8127045202740618287044e044c0068359048a088c14a8825020e152c26b80f50c2e08fc11e8189040a004c298852f07a6041408487050eca080400a818b0e760d9a061c0c10526056c1048217040608a404e8265022600340c4820501ea004c1e982010dfe02ec42490bd1c0a09ac40892750ec902ee0c4820507a608040699221119205ec05b8555048a030c083861709ae152c45e8c3f0a6102061118189040a42f444082531c0a0c0407788b504d5004e060829302b6034c1048217024e08a404e8223039610543dd8189040a10ec145846d1e3622c4030884b244223240098037048a02ec14a808106b6204a093c2030526042c4f2822901ea049c22f820b05260994089800d031208140ad843b013a097437f8ead27ae109c204826b27820c740d18dfd0ec20cca093c293024e056a105c29308d6056a093c2230652083a089c29301f6056c0c4836b01a603d40ec81130c26200c093820104161dd43f5888d0e721d1c3b2420f8026091207ac29301e9062602880c1021608440c440f580a203d40604191a26a12e40c841ff85224e8414341fb8e561cb46c24091855202443d8418d8f8606320fad113045602f45ac41f18856) (q (ReplayFast.packedGroup 6 0x39e073832d1999082610480c084e708cc1968ccf0ff23332119cb5f12623532108c0c9018108363c5859c820b000c10a8611020a18920f4c1b70b15079613880c081431b0c02080a0835f423c11490a28143067405086bc833b1b0c02086c482fb05f41399060825315ec99940538a02014c2bc9216821b19cc0864121850a09f418e40eba11608a484f40c9849e041a020c04100ef085400140418cce19a435c86b70252000c95e81e500820a1403b87cd054d01de334866b0529010635b86670cd2000c95e81210aa2030406f866b0d7218d402082d521fa000c064910700ee0a72064c0030c1a11dc295829c80831adc333866900064af409085510182037c87e860d025219b4335827d01920e6422d915b08ee07a40cf852b035e404410d80eb19f20ddc117903320b63e440e0804123122fe47f6887317aa067416441af88d6099464c87a7208a0bcc1d840c983ca1adc333866900064af406f90fd0242154409481af019211ac48282651a060aa41e88210819319a406480eb8f4e419a064c66d202201f4333866900064af42a88549018203ac1c9887102f631c415c82bb0192083403f40eb81d633e20f2c1210d6e19a433381290d72000c95e80df03ca0a1487e855104661e9c853423384ca418a0f4c3930382495a0f2c66b0cce04ba094c1290d724134142866b053104a635b86670cd2000c95e80df21fa04842a886b90cda19ac193890504ca23a415680c1231a14ac83f83b100261f3c0944121835e199c33486b700064af4090907520ee1f344108da282431adc33481af0242000c10a846b1042352a090c1af0cce425400181af20e6199c33591f10cd24af433681af20421ae435b865303d205fc142827b02420ac4118932122da08cc7b982a906ea03a40f28fce8563219448f885f2186199c3358669257a19b40d790210d6e194c158908720721f341bb87a70e6233fc3168393260a06fc7fc42b18cce19ac8f88669257a06bc35c86b7057a0ac43e69098857b06bc33483e285633b7454441e9a0ae417c0f487a70f9a0ddc4328a89123e15ac31541e9856207a415a905685670e4c009405187e60fbc028831c845f38dc80840518a5601420f4c2b1045e07a483642b1808202243c4932120be0ad484e42ad87de4dda019c033122e4c8214ec29d025309bc95e812905320a54a0882a78f4e368a14ec29d1e150a66790822b20dd0a56847822b1e690a460bf80c080b701b402d42438486420a137cf1f04564162132c2810181090e1158f2a830306046c241cd83622d7a0d7c6b90cce19ac001853b23e2041c12781cc8303360c4018d3482e708ec7984163a1fa326a098d09f047a3cc2097cf31025b08ac84541258c8218d425680e28243408444380411e4d04168ad80e504ca000a072c77d036e2caa058c0f50ae1024e830822920b101461f7923a809b1b1c47d404b8c1642f414c895a808b169c84d401f84ee0c9c00f809304e1007e00f82a700a1007e028854d003d00963dc90c103c6260200fc025003e0c9c0228131009639e407e404b864e007c012829104e20114025827705360c741fc83ef08be05cc17180b1022e090c02686ed01bd02c6148827704e20a6c193801f004a0114025831d02e6014494980b102c63562058c29104ee0c9c138829b003e0094022804b063a0fe41f782e30d8601348888050809b4bac998886b2635012e07e8861253d0116148827704e2009400f805102420c9c02280b100960c640b9899304de04b40928f7080970c9c090827104ee0a6c6aa84330561011614d942b1d0e01cc17382e3014a10cc02491111ab10096193801f008a01441488121009a012c888827104ee0a6c31180e5016250ac74382e7004a0b8c6ac83ef0375039614d860d0a563a441f78bdb035e0aac9ca40b185360c7c18e90cb13c1012e0288291003e01340258c19020a444405880e5020e03d4794410580a20c9c1388861253e09dc36181812802041409781fb84563dba082cf3322663cda072c12f019a3dba058cf75025e3cba026c3270a92013413882770ce20a6c12183ef086635649158978809b0c9c45d911705ce09c2025c051052209c413b804b08662cb44ae82bc80970a44138827705360c9c158401f80a20a44106805502420c9c072829501d22a8c96d80b1003e0ab402682e1057a188c0258b2d146d012e090805501ca0144148820d052a0ab460c92db064e03a455180b1003e0af402682e10a5614948cf804b009e18345c2897505661f0c9ca86e90dc6174439391690ad20afc10c800d020a300c43f8b24820b304c60581fb01ea041215fc9d9057b304461387fd18450ace0288291041a048414a80e900aa039496d8327154602c4158c01f146d013602a829101ca0484028820d052a4b6c19380e9154602c400f919f009a0b942198a36855b039409080510522083402a829525b60c9c0748aa30162007c153c60d0c4a17ac51b42a381ea13ea14ac83700a10396028820d0242039402180a511ae2a8a137cf9d04723e8209acf9b04523e82072c32705220154028820d026a09dc14a8271053604842a48aa327260fbc4ba890d0c1a04a431182a3054e4e5437482ab063e14e47c9826f09be1a74072859702e206f42c842ab8a4645a422942a7852228da151c327052209c413b829b00a208340908aa32726) (ReplayFast.packedGroup 6 0x514844906f0f52423a0a2c6f9035e08a43d39078805b02240e280a3012e02340e1818900aa01dc0bf835f020e00b419e814501a60d0c00a824f0a7601f407f80c1046e10ac4178a0505ca4b9c1c980b702ae0c9c3938297027e20ec07b81cf1789093e1a180f5178a03ac27a82450dba055c11b842b25ce0a5c06081cf81f232d20a2c0d306860cf400a853b00fa03fc11b842b105e281417292e702ae09e409a8bd50182360c07c85dd1936073c5a2402d811a025c1af8015038a022405180d30002070c0c4805500ee05fc03e814503ae00b4160853b06860b5419e84df01fe174411b842b0ac60e4c1c6866f0eaa0fe452a821f0b3a1cd434e8539051203bc08a832702ee2f540608249938a18246d24145820e023404b835f002a075c0e2802d01120b0429d80a301a60d0c00081c30312015403b817f00fa0b542c7833d09be17442b180ff046e10ac1c9838d0cde1d541fc8a55043e19f42ce87350d3a14e414480ef028a0454193824502ee09245e280f5207641bc7fd88471f85092606089c5017e18245c540ff81d2159c48280fe848b3dd43d58f68839f0a2419381cf027e2c0c96641cf816e281424740ad86721d3204ec0c9052102260bf80c1038a028c04b80d30686041c05184e30f4a027404b801b0312093c1248285050609f4810821b039e091407a829b05520ab41738089170a24e405580ad0676217c053831b032e0a8c7ca8fbd0386018c7f942a39f3a40fc7e6837518ee0bcc82e429b8146062400d809d09c61e9407484ec839f138c83681cf1eda0b9c88941cfa10a408482b82b504362e1449c80ab0676029c7cc81971f8200f40e781c310be018c7fc42498146138c08bc7a50639036611f80410519017e2f0805f0ae902ce16a834305c606fc0ca897f23c1012e0e2811680370b541a0817f01820b5418080d90036012c0c486f5054602cc89480c9022e071408391ad04922e1c05f8f7105be0aca059c0b305350a8e33381ab0dde1b3491f429b9df2070c07e414b85aa06742cb40b38ac6171c06c801b00960b5491f928501ca070c05980a3067e0252072c4d10b321e3a00dc01b05c1036602582d503f200ec180814a8097015403b82d50602056c14e815b05aa0c041518da705460b5418080771a9a0b54180829105460d1c0898207040a0d24072844d0536104c2368d1f020e0f3c8ff800d10920364915804a8693113430482d5115e42f449994030332166c3b083490fcd0d1e15182d5060206245c442a385460d1c1a5803b0dae0a443fc807703f234d40838081147249840068c99109249d406c845300950d2e0c483470ff201dc5af43498df6012a1a3c15b05aa0c0436b81890076081c2dc82051716361c040800d01b248ac91f42a382b60b54180805500ee0a7214dc34705461fe414882a3065e056c63a832d199e0a6c1a381891716309c193817f0dae0b5401d82071b0e08140408127001a24c493a90d701b21c9c22992ff0a650a8e1a3829102b60b54180805500ee05fc36b8189053a2d7c01d8207040a0394093801f126223243938849109e3b343dc88d3042206ac0258d3b054634c21a3c2d506020d1c03b8d4c868f0a440ad82d5060201540c48da717ae2e242098207040a041c3538af910910d161e883cf1aa10d0e2ae8318849342648518249211d0d061028206867f199c3f0433d833a167219dc0e9015a42ea199c17f06a10576334815d0f650cc61948d34865708a4850432981ea041a191c22720b10c7618e90830472422218ec2270452424a001d0f900050986130800280cb0194001425f84be000a012c02500050c6695c8002815f02bc001404b8096000a147c28f00050c5652b80028217042c00143099bda000a183d39500050c1648c80028417082c00140238046000a089c1130005034e0698002860749ac00141a98352000a04dc09b0005046608c80028603255c001418f831e000a0abc15700050bfe489800285fb257400142fb8f2a000a17cc83300050bd646b800285e34af4001403b8076000a175c98d00050ba64c4800285c72604001414d829a000a170d3ef00050b769cb8002818f031c00142dba346000a16bc7f100050b563058002859f179c00142cd8c1e000a163c55300050b162a880028587152400142c18c46000a15fc62100050af62f68002857317ac00142b1a0b2033478f42a78a0215f204ac09500050636001860b031a037a14ec0b5177103ee26780fa842b2904001420d8d86010435e41e98726070446241058ea609a2059c6710165028699d82e70ce248aa003c339279500060db800302fe08540f4820d020a2454a1780a10002001c06f82150c461524308896901fe0636219939521ee295438c8aa081ff0d340494007836e000c082942f01420854311854902fe07a40c4829d12d2001c36e856701fe0d4429380fa81ff041400185490c4607a414e8969000206dca1780a10125001e14e8003042a0414a17818d0c4606dc1068611002e10cc5f990f70b361e0c52a4001836e000c082942f014208540c686230a9205fc48a81e9064e03fc003800101bd001e19381890dba07942b38a3c8003115c00088f7053610cc00340ff864e000c08286230a9205fc0db820d042a18444828001053a10cc9ca90f714aa1c6407f429d836e000ca178215122a037a104c9310411))) (q (ReplayFast.packedGroup 6 0x2a6c084411b8182041c0068a052225045615f805380a6078a07fc693249606ac0c780d30a56082a070cf71044e3dba069c69304190136026908c8187080410340bd8de61bbc16581ba812f418411e8f1e811f0ac4830408981863fea036cd590dea019c0b78285146101a607d88310f3501960c4893880b7090c02d82271e5101361158f32806b1a540348f3704564244349803520560be488b40358d2a01a479b869321561a5c82380650456424447e8f7d006a3ea40368ee11dc6022489f81e3040214942be8fd9215a051c42f90c315664624177839902a20132044d0ab09c6141c854865f04620aec431890b246101b634a822b21221a4c31a82e905f2126a035c07702e101a60e1828502fe01d434a80650d2e411c1e5804d163e2b1416181ad17fe02fc7be40658d2605fc03282f90421019634a909a80b708ec1214015a0f208a48374005800a05fc00a8049038a01940e1805b0009019613090cd05e9016e2618064800b00540e1805b00d20014035822900da0e8c044907880db0224800406b800a01a4005805b038607142c784c71552023c053821d00da1a4412888c7119a240c03583a3287e4002035cfbf1fea00fc97040058016001402d81c30b1e3f9481b80bd098e4104341806b0cb21eac12888cd012d02f600281c300b6005406940698016001402d8015038607142c780691f623f940b480bd01a702241149040817b131c820868300d602f2034c58f00d201b4348913b04a101a60e1806900b6005404480c384524002034c05b038a0d0c034800103f2041c07a8d10811324442ce406980d20874005805b038607142c784c71552023c05380891f7e3f44348825123e648e2044c03f252d01ce406886d04ad013684083a3074a401a005c1c300c9001600a81c3000a23bc5f58015038607241358000800b07140e18015039205e4000808f014e0e6402d858f000a3f54801806b011100160e1801503921b4c0e281790002023c0ea8099073201cc02d8343031201dc0bf858f0b3a3be4a1787611d261a741df83bb0f0615642db85c70b92013400580051f7e01ac3448169017b4764128404d8542219c8fb832080170a841858fe903ca4d140dd828b0df24012002c2a10816029c035839901121a2412888c7119643d488a8397034a002c002816b017a3eb43328be704a6138c2ee80c31fae15cc93888db0cde1c5c0268fd281873eb43938377072608d415480e902123d1a05ec97b04ea0c5c7e88fd70f521f640704089807e05a40d28845072e2034465862f04a1016e00a81c3038a163c8378ffb1f8605a405e805b03920004044806b211a0694344839711960942044c05b002a23bc044405b8386005483780bd038a3f0c7fd81690b1e40ec03481a5072e232c2c7805a817b3fec1cc83a3039240ea044c0890c75025e4818df8811307147e181c31ff641bc2c780970386167434c82c1002a01dc0bf81c922c6456ca17808920b1025e356903a811b1b0c0ae86c0811306340f240198022006405240799f8608a47e8402d989202f45af401580260b0c009820505aa081a009c08d012e028c0618015002600b43db87790f7200040c4807702fe01e40c7821901d24f7c2b382f680f3028c0bf8089011a025c061801503ae004c01687b90e4e056c16081c501a60d0c0e1818900ee0b5403c811b0ace02b405b8ef901263e4c2ac82ab0e92003408380ff066203d40e88d8681ff03fc235906e81ff2d7c69a818500bd030e0e18aa880f3004c01687b9038a028c04b80d30686000403b817f06de030c1938905051208dc03c40c38026056c051800100ee05dc1b7817f011200b43dc87990a76025c0e280d30386015403e858f01fe09fc06180eb273e2a4c0778115053a03044e2813d0b56168c41d88d109ee041a08ac32b045241e48008fd10d164102061c0c3045241e48008fd10d5a4102061c1150caa40ec83780c31ff504568388fc51ffa407c81e83a3180d03fe01680a3012e07140698092805b070c16a8013041e022416080a3012e07140698001011a062402a807702fe0104358819b003a13744ff8bc7005a0052040c20901ce08ca016c2d5041e0104358801d054a066c26e8bc705060a140ad83430b3a1eb41c98369005a20c407780ab022a118c07f906720fe24140dd8081018103fe14187ad07260a1407f82dd120a413411781091ec503fe13e8283050a1e6407f904d20223d147cf912481ff051406080ff010215b20a2c0c120de020629d807d08d62d7c6a68127145500b6141859d0f5a0e4c16a820f00821ac400e828502b60d0c18983350fb214ac016828307260a1414e80c1010205148269063045e3e3c3e680f918f9051619480ff996a0cb41984081850a4164837846b28263532016d06720fe11ac5af83311a6a37bc00640138146070c19e8013005a028c04b81c501a602340e1818900ee05fc77c8aa917e603fc00a4013805a0714051809701a60d0c000818900ee1be40dc86d7028a004c83f8d1d1b0633e41a283cf01022d820dcc1c50146025c0698343005a0224000808d0386062402a807702fe051455480151df2158c2ce86f90a762c3407f8bd5105e21440e7869921ce1c140dc41cf9df2171c2ce807d15261b54077811504ca024c124827f0cf61d5a0dcc1b9003905160e280a3012e034c01683430df2) (q (ReplayFast.packedGroup 6 0x2f3c8f1403185720854133401d803a0b343e28799214a3b4c85193eb1cca3ee413491b9059e0654886820707f20fbc1c68031058e0a9c00a403182fe06243cc81070182073405f824501d20b4411b801f20c100760bf82cd0f3205441828107003a1fac9a390ad0d2606ac1fc83ef225e42a405180c11e6e09ac0bf8189040e426c16784f102561be47be8fa9241e467a00ec305020e05fc0b881890f324fac7328695003a1afc37782250e32429c175826b00d608b43cc820721320b3c03a4009859a1e9c3d58799266e11dc03b800921fa05fc0c48171006201c410382cf040a1be408390a3213206ac853807589e200340c08899039901c603890a3237219d437c807385d60052038c26b033900c60bf93370572031c1a6890520c208540ce400980aa01dc99b878108b60e643d387ab0f32087c1ae816b02fe06240b88009006243f40358c1105520dac1eb889f222a08dc11686611d3206ca035c34d120a4184330906680630d7422d821f059a11dc37d87a10f561e6423581b108d2119c40180c102be06042ad92f50332460456a817d199a0abc04f842b18e5002603b817f02e201543cc845b043e05ac16684770df64cdc3d3856b032a01ac00488030182069c66686ab013e31ca004c17f06d60e643d5879901aa1aac1eb834d120a227c451802120c23ed442083cd1e3e067401880870012061a035c17f0f8a1c1c00b806b020a0ccc0f2906680d71e04383842704b2041411f81e901b1018678a822b1ff501660bf8060807301dc06f40379da608f46e24015863a0b14035803901f600dc193831d058a0b0403b80750386015400a808908d601c436b80730f721edc917872700b230440608bb916be068c681877b017624140b08aef024e0202039c037002a11ac03b8d4b063a00dc01c82c500ea01c400a846b0f421eac3d3828721460b0c0bc84ad0d3a1a64154904111124282038c01508d601dc03887b9035e1e9c6a5407180ee03ec00a846b0386022402a8bb90346340c0d08a5316be0b14060807902d201f429d872700e234d43ce818300e6352c1ec8d6f113e228c6a7880d059202e451240738f564224161833080e301dc07d801508d6070c04480551772068c681860716be0b1406080eb064e0c642ac80711a961eac84482c3020e02fc0fe829310ae06b40ab915f14f63262038c077002a11ac0448bb90346340c5af82c5018235bc3db877b09fe2d4c6a78d4d05860c4c0838a391931018e0d18d0280b31b2c0574039838a03ea01bc0fb002a071418e82c500ee05c407d8093006e3f448448223042600e4811805910be430c03182792082239c0804063a186408c10d9089007e01dc07d809302860bbc038815506160a4c09a80a900c60402038cab3208100e6844803f01f650ac13f80472082050c19990cb014a087417782d1026a01c414980a9200205a41d18072806f06e418e82c500ee03ec04982290d0600e40a1833305de070c7fd8169034a4074168942b21960a4c81d8135006e02a412a41a58f56459c32d911512021a9201cc22903720c74162807702e203ec049827f04f2069401c903a837308a47e141a584521a0c111901d20761d8c939418d97aa2ee43fe8bd882d7053c5dc40f384563cda052c17f0149026616781e681230804181405b8996016a01ec6ef14ca1bca010c021014600f2010c091004208e4830403d807a024429d80770042070c04c82b9059e08140d3811d03a500f601e8021012214ec26440af8cde09a204cc53b0185024682e826b00920b0c82e4049812200f40e2804904be12742bb849f222e07141c9901100423ed44cf906701e60dec67c409182fe01dc00281a4807b024c010c17f00ee02bc048803d00420c8a01ec091038a070c7da85c320ba1a540ce816b0f5a05bc3cc827d202241347cf803d06ea44948b290328123131c82e8091031900860bf853b00ee0082048c17f0a7601dc04c8021898a0084335809100761b140d2c1710386170a04cc17f00ee0264057c00502e10266191809901464164826817f0a7606240dc80af1ec613bc0d241b98646028c82c904d09c606960e18fe90b8605a4962848d20cd06360e28fb4830b01dc0bf800502e201546018b8d03463fa20bcc66f0e324934110879282ef0ae44b4417380ee07aa0a3c07706a2051a08ac79108ae46dc1d381150fed05ae263940082a306740698e52828f444c7b14145865a333a09ec0f520dd042615c810921ed04c621f8bdc825f01dc091c17f02e102be8cf80ae82370d0c2c581c101f504563c886990f1a1c841e2410987de4d1a048c1f900921e94047d2ad283e127a037c2dd24960bc2030c34d120a023a029cdc51da6033475740338066014c11d909480a700cc0b98f2c806704c4097802f805e00cc4d482c5058201dc0c482c3041a067472980c101be43dc17881f1091e02443fe81f4806723f47bb402f91fa3ddc08487ad1dae19ac34a819b057e014c160811b0f32071c02a802f0936054c996402fa0f60184853802f022a4094019912502460e640378fa2822b0b0c88b406f80de0a3a084c11b022a3f4c47e8f7721521e6433582c50586445c89f902520f60dd448e81890212410c17386971211045676c8ed70229046e098812f11fa3c146e782c51dae3c8c15f80531e22062416191171e320dd408d4109891e) (ReplayFast.packedGroup 6 0x7e400280250166014c0624057833206fc6fe8343024500d60fc80d3007a017c0c780c9006a063c3588c18806b017c0c780d303f200f40e780c90d2a01dc16e80bb017202940918035065214da01ac05f031e034c0fc803d01921ac403b81c3006a06940a1826e806b017c0e1818f006a0ce412e403581a607e40e7805f037e070c03b803d002e0b740c780bb017202940918e0d006a09bc2358298806b1c3c31f8acb05a6159c02b80d7006a032604487b6806b00d402687e518062e3c5938e8b17f9029631f81f900ee50bc0028aa50ef2506440580fb0b9603243588be5003e09bc0a1830f0149017e06981f9013a01dc05a810702e6017421f85e3017e055c07a8849109e213485e883d11a6237c27d84f90b5616bc0ac81f30332017c01e906f0ae215bc235817b0e4e300419c83a8839f027403b8219016a041c0b9805d087e178c05f815701ea212442790bd107a234c27d84f90b5616bc0ac81f303321b5c215805f183a28da02fc0e7023601f40e3817b00be1f3466640d383f201dc1358017016a041c0b98157109242f40e781d301a610fc70c80ef0415074e10a85bd0b7609ac089801700ee23dc0e880f11c0a048a0e7c1f904d6005c0838157109242f405a843f00ee044c0e781d10246386470280ef01e2225451b41d184d6001400d91c900f20c4c35a89d8839f07e41358017016a01dc0e780d38246001406981551729073e135801703f2041c0ab8849217a10fc03b8e1901de14cc8da91ef146e1d7476640f194c2347a073c0f10ff2039a0a6c1070c2a3122092c125021d020615c814d042a0202022c0450b3a048a0e4c3330772040208fc30b061a047a0c8c1bd26bd05fe1008190801300241484147852205fc0a340ad82fe02b2032c17f00c900660bf801880d3080403441c184c60a420ddc9ab052106e6139829081b3036414841b784020aaa0d6c17f035906d61388290836719fc14841b185020a42093c1270521008e0bf8022835f444c14841a783c20a42041c0830521033e067829081cf05fc07341a5a4660a420cfca39052106760bf848e832b0934148418797be0a420c1c975052106060bf8b8482fb1e7c14841798d020a420b8cb77052105b60bf819e82cf206c148416382fe37420b0c5170521057e0bf8aa282b345e41484157a3fe0a420aac17f229d02160bf8084828b05fc828413f82fe24e209dc17f25b504e69308290826f3b9c1484135a2be0a42099c6a7052104ae0bf919c825308048b44125865e0a4207cc0f9052102fe05f8290823f080429a40e982fe03a208dc13f0521044609c8290821704ec1484109840214e2082c17f023d04060bf834c81ff0cb414840f78522326c07b80f90892100207bc17f052209945118c9a812f008404b40f1828a0a42075c11b002901ee0df8159038a01ea071c7ad033903660938172804b0b3c01240d585720492069c26b03b9032e15c80e2819316dc0da40c5859e0442060c44d127d02f6167872281770ae406240b985721bda057c71b025102a615e81de814b19bc05e409f859e160a04dc2b902cd024e15c8136811b05fc0fa80c081131de400a40878a4e071a040c09b02b6054400282fb01f501e613584d080eb05fc03b90fd069a24140c480e91ec501660bf853b16ae32341328bb30d522bca01ed13f13d61ee201dc201106219c401e8896806330345fb851f1641007e00f8290801705fc00580c0805b09f434b808c802f0ae4061400b98ea0cbc6a7400981f2058a001c1b116c1000600080090f4e1e843d580030f32001400590a3214a03ec3c2879900163b4c16787230055002e04d803b016613040a84003800243f400480010f321eac3d087a700061dfc3c2807700160ae40a6800504d60b0c0a8896900b2295437b400b8f561e9c3cc87a100120004001877f001605448518e99000a03ea005c799001609ac53c821480171dfc135870500160392001c2d50fd6429485681510cd20c14493814d01fe0422000c01700121e9c3d58799000201c403b80d11a060ae40bf818907a201540608b5f18220034002818d0266032c0018d350cde1cfc03a8c99003a31240168ac9109242f4a018199042a07e419e803080eb34d416a82070a760bb442b821503f2041c19880bf01ed01c603b8d4e806303a47ba401d8dc60ce411b816d03fd0006004807701a20ae410a8000802f002416a879908ca11ac1e987fd07aa05fc0c480d1184e348400680c117160ae400081b700aa0d740018207058e2b540c686d70a76041c3548cce8013002400b801d07a61ff4690401d80ee002400b80d10f32340c69f83d100aa00340c687df128a34d200bc00900ee034415c87a10f3205fc0c48055018205c40c6801d0ffa11345af8031002e0034608816710ae212c28b806b83f2041a00bc7c306ba2b5c001842f002e03c469a86b325ea066456a917f038d00c664c82ed01f2215c10a81f9109603240838be91dce02fc28b8c4902f6206c00686ab04ed00763cc817f0312002402a8077031a05c406887a11716353c235846908ce0f54613800d06ba2b5c065842f1b0e156c97a82af03320e2c11b8ad5038e0d34010400980ee00243d387a10f5643f41668799003a053401887eb02124294069830501fd00c615c80550f324fac7328031214609a416b90f705f2085400a850d0216)))) (q (q (ReplayFast.packedGroup 6 0x20ec4258b9302ce1a82010c1f9020e049403b812303f2062407481af1ec607e40c481af00ea03a4175809d00ee040419980210dae1bd45a98b2d24960a1413d83ef07e60c94077810b008a264441d402180aa06245a5831302e602d40ab843f109242f46fe8e05033203c49e9801f933e0592009c01903f201dc00f8189002609ac10a85b90ba601540838033024a008401a81010666047c35d8b80806b01dc09181af002e1bd40748f611eca37946f4810f1ba6139c045807f2722156c30392ba8043028c1998020802700640fc818901d2007c04e803d00d606bc02380490026046c01a80f5000a3bfa009c18901d211ac0d980131df9012600c81f9031201ac0d7803d01d207ea023c1f9013a062403581af007a03a400f8125008600d40fd811a806b20ec425815716f1007e03b81f9008e085415e808d04d6005c37a85d3006a048c02a801f02e60a740148849217a24cc09a8c99062601c4a01895b033200c407784570a66269c37d8aa72646030200fc04700aa007a023c07703f200f40c4810701d2023469a804381ea3dba01ac07700aa00cc0fc803d031203a40468005008900ce0fc826b0416044c6c491c919b607440aa402d83f20314012401980aa01dc00c826b002e00b408c86bb146d00c60318122805b025413582eb03f204741358017042a1ad416d820b0022003c027810505d6085413581f904163e9c18880a0803300b40fc807700661edc3d9815d003200f48bd81e3255a29943a580a9020e014c14e8173038e353c0cc940310ae212c0b0813919c5006601680330f661edc0ae81f900ee006401886b1031e041c0c4805b006a0a740b98d4f0582012464c8339030606dc02687e501e6424201ac7b702ba1ecc9a38e5307fa023c3b2403180661edc0ae80770d8222f451b81890f6e057436086390f661c9c03b821914ca02e469a80a50246156c0184019806607e403b801914ca34d408381c3000a03d429b8122803300cc02587b703f201dc01a82850312006406c813f0386001402f40358066012c03b8a370066012c03b829d006a011c0fc81070f6e0a0c13e82e7008606240b9815f030202ac417831b1932353c024c19f1a99011e019804b00ee1ecc39387b702ba07e436b86ef2456019c14f82850242011c21880d903720122023c1f900ce09f4142815d24561b5c03b805d00d900d602587b30e4e1edc0ae81f900ee0fbc01a80470dae01b403382d904fa01760c480b70156008418f81b8808f07e43db815d006a0fbc025807700ba1ac400c8189027e036407081630ed2011c7c980db0386017e3d1812280bb1b040b78285055900d6349803480971edc0ae81f90e4a22f49a38e53006b05bc1f783fb03562274172403383f20624019803500ba012c0ad90fd0eda00540ae818b056e1d9426e914907de042409d806c80bb0b740c780e30111012e0fc80d90096001403b8173053a041c2f181cb006a027400a81c50f5a1a5436082850b12066c0c1805d01ea3dbc75890830582060402f404b83f200d40ae8005002900d601e899f22f500ce0c481f900ee00cc01e8a65133e041c1b880350496071c0b9829d02ea012c012809912fe00da025c19903f200f44cf849f06e201dc09181bd0ef605941e0819b09ba012c953803702fd012e532807707520c240a085cb07ea461c6fe840d10ae212c0994033831207e403b80fb02ba041c019815b1ade43f43b6818b0eca048c26e8109010a04ec02281c1017e2d440d18060806707e407d87ad05ba041c14a86952802062403b817301b20a74022818100963ca407a805d004a027c2c4855f066e1e5c03480331e15012e115804a80670504019404b808a016c16081f901f61eb416e81070bc6072c34a815d0336027403b8eb11d5e012c02e805f13b21374101855902a6071c0bd85cd026d017e09193c30c0e156c10184d51155012e07d87ad05ba1a54a0081f900ee009404f85890abe0cdc3cb80691f360504a0980f9193901160fd8f02806700cc07c87cd193900b602a818903f200b4392805f00964d1c72983fd00e6027401e87b70f6605743b28045011f148c1608128808b01dc02281c300b501ce08c87b6809700b4392805f003e00b4392805f0eda22f487e8d6f02b607e401e801502ba1b043d682b703161d941fc83ef09ba4524084822d010a051409d8155032e01b40e3401f9ade056c0fc826b0232007c26987b9009606440e3401fa1fa35bc03b81c30146007c0a181848097091c025405f82b607e41758035002a07e417580351536027408390fd02ba0adc02987b325621d843f4805f00e603bc084405f85d607e403b8a9b020e056c09190fd1ade017a039c17103762c6202fc05710ae212c0ab840280af04d47028c8a80a71ce44bf87651ca500d66b7815b006a078c58e91e3255900d66b7815b0f6e1ee44cf858122f6478c24f402d83f200d453282eb016a041c0b9809d087e178c05f81571092213c85e8933107a234c016847b09f216ac0f9819903b6023a016c43f05d6299403b805700a6048c70c81351c0a03bc078807300be07140168589254e0f2a02fc2eb14ca014c039815d03f202740e3819300be0ea43d9809f02821d84073811b03f201a414a8f93025a1f3437d80c119a9017e03b8123059e4a9c05783cb0d2e13fc0cd87a309ba04ac101405385d6) (q (ReplayFast.packedGroup 5 0xb0c083807700fa181c012802100060b0c135800d0312070c3d28013004e34dc36d80431ff603a405581ad034622546824027800609ac29d8029003e11ac09e4025800614ec00981b102f2332a010c0030586049a001c0170005007e00680131b05000e004801302da01dc0c4800301be07e487e810700aa05ac00f8849217a04d4665401f817e00340098d8323ea04e46a840098012007c0028078803f07e40048215057209ac7d380130356007603b826b0226472410a8fa70572037c002877f22920392004c189002600240a58055041a190434b86c3008205440fc809d001a008406a80cb17e61b5c03b818d000a4e6c00e8327003e0092010c151007100460668f74801f004c5c3400983f20034004811701f900260c4805500ee07e404e800d0026001407d81770206127406f810702d6000c008800f21fa02fc0d881051e7a009c004400d8026308c175800d002615740a581f905d23be407581c3006e02f40df911705c200ac34e828c801b07e403b80130246008487e80df0fbe00b419380cf086602e418386e90e7a114c500818d1a9636940068de718462f4c68e402d802600b40c48b86805b004c01082eb024643f46a5810700aa04c40c6809d02ae00a4424807d217a38146fe8d1d0332071c0c98c2304b204549e94029817e055c581811a8043048c175809d002606c40c480550042041c001816b1a96009e0dd80f91995008600982eb013a01540108189059e030c0d887df0c7a1b5c0128027174a2f0c5d68b1b137e055c5cc884b018e22c406e8058804f004c0128be1004206240d88607005232b467580f9004e05f468780c7033900a60098025004206240d88029033a02fc0638b4f004e2d5a014c607002600945f08021031206c403a817d018e03e402c802718f500960c481b11776041c0c380f6804306240d8818d1a96007e5c38ccb003303e40dd810680270064009801f05d607e403b802d035200944d981830dea13fc1898100803f01540c481f900ee048c0108107011a01d40178327032a06d401986f502e60a7418985e30052181c42490bd0062007c10b403182460a7470280312806341a019c2eb012207e45a98b2d0e864fec04983f300a201bc38f89bd12a500be010802e806300c414e402f83f202440c48077011a01d4091805505d600bc3dc8015012e1d1c2c08577222e097c24f81010666071c0e4825b223500be03b809d0312041c01980ef011a03a4017811b1076212c3508b93089a00d2017c07700fa07ec01d8b4b029a00ba01ac189011a041c0748839107642f44258e051bfa262c0cc8f63028e0404056827b00f6021a019c08d0216) (ReplayFast.packedGroup 4 0x67c4248d4f217a04d4004816c802307e4002800c801f004c0fc8077013a001400381d903da041c2f180bf1a9a04e4424884f217a20f4469800d193203e42248159026a04440f785ab02da066427c833d019a004409d8fa0801b004c87e80de800b000c18a82a9020e02fc05c86e3001a00140e281c3179e04bc0008f691f7e41bc7fa810d00ca00fc12081a102d24064053916d043645ca006c0030172003486780010531003600180011ed1001e007800708660bf4063800d00ae0204011400f800e43f400f809d001e03fc00c401f800e003400ac1ed21fa00240b68135001f000c4018ccc801b215c4258157020d002617590fd04d6082c0aa80051729001e001846501a2000c209843f0866002400681070ffa02e418382eb0bc602fc0ab86d70dc61ba439e809d1092213c4258645217a234c45884fd08da16ac0d38c271c26114c0778006801b0004001400980060ae408387fd0172030c10a80bf02ae361c36b853b109e03d42874003801204bc00980771a96004c007800300aa053a001c0030586002403b800d04d6004c0bb8055031a054400a400f80060b0c0078106802b09ac00a400f887e181c0078021000609ac2f181571092213485e88df03e606640e3817b003e156c0584021802601545ea8021001f062400740218006))) (q (ReplayFast.packedGroup 3 0x7e403b809d0012002c001843f000243f4083819515d606ec07c8c328017076404680748013004c00480df001a06540da800b1a5a31245f48849217a004ca01819912b603bc04d8d03034603b4091400d8026000c0ec808d013a353c0b380f901d2037c0838c4919322fa442490bd28060664608809b1a06068c091833d04890026001843f00120034000810715d631d2006c7fd0005002600187fd0015001e002831503b2001c0fc80e8800f09ac003801b00260074003c01302da01dc625800704da041c0998849217a04d406f800d002a3262003c1f90de9001603b800f03f2001400381ed0022041c6a68c990272) (q (ReplayFast.packedGroup 2 0x408380bf02ae212c45880091762000400180070292031c03a400980060004209800708760f4c23690fd02e1001e000807700260632002c0770002004c00b816a8003000c0c48001000a01dc0048b5f0ffa2e2c04090fd025e2d0c07c808307c210340fb80068013004c0e6400785fe25da002c005000e) (ReplayFast.packedGroup 0 0xaa000403b8bb90002000c0c48b188007000c16180048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38731 : (runProg 6 (evenMask 217) (s38731,get4 s38731 0) p38731).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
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
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h44 h56 h64 h76 h80 h92 h99 h103 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s38731 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3276 64),(R (R Z7377 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z804 76) 80),Z4394,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1493 93),(R Z5358 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6094,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3536,(R (R (R Z7716 u44 44) u92 92) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨Z1028,Z4668,Z1028,Z1028⟩,⟨Z1725,Z5522,Z1725,Z1725⟩,⟨(R u49 Z2577 49),(R Z6449 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3794,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1170,(R (R Z4872 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1951,Z5658,Z1951,Z1951⟩,⟨(R (R Z2808 u39 39) u56 56),Z6723,(R (R Z2808 u39 39) u56 56),(R (R Z2808 u39 39) u56 56)⟩⟩,⟨⟨Z476,Z4142,Z476,Z476⟩,⟨Z1332,Z5184,Z1332,Z1332⟩,⟨Z2182,Z5846,Z2182,Z2182⟩,⟨Z3038,Z7056,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3351,(R (R Z7539 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4462,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5411 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2470 80),Z6156,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨Z186,Z3585,(R (R Z7819 u44 44) u108 108),Z186⟩,⟨(R u93 Z1082 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1762,Z5545,Z1762,Z1762⟩,⟨Z2628,(R (R (R Z6507 u44 44) u92 92) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z353,Z3854,Z353,Z353⟩,⟨Z1198,(R Z5077 u20 20),Z1198,Z1198⟩,⟨Z1976,(R (R Z5704 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2934 113),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z530,Z4206,Z530,Z530⟩,⟨Z1366,Z5230,Z1366,Z1366⟩,⟨(R Z2241 u99 99),Z5868,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u64 Z3059 64),(R (R Z7152 u44 44) u108 108),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3413,(R (R Z7612 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z926,Z4512,Z926,Z926⟩,⟨(R u29 Z1557 29),Z5449,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2512 113),Z6248,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3639,Z263,Z263⟩,⟨Z1118,(R Z4784 u20 20),Z1118,Z1118⟩,⟨Z1856,Z5576,Z1856,Z1856⟩,⟨(R Z2677 u120 120),Z6560,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z380,(R (R Z3958 u56 56) u120 120),Z380,Z380⟩,⟨Z1233,Z5110,Z1233,Z1233⟩,⟨Z2045,Z5741,Z2045,Z2045⟩,⟨Z2983,Z6905,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z593 76),(R Z4266 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1405,(R (R Z5281 u56 56) u120 120),Z1405,Z1405⟩,⟨(R u109 Z2319 109),Z5992,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7249,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3489,(R (R Z7667 u44 44) u108 108),(R u35 (R u1 Z92 1) 35)⟩,⟨Z971,Z4564,Z971,Z971⟩,⟨(R u93 Z1595 93),Z5480,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z293,Z3715,Z293,Z293⟩,⟨Z1141,Z4817,Z1141,Z1141⟩,⟨(R u109 Z1917 109),Z5605,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R (R Z6646 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u80 Z397 80),Z4022,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1287 93),Z5145,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5786,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,Z6974,Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),Z4326,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1469 29),(R Z5313 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2336 45),Z6046,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,Z7318,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R Z3286 u56 56) 64),Z7489,(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z814 76) 80),(R (R Z4408 u56 56) u120 120),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u93 Z1497 93),(R Z5362 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6118,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3545,(R (R Z7748 u44 44) u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1037 u92 92),(R (R Z4678 u56 56) u120 120),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1735 u33 33),Z5527,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 (R u35 Z2587 35) 49),Z6456,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3811,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1178,(R (R Z4890 u56 56) u120 120),Z1178,Z1178⟩,⟨Z1963,(R (R Z5668 u56 56) u120 120),Z1963,Z1963⟩,⟨(R u103 Z2829 103),Z6740,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z488 76),Z4156,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1350,(R (R Z5188 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2186 u108 108),Z5850,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3044,Z7099,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3357,(R (R Z7549 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z900,Z4478,Z900,Z900⟩,⟨(R u93 Z1530 93),(R Z5416 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2491 49),Z6186,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3594,(R (R Z7825 u44 44) u108 108),(R u1 Z195 1)⟩,⟨Z1095,Z4722,Z1095,Z1095⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u39 39),Z5554,(R (R u35 (R Z1788 u33 33) 35) u39 39),(R (R u35 (R Z1788 u33 33) 35) u39 39)⟩,⟨(R Z2652 u20 20),(R Z6520 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z359,Z3873,Z359,Z359⟩,⟨Z1203,Z5088,Z1203,Z1203⟩,⟨(R u103 Z2012 103),Z5714,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2958,(R (R Z6841 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z541 76),Z4230,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1374,Z5234,Z1374,Z1374⟩,⟨(R u45 Z2302 45),Z5939,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3067,(R (R Z7156 u44 44) u108 108),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,Z7630,(R u65 Z65 65)⟩,⟨Z932,Z4526,Z932,Z932⟩,⟨(R u29 Z1567 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2516 113),Z6270,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3645,Z276,Z276⟩,⟨Z1124,(R Z4789 u20 20),Z1124,Z1124⟩,⟨(R (R Z1865 u99 99) u108 108),Z5580,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u49 Z2687 49),(R (R Z6604 u44 44) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u80 Z384 80),(R Z3988 u20 20),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1249 u120 120),Z5118,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u103 Z2058 103),Z5746,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2987,Z6912,Z2987,Z2987⟩⟩,⟨⟨Z618,(R Z4286 u20 20),Z618,Z618⟩,⟨(R Z1409 u92 92),(R (R Z5299 u56 56) u120 120),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7254,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R (R Z7671 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z982,Z4584,Z982,Z982⟩,⟨(R u64 Z1619 64),(R (R Z5495 u56 56) u120 120),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u113 Z2550 113),Z6410,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z297,Z3735,Z297,Z297⟩,⟨Z1145,Z4825,Z1145,Z1145⟩,⟨Z1930,(R (R Z5621 u56 56) u120 120),Z1930,Z1930⟩,⟨Z2778,Z6662,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4034 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R (R Z5153 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2133,Z5799,Z2133,Z2133⟩,⟨Z3011,(R (R (R Z6985 u44 44) u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨Z714,Z4342,Z714,Z714⟩,⟨(R u29 Z1474 29),(R Z5318 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2357 109),Z6055,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3255,(R (R Z7336 u44 44) u108 108),Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R (R Z7505 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u80 (R u76 Z820 76) 80),Z4422,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6130,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u76 Z178 76),Z3564,(R (R Z7752 u44 44) u108 108),(R u76 Z178 76)⟩,⟨(R Z1041 u92 92),(R (R Z4696 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1751,Z5531,Z1751,Z1751⟩,⟨(R u49 (R u35 Z2591 35) 49),Z6470,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z340,Z3820,Z340,Z340⟩,⟨Z1184,(R (R Z4900 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1967,(R (R Z5689 u56 56) u120 120),Z1967,Z1967⟩,⟨(R u103 Z2833 103),Z6759,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4174 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1356 u92 92),Z5208,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u35 Z2209 35),Z5856,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3048,Z7115,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,Z7573,(R u1 Z37 1)⟩,⟨(R Z906 u20 20),Z4494,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1534 93),Z5426,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2499 49),(R (R Z6206 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1102,Z4755,Z1102,Z1102⟩,⟨(R u35 Z1819 35),Z5566,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨Z2663,(R (R Z6543 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z366,Z3879,Z366,Z366⟩,⟨(R (R Z1223 u20 20) u56 56),Z5097,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5724,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2968,(R (R Z6864 u44 44) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4240 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1383,(R (R Z5254 u56 56) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2307 45),Z5968,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7220 u44 44) u108 108),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7639 u92 92),(R u65 Z69 65)⟩,⟨Z954,Z4536,Z954,Z954⟩,⟨(R u93 Z1581 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2521 113),Z6350,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3672,Z285,Z285⟩,⟨Z1133,Z4800,Z1133,Z1133⟩,⟨(R (R Z1869 u99 99) u108 108),Z5584,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2719 113),Z6618,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u80 Z388 80),Z3996,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1253 u120 120),Z5127,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u103 Z2065 103),Z5750,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2991,Z6927,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4302 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1417,Z5305,Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z6014,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R (R Z7272 u44 44) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3503,(R Z7691 u92 92),(R u65 Z116 65)⟩,⟨Z988,(R (R Z4606 u56 56) u120 120),Z988,Z988⟩,⟨(R u80 Z1646 80),(R (R Z5503 u56 56) u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2554 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z302,Z3758,Z302,Z302⟩,⟨Z1149,(R (R Z4845 u56 56) u120 120),Z1149,Z1149⟩,⟨Z1940,(R (R Z5643 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2782 u120 120),Z6680,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,Z5162,Z1315,Z1315⟩,⟨(R Z2158 u44 44),Z5810,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3029,(R (R Z7009 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z746 u16 16),Z4358,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1485 93),(R Z5326 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6070,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u128 128),(R Z7343 u92 92),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3333,(R (R (R Z7515 u44 44) u92 92) u108 108),(R u65 Z24 65)⟩,⟨(R u80 Z827 80),Z4450,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6146,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u76 Z182 76),Z3574,(R (R Z7800 u44 44) u108 108),(R u76 Z182 76)⟩,⟨(R u29 Z1056 29),Z4708,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1757,(R (R Z5538 u56 56) u120 120),Z1757,Z1757⟩,⟨(R u113 Z2612 113),(R Z6494 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3825,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1194,(R (R Z5069 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1972,Z5700,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z6801,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,(R Z4190 u20 20),Z512,Z512⟩,⟨Z1360,Z5219,Z1360,Z1360⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5863 u56 56) u120 120),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3052,Z7129,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3392,Z7589,(R u1 Z41 1)⟩,⟨Z921,Z4502,Z921,Z921⟩,⟨Z1553,Z5434,Z1553,Z1553⟩,⟨(R u113 Z2508 113),Z6222,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z249,Z3620,Z249,Z249⟩,⟨Z1113,Z4767,Z1113,Z1113⟩,⟨(R u35 Z1825 35),Z5572,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2670,Z6550,Z2670,Z2670⟩⟩,⟨⟨(R Z375 u16 16),Z3883,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1228,Z5103,Z1228,Z1228⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5736,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2975,Z6889,Z2975,Z2975⟩⟩,⟨⟨Z554,(R Z4256 u20 20),Z554,Z554⟩,⟨Z1400,(R (R Z5264 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u109 Z2315 109),Z5982,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),Z7235,(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3463,(R (R Z7645 u44 44) u108 108),Z88⟩,⟨Z967,Z4550,Z967,Z967⟩,⟨(R u93 Z1591 93),Z5476,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),(R (R Z6374 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z289,Z3691,Z289,Z289⟩,⟨Z1137,(R (R Z4809 u56 56) u120 120),Z1137,Z1137⟩,⟨(R u109 Z1905 109),(R (R Z5594 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2753,(R (R Z6636 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u80 Z393 80),Z4010,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1261 29),Z5139,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2083,Z5780,Z2083,Z2083⟩,⟨Z2995,Z6956,Z2995,Z2995⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R Z1436 u12 12),(R (R Z5309 u56 56) u120 120),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2332 45),Z6034,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3205 u128 128),(R (R Z7276 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3528,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u65 Z128 65)⟩,⟨Z1021,Z4654,Z1021,Z1021⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5517 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z6430,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,⟨Z1160,Z4859,Z1160,Z1160⟩,⟨Z1946,(R (R Z5647 u56 56) u120 120),Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6713,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z455,Z4132,Z455,Z455⟩,⟨Z1323,(R (R Z5174 u56 56) u120 120),Z1323,Z1323⟩,⟨Z2171,Z5814,Z2171,Z2171⟩,⟨Z3033,(R (R Z7018 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u80 Z755 80),Z4374,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1489 93),(R Z5347 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6082,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3268 64),Z7354,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3277 64),(R (R Z7379 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z808 76) 80),Z4402,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6096,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3538,(R (R Z7741 u44 44) u108 108),(R Z163 u12 12)⟩,⟨Z1031,Z4670,Z1031,Z1031⟩,⟨Z1727,Z5523,Z1727,Z1727⟩,⟨(R u49 (R u35 Z2578 35) 49),(R Z6451 u92 92),(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z329,Z3799,Z329,Z329⟩,⟨Z1171,Z4873,Z1171,Z1171⟩,⟨Z1953,(R (R Z5659 u56 56) u120 120),Z1953,Z1953⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6724 u44 44) u108 108),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z477,Z4146,Z477,Z477⟩,⟨Z1333,Z5185,Z1333,Z1333⟩,⟨(R Z2183 u108 108),(R (R Z5847 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3041,Z7083,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3352,(R (R Z7546 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4466,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2476 80),Z6170,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u76 Z187 76),Z3586,(R (R Z7820 u44 44) u108 108),(R u76 Z187 76)⟩,⟨(R u93 Z1083 93),(R (R Z4716 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1763,(R (R Z5547 u56 56) u120 120),Z1763,Z1763⟩,⟨(R Z2649 u56 56),(R (R (R Z6508 u44 44) u92 92) u108 108),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z354,Z3861,Z354,Z354⟩,⟨Z1199,(R Z5083 u20 20),Z1199,Z1199⟩,⟨(R u103 Z2006 103),Z5705,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2939 113),(R Z6834 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨Z1368,(R (R Z5231 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u45 Z2297 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3061,(R (R Z7153 u44 44) u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3417,(R (R Z7613 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z927,Z4514,Z927,Z927⟩,⟨(R u29 Z1564 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2513 113),(R Z6252 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3641,Z267,Z267⟩,⟨Z1119,(R Z4785 u20 20),Z1119,Z1119⟩,⟨Z1857,(R (R Z5577 u56 56) u120 120),Z1857,Z1857⟩,⟨(R Z2679 u120 120),Z6562,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z3978,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1238,(R (R Z5111 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2048,(R (R Z5743 u56 56) u120 120),Z2048,Z2048⟩,⟨Z2984,(R Z6906 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4270 u20 20),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1406,Z5282,Z1406,Z1406⟩,⟨(R u109 Z2320 109),Z5998,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7250 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3491,(R (R Z7668 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z972,Z4568,Z972,Z972⟩,⟨Z1604,Z5489,Z1604,Z1604⟩,⟨(R u49 Z2531 49),Z6394,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z294,Z3716,Z294,Z294⟩,⟨Z1142,Z4819,Z1142,Z1142⟩,⟨Z1924,Z5606,Z1924,Z1924⟩,⟨Z2769,(R (R Z6648 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨Z398,Z4030,Z398,Z398⟩,⟨(R u93 Z1292 93),Z5146,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5787,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3005,(R (R Z6975 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z696,Z4332,Z696,Z696⟩,⟨(R u29 Z1470 29),(R Z5314 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,Z7320,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R (R Z7494 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u80 (R u76 Z815 76) 80),Z4410,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u93 Z1499 93),(R Z5364 u20 20),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6122,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u76 Z172 76),Z3547,(R (R Z7749 u44 44) u108 108),(R u76 Z172 76)⟩,⟨Z1038,(R (R Z4680 u56 56) u120 120),Z1038,Z1038⟩,⟨(R Z1736 u33 33),(R (R Z5528 u56 56) u120 120),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2588 49),Z6462,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z3813,Z334,Z334⟩,⟨Z1180,(R (R Z4894 u56 56) u120 120),Z1180,Z1180⟩,⟨Z1964,Z5675,Z1964,Z1964⟩,⟨(R u103 Z2830 103),(R (R Z6741 u44 44) u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z489 76),Z4162,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1353,(R (R Z5189 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2187,(R (R Z5853 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3045,(R Z7107 u92 92),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3359,(R (R Z7550 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z901,Z4486,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2492 49),Z6187,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R (R Z7828 u44 44) u108 108),(R u65 Z221 65)⟩,⟨Z1096,Z4730,Z1096,Z1096⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z5555 u56 56) u120 120),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6528 u92 92),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z360,Z3874,Z360,Z360⟩,⟨Z1204,Z5091,Z1204,Z1204⟩,⟨(R u103 Z2013 103),Z5718,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2959,(R (R Z6856 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z542 76),Z4234,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1380,(R (R Z5243 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u45 Z2303 45),Z5954,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3070 64),Z7203,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7635 u92 92),(R u65 Z66 65)⟩,⟨Z933,Z4530,Z933,Z933⟩,⟨(R u29 Z1568 29),Z5462,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2517 113),Z6272,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z277,Z3647,Z277,Z277⟩,⟨Z1125,(R Z4790 u20 20),Z1125,Z1125⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5581 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6606,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z385,Z3990,Z385,Z385⟩,⟨(R Z1250 u120 120),Z5122,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u103 Z2060 103),(R (R Z5747 u56 56) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2988,Z6920,Z2988,Z2988⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4294 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1410 u92 92),Z5302,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z7255,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3498,Z7685,(R u35 (R u1 Z103 1) 35)⟩,⟨Z984,Z4588,Z984,Z984⟩,⟨(R u64 Z1624 64),(R (R Z5499 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2551 113),Z6412,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z298,Z3738,Z298,Z298⟩,⟨Z1146,Z4829,Z1146,Z1146⟩,⟨Z1934,Z5622,Z1934,Z1934⟩,⟨Z2779,Z6666,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4036 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1307,Z5158,Z1307,Z1307⟩,⟨Z2136,(R (R Z5803 u56 56) u120 120),Z2136,Z2136⟩,⟨Z3018,(R Z6987 u92 92),Z3018,Z3018⟩⟩,⟨⟨Z722,Z4350,Z722,Z722⟩,⟨(R u29 Z1477 29),(R Z5320 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z6058 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u128 128),Z7338,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,Z7507,(R u65 Z21 65)⟩,⟨(R u80 (R u76 Z821 76) 80),Z4432,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1503 29),(R Z5372 u20 20),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6138,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z179,Z3566,(R (R Z7797 u44 44) u108 108),Z179⟩,⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1753,Z5533,Z1753,Z1753⟩,⟨(R u113 Z2602 113),Z6474,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3821,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1186,Z5059,Z1186,Z1186⟩,⟨Z1969,(R (R Z5694 u56 56) u120 120),Z1969,Z1969⟩,⟨(R Z2835 u120 120),Z6766,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4176 u56 56) u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1357 u92 92),Z5211,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2212 u44 44),(R (R Z5857 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3049,Z7116,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,Z7575,(R u1 Z38 1)⟩,⟨(R Z907 u20 20),Z4496,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),(R (R Z6208 u44 44) u108 108),(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,Z4758,Z1107,Z1107⟩,⟨(R u35 Z1821 35),Z5567,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨Z2664,(R (R Z6544 u44 44) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z369,Z3880,Z369,Z369⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5098 u56 56) u120 120),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5733,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2969,(R (R Z6865 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u76 Z546 76),Z4246,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1384,Z5255,Z1384,Z1384⟩,⟨(R u45 Z2312 45),Z5974,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z7227 u92 92),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7640 u92 92),(R u65 Z70 65)⟩,⟨(R Z959 u20 20),(R (R Z4537 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u93 Z1582 93),Z5472,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2522,Z6354,Z2522,Z2522⟩⟩,⟨⟨Z286,Z3675,Z286,Z286⟩,⟨Z1134,Z4803,Z1134,Z1134⟩,⟨(R Z1870 u108 108),Z5585,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3998,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨Z2067,(R (R Z5757 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2992,Z6947,Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4304 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1420,Z5306,Z1420,Z1420⟩,⟨Z2329,Z6016,Z2329,Z2329⟩,⟨Z3201,(R (R Z7273 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3505,(R (R (R Z7705 u44 44) u92 92) u108 108),(R u65 Z117 65)⟩,⟨Z1016,(R (R Z4608 u56 56) u120 120),Z1016,Z1016⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5504 u56 56) u120 120),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2555 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z303,Z3759,Z303,Z303⟩,⟨Z1154,Z4846,Z1154,Z1154⟩,⟨Z1941,Z5644,Z1941,Z1941⟩,⟨(R Z2783 u120 120),Z6694,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1316,Z5163,Z1316,Z1316⟩,⟨(R Z2159 u44 44),(R (R Z5811 u56 56) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3030,Z7013,Z3030,Z3030⟩⟩,⟨⟨(R Z747 u16 16),Z4362,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5329 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z6074 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,(R Z7345 u92 92),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R Z7517 u92 92),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4453 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2424 109),Z6150,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z183,Z3575,(R (R Z7801 u44 44) u108 108),Z183⟩,⟨(R u93 Z1070 93),(R (R Z4709 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z5539,Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R Z6496 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3830,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1195,Z5070,Z1195,Z1195⟩,⟨Z1973,Z5701,Z1973,Z1973⟩,⟨(R u113 Z2927 113),(R Z6818 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z524,Z4194,Z524,Z524⟩,⟨Z1362,Z5221,Z1362,Z1362⟩,⟨(R Z2238 u108 108),(R (R Z5864 u56 56) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3054,(R (R Z7130 u44 44) u108 108),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3393,(R (R Z7590 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z922,Z4504,Z922,Z922⟩,⟨(R u29 Z1554 29),Z5438,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6228,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z255,Z3633,Z255,Z255⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨(R u35 Z1828 35),(R (R Z5573 u56 56) u120 120),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨Z2674,Z6552,Z2674,Z2674⟩⟩,⟨⟨(R Z377 u16 16),Z3885,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1229,Z5104,Z1229,Z1229⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨Z2976,Z6893,Z2976,Z2976⟩⟩,⟨⟨Z557,(R Z4258 u20 20),Z557,Z557⟩,⟨Z1401,Z5265,Z1401,Z1401⟩,⟨(R u109 Z2316 109),Z5984,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7238 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3464,Z7649,(R u1 Z89 1)⟩,⟨Z968,Z4553,Z968,Z968⟩,⟨(R u93 Z1592 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3707,Z290,Z290⟩,⟨Z1138,Z4810,Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z5601,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R (R Z6640 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R u80 Z394 80),Z4012,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1266 29),Z5141,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2084 45),(R (R Z5783 u56 56) u120 120),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2996,Z6959,Z2996,Z2996⟩⟩,⟨⟨(R Z692 u16 16),Z4316,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5310,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2333 45),Z6035,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3206 u128 128),Z7308,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3530,(R (R (R Z7713 u44 44) u92 92) u108 108),(R Z139 u99 99)⟩,⟨Z1022,Z4656,Z1022,Z1022⟩,⟨Z1712,Z5518,Z1712,Z1712⟩,⟨Z2574,Z6432,Z2574,Z2574⟩⟩,⟨⟨Z314,Z3767,Z314,Z314⟩,⟨Z1165,Z4862,Z1165,Z1165⟩,⟨Z1947,(R (R Z5648 u56 56) u120 120),Z1947,Z1947⟩,⟨Z2787,Z6719,Z2787,Z2787⟩⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,⟨Z1327,Z5176,Z1327,Z1327⟩,⟨Z2172,(R (R Z5839 u56 56) u120 120),Z2172,Z2172⟩,⟨Z3034,(R (R Z7019 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z757 80),Z4378,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1490 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2381,Z6084,Z2381,Z2381⟩,⟨(R u64 Z3270 64),(R (R Z7355 u44 44) u108 108),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3280 64),(R (R Z7380 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z809 76) 80),Z4404,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1495 93),(R Z5360 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),Z6102,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z164 u20 20),Z3540,Z7743,(R Z164 u20 20)⟩,⟨Z1034,Z4676,Z1034,Z1034⟩,⟨Z1730,Z5525,Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R Z6452 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3800,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,Z4875,Z1172,Z1172⟩,⟨Z1956,Z5660,Z1956,Z1956⟩,⟨(R u103 Z2827 103),Z6726,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z478,Z4152,Z478,Z478⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨(R Z2184 u108 108),(R (R Z5848 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3042,(R (R Z7088 u44 44) u108 108),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,(R (R Z7547 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6178,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z190,Z3589,(R (R Z7821 u44 44) u108 108),Z190⟩,⟨(R u93 Z1088 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u35 Z1773 35),Z5552,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6512 u92 92),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z356,Z3866,Z356,Z356⟩,⟨Z1200,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z5706,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2942,(R Z6836 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z536 u12 12),Z4218,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1369,Z5232,Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3063 64),(R (R Z7154 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R (R Z7615 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z928,Z4516,Z928,Z928⟩,⟨(R u29 Z1565 29),Z5455,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),Z6256,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z268,Z3642,Z268,Z268⟩,⟨Z1121,(R Z4787 u20 20),Z1121,Z1121⟩,⟨Z1860,Z5578,Z1860,Z1860⟩,⟨(R Z2680 u120 120),Z6564,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z382,Z3982,Z382,Z382⟩,⟨Z1239,Z5112,Z1239,Z1239⟩,⟨(R (R Z2053 u39 39) u56 56),Z5744,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2985,Z6907,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4276 u20 20),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1407 u92 92),(R (R Z5294 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2321 109),(R (R Z6002 u44 44) u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7251,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R (R Z7669 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z979,Z4570,Z979,Z979⟩,⟨Z1606,(R (R Z5490 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6402,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z295,Z3719,Z295,Z295⟩,⟨Z1143,(R (R Z4822 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1925,Z5608,Z1925,Z1925⟩,⟨Z2770,Z6654,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z399 80),Z4032,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1293 93),Z5147,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5797,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3006,Z6977,Z3006,Z3006⟩⟩,⟨⟨(R u80 Z708 80),Z4334,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1472 29),(R Z5316 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2339 45),Z6053,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3216 64),(R (R Z7325 u44 44) u108 108),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3319,Z7496,(R (R u1 Z18 1) u33 33)⟩,⟨(R u80 (R u76 Z816 76) 80),Z4414,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1500,(R Z5366 u20 20),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6126 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3550,(R (R Z7750 u44 44) u108 108),(R u76 Z175 76)⟩,⟨(R Z1039 u92 92),(R (R Z4693 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1737 u33 33),Z5529,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z6466 u44 44) u108 108),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3816,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1181,(R (R Z4898 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1965,(R (R Z5676 u56 56) u120 120),Z1965,Z1965⟩,⟨Z2831,(R Z6753 u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z497 76),Z4170,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1354 u92 92),(R (R (R Z5204 u20 20) u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2188 u108 108),Z5854,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3046,Z7110,Z3046,Z3046⟩⟩⟩,⟨⟨⟨Z35,Z3372,(R Z7567 u92 92),Z35⟩,⟨(R Z904 u20 20),Z4490,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1532 93),Z5424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z6194,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R (R Z7830 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1098,(R Z4752 u20 20),Z1098,Z1098⟩,⟨(R (R u35 (R Z1791 u33 33) 35) u39 39),Z5556,(R (R u35 (R Z1791 u33 33) 35) u39 39),(R (R u35 (R Z1791 u33 33) 35) u39 39)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6538,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z363,Z3875,Z363,Z363⟩,⟨Z1209,Z5093,Z1209,Z1209⟩,⟨(R u103 Z2019 103),(R (R Z5721 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2962,Z6858,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z543 76),Z4236,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1381,Z5244,Z1381,Z1381⟩,⟨(R u45 Z2304 45),Z5958,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R (R Z7208 u44 44) u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R (R (R Z7636 u44 44) u92 92) u108 108),(R u65 Z67 65)⟩,⟨Z934,Z4533,Z934,Z934⟩,⟨(R u29 Z1569 29),Z5463,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1131,(R (R (R Z4795 u20 20) u56 56) u120 120),Z1131,Z1131⟩,⟨(R Z1867 u99 99),(R (R Z5582 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2713 113),Z6610,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,⟨(R Z1251 u120 120),(R (R Z5123 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2061 103),(R (R Z5748 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2989,(R Z6921 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4298 u20 20) u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1411 u92 92),(R (R Z5303 u56 56) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2325 109),Z6010,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),(R (R Z7265 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3500,(R Z7689 u92 92),(R u35 (R u1 Z104 1) 35)⟩,⟨Z985,Z4594,Z985,Z985⟩,⟨(R Z1627 u16 16),Z5501,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2552 113),Z6418,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z299,Z3741,Z299,Z299⟩,⟨Z1147,(R (R Z4834 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1936,(R (R Z5634 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2780,Z6668,Z2780,Z2780⟩⟩,⟨⟨Z429,Z4038,Z429,Z429⟩,⟨Z1309,Z5159,Z1309,Z1309⟩,⟨Z2156,(R (R Z5807 u56 56) u120 120),Z2156,Z2156⟩,⟨Z3026,Z6993,Z3026,Z3026⟩⟩,⟨⟨Z724,(R (R Z4354 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1483 29),(R Z5322 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6062,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3259 u128 128),Z7340,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7508,(R u65 Z22 65)⟩,⟨(R u80 (R u76 Z822 76) 80),Z4434,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1504 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z180,Z3570,(R (R Z7798 u44 44) u108 108),Z180⟩,⟨(R u29 Z1044 29),Z4704,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨(R u113 Z2603 113),Z6478,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3823,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1187,Z5062,Z1187,Z1187⟩,⟨Z1970,(R (R Z5698 u56 56) u120 120),Z1970,Z1970⟩,⟨(R u49 Z2895 49),(R (R Z6772 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4178,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1358,Z5217,Z1358,Z1358⟩,⟨Z2231,(R (R Z5858 u56 56) u120 120),Z2231,Z2231⟩,⟨Z3050,(R Z7120 u92 92),Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3382,Z7576,(R u1 Z39 1)⟩,⟨Z908,(R (R Z4498 u56 56) u120 120),Z908,Z908⟩,⟨(R u93 Z1536 93),Z5429,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z6210,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3617,Z244,Z244⟩,⟨Z1108,(R (R Z4764 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u35 Z1822 35),(R (R Z5568 u56 56) u120 120),(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨Z2668,Z6546,Z2668,Z2668⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨(R (R Z1226 u20 20) u56 56),Z5099,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u103 Z2027 103),(R (R Z5734 u56 56) u120 120),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2972,(R (R Z6866 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u76 Z547 76),Z4250,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1385,Z5259,Z1385,Z1385⟩,⟨(R u109 Z2313 109),Z5978,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7231 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7641 u92 92),(R u65 Z71 65)⟩,⟨(R Z960 u20 20),(R (R Z4538 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u93 Z1583 93),Z5474,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2523 49),(R Z6358 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z287,Z3689,Z287,Z287⟩,⟨Z1135,Z4804,Z1135,Z1135⟩,⟨Z1871,Z5586,Z1871,Z1871⟩,⟨Z2731,(R (R Z6632 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z391,Z4002,Z391,Z391⟩,⟨(R u29 Z1255 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2069,(R (R Z5775 u56 56) u120 120),Z2069,Z2069⟩,⟨Z2993,(R Z6948 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4306 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1426,(R (R Z5307 u56 56) u120 120),Z1426,Z1426⟩,⟨(R u45 Z2330 45),Z6024,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,(R (R Z7274 u44 44) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3506,(R Z7707 u92 92),(R u65 Z125 65)⟩,⟨Z1018,Z4616,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5505 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6426,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z305,Z3761,Z305,Z305⟩,⟨Z1155,Z4849,Z1155,Z1155⟩,⟨Z1943,Z5645,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z6696,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4126 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,Z5164,Z1321,Z1321⟩,⟨Z2161,(R (R Z5812 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3031,(R (R Z7016 u44 44) u108 108),Z3031,Z3031⟩⟩,⟨⟨(R Z748 u16 16),Z4366,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R (R Z6076 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3265 64),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R (R Z7524 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4454 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5405 u20 20),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6152,Z2435,Z2435⟩⟩,⟨⟨(R u76 Z184 76),Z3581,Z7809,(R u76 Z184 76)⟩,⟨(R u93 Z1076 93),(R (R Z4710 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1760,Z5540,Z1760,Z1760⟩,⟨(R u113 Z2616 113),(R Z6504 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3833,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1196,(R Z5073 u20 20),Z1196,Z1196⟩,⟨Z1974,(R (R Z5702 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u113 Z2928 113),Z6821,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z525,Z4198,Z525,Z525⟩,⟨Z1363,Z5224,Z1363,Z1363⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5865 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3056,(R (R Z7145 u44 44) u108 108),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3395,Z7591,(R u1 Z43 1)⟩,⟨Z923,Z4506,Z923,Z923⟩,⟨(R u29 Z1555 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2510 113),Z6238,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3635,Z261,Z261⟩,⟨Z1116,(R (R Z4780 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1830,Z5574,Z1830,Z1830⟩,⟨(R Z2675 u120 120),Z6554,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z378 u16 16),Z3887,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1230,Z5108,Z1230,Z1230⟩,⟨Z2041,Z5738,Z2041,Z2041⟩,⟨Z2978,(R (R Z6894 u44 44) u108 108),Z2978,Z2978⟩⟩,⟨⟨Z564,(R Z4260 u20 20),Z564,Z564⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨(R u109 Z2317 109),(R Z5986 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7240 u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3465,(R (R Z7660 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z969,Z4554,Z969,Z969⟩,⟨(R u93 Z1593 93),Z5478,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z291,Z3708,Z291,Z291⟩,⟨Z1139,Z4812,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5603,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2756 u56 56),(R (R Z6641 u44 44) u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z395,Z4014,Z395,Z395⟩,⟨(R u93 Z1281 93),Z5143,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2997,Z6966,Z2997,Z2997⟩⟩,⟨⟨(R Z693 u16 16),Z4318,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5311,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2334 45),Z6036,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3207 u128 128),(R (R Z7313 u44 44) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3531,(R (R (R Z7714 u44 44) u92 92) u108 108),Z141⟩,⟨Z1025,(R (R Z4658 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1723,Z5519,Z1723,Z1723⟩,⟨Z2575,Z6434,Z2575,Z2575⟩⟩,⟨⟨Z317,Z3773,Z317,Z317⟩,⟨Z1167,Z4863,Z1167,Z1167⟩,⟨Z1948,(R (R Z5649 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2802,(R Z6720 u92 92),Z2802,Z2802⟩⟩,⟨⟨Z465,Z4136,Z465,Z465⟩,⟨Z1328,(R (R Z5179 u56 56) u120 120),Z1328,Z1328⟩,⟨Z2179,(R (R Z5843 u56 56) u120 120),Z2179,Z2179⟩,⟨Z3035,(R (R Z7020 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z758 80),Z4386,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1491 93),(R Z5351 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,Z6086,Z2382,Z2382⟩,⟨(R u64 Z3271 64),Z7356,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3283 64),(R (R Z7381 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u80 (R u76 Z810 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1496 93),(R Z5361 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3542,Z7745,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1036 u92 92),(R (R Z4677 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1734 u33 33),Z5526,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2586 49),Z6454,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,⟨Z1173,(R (R Z4885 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1962,Z5662,Z1962,Z1962⟩,⟨Z2828,Z6736,Z2828,Z2828⟩⟩,⟨⟨(R Z483 u12 12),Z4154,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1343,(R (R Z5187 u56 56) u120 120),Z1343,Z1343⟩,⟨(R Z2185 u108 108),(R (R Z5849 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3043,Z7095,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3355,(R (R Z7548 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z883,Z4476,Z883,Z883⟩,⟨(R u93 Z1529 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2490 49),Z6182,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z194,Z3591,(R (R Z7824 u44 44) u108 108),Z194⟩,⟨Z1091,(R (R Z4720 u56 56) u120 120),Z1091,Z1091⟩,⟨(R u35 Z1774 35),Z5553,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6518 u92 92),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1201,(R Z5087 u20 20),Z1201,Z1201⟩,⟨(R u103 Z2011 103),(R (R Z5713 u56 56) u120 120),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2946,Z6840,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z539 76),Z4226,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1370,Z5233,Z1370,Z1370⟩,⟨(R u45 Z2300 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3065 64),(R (R Z7155 u44 44) u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R (R Z7616 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z931,Z4518,Z931,Z931⟩,⟨(R u29 Z1566 29),Z5459,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3644,Z270,Z270⟩,⟨Z1122,(R Z4788 u20 20),Z1122,Z1122⟩,⟨Z1863,Z5579,Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R (R Z6602 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,(R Z3986 u20 20),Z383,Z383⟩,⟨Z1241,Z5113,Z1241,Z1241⟩,⟨(R u103 Z2057 103),Z5745,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2986,(R (R Z6910 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4278 u20 20),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R Z1408 u92 92),Z5297,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2322 109),(R (R Z6004 u44 44) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7253,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3495,(R (R Z7670 u44 44) u108 108),(R u35 (R u1 Z101 1) 35)⟩,⟨Z980,(R (R Z4576 u56 56) u120 120),Z980,Z980⟩,⟨(R u64 Z1613 64),Z5494,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u113 Z2549 113),(R Z6408 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z296,Z3733,Z296,Z296⟩,⟨Z1144,Z4824,Z1144,Z1144⟩,⟨Z1927,(R (R Z5613 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2777,Z6658,Z2777,Z2777⟩⟩,⟨⟨Z402,(R (R Z4033 u56 56) u120 120),Z402,Z402⟩,⟨(R u93 Z1299 93),Z5148,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3009,Z6979,Z3009,Z3009⟩⟩,⟨⟨(R u80 Z712 80),Z4336,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1473 29),(R Z5317 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2356 109),Z6054,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R Z7332 u92 92),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R Z7501 u92 92),(R u65 Z19 65)⟩,⟨(R u80 Z818 80),Z4418,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1501 29),(R Z5368 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),(R Z6128 u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3551,(R (R Z7751 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R Z1040 u92 92),(R (R Z4694 u56 56) u120 120),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1749,Z5530,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3818,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1182,(R (R Z4899 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1966,Z5677,Z1966,Z1966⟩,⟨(R u103 Z2832 103),(R (R Z6757 u44 44) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u76 Z498 76),Z4172,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R Z1355 u92 92),(R Z5207 u20 20),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2189,Z5855,Z2189,Z2189⟩,⟨Z3047,(R (R Z7111 u44 44) u108 108),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3373,(R (R Z7571 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z4492,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2498 49),Z6196,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,Z7849,(R u65 Z227 65)⟩,⟨Z1101,Z4754,Z1101,Z1101⟩,⟨Z1818,Z5558,Z1818,Z1818⟩,⟨Z2662,(R (R Z6542 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨Z365,Z3878,Z365,Z365⟩,⟨Z1215,Z5096,Z1215,Z1215⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5722,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2965,(R (R Z6863 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4238 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1382,Z5253,Z1382,Z1382⟩,⟨(R u45 Z2306 45),Z5962,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7217,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R Z7638 u92 92),(R u65 Z68 65)⟩,⟨Z936,Z4534,Z936,Z936⟩,⟨(R u93 Z1580 93),Z5464,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),Z6288,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3651,Z283,Z283⟩,⟨Z1132,Z4799,Z1132,Z1132⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5583 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u113 Z2714 113),Z6614,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z387 80),Z3994,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1252 u120 120),Z5124,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u103 Z2063 103),(R (R Z5749 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2990,(R (R Z6925 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4300 u20 20) u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1414,Z5304,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z6012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3173 64),Z7269,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3501,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u65 Z115 65)⟩,⟨Z986,Z4602,Z986,Z986⟩,⟨(R u80 Z1640 80),Z5502,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z6420,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨Z1148,Z4839,Z1148,Z1148⟩,⟨Z1937,(R (R Z5639 u56 56) u120 120),Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z6674,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1310,(R (R Z5161 u56 56) u120 120),Z1310,Z1310⟩,⟨(R Z2157 u44 44),Z5809,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3028,(R (R Z6994 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4356 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1484 93),(R (R (R Z5323 u20 20) u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6064,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),Z7341,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7509,(R u65 Z23 65)⟩,⟨(R u80 Z823 80),Z4444,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1505 29),(R (R (R Z5386 u20 20) u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6144 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3572,(R (R Z7799 u44 44) u108 108),(R u76 Z181 76)⟩,⟨(R u29 Z1050 29),Z4706,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1756,Z5537,Z1756,Z1756⟩,⟨(R u113 Z2605 113),Z6488,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3824,Z343,Z343⟩,⟨Z1193,Z5068,Z1193,Z1193⟩,⟨Z1971,Z5699,Z1971,Z1971⟩,⟨Z2916,(R (R Z6799 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨Z510,Z4186,Z510,Z510⟩,⟨(R Z1359 u92 92),(R (R Z5218 u56 56) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5859 u56 56) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3051,(R (R (R Z7121 u44 44) u92 92) u108 108),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3385,(R (R (R Z7581 u44 44) u92 92) u108 108),(R u1 Z40 1)⟩,⟨Z920,(R (R Z4500 u56 56) u120 120),Z920,Z920⟩,⟨Z1552,Z5430,Z1552,Z1552⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3618,Z247,Z247⟩,⟨Z1111,Z4765,Z1111,Z1111⟩,⟨(R u35 Z1824 35),Z5569,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨Z2669,Z6548,Z2669,Z2669⟩⟩,⟨⟨(R Z374 u16 16),Z3882,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5101,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5735,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2973,(R (R Z6867 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z548 76),(R Z4254 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1386,Z5263,Z1386,Z1386⟩,⟨(R u109 Z2314 109),Z5980,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),Z7233,(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z87,Z3462,Z7644,Z87⟩,⟨Z962,(R (R Z4540 u56 56) u120 120),Z962,Z962⟩,⟨(R u93 Z1590 93),Z5475,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2524 49),Z6362,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z288,Z3690,Z288,Z288⟩,⟨Z1136,Z4806,Z1136,Z1136⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5593,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R (R Z6634 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z392,Z4006,Z392,Z392⟩,⟨(R u29 Z1260 29),Z5135,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2082 u120 120),(R (R Z5779 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2994,Z6954,Z2994,Z2994⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4310 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5308 u56 56) u120 120),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2331 45),Z6030,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3204,(R (R Z7275 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3527,(R Z7709 u92 92),(R u65 Z126 65)⟩,⟨Z1019,Z4618,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5514,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z306,Z3763,Z306,Z306⟩,⟨Z1158,(R (R Z4855 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1945,Z5646,Z1945,Z1945⟩,⟨Z2785,Z6704,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,Z5173,Z1322,Z1322⟩,⟨Z2170,(R (R Z5813 u56 56) u120 120),Z2170,Z2170⟩,⟨Z3032,(R (R Z7017 u44 44) u108 108),Z3032,Z3032⟩⟩,⟨⟨Z750,Z4370,Z750,Z750⟩,⟨(R u93 Z1488 93),(R Z5341 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),Z6078,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3267 64),(R Z7347 u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7525,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4456 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6154,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨(R u76 Z185 76),Z3582,(R (R Z7818 u44 44) u108 108),(R u76 Z185 76)⟩,⟨(R u93 Z1077 93),(R (R Z4712 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1761,Z5541,Z1761,Z1761⟩,⟨(R Z2626 u99 99),(R (R (R Z6506 u44 44) u92 92) u108 108),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z347,Z3847,Z347,Z347⟩,⟨Z1197,(R Z5076 u20 20),Z1197,Z1197⟩,⟨Z1975,(R (R Z5703 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R (R Z6822 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z529,Z4202,Z529,Z529⟩,⟨Z1364,Z5229,Z1364,Z1364⟩,⟨(R (R Z2240 u99 99) u108 108),Z5867,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u64 Z3057 64),Z7150,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3401,(R (R Z7605 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z924,Z4510,Z924,Z924⟩,⟨(R u29 Z1556 29),Z5443,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2511 113),Z6244,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3637,Z262,Z262⟩,⟨Z1117,Z4783,Z1117,Z1117⟩,⟨Z1834,Z5575,Z1834,Z1834⟩,⟨(R Z2676 u120 120),Z6558,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z379 u16 16),Z3894,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1232,Z5109,Z1232,Z1232⟩,⟨Z2043,(R (R Z5739 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2979,Z6903,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4262 u20 20),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1404,(R (R Z5273 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5990,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,Z7664,(R u1 Z91 1)⟩,⟨Z970,Z4556,Z970,Z970⟩,⟨(R u93 Z1594 93),Z5479,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z292,Z3710,Z292,Z292⟩,⟨Z1140,Z4814,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5604 u56 56) u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2757 u56 56),(R (R Z6644 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z396 80),Z4016,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u93 Z1286 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2998,(R Z6971 u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z694 u16 16),Z4322,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5312,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2335 45),Z6038,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3208 u128 128),Z7315,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z154,Z3533,(R (R (R Z7715 u44 44) u92 92) u108 108),Z154⟩,⟨Z1027,(R (R Z4660 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3793,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1169,(R (R Z4864 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1950,Z5650,Z1950,Z1950⟩,⟨Z2805,Z6721,Z2805,Z2805⟩⟩,⟨⟨Z466,Z4138,Z466,Z466⟩,⟨Z1330,(R (R Z5183 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨Z3037,Z7041,Z3037,Z3037⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨(R u93 Z1492 93),(R Z5354 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),Z6092,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3274 64),(R (R Z7370 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38731 ok38731)
