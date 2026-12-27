import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s19001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783709905562746904) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 1044920335097200652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564384921) (lf 3457325)) (node (node (lf 9740205143286557491204) (lf 864776896805077020) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104730989123407855654) (lf 1044926383417786406) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1876069) (lf 3408241)) (node (node (lf 10537312389) (lf 139646433067038) (lf 10537312389) (lf 10537312389)) (node (lf 12953559213) (lf 1062977065811017832) (lf 12953559213) (lf 12953559213)) (lf 1135037413930598572) (lf 107212853477404)) (node (node (lf 4362330141) (lf 963865984212058158) (lf 4362330141) (lf 4362330141)) (node (lf 48933166948361) (lf 8560181053094384680996) (lf 48933166948361) (lf 48933166948361)) (lf 14020088513050138345532) (lf 6443040835))) (node (node (node (lf 7158066364012550996100) (lf 963853888912982040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715651726) (lf 972862741193359374) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1728715) (lf 3440955)) (node (node (lf 10537246859) (lf 14362001438) (lf 10537246859) (lf 10537246859)) (node (lf 1515577) (lf 1071953478740197424) (lf 1515577) (lf 1515577)) (lf 15906676901) (lf 3473789)) (node (node (lf 819738705199775878) (lf 138550008840236) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228243487) (lf 1130538762373087342) (lf 4228243487) (lf 4228243487)) (lf 1657386792662171696) (lf 10939662366)) (node (node (lf 1466531) (lf 963875879816708160) (lf 1466531) (lf 1466531)) (node (lf 1958031) (lf 8560262124484747264048) (lf 1958031) (lf 1958031)) (lf 9408965512754617893054) (lf 702645106767003672))) (node (node (node (lf 11074117765) (lf 1134992876326076444) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 1130531059751780372) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3375437)) (node (node (lf 11745222791) (lf 819750793317302302) (lf 11745222791) (lf 11745222791)) (node (lf 105565532881048) (lf 891820488761327684) (lf 105565532881048) (lf 105565532881048)) (lf 16577798375) (lf 774702703288090648)) (node (node (lf 5972893705) (lf 138551351017536) (lf 5972893705) (lf 5972893705)) (node (lf 9445602264933595545776) (lf 8560181039900245147660) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 8523800631) (lf 786499)) (node (node (lf 88859811120685952352403462) (lf 738675560167014408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1098999269854691476) (lf 8707836088069808390212) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3178761) (lf 83567715794968))) (node (node (node (lf 4765048839) (lf 7084324429206577840156) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 792723704772952100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 106994141370981130044981282) (lf 3440993)) (node (node (lf 29138736029715) (lf 100060658843678) (lf 29138736029715) (lf 29138736029715)) (node (lf 1466523) (lf 1130522267014070342) (lf 1466523) (lf 1466523)) (lf 1908966) (lf 1135014318682636312)) (node (node (lf 1286299) (lf 864785692898099244) (lf 1286299) (lf 1286299)) (node (lf 11953940559313576148996) (lf 8707908119275567382548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7852597305) (lf 94568939651116)) (node (node (lf 15772016811) (lf 1130537656016338952) (lf 15772016811) (lf 15772016811)) (lf 135804116066455) (lf 3277079) (lf 138548666662936)))) (node (node (node (node (lf 286731) (lf 810731500911099928) (lf 286731) (lf 286731)) (node (lf 61026184060967) (lf 1098963530625744908) (lf 61026184060967) (lf 61026184060967)) (lf 778315) (lf 3178801)) (node (node (lf 10268778629) (lf 1134992876326453276) (lf 10268778629) (lf 10268778629)) (node (lf 101717107859607) (lf 1107976778201088038) (lf 101717107859607) (lf 101717107859607)) (lf 7047258149) (lf 3252619)) (node (node (lf 47830836387863) (lf 7516979230) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685058205) (lf 1099005862830047336) (lf 12685058205) (lf 12685058205)) (lf 13503521126143666995246) (lf 1335326)) (node (node (lf 6510092319) (lf 864790090944610356) (lf 6510092319) (lf 6510092319)) (node (lf 1925323) (lf 7969885243834116915238) (lf 1925323) (lf 1925323)) (lf 9445872513900345000124) (lf 138546787221571))) (node (node (node (lf 2483101701) (lf 1134990677303492632) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 1062934733740933134) (lf 35737416622125) (lf 35737416622125)) (lf 1663131) (lf 3408193)) (node (node (lf 11611119757) (lf 17046683678) (lf 11611119757) (lf 11611119757)) (node (lf 3825655833) (lf 140749300785200) (lf 3825655833) (lf 3825655833)) (lf 1892455) (lf 3383707)) (node (node (lf 963870385950048390) (lf 117659421818926) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575599) (lf 7305793433487435923464) (lf 12953575599) (lf 12953575599)) (lf 16577880275) (lf 139646432993310)) (node (node (lf 88255274414894044026257412) (lf 7516979276) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728595) (lf 1153056756349190192) (lf 1728595) (lf 1728595)) (lf 141304291885248) (lf 6641530511643681980440))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 12282388627) (lf 738675561106538518) (lf 12282388627) (lf 12282388627)) (lf 8523604055) (lf 3408215)) (node (node (lf 1450127) (lf 95663954444318) (lf 1450127) (lf 1450127)) (node (lf 417835) (lf 972885279906660420) (lf 417835) (lf 417835)) (lf 16040911047) (lf 819744752580083736)) (node (node (lf 101715094462601) (lf 917600) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620096901296) (lf 7969876223440722624526) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 140204310421687) (lf 17046986878)) (node (node (lf 819750800901554310) (lf 882790748243132424) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1761367) (lf 8781695123058330501190) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 83570400149528))) (node (node (node (lf 13355786375) (lf 7084333436405832597532) (lf 13355786375) (lf 13355786375)) (node (lf 6936804533563976614036) (lf 1130512369127571492) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1876163) (lf 3195235)) (node (node (lf 10182728842672787832836) (lf 1144014369366392862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2056347) (lf 1071965573368102982) (lf 2056347) (lf 2056347)) (lf 16040943787) (lf 10940022812)) (node (node (lf 1946329101) (lf 94565516967980) (lf 1946329101) (lf 1946329101)) (node (lf 98531217821732469624815622) (lf 7305793441184017317910) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1693418338862694456) (lf 95662612439086)) (node (node (lf 26941055082509) (lf 698136016963354636) (lf 26941055082509) (lf 26941055082509)) (lf 9076770979996205891734) (lf 3195173) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204357) (lf 819738702581776408) (lf 1204357) (lf 1204357)) (node (lf 61026049777679) (lf 738675560569667598) (lf 61026049777679) (lf 61026049777679)) (lf 1810643) (lf 3391797)) (node (node (lf 13624254603) (lf 1144000075715706908) (lf 13624254603) (lf 13624254603)) (node (lf 135801968418983) (lf 1130511270421233712) (lf 135801968418983) (lf 135801968418983)) (lf 7852564517) (lf 3506553)) (node (node (lf 84023517438318590189256710) (lf 1144052852273938462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091037) (lf 140754334580840) (lf 16980091037) (lf 16980091037)) (lf 17114718383) (lf 107213926793246)) (node (node (lf 6510092313) (lf 864791191529979958) (lf 6510092313) (lf 6510092313)) (node (lf 12249052438445024641036) (lf 7305739412282139934768) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 14093884496544902529118) (lf 1135024762163740739))) (node (node (node (lf 4630618117) (lf 774704900767727644) (lf 4630618117) (lf 4630618117)) (node (lf 1369129474381430828) (lf 140754333843470) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 8389402717) (lf 3195205)) (node (node (lf 9961448981879698046982) (lf 864785690750451742) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11511056563710617616408) (lf 891813891691561016) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 7047274535) (lf 3506559)) (node (node (lf 1677910025) (lf 12080185396) (lf 1677910025) (lf 1677910025)) (node (lf 17114325167) (lf 8560181037701221892104) (lf 17114325167) (lf 17114325167)) (lf 8389566517) (lf 13087653934)) (node (node (lf 1026919682631049378) (lf 129752774959212) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14564352149) (lf 8560181064089500958776) (lf 14564352149) (lf 14564352149)) (lf 3195139) (lf 702645111196188696))) (node (node (node (lf 1543577607) (lf 10469605404) (lf 1543577607) (lf 1543577607)) (node (lf 31339638579237) (lf 891797948437413910) (lf 31339638579237) (lf 31339638579237)) (lf 17114587351) (lf 3359067)) (node (node (lf 96766553849992) (lf 864790088797028382) (lf 96766553849992) (lf 96766553849992)) (node (lf 1548459) (lf 1062957274601717828) (lf 1548459) (lf 1548459)) (lf 15503777959) (lf 83567716098072)) (node (node (lf 119307280490633) (lf 783720900679024684) (lf 119307280490633) (lf 119307280490633)) (node (lf 614467) (lf 8560262105793049591822) (lf 614467) (lf 614467)) (lf 9372058511608756486326) (lf 878297596391964716)) (node (node (lf 8486322024707295297670) (lf 1130522262853320712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 65426780905495) (lf 3293453) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 783712104586002460) (lf 11208417415) (lf 11208417415)) (node (lf 9002857884217955877012) (lf 1071946881670430756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1892547) (lf 3211625)) (node (node (lf 10268876947) (lf 105559559241758) (lf 10268876947) (lf 10268876947)) (node (lf 8389140541) (lf 1044953871208480856) (lf 8389140541) (lf 8389140541)) (lf 62129722466349) (lf 819744752848519196)) (node (node (lf 846763051944411276) (lf 810743596881182766) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575395639430) (lf 8560181045397803286550) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1040507) (lf 98962489499700)) (node (node (lf 90673421238059478307651620) (lf 747682759690207244) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332287348809) (lf 3162407) (lf 774702705234247704)))) (node (node (node (node (lf 1335431) (lf 864774698855563288) (lf 1335431) (lf 1335431)) (node (lf 105015240155303) (lf 882790748645785614) (lf 105015240155303) (lf 105015240155303)) (lf 1827027) (lf 3522871)) (node (node (lf 42334217805837) (lf 12214255646) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925142) (lf 1130522265537675312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15638241477) (lf 3375485)) (node (node (lf 100615582834823) (lf 11543314476) (lf 100615582834823) (lf 100615582834823)) (node (lf 8523358271) (lf 140754334613612) (lf 8523358271) (lf 8523358271)) (lf 62129856913457) (lf 13086851102)) (node (node (lf 417827) (lf 1144014369366736950) (lf 417827) (lf 417827)) (node (lf 1958091) (lf 7969876242132420296752) (lf 1958091) (lf 1958091)) (lf 115457101795695841518534718) (lf 13087146080))) (node (node (node (lf 10000343173) (lf 85767007485980) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 1130511268542185492) (lf 11879702701) (lf 11879702701)) (lf 8389369885) (lf 3162439)) (node (node (lf 11745222791) (lf 94565516541982) (lf 11745222791) (lf 11745222791)) (node (lf 106115288703129) (lf 1130531062167699512) (lf 106115288703129) (lf 106115288703129)) (lf 7986798663) (lf 878287699444989976)) (node (node (lf 5972893717) (lf 139650191573046) (lf 5972893717) (lf 5972893717)) (node (lf 141300197744825) (lf 7305793435686459179020) (lf 141300197744825) (lf 141300197744825)) (lf 1135041812513980596) (lf 1335368)) (node (node (lf 10846928735012479320070) (lf 1130481580922486792) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16443449493) (lf 1153055657374416952) (lf 16443449493) (lf 16443449493)) (lf 3350935) (lf 783709901133430808))) (node (node (node (lf 2617368583) (lf 138548935098396) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 1062934734277804054) (lf 64325255864357) (lf 64325255864357)) (lf 843877) (lf 3490139)) (node (node (lf 10134659219) (lf 98963563118622) (lf 10134659219) (lf 10134659219)) (node (lf 1564843) (lf 1130537660042870852) (lf 1564843) (lf 1564843)) (lf 15638249700) (lf 89620398997528)) (node (node (lf 972878684850651272) (lf 810742498443296812) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1663171) (lf 8560172037099036901396) (lf 1663171) (lf 1663171)) (lf 7986815065) (lf 107213927055404)) (node (node (lf 11745468587) (lf 1130533257969762312) (lf 11745468587) (lf 11745468587)) (lf 122610110881943) (lf 3178773) (lf 10201169944))) (node (node (node (lf 40133852209159) (lf 810733702350274588) (lf 40133852209159) (lf 40133852209159)) (node (lf 65424767508519) (lf 1130511269750145062) (lf 65424767508519) (lf 65424767508519)) (lf 1925283) (lf 3244399)) (node (node (lf 10537345173) (lf 117653516156958) (lf 10537345173) (lf 10537345173)) (node (lf 4094009373) (lf 1130534362850115672) (lf 4094009373) (lf 4094009373)) (lf 138554371817700) (lf 107212853280796)) (node (node (lf 8117414155484147122316) (lf 864786790799114286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57730333745223) (lf 7305793448880598712356) (lf 57730333745223) (lf 57730333745223)) (lf 2056427) (lf 963875879145463872)) (node (node (lf 6936768500368374268044) (lf 891797947766325260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5973401625) (lf 3309863) (lf 6641611576436974796824))))) (node (node (node (node (node (lf 90117) (lf 9297942723055982067736) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 1130531059214909452) (lf 1433647) (lf 1433647)) (lf 14564376728) (lf 3506477)) (node (node (lf 1188989885655097350) (lf 85768350007324) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 93696104730989123407855638) (lf 1130531060959739942) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315726437) (lf 3457393)) (node (node (lf 12147990677) (lf 117655261069342) (lf 12147990677) (lf 12147990677)) (node (lf 12953559197) (lf 1130533264412213352) (lf 12953559197) (lf 12953559197)) (lf 138554371768492) (lf 89620667564060)) (node (node (lf 6509813789) (lf 95665028595758) (lf 6509813789) (lf 6509813789)) (node (lf 57729259970569) (lf 8560262117887677497380) (lf 57729259970569) (lf 57729259970569)) (lf 114852565098911132447113276) (lf 117653516156995))) (node (node (node (lf 1089541) (lf 83570400526360) (lf 1089541) (lf 1089541)) (node (lf 8781505959783715618958) (lf 1130522263255973902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 2056403) (lf 3473723)) (node (node (lf 11610988683) (lf 786462) (lf 11610988683) (lf 11610988683)) (node (lf 31339772813337) (lf 1130534360165761072) (lf 31339772813337) (lf 31339772813337)) (lf 16443547845) (lf 3506557)) (node (node (lf 963853893275631750) (lf 139649520484396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341871) (lf 140754334629998) (lf 8523341871) (lf 8523341871)) (lf 1657386792527921200) (lf 7516741662)) (node (node (lf 1351717) (lf 105560633245760) (lf 1351717) (lf 1351717)) (node (lf 16040681671) (lf 8707908134668730171440) (lf 16040681671) (lf 16040681671)) (lf 141304359002305) (lf 85772107743256))) (node (node (node (lf 13221601413) (lf 1144000075715035164) (lf 13221601413) (lf 13221601413)) (node (lf 3691421747) (lf 1062934734143586324) (lf 3691421747) (lf 3691421747)) (lf 6510338135) (lf 3391821)) (node (node (lf 1171597) (lf 864786790262095902) (lf 1171597) (lf 1171597)) (node (lf 516147) (lf 1130512371275055172) (lf 516147) (lf 516147)) (lf 15638257863) (lf 878296495538143256)) (node (node (lf 48932092846089) (lf 786504) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151800) (lf 8560262104693537964044) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986798647) (lf 1597536)) (node (node (lf 100617059360903) (lf 747682759421771784) (lf 100617059360903) (lf 100617059360903)) (node (lf 1098997070428668052) (lf 9076770969544670511172) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3211529) (lf 83567984230424))) (node (node (node (lf 9597689991) (lf 774704902915325980) (lf 9597689991) (lf 9597689991)) (node (lf 101716973625493) (lf 828752501791981604) (lf 101716973625493) (lf 101716973625493)) (lf 1892581) (lf 3473761)) (node (node (lf 29139004465171) (lf 963870381587218462) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056371) (lf 1044943975603830854) (lf 2056371) (lf 2056371)) (lf 1908964) (lf 1143997876692082712)) (node (node (lf 1269907) (lf 9298023798844391161900) (lf 1269907) (lf 1269907)) (node (lf 125357547602052) (lf 9076545764274534137878) (lf 125357547602052) (lf 125357547602052)) (lf 7047159865) (lf 107213927350316)) (node (node (lf 8633859947400709554314) (lf 1107970729612066824) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798002144061571270) (lf 3391773) (lf 139648178307096)))) (node (node (node (node (lf 286739) (lf 810731503327019032) (lf 286739) (lf 286739)) (node (lf 61026184060943) (lf 140754333827084) (lf 61026184060943) (lf 61026184060943)) (lf 778267) (lf 3211569)) (node (node (lf 83572078723204) (lf 85769423945756) (lf 83572078723204) (lf 83572078723204)) (node (lf 135802102669479) (lf 140754334040102) (lf 135802102669479) (lf 135802102669479)) (lf 7315693637) (lf 3408249)) (node (node (lf 30238650327059) (lf 138546787385374) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091061) (lf 1130537662458789992) (lf 16980091061) (lf 16980091061)) (lf 17114718443) (lf 548894)) (node (node (lf 4362313753) (lf 98962489573428) (lf 4362313753) (lf 4362313753)) (node (lf 1663115) (lf 8560181054193896308774) (lf 1663115) (lf 1663115)) (lf 9445872513899808129212) (lf 138551552344140))) (node (node (node (lf 4630585349) (lf 1143997876692451352) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688749) (lf 1071941932995690510) (lf 62125695688749) (lf 62125695688749)) (lf 9224371956932425629850) (lf 3473729)) (node (node (lf 95118293049477) (lf 783720896249823262) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737953542169) (lf 140754334122032) (lf 35737953542169) (lf 35737953542169)) (lf 7449944167) (lf 3408255)) (node (node (lf 1253401) (lf 11677728814) (lf 1253401) (lf 1253401)) (node (lf 17114341567) (lf 7969876220142187741192) (lf 17114341567) (lf 17114341567)) (lf 16577880243) (lf 11544059948)) (node (node (lf 99517413499013) (lf 138546787385420) (lf 99517413499013) (lf 99517413499013)) (node (lf 1761491) (lf 7305793459875714990136) (lf 1761491) (lf 1761491)) (lf 17249059008) (lf 7084252369413516525592))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 792718756635082774) (lf 16308953267) (lf 16308953267)) (lf 6376054815) (lf 3424599)) (node (node (lf 1155209) (lf 95665028186142) (lf 1155209) (lf 1155209)) (node (lf 94905178124558540946620442) (lf 1130522266879852612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 16040911015) (lf 819738699561877528)) (node (node (lf 119307280507017) (lf 16912449632) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 8560172033800502018062) (lf 1597507) (lf 1597507)) (lf 140204310192311) (lf 783720896249823267)) (node (node (lf 1035927981531652258) (lf 1130511267736879112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 65426915254343) (lf 8707908156658962727000) (lf 65426915254343) (lf 65426915254343)) (lf 3178765) (lf 1134990677302820888))) (node (node (node (lf 10134610055) (lf 783712101901647900) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 972867689868099620) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876131) (lf 3228003)) (node (node (lf 10182836929063844724740) (lf 105557948629022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227824150015983770) (lf 1098987171132375110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1941613) (lf 13087506460)) (node (node (lf 4093878285) (lf 1135001672419639340) (lf 4093878285) (lf 4093878285)) (node (lf 15503909063) (lf 7969876227838769135638) (lf 15503909063) (lf 15503909063)) (lf 1693418338057388088) (lf 819754099167117364)) (node (node (lf 59926672416805) (lf 698139315498287116) (lf 59926672416805) (lf 59926672416805)) (lf 9076798002144061472918) (lf 3227941) (lf 7084324427007554584600)))) (node (node (node (node (lf 1335429) (lf 864774696171208728) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 747682759824424974) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1810635) (lf 3424565)) (node (node (lf 7453250302387237781643) (lf 11543085086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135801968320663) (lf 891809493645049904) (lf 135801968320663) (lf 135801968320663)) (lf 6778560549) (lf 3539321)) (node (node (lf 84023517546404981246148614) (lf 95669054717996) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564735) (lf 1071986464089030764) (lf 1564735) (lf 1564735)) (lf 1144045712696983726) (lf 105557613084702)) (node (node (lf 303139) (lf 963870381587365942) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 8707691961886615994416) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 14093884496544902529086) (lf 1144031961552699459))) (node (node (node (lf 2483200005) (lf 783712100156686364) (lf 2483200005) (lf 2483200005)) (node (lf 1369155862660497452) (lf 738675560972320788) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 6510321693) (lf 3227973)) (node (node (lf 1215997189164187654) (lf 94563100622878) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 106115288719541) (lf 1130512370469748792) (lf 106115288719541) (lf 106115288719541)) (lf 7986864231) (lf 3539327)) (node (node (lf 31337759301641) (lf 12080382004) (lf 31337759301641) (lf 31337759301641)) (node (lf 1581121) (lf 8560262102494514708488) (lf 1581121) (lf 1581121)) (lf 16980549875) (lf 12215148598)) (node (node (lf 1026915284114751620) (lf 130852286586990) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832836757) (lf 8707908139066776682552) (lf 14832836757) (lf 14832836757)) (lf 3219847) (lf 9297861658262689251352))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 1130512368188047382) (lf 64325255864371) (lf 64325255864371)) (lf 2089183) (lf 3391835)) (node (node (lf 1204243) (lf 98961147199518) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 1071964473856475204) (lf 1548443) (lf 1548443)) (lf 1908841) (lf 83567984533528)) (node (node (lf 119309428007049) (lf 7084360466799689891884) (lf 119309428007049) (lf 119309428007049)) (node (lf 680003) (lf 1153051256509267982) (lf 680003) (lf 680003)) (lf 7986913385) (lf 810742495423397932)) (node (node (lf 1400875) (lf 1044920334828765192) (lf 1400875) (lf 1400875)) (lf 103367511432038939215151174) (lf 3162383) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 9297942725255005323292) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424645268) (lf 140754334023716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892515) (lf 3309929)) (node (node (lf 10537312403) (lf 105560632983582) (lf 10537312403) (lf 10537312403)) (node (lf 4094074925) (lf 1130531064315183192) (lf 4094074925) (lf 4094074925)) (lf 68726792233005) (lf 819740898585133084)) (node (node (lf 990878240020267148) (lf 7896026214343152943150) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 48933166964805) (lf 8560262110191096102934) (lf 48933166964805) (lf 48933166964805)) (lf 2072827) (lf 100066497658934)) (node (node (lf 90673421238059478307651596) (lf 792718755963994124) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 6510288983) (lf 3211559) (lf 774702706307989528)))) (node (node (node (node (lf 1597575) (lf 9298023787849274884120) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1130511268139532302) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1827019) (lf 3277113)) (node (node (lf 9887652997285959254020) (lf 12885426206) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076626847213796245654) (lf 1044931880975925296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15638241445) (lf 3391869)) (node (node (lf 118207768879239) (lf 11543347244) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309039) (lf 1099009161364930670) (lf 4228309039) (lf 4228309039)) (lf 62129722695729) (lf 117653516083230)) (node (node (lf 1351843) (lf 963875879145504832) (lf 1351843) (lf 1351843)) (node (lf 1958087) (lf 8560172052492199690288) (lf 1958087) (lf 1958087)) (lf 141304358953199) (lf 138546787385411))) (node (node (node (lf 11074084997) (lf 963856087935860764) (lf 11074084997) (lf 11074084997)) (node (lf 12953460911) (lf 891797948303196180) (lf 12953460911) (lf 12953460911)) (lf 2072797) (lf 3227975)) (node (node (lf 1171591) (lf 1135001672419213342) (lf 1171591) (lf 1171591)) (node (lf 105565532897460) (lf 1062950677531951160) (lf 105565532897460) (lf 105565532897460)) (lf 7986798631) (lf 83567380250648)) (node (node (lf 31337759285257) (lf 12885491776) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744817) (lf 7969876222341210996748) (lf 141300197744817) (lf 141300197744817)) (lf 2023543) (lf 1597512)) (node (node (lf 10847144912193109418018) (lf 698139315229851656) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16443285653) (lf 7969885260326791331908) (lf 16443285653) (lf 16443285653)) (lf 3449251) (lf 810731499300306968))) (node (node (node (lf 4764852231) (lf 139648446742556) (lf 4764852231) (lf 4764852231)) (node (lf 64324987297813) (lf 140747555692566) (lf 64324987297813) (lf 64324987297813)) (lf 876645) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 1135006070465789982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 1130538759554515012) (lf 1564827) (lf 1564827)) (lf 15638249700) (lf 83569326710808)) (node (node (lf 1269787) (lf 819749696624312364) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 7969885233938512265236) (lf 1728707) (lf 1728707)) (lf 7986815033) (lf 963864884029186092)) (node (node (lf 11611234443) (lf 1071941932593037320) (lf 11611234443) (lf 11611234443)) (lf 135804250415303) (lf 3277077) (lf 117657945423896))) (node (node (node (lf 1188963496369373188) (lf 819740900531290140) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 65424767508503) (lf 891803996086911014) (lf 65424767508503) (lf 65424767508503)) (lf 1990851) (lf 3285391)) (node (node (lf 99516071190661) (lf 6443073566) (lf 99516071190661) (lf 99516071190661)) (node (lf 8389107757) (lf 1130538760896692312) (lf 8389107757) (lf 8389107757)) (lf 1135037413930598572) (lf 85767007789084)) (node (node (lf 2080563215) (lf 864786792409727022) (lf 2080563215) (lf 2080563215)) (node (lf 48933166964745) (lf 7969876235535350530084) (lf 48933166964745) (lf 48933166964745)) (lf 2072701) (lf 105559559266368)) (node (node (lf 8707709976289488486564) (lf 1130512367516958732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510288969) (lf 3326247) (lf 7084333434206809341976))))) (node (node (node (node (node (lf 90119) (lf 9371729699350954491928) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 1062934733606715404) (lf 26941189349415) (lf 26941189349415)) (lf 778333) (lf 3359023)) (node (node (lf 1188989885655097348) (lf 85769423749148) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 101717107957927) (lf 1062940781927301158) (lf 101717107957927) (lf 101717107957927)) (lf 7852597349) (lf 3482023)) (node (node (lf 1237015) (lf 1135024762163740702) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 1071984265065775208) (lf 16980123837) (lf 16980123837)) (lf 1957999) (lf 1134992876326379548)) (node (node (lf 4362330137) (lf 1144009971320225838) (lf 4362330137) (lf 4362330137)) (node (lf 57730333745161) (lf 7305793449980110340134) (lf 57730333745161) (lf 57730333745161)) (lf 141304224719085) (lf 6443073603))) (node (node (node (lf 872488965) (lf 1134990677303197720) (lf 872488965) (lf 872488965)) (node (lf 8781505959233624260750) (lf 1044920335231418382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1728667) (lf 3522875)) (node (node (lf 10537246853) (lf 917534) (lf 10537246853) (lf 10537246853)) (node (lf 3825655861) (lf 1098975076504469552) (lf 3825655861) (lf 3825655861)) (lf 16443547813) (lf 3539325)) (node (node (lf 963870386017198226) (lf 100067235512366) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341855) (lf 140754334679156) (lf 8523341855) (lf 8523341855)) (lf 7986913395) (lf 138546787147806)) (node (node (lf 10773348923200854310916) (lf 1135012667535917120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040648847) (lf 1153051258790969392) (lf 16040648847) (lf 16040648847)) (lf 17249059068) (lf 6346382606463792283672))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 12282405043) (lf 1071941933398343700) (lf 12282405043) (lf 12282405043)) (lf 8523620447) (lf 3457357)) (node (node (lf 11879440521) (lf 95662612267038) (lf 11879440521) (lf 11879440521)) (node (lf 516139) (lf 972885277557686299) (lf 516139) (lf 516139)) (lf 15638257831) (lf 810737553325326360)) (node (node (lf 84122774184073) (lf 786508) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151792) (lf 8560081961807954444302) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7986667575) (lf 1335408)) (node (node (lf 127005875364007) (lf 1130494775062216712) (lf 127005875364007) (lf 127005875364007)) (node (lf 1098999269451923604) (lf 8781695121958818873412) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3227913) (lf 963853888912605208))) (node (node (node (lf 10134560903) (lf 774704904257503260) (lf 10134560903) (lf 10134560903)) (node (lf 134702591025317) (lf 882795697320525860) (lf 134702591025317) (lf 134702591025317)) (lf 1925349) (lf 3490145)) (node (node (lf 29139004497941) (lf 100062001020958) (lf 29139004497941) (lf 29139004497941)) (node (lf 1400987) (lf 1130531063107223622) (lf 1400987) (lf 1400987)) (lf 7449976939) (lf 85766403506204)) (node (node (lf 1269899) (lf 94564443062316) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 8560081966206000955414) (lf 1630279) (lf 1630279)) (lf 1693418338862825560) (lf 1135014320024813612)) (node (node (lf 1417261) (lf 1130538755527983112) (lf 1417261) (lf 1417261)) (lf 8191327264458147414166) (lf 3490079) (lf 6420241640352802766872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297969744653746339864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 698139315632504846) (lf 25841409253391) (lf 25841409253391)) (lf 104576584825608356753915930) (lf 3244337)) (node (node (lf 1006739467) (lf 1144000075715575836) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669463) (lf 828759098861748272) (lf 135802102669463) (lf 135802102669463)) (lf 7315693605) (lf 3424633)) (node (node (lf 47832447049751) (lf 138546787516446) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 1108013062084804712) (lf 12684992669) (lf 12684992669)) (lf 17114718439) (lf 1597470)) (node (node (lf 6509797401) (lf 98963563479092) (lf 6509797401) (lf 6509797401)) (node (lf 59928551661581) (lf 8560262118987189125158) (lf 59928551661581) (lf 59928551661581)) (lf 9335178535360133824700) (lf 117654187327555))) (node (node (node (lf 1409392645) (lf 9372080980121890029592) (lf 1409392645) (lf 1409392645)) (node (lf 62126769446959) (lf 1130534357884059662) (lf 62126769446959) (lf 62126769446959)) (lf 1810525) (lf 3522881)) (node (node (lf 774704907278172292) (lf 810742494416699422) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4362543157) (lf 882806692436803640) (lf 4362543157) (lf 4362543157)) (lf 7986815079) (lf 3441023)) (node (node (lf 1677910037) (lf 11677859886) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 8560172030501967134728) (lf 12819292335) (lf 12819292335)) (lf 16309182643) (lf 13087637548)) (node (node (lf 125906229436549) (lf 139646433230924) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728659) (lf 7969876246530466807864) (lf 1728659) (lf 1728659)) (lf 17249042624) (lf 702645109854011416))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (node (lf 8929043885775664726162) (lf 882790749182656534) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 8523603999) (lf 3490135)) (node (node (lf 1450125) (lf 1135002771930857502) (lf 1450125) (lf 1450125)) (node (lf 1564861) (lf 1044942876092203076) (lf 1564861) (lf 1564861)) (lf 16577781959) (lf 864774695835664408)) (node (node (lf 119309428007063) (lf 17046683744) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 7969885230639977381902) (lf 565315) (lf 565315)) (lf 1144050111280365782) (lf 783720904101576748)) (node (node (lf 1035923583015338118) (lf 891797947497889800) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48934106488855) (lf 1153051262549065832) (lf 48934106488855) (lf 48934106488855)) (lf 3195149) (lf 1143997876691779608))) (node (node (node (lf 11208351879) (lf 7895990175650529263644) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 1044925283906158628) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1925351) (lf 3342691)) (node (node (lf 86321931657363) (lf 105558217064478) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548349) (lf 1107994370387132486) (lf 1548349) (lf 1548349)) (lf 68727060930637) (lf 810737553593761820)) (node (node (lf 6241361933) (lf 1144008871808598060) (lf 6241361933) (lf 6241361933)) (node (lf 14430036103) (lf 8560172038198548529174) (lf 14430036103) (lf 14430036103)) (lf 1693417238545760312) (lf 864790088998453300)) (node (node (lf 59926672416781) (lf 698140415009931276) (lf 59926672416781) (lf 59926672416781)) (lf 9076798001593970114710) (lf 3309861) (lf 774702703892070424)))) (node (node (node (node (lf 1597573) (lf 864774696439644184) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 792718756098211854) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 2056413) (lf 3408183)) (node (node (lf 1155085) (lf 11677319198) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 1130512369932877872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906709733) (lf 3187075)) (node (node (lf 100615582834835) (lf 98967589650476) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362592303) (lf 1099008061853302892) (lf 4362592303) (lf 4362592303)) (lf 62129856946281) (lf 107215269134366)) (node (node (lf 319523) (lf 100062001201206) (lf 319523) (lf 319523)) (node (lf 100344827939107644646129676) (lf 9002839867066505691184) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 14093884496544902398014) (lf 10939662432))) (node (node (node (lf 4630683653) (lf 810733698323562524) (lf 4630683653) (lf 4630683653)) (node (lf 1369155863667154990) (lf 792718756500865044) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 8389369933) (lf 3293509)) (node (node (lf 1215997190170861574) (lf 963864884028997662) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 101717107974297) (lf 1130522266074546232) (lf 101717107974297) (lf 101717107974297)) (lf 7449927751) (lf 107212852977692)) (node (node (lf 48929945346057) (lf 117659958689846) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362543153) (lf 8707908112678497615880) (lf 4362543153) (lf 4362543153)) (lf 16980549861) (lf 12886237248)) (node (node (lf 1026919682161262724) (lf 698134917183275016) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16443449541) (lf 1153051259327840312) (lf 16443449541) (lf 16443449541)) (lf 3260675) (lf 10200793112))) (node (node (node (lf 4764803079) (lf 10469769244) (lf 4764803079) (lf 4764803079)) (node (lf 64324987412517) (lf 1044920335768289302) (lf 64324987412517) (lf 64324987412517)) (lf 6510338137) (lf 3440987)) (node (node (lf 1543675923) (lf 963869282075574302) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 1130534361507938372) (lf 2056381) (lf 2056381)) (lf 7584161865) (lf 107212584878104)) (node (node (lf 828746454143238280) (lf 810742496027377708) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 7305793440084505690132) (lf 1614019) (lf 1614019)) (lf 7986913369) (lf 864785690951942188)) (node (node (lf 3154485291) (lf 1130531058946473992) (lf 3154485291) (lf 3154485291)) (lf 103366625961301253300994070) (lf 3244303) (lf 105563317338136))) (node (node (node (lf 13356032135) (lf 9371729701549977747484) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 792724804284579878) (lf 1499191) (lf 1499191)) (lf 1990891) (lf 3342697)) (node (node (lf 86321931657349) (lf 1135012667535654942) (lf 86321931657349) (lf 86321931657349)) (node (lf 4094074909) (lf 1062968269717995608) (lf 4094074909) (lf 4094074909)) (lf 110016382146554406048989228) (lf 864776894858919964)) (node (node (lf 990895282651873428) (lf 819750796135940142) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259987013) (lf 8707908120375079010326) (lf 57729259987013) (lf 57729259987013)) (lf 2089211) (lf 100062001127478)) (node (node (lf 130304007577765) (lf 882790748511567884) (lf 130304007577765) (lf 130304007577765)) (lf 53332287348761) (lf 3227943) (lf 9297933715856727310360)))) (node (node (node (node (lf 1204363) (lf 9371810764144247308312) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 891797947900542990) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 2056415) (lf 3359035)) (node (node (lf 9887797112474035109892) (lf 589854) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9076653869361651826838) (lf 1130531061630828592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16443613413) (lf 3416479)) (node (node (lf 118209782161559) (lf 11543511084) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309023) (lf 1130537662861443182) (lf 4228309023) (lf 4228309023)) (lf 1657386792662171752) (lf 6442999838)) (node (node (lf 1368227) (lf 105559559307328) (lf 1368227) (lf 1368227)) (node (lf 1630351) (lf 7969885249331675054128) (lf 1630351) (lf 1630351)) (lf 9445881521099733975230) (lf 139646433230915))) (node (node (node (lf 13221568645) (lf 85768349663260) (lf 13221568645) (lf 13221568645)) (node (lf 12953460909) (lf 1130512368053829652) (lf 12953460909) (lf 12953460909)) (lf 1810589) (lf 3293511)) (node (node (lf 1433743) (lf 1144008871808172062) (lf 1433743) (lf 1433743)) (node (lf 864792845495992472) (lf 1130537659237564472) (lf 864792845495992472) (lf 864792845495992472)) (lf 6912794663) (lf 107212584501272)) (node (node (lf 48929945329673) (lf 12885524544) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197695665) (lf 8560172032700990390284) (lf 141300197695665) (lf 141300197695665)) (lf 7986896951) (lf 1335372)) (node (node (lf 10847144907794593103878) (lf 698140414741495816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1098999269854691524) (lf 8560181070686570725444) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3482023) (lf 819738698689265688))) (node (node (node (lf 2617434119) (lf 6420241642551826022428) (lf 2617434119) (lf 2617434119)) (node (lf 93089501971846011145191444) (lf 140754333909014) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 827459) (lf 3375457)) (node (node (lf 1220629) (lf 1144013269854748702) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 140754334285892) (lf 2056383) (lf 2056383)) (lf 15638249700) (lf 107212585041944)) (node (node (lf 237595) (lf 864785691287486508) (lf 237595) (lf 237595)) (node (lf 1613893) (lf 8560181044298291658772) (lf 1613893) (lf 1613893)) (lf 7986683961) (lf 94568939520044)) (node (node (lf 15772000427) (lf 1130534357481406472) (lf 15772000427) (lf 15772000427)) (lf 119311441649815) (lf 3162391) (lf 10201333784))) (node (node (node (lf 9740205143286557491204) (lf 819740901605031964) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 65424633258023) (lf 1130512369261789222) (lf 65424633258023) (lf 65424633258023)) (lf 1990819) (lf 3342703)) (node (node (lf 10268876933) (lf 7516815390) (lf 10268876933) (lf 10268876933)) (node (lf 8389107741) (lf 140751984877656) (lf 8389107741) (lf 8389107741)) (lf 130307833233580) (lf 963856087936163868)) (node (node (lf 86441664369572064459407374) (lf 9298023799943902789678) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259986953) (lf 8560172045895129923620) (lf 57729259986953) (lf 57729259986953)) (lf 14020088513050675347516) (lf 107215269396544)) (node (node (lf 8707655931444491223180) (lf 972862741059141644) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510288921) (lf 3375405) (lf 783709902878392344))))) (node (node (node (node (node (lf 155659) (lf 7084360455804573614104) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 1071941932861472780) (lf 26941189316623) (lf 26941189316623)) (lf 761939) (lf 3457327)) (node (node (lf 10268778631) (lf 85768350040092) (lf 10268778631) (lf 10268778631)) (node (lf 135802102669491) (lf 1071947981182058534) (lf 135802102669491) (lf 135802102669491)) (lf 7047258181) (lf 3506545)) (node (node (lf 30238650343447) (lf 1144031961552699422) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058221) (lf 1130534363923857512) (lf 12685058221) (lf 12685058221)) (lf 69826572574767) (lf 1144000075715338268)) (node (node (lf 6509813785) (lf 819754094670823476) (lf 6509813785) (lf 6509813785)) (node (lf 1663051) (lf 7969876236634862157862) (lf 1663051) (lf 1663051)) (lf 141304224653533) (lf 13087146060))) (node (node (node (lf 1409359877) (lf 9298122867041077215256) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 1130531059349127182) (lf 1450033) (lf 1450033)) (lf 2056395) (lf 3350935)) (node (node (lf 11610988677) (lf 16912449566) (lf 11610988677) (lf 11610988677)) (node (lf 4362543159) (lf 1107982275759226928) (lf 4362543159) (lf 4362543159)) (lf 15369543845) (lf 3359103)) (node (node (lf 963870386017198214) (lf 11677532206) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953575607) (lf 140754334695542) (lf 12953575607) (lf 12953575607)) (lf 16577896691) (lf 138551552344094)) (node (node (lf 10773348927598900822020) (lf 1144019866924875840) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770662473870) (lf 1153052358302613552) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 141304291885248) (lf 6420169582758764707864))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 140754333892628) (lf 12148170899) (lf 12148170899)) (lf 6510338079) (lf 3490125)) (node (node (lf 1171593) (lf 963865983540641822) (lf 1171593) (lf 1171593)) (node (lf 516123) (lf 972885282054144068) (lf 516123) (lf 516123)) (lf 16577847527) (lf 810731500307120152)) (node (node (lf 101715094462613) (lf 14362083414) (lf 101715094462613) (lf 101715094462613)) (node (lf 1153027620231119024) (lf 7305793436785970806798) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 69826975031351) (lf 16912769148)) (node (node (lf 127005875298439) (lf 792718755695558664) (lf 127005875298439) (lf 127005875298439)) (node (lf 1098999269854576788) (lf 8560262136579375169606) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3293449) (lf 83569326407704))) (node (node (node (lf 11208302727) (lf 6715398554930970476572) (lf 11208302727) (lf 11208302727)) (node (lf 134702322458773) (lf 891802896575283236) (lf 134702322458773) (lf 134702322458773)) (lf 1990885) (lf 3514795)) (node (node (lf 29139004465157) (lf 100063074762782) (lf 29139004465157) (lf 29139004465157)) (node (lf 2056363) (lf 1062958374113345606) (lf 2056363) (lf 2056363)) (lf 16040960235) (lf 107212852936732)) (node (node (lf 1286173) (lf 94565516804140) (lf 1286173) (lf 1286173)) (node (lf 12027736542807803314182) (lf 9076590800270807924758) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1693418338862825528) (lf 95662612267043)) (node (node (lf 24741897609229) (lf 140754333794312) (lf 24741897609229) (lf 24741897609229)) (lf 9076798002144061571222) (lf 3178789) (lf 6641602569237720039448)))) (node (node (node (node (lf 1106053) (lf 7084369463003828371480) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 698140415144149006) (lf 34637770711055) (lf 34637770711055)) (lf 1827037) (lf 3309873)) (node (node (lf 11476770955) (lf 1134992876326748188) (lf 11476770955) (lf 11476770955)) (node (lf 100617327796375) (lf 882802294390292528) (lf 100617327796375) (lf 100617327796375)) (lf 7852564549) (lf 3449251)) (node (node (lf 84022336846697872777953286) (lf 139646433361950) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16980091053) (lf 1130538761970434152) (lf 16980091053) (lf 16980091053)) (lf 16040911023) (lf 94562496643102)) (node (node (lf 6510092317) (lf 864791190456238134) (lf 6510092317) (lf 6510092317)) (node (lf 12249124504285601153092) (lf 8781623047872106397734) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2089087) (lf 117655261069379))) (node (node (node (lf 2483134469) (lf 10469228572) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446957) (lf 1130538755930636302) (lf 62126769446957) (lf 62126769446957)) (lf 6510321741) (lf 3547567)) (node (node (lf 1171471) (lf 819749693805658142) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 1130511270958104632) (lf 3825639449) (lf 3825639449)) (lf 7047274567) (lf 3473791)) (node (node (lf 13745439023113) (lf 139649654702126) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325175) (lf 7969885227341442498568) (lf 17114325175) (lf 17114325175)) (lf 2007157) (lf 11678277678)) (node (node (lf 810742502000967812) (lf 138546787516512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430134419) (lf 8560172056890246201400) (lf 14430134419) (lf 14430134419)) (lf 3162371) (lf 7895909108658213191704))) (node (node (node (lf 1006706695) (lf 10469572636) (lf 1006706695) (lf 1006706695)) (node (lf 1482805) (lf 1130511268676403222) (lf 1482805) (lf 1482805)) (lf 1827031) (lf 3539287)) (node (node (lf 1450121) (lf 1144009971319816222) (lf 1450121) (lf 1450121)) (node (lf 1548467) (lf 1130531062973005892) (lf 1548467) (lf 1548467)) (lf 16577781927) (lf 878307490654584856)) (node (node (lf 101715094446217) (lf 6641611587432091074604) (lf 101715094446217) (lf 101715094446217)) (node (lf 581699) (lf 8560181040999756775438) (lf 581699) (lf 581699)) (lf 1144050111280365750) (lf 783720897659125804)) (node (node (lf 1035927981061849222) (lf 972862740790706184) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 65426915254295) (lf 1153056760509939822) (lf 65426915254295) (lf 65426915254295)) (lf 3244301) (lf 94568200896536))) (node (node (node (lf 13355835527) (lf 783712103512260636) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 1062939682415673380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1990887) (lf 3178857)) (node (node (lf 99516071190675) (lf 963875879145439262) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575917) (lf 140754334302278) (lf 4362575917) (lf 4362575917)) (lf 68727060930605) (lf 810733699330375708)) (node (node (lf 85837127663780156267462668) (lf 810743595539005486) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503777927) (lf 7969885235038023893014) (lf 15503777927) (lf 15503777927)) (lf 1024123) (lf 98966986031156)) (node (node (lf 59926403915789) (lf 738675560435449868) (lf 59926403915789) (lf 59926403915789)) (lf 1777753) (lf 3326245) (lf 7895981166252251250712)))) (node (node (node (node (lf 1204359) (lf 864774697781821464) (lf 1204359) (lf 1204359)) (node (lf 97318524510375) (lf 1130500273023090702) (lf 97318524510375) (lf 97318524510375)) (lf 1810587) (lf 3424567)) (node (node (lf 42333143932939) (lf 12080021534) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651925158) (lf 972874286937866288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16443580645) (lf 3219847)) (node (node (lf 118207768879251) (lf 105564659515436) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592287) (lf 1108015261108060268) (lf 4362592287) (lf 4362592287)) (lf 62129856946225) (lf 5100822558)) (node (node (lf 352291) (lf 100063075106870) (lf 352291) (lf 352291)) (node (lf 1663175) (lf 7305793455477668479024) (lf 1663175) (lf 1663175)) (lf 14093884496544365527102) (lf 7516979267))) (node (node (node (lf 4630814725) (lf 864776894657314844) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 882790749048438804) (lf 106114751783085) (lf 106114751783085)) (lf 6241755165) (lf 3342661)) (node (node (lf 1171595) (lf 94564442800158) (lf 1171595) (lf 1171595)) (node (lf 106115288719513) (lf 1044936279022436408) (lf 106115288719513) (lf 106115288719513)) (lf 7449927719) (lf 702645109250031640)) (node (node (lf 1677893641) (lf 12214599734) (lf 1677893641) (lf 1677893641)) (node (lf 11806208975238779568176) (lf 8781695088973470040072) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16980549813) (lf 13087801408)) (node (node (lf 1368103) (lf 698136016694919176) (lf 1368103) (lf 1368103)) (node (lf 14564237461) (lf 1153052358839484472) (lf 14564237461) (lf 14564237461)) (lf 3293443) (lf 774702701744472088))) (node (node (node (lf 1543626759) (lf 10469900316) (lf 1543626759) (lf 1543626759)) (node (lf 31339638464533) (lf 1130531059885998102) (lf 31339638464533) (lf 31339638464533)) (lf 1585320401457348696) (lf 3473755)) (node (node (lf 3422740499) (lf 98962489376798) (lf 3422740499) (lf 3422740499)) (node (lf 1564851) (lf 1098986071620747332) (lf 1564851) (lf 1564851)) (lf 13282160193960349040712) (lf 963853888912908312)) (node (node (lf 972861642219094152) (lf 810742497369554988) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 7969876226739257507860) (lf 1630403) (lf 1630403)) (lf 7986913337) (lf 94568939356204)) (node (node (lf 7181033515) (lf 1062934733338279944) (lf 7181033515) (lf 7181033515)) (lf 103367511432038939215151126) (lf 3260687) (lf 10201137176))) (node (node (node (lf 1122313) (lf 7084360458003596869660) (lf 1122313) (lf 1122313)) (node (lf 31339772698647) (lf 882796796832153638) (lf 31339772698647) (lf 31339772698647)) (lf 1925315) (lf 3195245)) (node (node (lf 99516339658901) (lf 1144019866924613662) (lf 99516339658901) (lf 99516339658901)) (node (lf 8389107765) (lf 1071975468972752984) (lf 8389107765) (lf 8389107765)) (lf 139104127590573) (lf 85766739353628)) (node (node (lf 990895282651873420) (lf 819750797209681966) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 40136939708425) (lf 1153051257046138902) (lf 40136939708425) (lf 40136939708425)) (lf 2056435) (lf 105558217089088)) (node (node (lf 130303739076749) (lf 1130511268005314572) (lf 130303739076749) (lf 130303739076749)) (lf 5973401673) (lf 3260711) (lf 9371720692151699734552)))) (node (node (node (node (lf 1335443) (lf 963853888912949272) (lf 1335443) (lf 1335443)) (node (lf 8781442908838841073806) (lf 1130512367651176462) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1826971) (lf 3391803)) (node (node (lf 9887797121270128132100) (lf 622622) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9076653868811560468630) (lf 1062946279485440048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15906676933) (lf 3441021)) (node (node (lf 118209782145159) (lf 11543642156) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 1108016360619688046) (lf 8523341879) (lf 8523341879)) (lf 13577312605488510992432) (lf 13087014942)) (node (node (lf 1400995) (lf 105559559340096) (lf 1400995) (lf 1400995)) (node (lf 1958111) (lf 8560181059691454447664) (lf 1958111) (lf 1958111)) (lf 9445881521099197104318) (lf 138551552344176))) (node (node (node (lf 10000375941) (lf 85769423405084) (lf 10000375941) (lf 10000375941)) (node (lf 105564995961004) (lf 1044920335634071572) (lf 105564995961004) (lf 105564995961004)) (lf 16980353181) (lf 3342663)) (node (node (lf 11745222795) (lf 810743593928343582) (lf 11745222795) (lf 11745222795)) (node (lf 101717040857240) (lf 140754334187576) (lf 101717040857240) (lf 101717040857240)) (lf 16040927463) (lf 10939990040)) (node (node (lf 3825410057) (lf 12885688384) (lf 3825410057) (lf 3825410057)) (node (lf 869299194305118384) (lf 7969885229540465754124) (lf 869299194305118384) (lf 869299194305118384)) (lf 8523800663) (lf 1335392)) (node (node (lf 10847144912192639614982) (lf 1130485978969063432) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 990910679371776148) (lf 8560262135479863541828) (lf 990910679371776148) (lf 990910679371776148)) (lf 3547567) (lf 864774695634059288))) (node (node (node (lf 4764917767) (lf 6641602571436743295004) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 747687708499165220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 843843) (lf 3408225)) (node (node (lf 15944596496403) (lf 864791188308672542) (lf 15944596496403) (lf 15944596496403)) (node (lf 1466539) (lf 972886381565771846) (lf 1466539) (lf 1466539)) (lf 15638249700) (lf 1134990677303123992)) (node (node (lf 253979) (lf 864785691555921964) (lf 253979) (lf 253979)) (node (lf 97926681079912863791333380) (lf 8560262109091584475156) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852597337) (lf 94564442988588)) (node (node (lf 11745452171) (lf 1098963530357309448) (lf 11745452171) (lf 11745452171)) (lf 135804250415255) (lf 3211543) (lf 10201464856))) (node (node (node (lf 1188989884648439812) (lf 864776895462899740) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424633159703) (lf 1130522264866586662) (lf 65424633159703) (lf 65424633159703)) (lf 8929278100447367282850) (lf 3375473)) (node (node (lf 12147957909) (lf 138546787221534) (lf 12147957909) (lf 12147957909)) (node (lf 12953559221) (lf 140754334449752) (lf 12953559221) (lf 12953559221)) (lf 138554371817644) (lf 85768349966364)) (node (node (lf 2080612377) (lf 95663954690094) (lf 2080612377) (lf 2080612377)) (node (lf 57730333745221) (lf 7969885242734605287460) (lf 57730333745221) (lf 57730333745221)) (lf 14020088513050675216444) (lf 1135012667535679552)) (node (node (lf 8707709976289488486540) (lf 1130522263121756172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5973286937) (lf 3391789) (lf 783709903146827800))))))
set_option maxRecDepth 524288 in
private def p19001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f821b1c35506c5308e0388c228cfb114c33e43e1899a0f8261ac071186914d61978534982f01d460b4c2986aa30a265fc2df05b20a5a100c02108e207320fec1fd05a2080265ec37f0ca932ee04680b299730d5c1ed829c996f127c64b4beb865a2faa65ac1e50135073e03381ce8bf7189c2fd409d82d20272337c195041214643374c23833a0a4c61140d9851201c406c4cb3833a0a2c26781ca839f06740e74369869e0da21b0c34d06c106fe0ca81be8c7f06541b382110c7d0746038819d05260742604c19d181132c6013813d010132be05f802086d30f341b44419832a106232ac34d090e0d82325c3d3081a192c347865498130a246044cad8962323261cc4870956146426b41cf899e073a33ac5c90cea135a33ec5111871053e0a7867c9957315c03d4c9b80e6326a1d8c3b108550f861ab807307c20dc233bc6970ced1a2605985d38d2a174a33cc6890cf113d60f6848b071a13d2648c13700f5178602a812f01aa17822f8c5f104650a360a6828c8bc309fc1e885e1192131460ca8c5082a3054433ec0390115043e28485fb0c4e19f205ac17b0169001e003810e8c3b1aa430e82ca991b06546464ca98a4e1532653c4950105329613b8c908973018425c8c90878f067460443c3878610441e344b9897217ea651c30103f132860308c9081d300c406a816901d118ee05985d50c7531460de82350be331442f84c9f898a049a2eec6950bb9325e1aa8c96851b0f7c1468124810b065404244f589ca13d264ec0d50225326e26185ee993311c423980209913322431e4c9780860d8a618c357098230c21b3c4b506cd0f2e02a83ca8cd31a5c33484609927130c09344db892a136a632c19500a6021625d8c648107139c27e40018106000404241cf8516073a629c34d192518c66298630992b00ac1f54c9380560d82648c195097a06fa61ac4c51869323e0ce81ce991b081c0de463f8c7a32240de44b98c4e18fc62f43cb869e12e41e5836899170eac1f64c898cb617e223ac4750a25106610481bc87d70d34247836087d30fa420c83ea986710046194c878a4e128c23f4c8589720f441b445c78cb6171a0a5c14b00ca022a14ec4cd00d20dc214dc29b05ae0a72641c05702f60442640c49709bd310e0c98c4298ff065410381bd016230662fa85d58d12175233dc011001e04822f0c1130bee09ce33d85e084df09cc167826e981301d4604450381f210f41e044ff86623062093c49909b10496093801702491196281846509fd31f635086018d0a180263dc43d02e531e6293853898ef128c29c417782c205da33ac6270ce906960c9802f03de06920bbc43d02ed31d6227842a98e7090c625c2cb18961a62079c0f318d9074626781d097b30ca45ec46b38d661896165862f0c4931c614186ad0c2f1a3c30b4c6f887a0eec5e84c6d887a2f42635c54f0a9a0a4c1f24c6982c205da633c19f03b6008231cc0550c71319613c81be98c70ca419f4c61803211fa62fc4bd06cf0d3c1b34c5d869e01841b44c5b85a60b940fc4c59833a132c23f4c578c5a170262ac07f0bd317a4629c6970b851836344860c8cdf135c0de862d0cdd314634a86088c730d3c1b3807f0c721a542e04c4f83b2086a626c52d085514a623f85770a5210aa625c6a90c391a3618a83368ad31a7c2b485bb8b761a321afc34d06bd312634a8638988f064c0d2457d8ade15f2622c4bf09b1310e12b84890066069a620c5370b1114d62ba84510a961672299c5350a6611fa61fc5710a7e164261ec2fb09e616025ecc1d9046e08822d9c43509da2f622cfc32b0b3d162e2b985890b16149c24e847e8693066c01d84a504ca06d21a3c349059a0d1a2d8c00d0b6616c261dcbd70cb92fee11b8bfa98730cc42d04c378912069261ac19d186917be1ab85ee986b0a240e74c3387560f9a618c3db06e1092e12582ea985f091414b45a18aea168230dc67b0c3530b61aa819b00920082615ca2d145610aa614c4a700920d8a31ac65b0c69309e34b85e88bdf0f741b845b98b7217ba049c1650125086610c821705d530961ce839b0441308e26781ce984306740e840d981b2048260fc30d02e9040608080f3004103f607880fd004130761ce8a92983711d429c4175887a05d260cc57508a614442cf4c17833a13440e84c1586060d12609c3ab0789304631985cf8d12173a607c305068930160b08c048bb719ec2ed4c0d8ae6162a605c6970c61302626881ce8bff1a742ff464d8cce1932603c5bb0c95300e0b08c02980b0c0c0bb4c03887e0c440bb46a78a620bdc2bf467f89ce13ea271c67f0a411386270846309c51a0e263854e8cff1a9c354867e8b7b16f43414bed85f22fb2600cbd70d312ffe3558bfd8d362fca5fdc301067d2fce17a8bf297f30ae45ea4bf7833e06841754bf583b207fa5f0c56f17c12fce2b784390a6215fa2f1c69d0bc52fc65f383368c231a74308435986b20d6c2154bef89de07ca5f6c43909de16025f5c24503b20c1c1754be98ade0ab429883370afa2f9e34d862897cb0c2407b8bd097c7090c1414be1887215fa5efc0ff02b12f762f3862d8d2a17c22dfc5bf0c59181e34286068c0b1aa43024bdb87560f025ecc5210b021a0434dc69d0d35179635886670bc92f5e35486a697ab0bfc19f4bd3862210fc0bac16101f205d25e8c16102e9) (ReplayFast.packedGroup 6 0x18ba69cc6ab0d3634e26bfc3af01b535f61828c0c9ae30c0c0ba47d78fae35c444e4d7b85fe0ae41a14d7984560754278809903e535de1f086a9052d35d62838d73864a11342cb4d719ae60c0c6b84d7382ea35c64278183128535be19585a306850e2e1c580929adb0ca411d833e9ac303dc0b84d35894206ca23ac3291ac111be23784749a0b10d42c047d7913a1f5c0c389428d67075468245e58ae2150412186b30b2916661158d3482fb16642f2817c9ad718742fe81f098db0c0c6364d698726102422b4d678a0e164a6b2c243054a097a6b1c6a10c02357a6b0c23b17f1357e0ea822b03e5357627984350b05356e1888c0c9ab310d43324d578bfe18440f982c904c102de1c580b69a8711246a14d558a7e354e18c859499870c9c6614d51817a086a6a7c4570c8e1a4268dc4451a35353618680a902e203b407a8d110826021c0108c671a8203140494d47814e351a6a5c1d9047202f428883310441352628385969a8f028c01040b7816e024a5f8cbf10afd35162268d1a9a2f0cdc5f38580871f345c1c74d3d85ee34f2692c4a306c5072e26581ca8acf15042ca8d250acd350e29f85949a8302a40b881ff03f203d469fc4a1036934f613086130d3e15fa690c301046e348269dc0a9180534e65f080ff0a5e09b269bc0a902e134d628384e29a6708141404d318d46191c22b44e389c6165a697c4ef0cae34b663e81f09a570c146914d298d561a6c3174d2782062f425e7c541179d34962dd86ac9a4708ec690c3290689347e19482209a3b151c2ca4d1b863e15042ca4d1984861872326c64d0d61345e31386a29a2b2fcc298869f0b7615b25b9cb5102f62dca689c6a10c8a0e4a688c0a918d113e624f81dd83f2077427c4d0f808e205a5abc16916ad2f5619382b317a9343602281ae9a170c9c15b83429a13124c66f4d07807606ca65ec04f00f500d609d80350bd20002658c4bd0379187e62a8cde8c0f079411841e383c60baa10ac2150c0e187a318c027196218c465e4695891200a4258804f0b861704613862d0cce069c34a8c3d037e090c179820d041e341630e85fd03e5340e1bd863899f7009c67d4d01894e01240d94cff840e08c267ec49104b601ec2f481a699f70e041b0400782f6001a133c045094a099c0da4cf98c920f4a67bc48919bd33d6620807e88cf093423381b499e712bc1be802909d3122467641e389d2078a678c025009e01fa677c3dd0d5133b633a807e992f129c64b4ceb8932325a206c6450819106625b841899d3096424881a699cf091414c4ce589863202344c6890b81310662085c299c7131426f4ce189a2073205ac5d50169176e02c85da99bf00bc0f48c46806b00d412b81a699bb017413b81be8bb702342ed4cdb894a06d266cc49b19af130c26e4bdb81fe2f6a66ac11701b52fbe0328bee99a7309c33884d698eb0eac63a445d811a07a40178057032603540b4809b0b9617442d785ed08ba311a003c0570ba6177400380b099a332041e14ccf8c6e16e40d34c5180b2081c2588c50999b0eb406d4beb991e07340da8beb0365332e25381b499930c0419f82d903fd331e25381b2998b0a8414d827712690ece01b8360876316b42d283390b410da61d983b080bf017c1b44cc3856e0cfa31dc05b06ce082c31d4cc1848a09a2608c4cf0399023e274808f03c502d602b80b4813f122c046803103da027c608835e995b12fc26d4685892e3112284c4e70d09116e31f85f508b61422654c2cd053d176e10385da994b130426f4c8786062f42642c4c119511a9e03486a694d3299c534842a98ff16dc2fc4c37986e121c01a8c6b8ce231066058360903f0fcc1fe881e987f01646564c3d896206f261bc48709ad3066264837097df05240454bed9912328240bc49f06c51f1e05080208f63023410885db816630640de400d8bb6003233cc8170f8e06043d845098cf21422354c4d106e11a9e26183708d3b133c635466f80b231fa2d9c56f0b6518fe258866e827312d431f40e9827203a234bc2fb17dd1a560278cac89eb145c27a468f80a63232342c355190d19b61a78c848cd701846524667832630da332c56f1879196e2b98c408cb3112461f45838ade160a0d4c1930351069e0c981a682df05740b7417d82be05f20e0c195038106e60ca81b8837b06540de41bb832a06ea2c9c5710b2516662b885988b2b15c42ca45918ae2164232bc56f17d918be2b786a68aff15bc2bf45818ade16022cbc5710b2d186631786188c47199c31146478cce1992313c6670c8d172631385c88b6f196c2db463d8cb618f22e8c65b0ba1191634286448c271a3c30946218d3a18822dac69d0b69190e34e86428ca31aa432845cd8d2e17322d7c6950b5d118633684608ca719ac230440d8cae1032328c6510819188e32c840c8c43194c20642cb8c420b2a30fc623059516d630f82ca801b16d400645af8b5e00322dbc5b7001931ee0b08c7a86cf016c1b3429d86ae0a721e5c37b0795069624681a498bf018462f4bfb86522fea2cfc5750b3d17be03985ee81b7058c06d41e3833e078a2cec5750b3907360ce81cc839706740e5417182c205c20b9c16102e505e60b08178836b066c0da41b1833606c20d9c19b036507260ce81c88b1315cc2c4437186ae0dc2126c1a1049906be0cd81ae8b1b15cc2c64be185fa)) (q (ReplayFast.packedGroup 6 0x179c2e9807919e20fae1ce8a2880f301e41cd839d162628a4046820b01650a2668485ed0b8e000465e837709e904ee0118049007a011c6d08a6f13ae290c1f585c515ea183c52c86751602199c2f3862d0276000403d837d00a62b9c6778a848277058c095813b0cf6048c55d827507ba0a245738ca1150919d6011860f14b2326c57380551921183e028812f00f5171609e8001197a0dec27aca29091b0e7457343eb940a170c6138c4719ee12445808b15076a2bd41f58ce515cd0fae1bd8918813f0b4c17281ff040213d404f83eb074203421f5c3eb03da058401e803919a628dc241c16910890fae01189b5007a00ec01c89f51b4227bc1f58a01097e320430743eb8916146c3338c270ce20e6c4fc8375095e135a04fc4f5013e0fac1cd89f887d7027c27a82010046120c50084bf07d60ddc09389f487d7008c2418a0100aa01fc2e18c0b184e0fac4f7848d0b890fae011816302ca30b44fa83eb190228222e2cda1188e27ba04fc4f50402008c16982e503fe1714342809f09060e84512448380aa146c241837d095e33b204fc055069e07b4011808d0cea027c5668049008e29b451f8193034a179c2f585ed0b5e173c2e3809b01be01ea04fc377013d19d628d848306fa12bc33a8cf08d0b008c1cd81ed15c6146c34285c30be6182c11982030e9a011c51d83a1143a30fc65e8a7b025e04ec2658c2114a20a24558474d95820e344b34685890610a40b1841f082e10940b28c0b184e06945348c2d15820e341c1835e8c1f105c21283c48b8b07b427a82d305ca07fc34282d3082e1634490891f09da246a04fc38d013d13d63a682010b8a0b4c17281ff0406008c307851709ea26d401e803b13ea36844f7848b0466311c33bcc270c1513d628b81ed0466182c33b8c2709ea06943b08049007a27023b0c9c900762992307ca0713b607b443145c585ca0b6c3a6821d0442080c10080230b8a36843b0848d188e17ac30682330a36145c5828a07098a0e7457480550c3e0ddc0938ad28b8b0b9416d874d043a088410082d303fe01140b28163185a080c0118a631b3a145c2e28d9b03da08cc305860f0cee171c27a807b146e04ac097813b149a2ab46cfc2890cf5366e4fa83771b35171628b816502c630b403f85c30b8a302c306823303da27d41f58a091b3e28042628c809b3b281c5698cd383da244a531c16502c630b402a8d9b14c60e745744a638a2e07b4119860b0cee13d41ce8ac08ec3008c214841f082e10946d089ef14e2145c119860b0c1e19dc2e384f514ca011c519876100f601541ce8a688ec3058c095813b025e298c524828902411d3616982e503fe08043a687610a2e368416982e503fe247a61bc20b04651d866d0876090c700f44314761940e05844228761148a011c431c91315a51d860b48a068e9b080416982e503fe058c0b08165185a01143a68ad3140e29141c681ed02d2218a3a6c16502c630b4100803b05a60b940ff84e50a2e1d844da874d13e2073425484c5186e28023b0c1ed0ec2244e1c6891a8ec307b44e4875714ee073426884c515822b341be89188eaf0824489475187b60a623a6c209096e014c087c10f0379080616982e503fe369c3a882d305ca07fc0b182db02ca36746d08757040208740ce80210e9a1d8450385170ec51d861c68dae8e9b28146698a6e840336840b181650e9a36ac3b08b1304122a140ce82008ec31d5c1c6816302ca36bc010846b0ec20d8c6d64daf86aa1d8c6d6c51715a536ae3a6816302ca28145038517041227c40ce8763004136866d58da1140936ae0f481ed14dd36a66d4820b040e2a1a6d4c429083e105c2128a13041230aa6cec2d305ca07fc54f8da913e51d4616982e503fe1d4454f89f31b3a36a653081ef02c605943ab838d1b522a3a6cec2d305ca07fc6d3475185a60b940ff8da705b60b4c17281ff0ea20e8410d8d9d02c605946d681ed1b561d3401083550eae0e3453b8207143136b64f889e913de081c0f5874c9b5736740f682d305ca07fc3954da782c605946d34da986aa1cac0104da78366066c23480208eaf058c0b287570eb200826cec2d305ca07fc0b18165140a3674010819b14de07a43954d9d85a60b940ff8751150a28141aa835715a22b9c01884bd00c2367453781e90926311c2f3862d191a0e84514475182c605940ce802108d21d445028cd3036629ba6d1c4af0c71334e0f4872c8ea30d541ab875103d612343ac8da313ea27e401b8da71402146c257837519a6199a6d3c4691889368e2348355071a368c6d2cc451599368e0f5851b0ec51d4623483550ea207b43ac838d036629923a8c1b313dd1d360b181650ea21d340104da183d627ba6cfc16502c612ac0ce8c370042367623481b2986f05940b18c2d13ea00ec02289b513d60e0c61b4d9b873a27e232dc43b0616196a6ccc49f093a0ef26cbc19f033a086a6cacc03007e2f426c9c1df044136162008d849b23111422388f69abb062435e4d138622162249dc4351a26357244ec1870312204a3ebc7d7127622726adc43f1ab52f4621f8bd0927724ec0c489429b1f114c2ce4d8785de08a46c34d83887e360a6c6c44f06da0e9a111c511043f088c16c821e9b1702546c4c0f918f535861848d608ccb10bc69886649b0f07540f94d8581f20efa6c1c0f717a30c445e84d818862) (ReplayFast.packedGroup 6 0x2b341bb863881bf06c427089d301062c1425b819d01be2b34138c3770fad037e25a807914020094172816305a605941aa8c2d004207e40238097076a340c5784097947e29b40f4819300aa0d3c01282d302c20b8458482710922096c67e8cdf12aa217c06f85e7012e16ba25bc0830362138458284b513a6015403c8a01004a0b940b182d302ca2a0410481bd0bf2171c03f8377159a30b40fc8a6d03d21d5a256c025005627d2246c96110c2060c458448b983613ea240c04507890e360c08230810700141c68ca7010511b6014802513dd020e002838d027606c403c8a0113a62b34012808314da342424985ed0b8e0fac30f8cf100aa11b21f5c37707d5020e250808288db2b8c1d28a24871b00140d882e505a607e4250838d0fad0fae1cd8ae2871b05940b18c2d07360e3462289d2871b36941bb8c4515c506c600282e502c60b4c0b287d70362038461681f9027503861cd836107060df40704361939a0dd44e441b18fae01e400282e505a60e340fc83eb070a0e0c1be836113fa27bc4fa89f90052343c1ce89eb076a27a4504804f19fa04ac09781b086c30b4c17081d106c229c457b8ad303d2343c52283b5163609c412d891486c30e7428c848106c229ac2368a2089031464532846d14310d8628c839d05a60b8440b8047076a09c41b08a33141a11b60f48cf70cee30da1b0c51905ca0b6c1ce8221004a058423681e914220234027820b10e202644b7848101ca0d82240c09901c61d9c3b485b088db1464012846d0b9a309c67b8a11011a013c105809b0e961d3c4a780e30b6111b601285c30c16183c61b8233141e33bc6d441d1804a10a420f8417084a29a45608ae915be07a467b8817008e14642f585ed14760ed430685c715d608cc3078553040608245288aed03a229ea1f5c2d305ca0e340fc87d700f2001417089b513b6270428c81e919ee17ac3068c37136e0e744e6837906ea273c4e48817008e26ec1da89df04e2096c4ac438d8fae01e4172816305b6059461683eb13b6272428c8375139a0e744db822107190fae0b28163185a01e41c1837d15a62b0428c839d15a60b9416d822114320e36105892c86c3170c03d435f9872121c635428982462932100cac1035a29920d8c12313d906b602a8cf28353018431f4143866a05a4426413b89ce127c27e40e187362b0204fc09f0996131c544409f963e133c543407d89ce316203cc4e1153601e403e8563151901f603c84e11536001417282d30ab22a9c2af8aa51552127429385850a7209940fc846480f3138454d8079027601f40118a9713e6001417282d30fae050c4e3838306fa2a3c5498049008e07e45308a3501c2069c2f685c7013e11b427e4143807a00e45478a3506ea2a4c0b48c1d142a02240b08123149604b40bd87a08247058c1ee81228277121c2448a8f0092298203ec0790046004c00a84e1153600140b28481093e128424e8a8f14c22a9409d89c700960e0c07e83610c6e17242dc8ce9151a01fc029805100f904ee20b842500720f1203cc16502c62a5c03c802106ae2a4c2708a9b000a205c04eca8f06ea1f5a03cc005102e2a3c04e84e1153627cc0ce8a750e720dd454985ef07360e745258aa1142a017403c40e1876e0ed451a825b1549036602a8143010102760b18165193101f652580d914e901e625b87b0800b0b4c17281ff040201e454f89f3000a2a3c04e8049008e28d401e802301c22a6c53081a50bda171c4e3807d013e2a4c02a837d00fd027e2f7809e80fb2a6c53081a50bce18b40f789c7083e0b6c254807d06fa2a4c1cd84d1099a29d455385a100a606fc2a0892281c301245308a9f13e606942f685c70bce18b40238a35007a271c01180e1024e2a4c26284c100aa29d45538ca10bc2021413a8a4b151a053433d40e19936027e3078a4a813b011c51a803d138e01245308023152e04f404e837b15260e7450a804f034a17a403d409d809201f653081ef1231001603c89f3153e080416982e503fe122c1c6809f03de2984022835d082e109400281b1094a0f12002c03b138e06b4002838306ee2a6c66b8a92800b011451a803b138e008c1af86330c6e173c2e480e100fa001404e40e1808a28d401d8137138d027e03c89f3153e0b4c17281ff122501e610082d305ca07fc04f8a0502762b4403c89d70076368414480e1018e28a2070cae7007629bc24981930072290c1a6802302c2023402d8169013602242e585d10f4a16bc2f680e103510a261cd809f040201e44eb803b14de368416982e503fe04ec5688a05162634242f5860d05122c0428c8c3707d50a2604f820100f2275c01d8a6f05a60b940ff813b140a00e45218417084a1a9c1ce8a29077e0f7422e8a5880f3027c16982e503fe080409d8ad1140a008c03c8a6f008a0a2458084ad091a0e0c6d144ad813e0b4c17281ff040204ec5688023140a01e4537804505122c041c18a431452013c67886310b82171c57a862d0ce630fc5428c39162612b41cd863915cd12b625684af162e2b9c1ed86a88513290c568828906ee0e045738af509860e6c1ce85ef162628a452c808d0416013c344860e85132b4403c8a6f0936290c14485c1189233645738c5f19c62a12144c5c50c1e01fc57a8a5900aa326c57340799a1217b42e3807915ce01541bb807e80f30a2468485ed0b8e))) (q (q (ReplayFast.packedGroup 6 0x299424481a709fa096c24e8ad6804f302c32a4003804a009c0ce806f0006368c57484ab0a320d7c002816302ca2b041aa8043004206b402684e881bf07940564003833a00140b1816102ca008c001802b005205b428c81ad0c76056c036802106aa037c10041ad8852058420f8417084a059406f8a6882db05840b280df14e1056e0b0816501be2842037c025000a05840b2820d0046056a013c025000a05840b28027096201bc549813b0c72056e0148a6101bf07dc056406f804e12c4012806f15d2037c09dc0230c71037e03789b300a60254002815b02c2059405680c303ee28ac53880290d2a01fa037c4b100a6082428c845b0831009e012800514ea29ec5438519035a035c52f4025800a004c007804d00de05b4036845f0276009c53a89f1004a01fc2e38673102e06c2013c01302da01b422f800500de04ec06f820f095a009401389f313f2281c4f581a9090a0eec504420f8962004c026807f0b8218b461e820f041218e4549420f896218e457440df8026013454d8a0115022c1401280de8277004c007813b0786083c57143c386fa0f0a22fc3a102d90f0e1c18c2915810d8e257837d0c7107462848b088277316c009800f0996083c57189f907060e14560813b03a1083e1be8377102e2b32106c4cb15262a6c55084ab0c7107d654d8383151d06e61088a1483632a045438c3914ed01be009806f02db01dc06840d78082035a057c049015d05ae02283c281af12840fb81b2816300ec057c1f51a69001600287d7015e28a40378063016102be3eb8005015e296403280730163275c573837d036102be0dc8ad1000a003c05780b113ae00a453784a706c502c605781b915a2001400782e505a6032c0678a0503fe00bc2e440af815e117c54281b915a2001400782e505a60b6c05889d70196033c54f821b03fe081c663817b1b4222aa058c5d108be2a140ca81b915a2001402689b102b60b4c0b08417019a2814098817b011a01ec385882f0b8617040b5816902da16c40588a4301ae083c10683bb0c3a163434c8581114d1746057845f150a0b9416d8a9f0436172e103817b1129117e3eb81b915a2001403a806715ce275c1be8c9f160106e63eb81b913ae0e0c0d841b9800a01a45738375036313845804005837200142708b0102c6059406780c913ae28a40d887d7009e0df41c1838515ce2b4457a8c2d14de12242e58047148604dc03d85c3184e069c12d845e8b970d5c0b18165004211ac1b141b989c22c04172816305a605840b280cb019a275c3eb838315a230b402181b888bf0ed458a41bd82c605940ce8075004106e60fd80ac8217124c01b8c55188d02c60ca85d30c5a06f40dc80b108be042c2d745c9998e29ba2e2c18311d9149e49f885509eb060445144cb95360df45494495807a01a450c8375143911b61c18385158d08ce03a8ce0846333dc33b82328107004c4e3846d136e01b416982e5010607fc4eb89b503da0e844e189c705ca0b6c4ed821d0ead020e041801308da26dc037806d00d612544e189c705ca0b6c65689db043a0824652823085c308242f884188107004c23689b700da270c4e389b5010608241d089da810726dc4e3808313a508c64de89c3139a107c16d82e1084a278c14f83ed07a209fc4b9408380da270c026806f139a12f40de85f50c1a120c4eb800f010608c405c8161112a060442344b7852a03ae13b8924801b0034075448383da146c119408383ca020a236c0af01a1020e0f48d351381004e0028083007a004a096c9f514020dd44fc4079825a01e41ba837f15bd04b65608acd06f22b1a03cc5d115c500f624f803d06c5004e041807905ca0b4c009819b03f21cac09681e9018e06744f882db1b2e27a4103872e825b0584374819b13de026439e40138026020c03c842905ca0b4c0b0841f082e1094236803b007207e426584b7025a27bc5198169105e031c0448a110fae05ec1ba837f149229a40918a6a825b020c23682d305ca00ec0fc84cb007201e409681e913d504b616982e5010611b401d81f900f2058424189f50026020c03c82e505b6031c04489e90fae0dd41bf89f913fa0e6c0918a07044227b4105812d0fa1132e0b08893108a05fc04487ce890707a4241446d82c6059401084690106058416d86eb0e1a11b40da808b17f2060439b446d86ae004c03c82e505a607e423684b70a4e0dd439d40138106004c27a85c880271714500807905ca0b4c0cd801303f2132c53645c98b8a2b342e585c88ba30dcc57845cb8b8a2804041816302c205941cd8ae30fae0dcc5788151147e05a4375882f10aa00840c380890f4517262e28a01010601e42e480c705ca0b6c11080830852107c0638ce1074d172658282e505b62a0410e820902c605840b288470e62008401c8169147d171604180050852107c24a84dd097e130c06383a6896f12dc4fa455f8d7e05fc37445278852107c20b842513f207a453444fb944a081c54044f582c605941aa803d0041132e0f4846c896f07a453244b58dba1c040bf871e88db058c0b2872b0e5a00820d8c16302ca11b461684ac81bf01fc62b8418812f014c65584188107020c1ce80d0810706c427089d300f2280404182e502c60b4c16d816515c6037c10e819d096a0d54616802103f2011c04b83b515e20dec3eb44b5960a2b8c25a89d3004a) (ReplayFast.packedGroup 6 0x3512307c0491995182e24b85388c1310e469e404183fe07ec0208cda851314dc14445f197ae354a2f4c489034d178617781f2861717fc0f9428986160a242c645dd8b6200ec13445d389e626a21c5c6190d25077e0ef838a8b2f067c0ce821c818303042cb451f8b7a147a1c4c38918e9174663e857c8b9311442d045b184d2140c0d94599899601c410d4597843e364c0e180208997132c110457f875632dc1e245678c9a0f4a284c3af0855140e13484a504d913ee17d81f318fa160a144c26b09420a2204bc3230c0a025a274c4d50a45138e266854e89b70c6c191899889af133c2a744cb8a1e323c10d445f8636117a209c5a5068d103e2078413074d12b6260854e89570c8c6a1446f898e11bc2a7449580ce323a249c107050512461208268890b0bc42bf446d8a9616821f5c3eb126d117e2a08d6688b70b5c0704459897e11fa214c2b5048a0382205c43b0616102a20fc24101c1102e29b858c87d7351445143c3929208344a24097812e084a1b3c4ef03aa07c21b0c4010756140a060c0c1195d0d7e03881cc861303fc13742db81de0082144c26b04da01140d9427d8f2a1e6423f425b89de259211ac0670391083e0d581fc82730c2409c420d89da3412100c3230b3107de17e8d2e83eb0c7c2b341d1815a353202fc4bd00bd03661bd80d8837b0c8c6a440238922008a0dcc3ab1b0906c61fd881e835b016464640e3889a038a06fc31f01bd05b60308cb082cb0c146b7415b8702325209dc30d1a2104e621e8d26825b0bc45f44123887e344a085c0750d5103966148cb703f1038e192859481c30c2c07f853704d9037e2248d1c815b02a46b0409f8b5a13fa04ec9ff13fa10aa04bcbd70b2e164c205827d0c39020e1848174801b0234016800c80ff08b4346406f847a0d12036c3190a0e08b4271405f80be322466e40258b0a1692011c25b034d004e0bd88c0800706044cf40018002004c04180050006273c3eb8cb713920dcc1bf89cd004a274a001c003002701b403480cb0025000e03680010046000c4e940238002020c0028cb71392271c036835702c2059406189b7004606f405689c303ca07dc61f89c10be600dc6138666804700040418005196e030c4db89c9090e271c03682e502c20b6c0078023007e01041cd89bb1382276c1108519041621c403781a701ca038c03f8c51046a270c30484d10d5217742f783c9190626f203fc181119501be2f3862d187e08cc4e1406d80020014037806d010632dc1b087d680db01bc2708005007a032c009809700da0274549406d80ca019c03f8a7b13f22944258806c812f018c24a87d680ff019403384af0fae0dd40968a7700da2932037c4e100022a6c4e98ae30196004c500806700c601945408a2514aa12f4036c08d02f619ba02ac0610271013e01b8493188d00062708000806b006c630402b831e06243d0402783061eaa012c4c309b5000e26184db0009000603b800505ca058416d8025000232dc0fa800306fa0e0c2368ac1004e003c011803f0082038451b8a6515a60e7411084890a322864027820b10e200ac03d80970b86170453b8c270bba13443548c17034e17bc1e4827501c6044c526402b825604bc144402786ae00140b08165037a02b453b80c303ca07dc2588a1914ca1a3c0148bdd0ccd000e0008025000a32dc0fa82e502c20b6c566802b06ee2b8c1ab8003037a2a04061821b09f60e6c4238895160a05fc04b400387022bc41bb8ae300560b9416d800f007e0fac51f8b05073a2894110804f000601ec04b85c11502177426886a9182e17bc1e48275193a2952001c12b025e048c52a400180060004540802715c600d425e813a806b000c0008a8100a6009454d800500da035c5364027804a00040018a811536014c0138acd005601fc2e0862d08320e6c58240018006009454d8027159a01541ab81bd007e010451f8a6d092600d40378ab700a229546cf812b029a000457885c3181633ea037c003004a2a6c0138acd00aa0d5c0de804114da124c0374055800a05840b28ae300aa29b40fb8041015901560138acd09260154037c02b19e901b60138acd02c2059406f810a804f00140b1816102ca0d5402180ad03ca07dc5368029004e2a040ce81bd00422b8c026806d00e201fc5128a550b8617046138c49188e0d9c3368491160a2c3404f81d0804f00a4029807f0b861704613862d188e116434780c31449000e0128005000600ac0148cb7004d000e001839b004a000c0ad835702da06f4021803f00822a3c569851900dd05b6012815b000a32dc53b80c300a601fc5478da90359056e001839b02da121c1ae8003004a0b9416d821d02b629d4550839d0372249a0adc0c31b52056c027807f035b17042e3862d0ce630f40d8415b9426056c029863e82db00940018357037a00fc2438c6b02da28d461c839b148905b62438c41026e00020adc429083e105c212839d185501be5328a3709122b4c25584d70ce219cc61385c7188600043078aad0256367c526402781ae2992001c0250006009c011802b005200140b08165015a07dc40b8a64804f009c6d1800502c2059406180ad143a07940fb804f14ce01fc2f48666804f001427380a7008200fc02180270b8601fc000805500a601440958ac11476299c53d8a51090e00d46cf8ab0804f00146138027146e)) (q (ReplayFast.packedGroup 6 0x15dc1ab8624908f15dc2ba854c89c715dc2ba84e28a9b13341ed854c8f57121c1c18c528093012417382d50f551aa62bb857304ca1aa23d5cc97102e07fa3d0c3e10f411d9e2bb85750a9a153c1e4827517da1d9a336c3df0a99186e2bc857706ae19b22fbc5530f560ed455e45a78ae615d42d242b198ca17dc30d82790ae615d415883330b4e2c4241bcae115962be426487a2903f0f6c2a8467984fe0f4433c437795ba0ddc4f344ad8aee15d42564679841225ca0c5c0270cf2062c0c2817f1101062e478818b10791fc655f855b164d1f4617382dd043a0b8c14b8adb14f22abc5488ad504f2146410489768f631ec41ba837915951ec6570837f15851eae2ad855915691e8e2bc857703360d54253847e8f432b94567837713a9013e25e81ad17ba013a3ccc79906ea0de459d479996720dfc59f4795860605c23b4c3c7046634341968bd905820a623b3c4bd18b905de18181768ec30ae45fc8347090b0cac2d242e58ad212120efc3251a85036601480d8804700cc01140bf817e077a169c2e5000213ac16981fe8eaf0bcc6ab45e5863e17923a6c30d1a811d2e0828cc48dcf01cc6bb46bd88d2137a35cc6b90dce063435e46b98306061c35c472782721c6634987b5031a20ba388c1870e291be61fe87b68d27060c0c387a2848f111422388a881f706ac07d40ef81de091a33fc445088e110c48343e5889e0f92312c4d108fd152628f8b2b0a922cca2e9c43f0b19171617f8c628a3f147c5df8377178d15f628f8b2b0a930dd4597451f86fa0e0c5dd450f87f61be2285c3fb10d50eb61fd884e84d7125c24d826a848f0eb4123443987f6266a1f5c8b5120a13cc47c43c3827200aa1cbc4a11a0d091e1238cd485b710c4219842f111100ae01582db11350d9e1b385c510fd0d9e0c4818f10710b6e0c1884c805706240c7882e804f00ac013802b0f7e063441b402b832200aa013c187004d00e601c82db011503ee07d804a868710c421788fe85b30eac63a839707c90b2e2238650850f082c1038b8e85071c643888d590e4d09561fe856a842b110c1e941e389e60bec49d406f8afa357a022c933008a0cac0f1806f06061d341a1406f808a0cac03781e31292011427f84530b3e142c28685050656167429d87430e7e2474495822b042a0c1428742158d2a228c42a8937123a24ac4a5824306360754141821483c7011427f84530b3e0cac2ce857504aa05841818c15068608f414381e284ab0114195806f008a13fc229859f0a161434195859d0a92252434a88a30e861cfc42a891d12560c8423f82f50456075421c82b702ca0d9c4a5406f860201ba022c0451265081628f86ae808b25341028303008a09544a482050606348c3128571114624dc48e892b02be113412184930ec10956102832704aa08f460a4255864e252410283031a16305469182270e9615c4451891d128a24ac0af8325089a0bcc27881d5037a1aac34d825507861a4c4a54045815208f40b88c1505b207e40ff80451a7d0816499894d10aa0bd44a485d305961a5445189370cfe11341218757068e3484150892b07d6141c2a082048eaf228c22682cb0cfe24dc17a8695123a187c2f2894b03aa0c14691892a8ba72534165823d0476252431285710d2a247449589370486124c355845e859724cc34a82cb05421d5c6858347060a0c04113823b12922534451891d129624ac192844d0ba61d8635581bc8eaf1d2c165c2cb0b06193615b83468b1322dc0bf87f08a1f10ec2998588838b0714287821e8597253411e823b0b060adc6858305059625222c1c43910a915f632685fc88731f740bf88a285972474495894b09de15f2141c2f50ade10e4277861d1ad61a6412c8582842b08ac0ea82f502be0c6c121856f0596085430b817b05050d9e2b785310872195c27787570d4213ec30081e706cd1d5e29884ef177212745da446f837a300410642058bca1ab430b8281040a11ba304c5310c111d3e21e813a853730042c042918232070c14d428585d60a1410d4219852208623a6cd71057d1d2e49982af0fb91cee26a87d68d53129429c41b9887a06e20f1c2eb011e05da00ec01d0492078a15ec139057914ae05580f502e10936295824c8393072411a807102a91a560ae815f107919ce16681748c6f2f9c34640df821a037a2bec6370ce62ed20f3c2f303ce0964128857c8d27300c5e8809501ba355a347c4ef02591a2617885808d0b10f463a4529899a14a2151c541054519fe18e83251331124e0ea82f30b690a8e12182a30925160e17b858284ab17fc2da825503e119ce33f84e70ce5174e0ea82fb0ade17fc2da825106cd096e12d89ab12d613c44d7425b8ba613b412d45d38ba625a233dc30f05d519de18d8d188a5b14b41d7824c8cab19dc32a89888cef0ab4152898e8ceb037412e42c985ee0832109c2c90482084a339c4630a2506fe25881be88df2e9c2378ba88a8f0d3c2a346718a9619f2236c32f08d919b6261847e84bf14bc12f4655854e261a326cbd70379189626d8975063e26122a3c06118fe05b2245cb9509162e4a109c297036e084a06fc31f0a8e31c406f457d8c4a1a942be448b893a122a31fc1f90c73128431c463b84920baa10bc217197d18e601d81b48c6f141c5db425f8346097a319cbf31802350a318c11d089e30ca30fc4391a52) (q (ReplayFast.packedGroup 6 0xdec1c2838117790656228842a82a70dcc1bc8b2c829711a4238814b06aa0d5c2be84d91665052e234847106ae054c1b9814a82a70d541ab847108d22ca4595837909b22cb20a8c37f1661052e1bf84d91661050e11d8bd4827b089c291412f84f208240dd40d380a204ba01dc4af0076032c06780c716762e645a4813d170e034c5d6833502860e5c0d781b31782118c0f6849517aa245a069cb4906ca2fbc0e78b6b17860fa40bd80d2828700ec033808b16922e64150833502862dac0bd889b06022fec66182348287308c2ad8bc2827b023401d8207187e19bc2fa817b0c1a2dac2418bef17822eb469a83350c0d04be01481330101049617d84ef08621602089c4d51149035e33288a681a70f4445040b596de05ec5a640b38056149a04ec347067e0c142d24093929213544a14077957e158c58840598fe22c42029c12b0e3101260a883c4807315dc2ba84cf0516153a012c3d104f624d2009c5a716310036588800b8aa62c92004c7d7001630a400485a706ed002600485a715dd002e005803b019e032c06b400b8016018c032806700120b9c16a80cb019e00940068375002600e40598d0080730b74173821b14f2286c2e58a908027293c0248d00801b0024005806300ce019406580cf003615e42138577083a066c006801314ad003620e8579084e15dc0cd800d00262a0a006c02505ba0b9c10d85790aee10741718423033600345138a17093611fc26084bf053e0fb45178679145900362bc8577033605ec006820704222a74551849b08b1003616e82e70436105416a8c69106600e4501800d02d2098c5204039883a15e421385770336004a012c2dd05ce086c50f8a7d14a6172c54a4013893611fc25f83a6801b295c54182dd05c612dc55c400b8076002417382d50116002c1aa846908e206cc0da80ad0196033c0ff800d0f6213745798ae506e62b3a006c08b05ba11c40678bf9018e032c16a857505c6052c0a8815300a600946408b11001a0dd45598a9513f6050c51e400d86aa286c5488aaf149e05ec19a871480170b9c213800b0196031c049400b8076022c09580090af20b9c213857705aa107416e841505c6108c0cd802101a602d406780cb018e035c127803901b6052408a85dd0a06132c0ff847f039200f43d8800b15c22bcc54c809d1596288c53f84bf050e00c404681950a8d002e0058a7d13f6287c5618a3d032a01641a6800c80170dcc4fb8a1b14f22a4451c802d011a06541038546801301dc00980cf001201dc009800b007601a4045835705ce109c16e82e30846066c065839b018e088404982330042035c01c80ef01b60a740a48c290fa1035e17382d5035e06d425081fe816b052c0a880da8017002c6148ace816700f40ff407780ee002c0048acf083a0d5c0cd84150af2109c17484a70a522c3c3128a830c1e02cc57980b50aaa2c2a05ac24f04ce09945208ab9027a0ac2059c0770016002456784a70f46132416a819b083a0d5c20a8579084e0ba4294860f05c60edc1da826d083a15cc1d88b1080ef00241c283570af2109c174841d082a15cc0cd80770a0a02cc2538529016a156c2a985f70d520ec459240b5883a0d5c0cd84150af2109c17484a70a52183c16a857305c62bec1db83b504da0ec459340b38aee15d456580b30a9a2b6a059c55b0aa62abc3548ad880ef0d9441b839b06ae15e421382e9083a10540cd8ad5094e14a41da8b210aa62c72009c0091852272a004c3570af215dc0cd801308fe0dbc0cd85770af20d5c009847f0992107420a842705d214a4312800906fe0e0c17382dd0aea01dc4e289e513ba0dac1ce822513720844494853f125d01de0cd85770af20d5c23f84c90c4a0b9c1718423007606cc0f280770296054406d80211a8e02da03bcaf9018e033c5118a9914fe146402c82e080a705440a9826c802700241bf8383094a1284243834d073a004c026807300ea01a44df89c513a227644f089b909620e6c4ee84e50422014c42389e480a70654292827f08c217ec0e04013894a0d7420a84230902118c1b8839d094a128400989d113c20f6c2a989e480270d5c173842705aa066c065808b019e024c0ff802101de06ba004c00b05ce0b5416e800913aa004c2508b030736031c06580cf160e289c5018a9d184a07fc0f6851704162542009c00b00122754034803b06ae066c31281b515060654127808b02560d341738427018e032c5138a0301260164010803901a60034520400b8336126c30d400987020d341ae8af300ee1aa4585848f00a6002452b8847161e0f1c541827f05ce0b741cd839d160e089451382110025002642382dd05c609d414f810b073a0e6c1e48b07033618942508b0309ca211c58784b3144e08cc1018a570d522c2c2928009016a194a004ca270466080c52b805105c6002400580b30bae09cc089812b025e2904131876880a7211c58786a916161494247834d00e617bc1ee8c09183212a41ce8a83160e289c0ca80530422049413a81c10be617d433485d509ca2c0c06b8cbb140504960a6812480ef01dc17382dd05c62ae413b87a100e617bc1ee8b0f18321344373839d160e2a0c1128a2704f2084449242779572107416e857505c6295c099875115060a5413b87d31272207c587853f186624d240fc5770aea133440f4751878e1d4408546258af2) (ReplayFast.packedGroup 6 0x2afc2ab8b24805b2afc02f8059005901861058c7880b30024539825904ae2c941dc8a46805b2c4402f805919722bbc0048a73091201841da8add006e0dd4016406196222afc2b08b2480bf2afc57f812f00be2a2c03080cf05ce0b746128c1080c32bfc57787d7000e06742bc857706f20dcc5888add098a126423f405f95fe2afc0308a5d024e2bbc335805f0be6309c0d2412785ba0b8c0db829509c629740db8aff157e10742118b2707ce0f3c3a5406195fe2afc03083e1025d018655f80cf15562bfc03085f3184e06dc16a82dd06820b9c57781ad024e2c8c10e8209034a0cd44bc41a5801229cc1bc837316222b74675803d1416069458c41ad95fe2afc097c55d164d049e2638767098e0de41b98b11024e2b72030c12f15de12f403081ad083228c41d08b22825f0f8459384bb025e06b459183a5146109de1db8a4684e7131c3b3417982f20efc1e080431a4908c619585c883d307a411840c7818e12344328181116d099e00380a50f8d099600384a100f9000e1b388fb0006221a0e6c86509e2222a063c0c70306062443040c79062063c458407980f220c40c687b680f3060c0c387a4800f1d0c0e68139000e11a423d8175018e01e20dac1d90472088200ac01b0379001e3a181b50e8600540034013864e004a11ac2b3185d052e22281bc805f006c68d4007800e1d3c01741458b46167a003c007046a00ba009c2b319cd001e21e800706aa0d6c00981450779004e0b08013087a0d6400387430296110411a83ef08ae099432f869b030e0a0a132c6d50d8619943704007887a0c0c23b846909fa16345e883b9000d098e31783f31a6108d600a8742846702f410f40159ae20732009c4770ae611a428080150025082e1dc826880f30d541ad80f900f107de14d8d7283db168c6074015802a1e7c3b284f10f15073637581830e1907262d28d228383002417382d5046e07ea01dc237007506ee181833e836b06d46ae86ce836b064438841b38c8a198a0a5c431085e1e2a0a2c46908f604e429c40b59a7602d2088c5a3008903a60ea822b03ed031e1888538816b13f46ad408b862205e203cc43d0789016e29f8bff01c5013e17f82b91af60d1c16b823d0b6100c61788bf0805b333c1d9401b9876115a00ac0150f0e13cc3b1401589da13bc3ac40078fae001c00a83fb07fe1b7200ac01b000e00541bc8373029611c42348355018e032c26f8b4b167a0fec38f817b16da35c40a2870102d22d6200dc02d009e001a00ac1bb00620d5c1aa814b005a01e41aa8357177a2b0c23884690036005406780c701962e5c5a38b390116016c5bc81b517d62e1410387370e62026e15c85c480b70d541ab8b9708e2006c67b81e90e6e179c396862d060230fc6618c8f170900c60a5801b002a022c1ab800706fe2b941aa8079005a052c2388469003600540188b81019e031c5cf8b4f0e6e06d45f584751716081c398403b8652313a018c357000e0dfc0a5803100762e2c016847106ae006c06780cb173e2d0439b81cd03d22fec3964031800e0dfc0a58357019e00c45cf404f87f61df2018c357018e032c018403b800e0dfc016814b06ae00ec2f5860d016a2e7c06580c716822d3c0f48cfe80770d5c003837f029600ec0678b9e80770d5c68480cb168100b600380e906f2026c0a5847108d20d54067802d09ba0cd45cd402d800e11c4234802d09ba00ea016c0150036052c045812b0196031c067800701d20de404d846906aa013c5f7814f17362d2c59e8b6d16b2016c04683cd02f603540b4845d005a04445be85df0366173465a40e98136001c0a5846906ae006c00a83550116032c06780c701d22ce45cb8b4717562fbc0a78b6916aa05a422e8b79036a3584287870081d30d5c1aa80cf066a2e5a04dc09b016b033c0a5409b800e0dcc1bf847108d20d5c04d833509ba2e7a04dc09b000e0dfc1b983571722013c5cf409b8296032c063800706fe0dcc1ab809b009e00c65a783571682023401884690696006c00a808b17de053c5b88b5d01d2015c06a816908ba17645c085af036a358435a409b86fe0dcc238846906ae13745d8404f8296006c0a7847106aa334201dc35500760dcc1bc8bae80770d5c1aa8bb106fe2eaa017c6b90969001e238846909be001c0a58355009e00bc01d8bbe805f052c00a801b06aa013c06380cb000e0024234847106ae01e45f5802f011606cc0da80ad06ea2e345a184bd16a20234375866f02d22dcc0a28b5e809f00540038009003611a4238835506ae01e45f5802f0296022c0d981b5015a2f1c5c484b10dd6032c0638b3f169a05a40468b5b0cde051405a402f82960d5c1aa81bb009e033c5ce400788e211a41ab802f000e137c5e3400786ae00bc5bf8355177600dc00a801b0296022c09584710196033c0638b3f173a2d340f48cf7011a179c2f5862d0b9e30fc04d8b8902d2323c0e68b5b04ea080c0a2800716dd00be0a58355005e06ec027c0cf17420dd45cc402f88e211a426f80150036052c045812b08e20d5c1aa80cb018e013c1ba879916f62d24017808d03d233dc2f385eb0c5a173c61f809b170e2d5c64781cd028a09d4101800716d5013e238801b06aa2efc5c18b4316a200dc04681e91a12013c2f58b8d0b9e18340e6809b04060e34386414b86aa0d5c0a581af037711c435e41af8a3e))))) (q (q (q (ReplayFast.packedGroup 6 0x105c11e84fd1af901e603d8d2b08f211cc1958513064e11f43a4872f0e66141c03c407b80f61c84381847908e611ac23e818304f901ee23c846b016901e62a78bce80e710841d183e280d708146b940698ae207542838096803f10fc045401980d20cac3a4847d00d20cac19384730a9e01cc03583290626067400c801f00f20ae4090807b0e12113439786bf0a82041c5b18207041205f203dc7090d7e15040838b6680f3066c03482cd00d606841348709020603fc2af407380d20c9c399406b8e1201a4195874900d20ca4397807300f21dbc0c3818300d61b1203cc15f00d20c9c18987330ae2090c249872a80e701a419386ab00e61dac68d876e80e701a419383130d5611340af807900e6060c68d8d710de101ce3ae80730ee501e630a86ab00f20a8c68d86d880f31dcc0c386c880ef0754625407383aa01c617985e480d735c43764069801201a4031c06300cd01a603487470e5613bc3a2406980022fdc18180678dd21c240c1873e80cb1a8435286010b7e1784162833680c705842b9831117ed018618a812c80bf14dc5ed4039844200e410d405d82a62ca202cc10d054a151418e8be280af091415a826c80a3239c4cb80510312264202ac2290d1901464738d711022061c4cb402380461672026c1d9036a08e410d8bf504ca07e2024c531055a0b9201ec5370afe102a011c4c7181a139c0114007800e030201cc00700f900de00380fc806b001c0804033800e351a016c00703a100a60038c66804b001c2994023800e162a010c0070041003647f82fb1165002e03c858910c900262d3800909c22c42004c00d15fe00d401280391516002c57780231646003457f837900aa28c40048a73091206a40648aaa8047002c577800d15fe15dc20e85750846008c545869d001a00d457f4023806a0de4139400d80162bbc0048a73091200942bb8575001a00e4545802913ce00b41ba8add019e00f45558b190a3600cc3418275194217cc613802304ed00ce0048a7315562c640f582e705aa07ec54582dd164608741048950805b00a44f38025001a00e4545800914e612240058aef0ece131c59181a900aa2aac0628a308053002c577837d0fad003659387d700162bbc2698375001a2b72005c0370016324c588400d876a0032011c00914e600cc2bb8573034e008c1278c771649002e0168aff006e00a459383b5001500de3eb8add001229cc2708b110706279c1cd8b230196282c01b84d11516033c5558519041207a201bc069005a2bfc0658a0b001229cc01b834d032617bc1ce8a5d1462015c0248a4701aa02342db85ed1a12033c5554049829e0092016c029164e107416e82e308460fbc0168add009229741f383cf02162a2c14f827f13260dfc1c08b110d4e279a024c02d15ba00a459380250ab22c4461a8a8b097601241c089e7073a033c0658a311556176c5054049800e00a459385591622130c2bc857700921ce423f4049892e155459240358ab22c9a016c029164e324c2ac8b10805300a45888847099a10542118c9319020ef2014c3e114ba00944238aff0052279c0e78a8b096201743eb837f15ba0e6c01e839d16462c6451884e50a2a0844087402987c22974012884715fe0024539802900a204d41c280810b8218b401c84e3151609d40df4025804a2afc01684ad164e155c2ae8b25025e2bfa016cabf001215dc16a85730aea0b8c58880770ac21fc457f8b250a9e118c0304025806a0124577810b004a2c4403b87f107b62bfa012c035033a0124577862509a2009455f800914e600b44f3802905ba0b8c24b8499164a2b7467485ed0c6a056c57f8c310bde0a62024c007006a06742bc857700922c44262804d08fd01261b28035157e0024539802d13ce00a42bb841d05ba15d4171842306fa12240248a5d0532034c2e18c270d3a01640d34049806a0a4c3f8403584ea2afc0048a73005a279c01482dd0aea0b8c5458297052a0f845778ca10be617e461385c719d203645928aff00b20f7c0d38c8509122c42012cabf001229cc01689e700520b742ba82e3004a09d4024803515160a5408f807315de32842f985f9184e171c67480d9164a2bfc64280590bd22c4201ac025001229cc01689e7005215e42bb8075038e2bbc01a804d06c62c42026cabf001229cc01682d505c6125c24c826b164a0ddc12c893080930b74171829700e20a62012cabf083a108c024807500e22bbc52e804d164e0fb4012404d8aee15d426b404980922c9c02684e315dd01360248b2715162afc2bc8575097a01342fc816d19ba080c52e806b1462084459184c70a25013654584bd00922c9c55f800914e600b44f380290aee15d42e3863501b22bfc0268b2519d2179c316816d19ba297403583df1462154410884c7164501361da84ad15ba1eac58840499516013455f800914e600b44f3802904f202142f985f9184e18f46748b2500be01cc57780490971017e55f800914e600b44f380291516013404285f90b8e2974099807a8093279c1e58377076a2bfa016cabf05ce0b7417180cf155600b4031806700ca28c410d8a8b14ba0a5410380ea805b017c0168127082a108c09781a5193e01220d2c57705ba15d41718297052a1304336412f801215dc16a857305c604ba093c02d00be002416a85770ae60b8c093812f8416182a093c4ad164e) (ReplayFast.packedGroup 6 0xd341a9835118060254093815f030e1b4c217810a824f300c04a8445069a0d4438b842f0335048608087410dbe061c3924101824200fc3a0802301f211142b8835306a22f443bf8c870e4a10b40af810082431d04011818917a61c92048c0910241043e04a8176820719443af864103250246279875e807f008c009803f01221e6c3c6879d0e3a10fc03d877b030a2f4c36d403d8a96049c236401f820600f400f40918026008c01f8091021e04b63bf81890e49043e39281871ae21b7a048c0910046043c21f807b1ae21b8c0c38728821f008c087818903220c44099410f821e061c389412787460fb2048c013004600fc3c98791024e02443bc41278046041e21f816c807f00fc3c7878309da05143a7875a8123062438d403f807e10c42b7835306a202440af84470312188c35181870c5e041c09c876c820f054c6ac874f0269041621e84310e9e05cc04a812681231c5c39184ed028a1d3c38740738b5a167201fc79d0e3a00fc3bd8317087a04e409d87710ebe02043cb403f825e114419583030aea058421e83ab027203cc0ba8c87180a10ac3b886db01ba024429882af006a34f412082430eea152c236811f053e00fc03940759ab208a431b40238dfe008c21786fa80471bfc01184450ae20d4c1a886e502be0c9431186b1030e165435b853b00261bf46a286310de5008e00986fd0e0e114403a86f50046056c38240238e0e004c37e845100ea1bd401186ff0dca111c0af835306a215bc080c6510cba115a011c6ff085a10c4011870480eb06843724013820e1b940838075002605f43834013820e069437a832b02be01d437f844300260d4c1a8812d020a043437982b702ca1c142b781010ca214ec34c8ce70c5e1bba096c107034a1bd403a86ff0886004c096856f0e0a168c0b28afd029a296a0d2c1070dfe062408386e48343062437f4075820e1b9408386ff00ea062437a4075820e1bfc1a9834f00ea068410a4075820e1bfc2188705060a004c327861900ea1c1c19585a31af6342c37286ef00b21bca03ac107069e01d437241a18dfe10c4382842d0a7e1c1c0b6c453004504861a6835102421a22083c0131ae22f4c60f8d89020e04bc3c4842f0f3504be21884350f09041e04a834d06a60d44083879b0f0a1c743af856f02be112c27986510c820e52083c09506a60d44221812f02be05b42b781890ca21904083416d83121dfa08cc1150232019a097c725012a02a4093c34d06a2042638781270e2d041e1a683510eaa064c3bb4013820e1adc36d8013085e1b4a009c6db08860d4c1a780130a76085409786df06a20d4c0848648825f04bc37186db087e114c011819c821315bc08440138db6004c36f812f0dc605b42d1819d8d9a062435d416d8db61aec6c7832b03121b32009c0130d9615bc36d844306a60d3c0ce83d5021a1aea009c56f0db6110c1a9835102da041435d815f0312188c36686a3002618bc363419d86a60d443248109821218820b6c6db088604b4084c15f0d75041e0b681090dca05b40848107033a067e0c88712833b0424221834d06a21c5c21e842f180a02540cdc45703660e420b6c10702da061c1a7835308860f5432486430322066c38b8c03012a2f44188843f069e0d4c22183d50c92190c1a68351085e0e54275858d18de0ee45648ac50259066e1a683510e4a1c4c21e84310e9e301438b870f012a064e279839482db061c372415b8876008a083c6ff02b61e7438e815f030a112c08481070ef6192421e8c8701ba301404a8303065604e43b8874f0ebe1e140b6879b0b4605940918c0d068a0a8429784eb044e1d5a0b6c56f02d9056e2248571069e1c740af810900ea04b2097c15b058e04ba0bec6e502be056a080c353069e04020b7c39906d105b621a812c82d713542b2415b8ae20d4c1a78351089214fc32541539ae21b4a0a2c34d06a210d41c78d58825b0d4c1a7812c826b04e43a94101820233e2099c1750d7504be1a9834f0a7e350c2248566825b040432483d4824f356427981218d4219141ca401984720062087c6cd17a61bd2085c40d072101d603a8c070d5a077a083c353069e04241ea410186a20d4c3104075880e101429f83d2807f0eac01f836907da024403a802080fb03b4033404d886234a468d401980320132011c019004501ee00c807c80cf00641334037803200da01ac019006900ce00c8032805b0064016402580320092010c0190041018e2d68ba48033018c03d8067003202a4031819f0336328c00c406380c601ee39a870903121cfa031c227047608f403187450e561d1c397870905f6075439e820d0d321a845eb86011aea1a5c3a4809900f61ba207ec2fb1ab213cc69640eb81ba0f0203dc161060601ea018c2ad00610366680816a81ab10c429885690c5d034e18885d2819303740b7404d865a076410d81c30ae60c3c026803302c618ea026c30f0ae60cb40ec82d304960132003c32d000d0316056874c80e7106c039405f8802017a01ec43b007903062228d54816b0dec0a94097864e08d2028c05110f902360f781e681170cb414240858586084a00ec1630039001e2cb8006810308bc347407d88a2008e182832b0b46008c0a2407b833e06842ba832b05d501e62b9867a80c701e4031833b003234ec0334079860a15cc23c846b033e068403c82eb068a)) (q (ReplayFast.packedGroup 6 0xaa41218531020634f200ec17d0606058419585750e9e00741d5843d02ee036c01e8066818705e406187d882f3030c0a2c187113d030e0cd80c302f22012061c19b0382064c3dc81830f4e06942b9843f1b2a300c69d87e509e206a422781830f4e028404a8445085e115c102865f0d62190c6b98393018614141c38d8d028a00820d2c19b0326111440181a50fca06a433241a58326066c3dc81830e9e1e9a0c9c19b0382061c0c6883303de34ec45584f1180602540b08445085e069422b865f0c860e4c1c3819283df066c0c38445119a07bc45581a50cc907be0c3819b031a1d3c41941c19002061c465419b838208244158719085e07bc2b98c031a7602543fb84f104161a043218393070e066a105c22b09e2081a0f7c1c1041220ac38c8023105a07bc3fb820183aa08ac100812484131114217820902961ac432381c708ad08260e087de83bb19940e3c3fb0fad07060c381c70e32008c0ee890f0e3234ec45e822b09e2300c04a81c1040a1a1c103c4e90fad081621786470c4e35a20eec187121e24443a788bd03ba075411582018d4218040878696838f071c22281870e3210bc69d82010296141c35786b10b7a191c01a86f908ad08060c388a4838f11140c38719085e071c0a585070d5e1ac42de8647006a115c3a786f8838f061c48684450e32071c3a78665117107be3a7871883db0fec22b41eb888a006c2c841e9887e01ea0f3c3fd0f9507764888d59117907464868d591171071e1fe87c883830ff43e641bf805e23020dec3fb07fa1f020d9c2fd0365025e195809683670bdc41a41ad89da13c445d4097812e0acc673850d06bd06a61fe83fb0ff906961fe87b882f3061c4674047808e05e201ec4210079068622782d8811b15bc046406585de01920a3c315062e2312091c4ed0d1101b621f80558b56048a01ac4f10349008e01a81910312009c3e187b900aa1f2c01187cd00da11146ac80750cca1a642ae85f080471f2c01187bd054e01d4036c74f0f6d01563e187b91a761edc02a87cd088a1f24278806c80ab1ee40d087bd1a761edc11481d505de300c04a87c3054e01543e4862909e20c2a02ac2ef00a901d6178807482030bec11585b2806b051c013803500463644080818711da23d41fe8665034f1d3c45841019b22205440d81a70cca1d3c3f54035828e009c6018bd1014206846c880350202061c46188ed11ee10bc22b865d17ae06f44794101834236443fd881d0b5606a201ac3ef075600d408f8100835334ec3f58d5b09d6080440c41a19a76300c1888573089e0cbc2a5846d003a019c1b6811f1915051e0a381a10316061c46f82a90b5a23b447a88f309da1d3c23282bd1769068640a87fb101e206c01387bf02be06820a3c147030e062c6018d3b118623b404a88b107fa10bc47984f1045606b422b84090726190c34081a8835b198c2de81a989d223aa0a3c8150ff610bc01387bf1a76111c3f5881909e208ac0a38457034f0fec40941478cc616f427488128247356c091849d028e13f20d2c22b0a4106862b7831b0e9e04e43f5880703aa356417d8c72833f237c0cec3fd005f1114017419b82c21a120cac329046e076418081c103f6119c17541478af20e22072cc2901ca07ea025c149028e012c09741938ae6064a04bc54b012d064e21d8c7481b715d40ca402985be036c014417d88a211b20bcc817077616320a9c42502a505b60ee81fc82c710c4217882482a7108c29682ea80bf10ec02f414582c6142201ec11f08a200f209dc1b91a4a0d8209ac3ab07c904be08d812e8267141429d8230825f045c01040138b72004a02bc30700ad04b6186852a824f31f434b41218a7601ca04dc237013502ae07a80ab0f29004e0098460821713542b5410986ba0e42082c2610207037463640918a82238a018c531006100fe19581ec80470cbc2a580728027004c3a081830e15004e01186ff002600fc3c683f90db635c43bd81050f361e140978d89183e0254048407388a601ca01fc0230dfe10f4081879d0aea058400983ef07561144215810901f20d840dc84a3007e041463c83e302f20b341d185a08213008c00981090db5040e011871d0046113408586db020a040c3cd41058046042c08286da8217008c009810987fe1e0201fc0230dfe004c1f7803e8207008c37f815f1b1202542b780230dfe0d341a9835101521e140978102820b2f4c37f40238046004c1fd86f682030db41f240238046004c08083fd0dbe35c4096410197a6004c1fd83fd0da1008e009802307fa04e4218856f06a60d44363862f0d321aec0af82ca8047004c0118d710eee008c0c4871680471154218856f069a0d4c1a880230ca2190408240238046057c08041059b160e42080cc1f0e1d00fe07b80ef1ac2019c08d808702ad008e27981448027004c011803f0e82040408581210212049c08286c1061a34da082c109024e1b4c21884450ae20d4c1a88d590d3219440af8104824f10c4222857106a60d44082815f0312194434c817505da0c3418185810eaa13cc3bb4109821203e40ce4109886211142b8835306a204240af86510d32054c6ac81330372049a099c3bb06c2049e3a786c0824304840c3810988620d341a88177012a02a40844121830e067a085c71b0312061c3bc8d710dad0406080803f0e82008c09084450ae2) (ReplayFast.packedGroup 6 0x16d40e9802480071f7401080c7000623ea03ac23903b20312001c075183e000a03ac99f062e000c4b2899f135226ac04080831315008649f88a300fa031c3ee8075129200840ec8239018a02ca010c58f0b52119412d80db01ae2e9418c894b05e210d409181f71a2e1a642828bd701c614ec01080cd1ac1008615086550522085c19680bd16a608940bd8b770232047408a828f017e1b9c010840f01ea05ca03ac07d018e1f7407e898300fe26bc12d807512d103f6226894b05e211bc49540bb81760082079c23903b22fd40fc863901a1031e06387dc81b7060442a40d7845e2472063cbd30165027e01980d080fb01f449f409787520fbc1eb407d812e01f203fc74f00fd025e45181810e9e215203ec94d00fa027c04b8909012e25a44c1807d135e096c3ee807582be07541148315086a15bc17780750d1203f40c086990d42222c30e860104a2361c063898c812f01f404f809681a7021c010409780fa096c2328096818f02546b040978b5a08fc0698ba480fb025c03e4025861e009204bc8a3030234ec42a407d8fba01f44848bd300ff0604445407d80fa1f7427a807f17a6223203fc07f17a6219203fc85509e208bc33e8511017a0cc403f85ff012d01fe2b98161087e300c5e88be50622025407685e103a6088417582250432093203ec4f500fe01f441e407f8fba10fc6018be5012a01f445b88c911ae0bbc2788d870bfe18a4156807e80fb1f7403e8bd310f621bc06381cd045e0bbc153807f0c5616f4274888280fb21546018bd100fa046405d823f01a6024c2708b6502f62d12069c22d125502de0ed80b68187065c0cc861c8173077c29f83f70d5a16ec0b5408f89aa1472045c0cd174902162a082a500f6090c699407b85ea1792036c30f0b1a102c020405d8a9206bc02e40558a8a0352029c53b010900f621d8288803f007c0a240358606348a012c1fb04be163200fc191003d008e1598cc0803f0094011801f0272014a00fc03500a6041c0068035003e110c1fa8187007a0fd4221818701ad00f621788bb115a00f445c401f830e22d400f890309e2041c4828d590d460ff40bc402788a6056a012c0250e9e009a012c035001a1c9c3a78024807b34c41644025847a00fc0c3818d085e007c41f884108860fd46988024806b064401a8187115100d60118187006a1114217805507ea115c32e8bd700790156006842f00d900d60c38053001a00d41818445085e229445083f508ae197432f866117ae17fc2dd814b112a08ec6918bd50b4a300c449809500a901b60ce88e280ab13c444b82f30a7e350c32c82af04aa0b1428c81f2806b0c9c69d823d006900960d9820c8047061c44d401f830e00660c6883a801b003400587d8801b061c44f800b80321ed40c48019001a007c00587d5060a168c691400b801a007c04f801f001a002c33880228017006400f8183088e1ecc03681dd0015007e03d801f004e34ec21f816100a9007e03d80190d261f8c006801f001a08ec69d80bd180602546ca843f02c20c146b68573011607140f0802501a613ac27e808f07de0eac6cc408f840a1ac46b98505000f03cc003407b803201ec01381891036111c3a787eb0cca0fec44e407b801a0ca411d80350d2501b66a5800c806b169460a40198322006401a818711be01ec217800d07fa0aa4479819f11ee352c04f867d1162300c29d87d709e2025426a82050d2215aa00cc19100da01ec01a800d07fa006421785ad0a6a364422b406d8322197c0c3807b006a1a6c006806d003223d2036cd59034d00660b080bd0ce20064036407b806a009a01ecd1b1131007e11d83290376007c15f403580a6061c01a8023001900d600683290476305401e81e9085e00d40e1811f0172087c10d850505be0a7c29d81bd03d622a201ec00d0ce2169201ac30302ee03cc033402384760ca40dd8139057d007605e8018801b008c061803503d2007400687ff1046209401e82010fd900f63a78034801b008c061803503d200740c388c511fa23fc3a788b3001a13bc09286a10c02023a01ac01d006a1f0c0c187ac806b06340c38838803b030c011801d007a1ee40c187a7006a07a4401403582c20eac21e81390e9e05dc06d87f9006a1f9201ec18d030e20cc01e81e9119900f60b083ab087a04e43a7817701b622fc4558035812a0e1c01e401d81861144011815b003a10bc0118719006a1f2c3e484ed02721d3c0bb87bb0f6e025429881d5045613ea01ac7190272008c061801d0e3200d4190815f065601ec3f040978d02081a03dc42f00f613b43a780970fce05dc17d8125012a358a04bc74f09da10bc17b862f0a621a7c35086130c02025c0668176812f06ec150808f0fd2090c082407b8ade204440582f704860a9431785311a7a1a6406e861d0f2a075405487f2806b0cac2ba854b02fa025c282807b105220343a787f509e200d417986810bfe023e0878d5e80f71414217807b02021d3c3e7407b8ade0c840af830302c2202c17b862f0d321d3c3f981d50c3a0904175808f02ed00f629881e2803b030c011818d030e007403d843f105d00760298139030e008c00e805303ce243446d874f035a22ec179810f040a180c6af401d8046030c0c38053003a04e4217810309da0ff43a7803d1ab21a8c0bcc10f040900f6457803d1159040e47388d9007b))) (q (q (ReplayFast.packedGroup 6 0x17c45e867f117222d423a83f3002a005a035c13900d6002c0c18447108a1f5c1f8807b10ad01ae035818310b101ae09c806b005601b60b282b90e4d01ae03585ab0cb501ae39382b90a6e102c21480e106120b5c04e800f8162003a034c1d111f9003e02f80ff081614dc0aa826f001e34d202ec8a500d2224a027c54900ba06bc05a8150803300640c381830f5d006600c87c48017002c1e188a1030e060c035806d10a603dc6b080a5009e12146b082b900f101b64508187030601ac6c1885280d704e43d7400b8786023400582b905fe023c035823d010a121419f406b811e01ac00582b905fe1694036406b80160cac6bd8bf9080203fc035408f80be002a046c3c3113e0234006406d9af60b5c036408d83060ae442880ef01ee358405080a500ce04bc0438154810b08f41a3406d880203fc03640838112034a037c1d50456049c0924069824a229a020c01f1041005e020801700d20bfc218806f0306020c038823d015a219c5fc832b10ea142c017408380de060c2238d7110ba142c438807b886234c40924079819a06ea037c2b905fe01bc4558071047a02b44608bf910660b5c19588cf1a72346a037c7d711960fec218812509de135435086a30b7a191c2918457044e11145fc832b119d01b62ee8bde80d301040348189031e020c41940699186060c0364017808201bc00b88cd030635c4439401780f60ae400b81831b0601e40c18d830572059443a84471a3615043568c0700be038443682d7021a01a404e407b80f6360c4198433057205944678429037d01be020806f0312060c4be8d8310d101be46188cd031e01ba03dc8cd07e6017c46340798852219a037cd831065010602087f9030e22fa020c01f0f72060c020401b8036077a036c13910d101ae19e80cf02b101a607f85370876102c1378d35015e036404b83c480c30fcc21c40538e9e1f9a020c1390f4d00861798321004100962d2804480430754277856f0042094404680be804315bc6b582530ba207c2008c2cf1951003e008800f0251000e0008003047a08ec113825b129624744998945125610d40ea853109f6025404c817710a9000e001812b0042000401285ad05822ed4029804109da23ec0c2899e80a7268c0c28908804b009449f4041934a06144854039966a05045e54021844e000401c823909d6008201cc00108c900864a5893f126601844954007814e083a000c0071a76036c0038003047a1f74000834705720112000c0030fba000415c8007002f08f40294001800e01a4053830f00061f74038823d0042076419480bd036a132c00b8399073e00040208195082e1632000c1d90ae613ac27b85870072000462680788043000c03487dd018e01ac4a48003000e0c3c3ee80711a7608f406386951146001c226802110de25d44b8807b03a610ec0364021864a15c40038d750d5624dc037885512660bd4152843b004101ae003830f00e234ec2c38585129213ac04a806b12fe21bc464897512e2035c21b844d064a150417a82430b2a037c35589810bc603242bf406b8d2a228c283844d1aea1ab430b8085012601aa034c007061e031400380030fba08f4063808f19920ce4003823d199207f430781a305420c3c0ff80711a76024c27080e501c62524283886f119225c417a806881cb0c3c0448087069205240a7858d082200a2071c0d107420e745e28b3704e22f22047c4eb0b0e161404740858646215449b80851265023e4a487dd0006031c0038d3b0d2a08f41878071011e21bc464897501ae25c422683250a820bd42f282430b2a074c06f86ab03f203944c08611034619d4609408f9146141c6ba86af0b7a023c4a140c781c6031a020c23d03b20102071c007047a00fc4a640c5817a03ca038c23d198500f612480f1199900961558932800f252448e8025007a0c146b682a1047600fc0038cc3065211d449b894d0a820314356861700e1031607188a280e324dc4a6831f0a8201bc14081b700e2074c6a84053860a116c19f403d923a24ac0ea803d004a001c02982b902ca136c6c18937129a21542b8845f02ba0be4040c6ab083e16d201ec03d00a72474029892a80d325d42a0806912e1014e0128081007e001c02982b701890206012808100a7001c012830502ca014c661891d125603160ea894d00e3228c499893702be11340384053923a014c49540698486057c22681f501c6037c2f2852f0d5626040e9861102a6100421d80eb04b9014e012805301fa089c0b2806880df24cc121893680d307540038bd310aa0be407a84f10132031403785fd089a01a447240f581ea262a029c91d125600940038bd3064e03f411381d50a0e0c8c34a885505f2014c2fe80c5128903f601281651299035e4b882a512e9001e2c18139000d00f601282b3048a00f2003c91d004a035c1828d6d000e0afa07ac8fb135a26540af844d0bc9001e3ee800701b7228c0bf8854800f035c06d8505004a0c1411d8d95000d036e012823b007e25344a284f1114635cc35785bd011e1f5a06bc8a3123a1f740bf80d710aa036c4a685071255036e6018095129a35cc355892b126617fc1798d5f09e2251206bc1110049031617c8d78817f08ac3594025804a24fa029c57117ae181430e80530b25020619e804480ff0fdc085407d866602ca012c8a30666061400140218c22) (ReplayFast.packedGroup 6 0x106004891c807f00244a5403180122202017c009129900ae0048948804f00244d34025801225b2010c00913490076004807d1102007400488f1000226944c489a10042263c02c8bfd0c29008600489a100120cbc4c48001134a14c4039853b17e61a7c2dd89a3133a0fdc0b5401d801201f4440898900022684478897b064200244d386331349006e065863e8033057c01040178012215200ac0091145004e00480248023002449f400f801224da006c0090089002e5f986770d3100260078009001a004400988270082002c22380190e9e1fbc0d886648027002c0c1800f088e002400887270026202440687a907e6199402940138016002400780110086111c13187e0801f003c0138009001a00443ed800900221f6400880090fc610bc00d800a801f0024005818900221f52005c00900221ed2004c7d7002a002c6a580150056003c0c1800b065608f45fc889707f6002c11e830106560cfc150803f001e005c00484d51a2a00fc4534009801e0bd41fd800b047a0c04195833f054200fc02e815d0012239c121831b121a15bc2988bf301aa182434c869f0a7a150c07380c30c3a184c2dd81d71aca15b433384890025005e1fd800f1196135468a88cc802b1f5c007800b002a005c00e830100ba026c0e48183121e23a401888dc803b014400bc015002e002c0ec823917f60a84194805d088a003c21983fb0306044c22b86610b7615ac29d853f012202f422785991865005e2228015001e10cc1fd802f08ae197c34d801d02ce002c0c78183002e237c5f98be100f203fc2978056803b003c219802f0016003c0c78183003a237a00ac015001e060c45440318306240426a83fb08660bd4152824300aa241c21d8401075600c4297856d0d161a4430886430c8e098422b80dd02d2102408483be806310ec1e0804707790056018800b00ba003c0c183fb001e10cc00a88e7009a23f2018c051001e0fec0184051801e059c0c1805e806310cc0c7818311e600c4461404d885e0fec017400f801600ac11e830100ce002c015805d001e0144032823d111e10c4026832b17f221e46c086a30c8e20fc22381ed1109013644785a511220d1c02682b910f1003e015800b060208f40078067805a02a40b880ab00930344076801f0175003e005802b00ba212c4288067005601a42988d81001e13b4026869f0d4216ec2de885b10a60124427406980ca2162033c065001600ac11e806706562fe442440678b4a0d1c15c884880cb002c0158d3b00ca10bc033800b00ba212c0e3802e80cf002c0158d3b047a00fc42d4065801634ec428402b8016307c01540618e32160a020c00d0081017618080708087058c3ee400983ca002200fc0a3016d0046095801e8017002400581831125002e0088d71108a002602e81830012017422380111ae20eb402140098022009c02e8183001200446b883ad00c10026008805d0016060c270843b001235c4424885710b60eb442784d500ca214c2008af110a20684217811d005e212a032c4d5060a077c05c807f0d5e14bc42585bd0b1a330c275813c80ab0fec2218d4f00a9017645280111ae20174032882f114e22540378099113d01960328027002101261fd804880bb00446b88065047600fc417805d114e1a8c277889f0132071c1024065914a019c03488a900ba019444a4067802208ec03485a5115200443268067114e013444c406980d2229200ac445002a06fa034c8a900d200440e38d71105e2254219803080d300446b88069086620ba034c01104760c144548cc3038e00bc44c40678016225a032cc01029500f601e8d6c8037111c1f9801a80c3091c021403d85a200f2024c4d50aca04cc28e404390ae01ec42c403d817a347a018c445002900460088031007a0fec4ae403d8022002c018895300562f4c4b18d810d46191c458844712be10bc22b4031805600c40248043002200f403086648093004449e4043805600445e98940807b110c22388ee8023062404087d70022002c45688bb1b021a8c323802b116610bc1fd84570092111429d88bd0ce601ca008c011005600c607c81b918f6010c09d4011805603e40088081006231ec04a81890016241446a83eb055a3564032822f120500c60c4802b02ea0b340408011085e01a4005803107e6229c09080488063110c46d83f30cc90046008818911f10046040800b002206240a3834311a623fc01888c480230204015800b031203e41a188d311fe0fcc007804911c214ec0ba8c7b007a046403381c3002101a60c4802b01f22f4c63d85a908ca01ac034869917ae021448780c11205021611784ef011501a6092806880d701ac47f408197a600aa01ec115007901fe02c838b00a901e603c88d1030621da03cc189031e20d202ac2a50a8a01fa018c2290061003e1f982a500a9002e393800b085a2f9421782db06ce0ae407f840b0a6e10a4070826f05ae003c5fc406d8272062a005c139001501ae48688f509e208bc045405f91ee063c421400b801600aa00bc8f5031e2102005c72700d6229403580171126002c03c844300f5005e09c806b002e01b4453401780d6002c03c805f002e229a03cc3f10fad005e1278475002e075400582b900d601e441f890f02ba0be42b88323010212aa03cc06b049e11d40058443002e0054454405f857201ac12788bb02ca)) (q (ReplayFast.packedGroup 5 0xac001800100ce1194004873b17450026015822b0085001e026800700021194033800b00060084004800b80220134001800101661d8400b80690166001c000800b0026003c029805100aa01642b782fd00660c7430f82430d32009400c861c801f0114059800b0026003c00580b3004e090c00b802b0cae1a642b782f900d2005418e861f0c3a00bc00cc1d30035002e00b8019000e0104000804303aa003c022800b007d006600080b30086001c0158003056e00740208045007e006429884ef0915006e00180bd0a22347a00cc003068e0054000803f0056006c2d2804106560cfc17f8045054a006400780130085002e17e815d0ade002a002cbcd166a2c0c002813f003e04dc01c8bb316c20a3420185a50b5a0f640b78230803f04c45ba40119ae20132001c0030272007c00880b2803f00ac00181390002007c101802d006a03fc0188023034600da018c203005a000c01a82b901fe007c17f8139005601a40008041007e003c00b80370636068c2488030806f010401f80e9002d00d6001813900c100ce003805917e635c4422401984560062018c2fd0ade01dc32b402d803e08fa011c2ff0045009e000803e8027009c0a180010025009e0138329047630543268060804f009c11d859b005a0a2c119402d804e08ec2cd803c804f0004013803e805305fc00a40278052059c01382b700c100a60148035002d00a62bd867d0b49009e11d832d0cfa0272010c00100c5007e0018007047a01b200ec22b0081004611d8042801b00042d6400980220104117802a800f002400680b3000e006e11e8301067e0cac0008412801b04b401680a9061a01240b84007800e006c0108001005232cc00e805d001a072c00f40218002352c03a85a5001a01f402f803100ca008402b805b004d00a600d80090052076405e803b04360cb415d4029800e006c00e805d005100763a7801c80531f5c023802b002a011403f800e803f169422983b0803702b415c80b2801308f400180ad0165001e00f801b0292053408b80090052001c61484e1009d001e0008149025e045c08d8033000e047402581fd093e05b418082ba800f0c1c00381ab09f203ea004c01f003604bc09680088037006c00f840102ae01bc1b6803680df100409a404f809e1f5a014c36d073a027a00dc01f010e020c0a780ef0006032c1d78089010e35fc01482cf003607fa004c23d0165000e004800280030024000406b8012024a034c0090d29019e004825a80cb00244d0405f801223c202cc00912ad015e004898880ab00244ad4053801225aa028c009116d013600487dc808f00244a34045801224ca021c0091255) (q (ReplayFast.packedGroup 1 0x400185a508ca01ac5e64003801202f400183310a2213fc33e822304420b4400084650012001c09584e1005600346b681cf0e760012004c04109c2) (ReplayFast.packedGroup 0 0x1874f0001000e00b8029000d0006000806709c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19001 : (runProg 6 (evenMask 217) (s19001,get4 s19001 0) p19001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h72 h79 h80 h84 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u102 := (R u104 (R u103 (R u72 Z2060 72) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2063 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2065 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2066 72) 103) 104)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4975 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,Z6078,Z1147,Z1147⟩,(R u106 Z2272 106),Z3531⟩,⟨⟨(R Z165 u20 20),(R Z5143 u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1382,Z6426,Z1382,Z1382⟩,Z2522,Z3827⟩,⟨⟨(R u106 Z503 106),(R (R Z5284 u79 79) u102 102),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1528 93),Z6654,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2785 u102 102),(R Z4172 u112 112)⟩,⟨⟨(R u16 Z780 16),(R Z5572 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1833,Z7533,Z1833,Z1833⟩,(R Z3182 u64 64),(R (R Z4571 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5023 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1198,Z6142,Z1198,Z1198⟩,(R u109 Z2322 109),Z3593⟩,⟨⟨(R u72 Z275 72),(R (R (R Z5202 u20 20) u79 79) u84 84),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1413,Z6478,Z1413,Z1413⟩,(R u113 Z2555 113),Z3877⟩,⟨⟨(R Z559 u79 79),(R (R Z5325 u20 20) u84 84),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1567 29),Z6696,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4238 u79 79) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5738 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z7667,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,Z3263,(R Z4904 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5071 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,Z6212,Z1254,Z1254⟩,Z2382,Z3671⟩,⟨⟨(R u103 Z345 103),(R Z5223 u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6534,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u113 Z2603 113),Z4063⟩,⟨⟨(R u16 Z583 16),(R (R Z5371 u20 20) u84 84),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1654,Z7003,Z1654,Z1654⟩,(R u60 Z3006 60),(R (R (R Z4295 u20 20) u84 84) u112 112)⟩,⟨⟨Z962,Z5974,Z962,Z962⟩,⟨(R u106 Z2185 106),Z7749,(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3351,(R (R Z4927 u79 79) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5091,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z6354,Z1330,Z1330⟩,(R u49 Z2505 49),Z3760⟩,⟨⟨Z462,(R (R Z5249 u79 79) u102 102),Z462,Z462⟩,⟨(R u93 Z1494 93),Z6576,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z4116⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5459 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1736 u42 42),Z7278,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u60 Z3067 60),(R Z4354 u120 120)⟩,⟨⟨(R u93 Z1083 93),Z6020,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2235,Z3427,(R (R Z4950 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4982 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1155,Z6090,Z1155,Z1155⟩,(R u45 Z2303 45),Z3545⟩,⟨⟨(R u72 Z178 72),(R Z5163 u102 102),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1394,Z6442,Z1394,Z1394⟩,(R u49 Z2526 49),Z3854⟩,⟨⟨Z519,(R (R (R Z5303 u79 79) u112 112) u120 120),Z519,Z519⟩,⟨(R u93 Z1532 93),Z6662,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2810 u39 39),(R (R (R Z4190 u20 20) u79 79) u84 84)⟩,⟨⟨(R u16 Z787 16),(R Z5603 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7598,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z3207,(R Z4615 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5052 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,Z6150,Z1203,Z1203⟩,(R u109 Z2326 109),Z3615⟩,⟨⟨(R u72 Z287 72),(R (R (R Z5207 u20 20) u79 79) u84 84),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u60 Z1423 60),(R Z6490 u64 64),(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2575,Z3881⟩,⟨⟨(R Z564 u79 79),(R (R Z5334 u20 20) u84 84),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1581 93),Z6839,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2933 113),(R Z4251 u79 79)⟩,⟨⟨Z908,(R (R (R Z5807 u102 102) u112 112) u120 120),Z908,Z908⟩,⟨Z2083,(R Z7687 u64 64),Z2083,Z2083⟩,(R (R Z3314 u112 112) u120 120),Z4908⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5075 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),Z6238,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2394 45),Z3718⟩,⟨⟨(R u104 (R u72 Z389 72) 104),(R (R Z5230 u79 79) u112 112),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u29 Z1477 29),Z6543,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2613 113),Z4074⟩,⟨⟨Z599,(R (R (R (R Z5408 u20 20) u84 84) u112 112) u120 120),Z599,Z599⟩,⟨(R Z1658 u80 80),Z7130,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z3038,(R (R Z4310 u20 20) u84 84)⟩,⟨⟨(R Z983 u84 84),Z5990,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z2189,Z7783,Z2189,Z2189⟩,Z3359,(R (R Z4933 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5104,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1354,Z6368,Z1354,Z1354⟩,(R u113 Z2509 113),Z3767⟩,⟨⟨(R Z481 u42 42),(R Z5257 u79 79),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u93 Z1498 93),Z6586,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2720 113),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u16 Z682 16),(R (R Z5499 u112 112) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1789,Z7353,Z1789,Z1789⟩,(R (R u60 Z3075 60) u64 64),(R Z4387 u102 102)⟩,⟨⟨Z1107,Z6030,Z1107,Z1107⟩,Z2239,Z3489,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4998 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1167,Z6114,Z1167,Z1167⟩,(R u109 Z2314 109),Z3564⟩,⟨⟨(R u65 Z227 65),(R Z5189 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,Z6456,Z1401,Z1401⟩,(R u49 Z2531 49),Z3863⟩,⟨⟨Z534,(R Z5312 u79 79),Z534,Z534⟩,⟨(R u93 Z1536 93),(R Z6672 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u103 Z2833 103),(R Z4196 u79 79)⟩,⟨⟨(R u16 Z796 16),(R Z5659 u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1946 u40 40),Z7634,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R Z3232 u64 64),Z4687⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5058 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z6168 u64 64),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,(R u45 Z2332 45),Z3633⟩,⟨⟨(R Z321 u8 8),(R Z5211 u79 79),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1434 u20 20),Z6498,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u49 Z2579 49),Z3885⟩,⟨⟨(R u16 Z570 16),(R (R (R Z5342 u20 20) u84 84) u100 100),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1594 93),Z6850,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u60 Z2959 60),(R (R Z4260 u20 20) u84 84)⟩,⟨⟨(R Z931 u84 84),Z5935,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u106 Z2166 106),Z7699,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3319,(R Z4916 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5079 u20 20) u84 84) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1309,Z6258,Z1309,Z1309⟩,(R u109 Z2420 109),Z3733⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R Z5236 u79 79),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u93 Z1486 93),Z6550,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2617 113),(R Z4083 u100 100)⟩,⟨⟨Z606,(R Z5427 u120 120),Z606,Z606⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7152,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3051,Z4316⟩,⟨⟨Z988,Z6004,Z988,Z988⟩,Z2209,Z3378,(R (R Z4938 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5111 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1358,Z6386,Z1358,Z1358⟩,(R u113 Z2513 113),Z3794⟩,⟨⟨(R u106 Z489 106),(R (R Z5263 u79 79) u112 112),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1504 29),Z6630,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2750,Z4142⟩,⟨⟨(R Z718 u80 80),(R Z5516 u112 112),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1815 u100 100),Z7364,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4451 u112 112)⟩,⟨⟨Z1117,Z6050,Z1117,Z1117⟩,Z2247,Z3498,(R Z4961 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5008 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1179,Z6130,Z1179,Z1179⟩,(R u109 Z2318 109),Z3579⟩,⟨⟨Z267,(R (R (R Z5196 u20 20) u79 79) u84 84),Z267,Z267⟩,⟨Z1409,Z6468,Z1409,Z1409⟩,(R u113 Z2551 113),Z3873⟩,⟨⟨Z546,(R (R (R Z5317 u20 20) u84 84) u100 100),Z546,Z546⟩,⟨(R u29 Z1557 29),(R Z6688 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2847,(R (R Z4220 u79 79) u102 102)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5701 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z7645,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,Z3237,(R (R Z4696 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5064 u79 79) u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u72 Z1230 72),Z6196,(R u72 Z1230 72),(R u72 Z1230 72)⟩,(R u45 Z2339 45),Z3642⟩,⟨⟨(R u72 Z332 72),(R (R Z5218 u79 79) u120 120),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1451,Z6512,Z1451,Z1451⟩,(R u49 Z2589 49),Z4052⟩,⟨⟨(R u16 Z578 16),(R (R Z5362 u20 20) u84 84),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1639,Z6992,Z1639,Z1639⟩,(R Z2994 u124 124),(R (R (R Z4274 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z957 u20 20),Z5960,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u106 Z2178 106),(R Z7731 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3328,(R Z4923 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5086 u20 20) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z6274,Z1322,Z1322⟩,(R u49 Z2490 49),Z3739⟩,⟨⟨(R u65 Z434 65),(R (R Z5243 u79 79) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1490 93),Z6560,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z4102 u112 112)⟩,⟨⟨(R Z617 u80 80),(R Z5439 u120 120),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7251,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u60 Z3060 60),(R Z4336 u102 102)⟩,⟨⟨(R u93 Z1070 93),Z6012,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2222,Z3412,(R (R (R Z4943 u20 20) u84 84) u102 102)⟩⟩,⟨⟨⟨Z150,(R Z5123 u120 120),Z150,Z150⟩,⟨Z1369,Z6412,Z1369,Z1369⟩,(R u113 Z2517 113),Z3821⟩,⟨⟨(R u106 Z498 106),(R (R Z5279 u79 79) u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u29 Z1508 29),Z6640,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2781 u102 102) u120 120),(R Z4152 u100 100)⟩,⟨⟨Z722,(R Z5532 u100 100),Z722,Z722⟩,⟨Z1826,Z7522,Z1826,Z1826⟩,(R u109 (R u93 Z3151 93) 109),Z4531⟩,⟨⟨Z1142,Z6066,Z1142,Z1142⟩,(R u60 Z2252 60),Z3505,Z4966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4977,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,Z6080,Z1148,Z1148⟩,(R (R (R Z2293 u100 100) u112 112) u124 124),Z3533⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5152 u100 100) u112 112),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1383,Z6428,Z1383,Z1383⟩,(R u49 Z2523 49),Z3829⟩,⟨⟨(R u106 Z504 106),(R (R Z5299 u79 79) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1529 93),Z6656,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2786 u102 102) u120 120),(R Z4174 u120 120)⟩,⟨⟨(R u16 Z781 16),(R (R Z5577 u112 112) u120 120),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1834,Z7546,Z1834,Z1834⟩,Z3183,(R Z4599 u102 102)⟩⟩,⟨⟨⟨Z35,(R (R Z5025 u102 102) u120 120),Z35,Z35⟩,⟨Z1199,Z6144,Z1199,Z1199⟩,(R u109 Z2323 109),Z3594⟩,⟨⟨(R u72 Z276 72),(R (R (R (R Z5203 u20 20) u79 79) u84 84) u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1416,Z6480,Z1416,Z1416⟩,(R u113 Z2556 113),Z3878⟩,⟨⟨(R Z560 u79 79),(R (R Z5326 u20 20) u84 84),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1568 29),(R Z6700 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2866 u40 40) u64 64),(R (R Z4239 u79 79) u120 120)⟩,⟨⟨Z883,(R (R Z5743 u112 112) u120 120),Z883,Z883⟩,⟨(R u103 Z2015 103),Z7673,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3294,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5072 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1255 29),Z6214,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u45 Z2383 45),Z3672⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R Z5224 u79 79),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u29 Z1473 29),Z6536,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2604 113),Z4064⟩,⟨⟨Z585,(R (R (R (R Z5377 u20 20) u84 84) u100 100) u112 112),Z585,Z585⟩,⟨(R Z1655 u80 80),Z7016,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u60 Z3008 60),(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨Z979,Z5978,Z979,Z979⟩,⟨(R u106 Z2186 106),Z7752,(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3352,(R (R Z4928 u79 79) u102 102)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5093 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1347,Z6358,Z1347,Z1347⟩,(R u113 Z2506 113),Z3761⟩,⟨⟨Z465,(R Z5252 u79 79),Z465,Z465⟩,⟨(R u93 Z1495 93),Z6578,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z4119⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5462,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1761 u100 100) u102 102),Z7330,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u60 Z3072 60),(R Z4356 u120 120)⟩,⟨⟨Z1091,Z6022,Z1091,Z1091⟩,Z2236,Z3452,(R (R Z4951 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4987 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1158,(R Z6100 u64 64),Z1158,Z1158⟩,(R u45 Z2305 45),Z3546⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5183 u112 112) u120 120),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1395,(R Z6448 u64 64),Z1395,Z1395⟩,(R u49 Z2528 49),Z3859⟩,⟨⟨Z524,(R (R Z5305 u79 79) u112 112),Z524,Z524⟩,⟨(R u93 Z1533 93),Z6664,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u103 Z2827 103),(R (R (R Z4191 u20 20) u79 79) u84 84)⟩,⟨⟨(R u16 Z789 16),(R (R Z5620 u102 102) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7599,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z3208,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5053 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1205,Z6154,Z1205,Z1205⟩,(R u109 Z2328 109),Z3617⟩,⟨⟨Z290,(R Z5208 u79 79),Z290,Z290⟩,⟨Z1425,(R Z6492 u64 64),Z1425,Z1425⟩,(R u49 Z2576 49),Z3882⟩,⟨⟨Z565,(R (R (R Z5335 u20 20) u84 84) u112 112),Z565,Z565⟩,⟨(R u93 Z1583 93),Z6841,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2934 113),(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z926,(R (R Z5809 u102 102) u112 112),Z926,Z926⟩,⟨(R u109 (R u106 Z2110 106) 109),Z7688,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R (R Z3315 u112 112) u120 120) u124 124),Z4910⟩⟩,⟨⟨⟨Z87,(R (R Z5076 u20 20) u84 84),Z87,Z87⟩,⟨(R u93 Z1293 93),Z6246,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2395 45),Z3719⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5231 u79 79) u120 120),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u29 Z1483 29),Z6544,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2614 113),Z4075⟩,⟨⟨Z600,(R (R (R Z5410 u20 20) u84 84) u112 112),Z600,Z600⟩,⟨Z1659,Z7131,Z1659,Z1659⟩,Z3044,Z4313⟩,⟨⟨(R Z984 u84 84),Z5992,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z2197,Z7818,Z2197,Z2197⟩,Z3372,(R Z4935 u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5105 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,Z6374,Z1355,Z1355⟩,(R u113 Z2510 113),Z3769⟩,⟨⟨(R Z483 u42 42),(R (R Z5258 u79 79) u100 100),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u93 Z1499 93),Z6590,(R u93 Z1499 93),(R u93 Z1499 93)⟩,Z2734,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u16 Z685 16),(R Z5501 u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u103 Z1808 103),Z7355,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R u60 Z3077 60) u64 64),Z4422⟩,⟨⟨Z1108,Z6034,Z1108,Z1108⟩,Z2240,Z3491,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5002 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1170,Z6118,Z1170,Z1170⟩,(R u109 Z2315 109),Z3566⟩,⟨⟨Z244,(R (R (R Z5193 u20 20) u79 79) u84 84),Z244,Z244⟩,⟨Z1406,Z6458,Z1406,Z1406⟩,(R u49 Z2532 49),Z3864⟩,⟨⟨Z536,(R (R Z5313 u20 20) u84 84),Z536,Z536⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,(R Z2835 u120 120),(R Z4211 u79 79)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5666 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1948 u40 40),Z7638,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R Z3233 u64 64),Z4691⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5059 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6178,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,(R u45 Z2333 45),Z3635⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5213 u79 79) u102 102),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1440,Z6500,Z1440,Z1440⟩,(R u49 Z2586 49),Z3886⟩,⟨⟨Z573,(R (R (R Z5347 u20 20) u84 84) u112 112),Z573,Z573⟩,⟨Z1606,Z6863,Z1606,Z1606⟩,(R u106 Z2978 106),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨(R Z932 u84 84),Z5939,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u106 Z2175 106),Z7718,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3320,Z4919⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5082 u20 20) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,Z6260,Z1311,Z1311⟩,(R u109 (R u103 Z2422 103) 109),Z3735⟩,⟨⟨Z406,(R (R Z5238 u79 79) u102 102),Z406,Z406⟩,⟨(R u93 Z1487 93),Z6554,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2628,(R Z4087 u102 102)⟩,⟨⟨Z611,Z5432,Z611,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7166 u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u60 Z3054 60),Z4319⟩,⟨⟨Z1042,Z6006,Z1042,Z1042⟩,Z2210,Z3382,(R (R Z4940 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5113,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1359,(R Z6400 u64 64),Z1359,Z1359⟩,(R u113 Z2514 113),Z3799⟩,⟨⟨(R u106 Z492 106),(R (R Z5264 u79 79) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1505 29),Z6632,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2754,Z4143⟩,⟨⟨(R Z719 u80 80),Z5526,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1820,Z7377,Z1820,Z1820⟩,(R u109 (R u93 Z3141 93) 109),(R Z4494 u112 112)⟩,⟨⟨Z1119,Z6054,Z1119,Z1119⟩,(R u60 Z2248 60),Z3500,(R Z4962 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,Z6132,Z1195,Z1195⟩,(R u109 Z2319 109),Z3585⟩,⟨⟨(R Z268 u8 8),(R (R (R Z5197 u20 20) u79 79) u84 84),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1410,Z6470,Z1410,Z1410⟩,(R u113 Z2552 113),Z3874⟩,⟨⟨Z547,(R (R (R Z5318 u20 20) u84 84) u102 102),Z547,Z547⟩,⟨(R u29 Z1564 29),Z6690,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2853,(R Z4231 u79 79)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5711 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z7646,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,Z3242,(R Z4703 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5067 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u72 Z1235 72),Z6198,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R u109 (R u106 Z2361 106) 109),Z3645⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5220 u79 79),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R (R Z1461 u84 84) u124 124),Z6514,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,(R u49 Z2590 49),(R Z4055 u79 79)⟩,⟨⟨Z579,(R (R (R Z5363 u20 20) u84 84) u100 100),Z579,Z579⟩,⟨Z1641,Z6994,Z1641,Z1641⟩,Z2999,(R (R (R Z4276 u20 20) u84 84) u100 100)⟩,⟨⟨(R Z958 u20 20),Z5962,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u106 Z2182 106),Z7734,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3333,(R Z4924 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5087 u20 20) u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1327,(R Z6291 u64 64),Z1327,Z1327⟩,(R u49 Z2491 49),Z3756⟩,⟨⟨Z455,(R Z5245 u79 79),Z455,Z455⟩,⟨(R u93 Z1491 93),Z6564,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z4103 u112 112)⟩,⟨⟨Z618,(R Z5449 u112 112),Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7258,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u60 Z3061 60),Z4347⟩,⟨⟨(R u93 Z1076 93),Z6014,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2223,Z3417,(R (R Z4946 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z5133 u112 112),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1370,Z6414,Z1370,Z1370⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨Z499,(R (R (R Z5280 u79 79) u102 102) u112 112),Z499,Z499⟩,⟨(R u29 Z1509 29),Z6648,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2782 u120 120),(R Z4155 u102 102)⟩,⟨⟨(R u16 Z729 16),(R Z5537 u112 112),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1827,Z7524,Z1827,Z1827⟩,Z3158,(R Z4535 u112 112)⟩,⟨⟨Z1143,Z6068,Z1143,Z1143⟩,(R u60 Z2259 60),Z3506,Z4968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4978,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,Z6082,Z1149,Z1149⟩,(R u45 Z2297 45),Z3536⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5153 u100 100) u120 120),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1388,Z6430,Z1388,Z1388⟩,(R u49 Z2524 49),Z3830⟩,⟨⟨Z512,(R Z5301 u79 79),Z512,Z512⟩,⟨(R u93 Z1530 93),Z6658,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2787,Z4183⟩,⟨⟨(R u16 Z783 16),(R Z5580 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1838,Z7588,Z1838,Z1838⟩,Z3195,(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5027 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1200,Z6146,Z1200,Z1200⟩,(R u109 Z2324 109),Z3596⟩,⟨⟨(R u72 Z284 72),(R (R (R (R Z5204 u20 20) u79 79) u84 84) u120 120),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u60 Z1417 60),Z6482,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u113 Z2557 113),Z3879⟩,⟨⟨(R Z561 u79 79),(R (R Z5328 u20 20) u84 84),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1569 29),(R Z6708 u64 64),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2895 49),(R Z4247 u79 79)⟩,⟨⟨(R Z906 u20 20),(R Z5745 u112 112),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z2022 103),(R Z7681 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R (R Z3311 u112 112) u120 120) u124 124),Z4906⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5073 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1281 93),Z6218,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u45 Z2385 45),Z3675⟩,⟨⟨(R u72 Z385 72),(R (R Z5226 u79 79) u102 102),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1474 29),Z6541,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2605 113),Z4070⟩,⟨⟨Z593,(R (R (R (R Z5385 u20 20) u84 84) u102 102) u112 112),Z593,Z593⟩,⟨(R Z1656 u80 80),Z7112,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u60 Z3009 60),(R (R (R Z4298 u20 20) u84 84) u120 120)⟩,⟨⟨Z980,Z5980,Z980,Z980⟩,⟨(R u106 Z2187 106),Z7755,(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3353,(R Z4931 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5097 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1348,Z6362,Z1348,Z1348⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨Z471,(R (R Z5253 u79 79) u112 112),Z471,Z471⟩,⟨(R u93 Z1496 93),Z6580,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2682 49),(R Z4123 u79 79)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5476 u102 102) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,Z7337,Z1765,Z1765⟩,(R (R u60 Z3073 60) u64 64),Z4364⟩,⟨⟨Z1095,Z6024,Z1095,Z1095⟩,Z2237,Z3465,Z4952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4989,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1160,Z6102,Z1160,Z1160⟩,(R u45 Z2312 45),Z3547⟩,⟨⟨(R u1 Z195 1),(R Z5186 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1396,Z6450,Z1396,Z1396⟩,(R u49 Z2529 49),Z3860⟩,⟨⟨Z531,(R (R Z5308 u79 79) u120 120),Z531,Z531⟩,⟨(R u93 Z1534 93),Z6666,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u103 Z2830 103),(R (R (R Z4192 u20 20) u79 79) u84 84)⟩,⟨⟨(R u16 Z790 16),(R (R Z5643 u112 112) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1943,Z7612,Z1943,Z1943⟩,Z3209,(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5056,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1210,Z6156,Z1210,Z1210⟩,Z2329,Z3619⟩,⟨⟨(R Z298 u102 102),(R Z5209 u79 79),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u60 Z1426 60),Z6494,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2577 49),Z3883⟩,⟨⟨(R u16 Z566 16),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1590 93),Z6842,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2939 113),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨Z929,(R (R Z5810 u102 102) u112 112),Z929,Z929⟩,⟨(R u109 (R u106 Z2116 106) 109),Z7690,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R (R Z3316 u112 112) u120 120) u124 124),(R Z4912 u102 102)⟩⟩,⟨⟨⟨Z88,(R (R Z5077 u20 20) u84 84),Z88,Z88⟩,⟨Z1304,Z6254,Z1304,Z1304⟩,(R u45 Z2398 45),Z3722⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z5233 u79 79),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨(R u93 Z1484 93),Z6546,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2615 113),Z4079⟩,⟨⟨Z601,(R (R (R Z5411 u20 20) u84 84) u112 112),Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7138,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z3046 u124 124),Z4314⟩,⟨⟨(R Z985 u84 84),Z5994,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2198,(R Z7836 u64 64),Z2198,Z2198⟩,Z3373,(R Z4936 u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5109,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,Z6378,Z1356,Z1356⟩,(R u113 Z2511 113),Z3774⟩,⟨⟨Z486,(R (R Z5259 u79 79) u102 102),Z486,Z486⟩,⟨Z1500,Z6594,Z1500,Z1500⟩,Z2748,Z4138⟩,⟨⟨(R u16 Z686 16),(R Z5502 u112 112),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u103 Z1809 103),Z7356,(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R u60 Z3078 60) u64 64),Z4427⟩,⟨⟨Z1111,Z6038,Z1111,Z1111⟩,Z2241,Z3495,(R Z4957 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5003 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1172,Z6122,Z1172,Z1172⟩,(R u109 Z2316 109),Z3574⟩,⟨⟨Z247,(R (R (R Z5194 u20 20) u79 79) u84 84),Z247,Z247⟩,⟨Z1407,Z6460,Z1407,Z1407⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨Z541,(R (R Z5314 u20 20) u84 84),Z541,Z541⟩,⟨(R u29 Z1555 29),Z6678,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2841,(R Z4212 u79 79)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5675 u102 102) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1949,Z7640,Z1949,Z1949⟩,(R Z3234 u64 64),(R (R Z4694 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5060 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1226 u8 8) u20 20),Z6186,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,(R u45 Z2337 45),Z3639⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z5216 u79 79),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1442,Z6508,Z1442,Z1442⟩,(R u49 Z2587 49),Z3902⟩,⟨⟨Z574,(R (R Z5357 u20 20) u84 84),Z574,Z574⟩,⟨(R u16 Z1623 16),Z6869,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u106 Z2989 106),(R (R Z4270 u20 20) u84 84)⟩,⟨⟨(R Z933 u84 84),Z5954,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u106 Z2176 106),(R Z7726 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3323,(R (R (R Z4921 u20 20) u79 79) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5083 u20 20) u84 84) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1316,Z6270,Z1316,Z1316⟩,(R u16 Z2442 16),Z3737⟩,⟨⟨(R u1 Z408 1),(R Z5241 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z6556,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u60 Z2645 60),(R Z4088 u102 102)⟩,⟨⟨(R Z612 u80 80),(R Z5434 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7248,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z3055 60),Z4327⟩,⟨⟨(R u29 Z1044 29),Z6008,(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2211,Z3385,(R (R Z4941 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5114,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,Z6402,Z1360,Z1360⟩,(R u113 Z2515 113),Z3800⟩,⟨⟨Z496,(R Z5266 u79 79),Z496,Z496⟩,⟨(R u29 Z1506 29),Z6634,(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2757,Z4147⟩,⟨⟨(R Z720 u80 80),(R Z5527 u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1821,Z7383,Z1821,Z1821⟩,(R u109 (R u93 Z3147 93) 109),(R Z4495 u112 112)⟩,⟨⟨Z1134,Z6062,Z1134,Z1134⟩,Z2249,Z3501,Z4964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5011,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1196,Z6134,Z1196,Z1196⟩,(R u109 Z2320 109),Z3589⟩,⟨⟨(R Z269 u8 8),(R (R (R (R Z5198 u20 20) u79 79) u84 84) u100 100),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1411,Z6472,Z1411,Z1411⟩,(R u113 Z2553 113),Z3875⟩,⟨⟨Z548,(R (R (R Z5322 u20 20) u84 84) u112 112),Z548,Z548⟩,⟨(R u29 Z1565 29),Z6692,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5712 u100 100) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z7653,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,Z3260,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5068 u79 79) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1241 72),Z6200,(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R u109 (R u106 Z2362 106) 109),Z3649⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5221 u79 79),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1462 u124 124),Z6524,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u49 Z2591 49),(R Z4056 u79 79)⟩,⟨⟨Z580,(R (R (R Z5364 u20 20) u84 84) u102 102),Z580,Z580⟩,⟨Z1650,Z6995,Z1650,Z1650⟩,(R u60 Z3003 60),(R (R (R Z4278 u20 20) u84 84) u102 102)⟩,⟨⟨(R Z959 u20 20),Z5966,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u106 Z2183 106),Z7735,(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3335,(R Z4925 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5088,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1328,(R Z6292 u64 64),Z1328,Z1328⟩,(R u49 Z2493 49),Z3758⟩,⟨⟨Z459,(R Z5246 u79 79),Z459,Z459⟩,⟨(R u93 Z1492 93),(R Z6568 u64 64),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R (R Z2677 u84 84) u100 100) u120 120),(R Z4104 u112 112)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5454 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1712,Z7259,Z1712,Z1712⟩,(R u60 Z3062 60),(R Z4350 u112 112)⟩,⟨⟨(R u93 Z1077 93),Z6016,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2224,Z3422,(R (R (R Z4947 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5134 u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1375,Z6416,Z1375,Z1375⟩,(R u113 Z2519 113),Z3825⟩,⟨⟨(R u106 Z500 106),(R (R (R Z5281 u79 79) u102 102) u120 120),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u29 Z1510 29),(R Z6651 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2783 u102 102) u120 120),Z4167⟩,⟨⟨Z750,Z5540,Z750,Z750⟩,⟨Z1828,Z7525,Z1828,Z1828⟩,(R Z3180 u64 64),(R Z4536 u112 112)⟩,⟨⟨Z1144,Z6074,Z1144,Z1144⟩,(R u60 Z2261 60),Z3527,(R Z4969 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4980,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1154,Z6086,Z1154,Z1154⟩,(R u45 Z2298 45),Z3540⟩,⟨⟨(R u72 Z172 72),(R (R Z5160 u102 102) u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1390,Z6434,Z1390,Z1390⟩,(R u49 Z2525 49),Z3831⟩,⟨⟨Z518,(R Z5302 u79 79),Z518,Z518⟩,⟨(R u93 Z1531 93),Z6660,(R u93 Z1531 93),(R u93 Z1531 93)⟩,Z2796,Z4187⟩,⟨⟨(R u16 Z784 16),(R Z5593 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1871,Z7590,Z1871,Z1871⟩,Z3198,(R (R Z4608 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5045,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,Z6148,Z1201,Z1201⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5206 u20 20) u79 79) u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u60 Z1420 60),Z6486,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u113 Z2558 113),Z3880⟩,⟨⟨(R Z563 u79 79),(R (R (R Z5330 u20 20) u84 84) u100 100),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1580 93),(R Z6712 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2921 113),(R Z4248 u79 79)⟩,⟨⟨(R Z907 u20 20),(R Z5746 u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z2029 103),(R Z7684 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R Z3312 u120 120) u124 124),Z4907⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5074 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1286 93),(R Z6232 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2386 45),Z3677⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z5229 u79 79),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u29 Z1475 29),Z6542,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2612 113),Z4071⟩,⟨⟨Z594,(R (R (R Z5403 u20 20) u84 84) u112 112),Z594,Z594⟩,⟨(R Z1657 u80 80),Z7128,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z3018,(R (R Z4306 u20 20) u84 84)⟩,⟨⟨Z982,Z5982,Z982,Z982⟩,⟨(R u106 Z2188 106),Z7776,(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3357,(R (R Z4932 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5103,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1353,Z6366,Z1353,Z1353⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨Z476,(R (R Z5254 u79 79) u120 120),Z476,Z476⟩,⟨(R u93 Z1497 93),Z6582,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2708 113),(R Z4124 u79 79)⟩,⟨⟨Z671,(R (R Z5477 u102 102) u120 120),Z671,Z671⟩,⟨(R Z1788 u39 39),Z7341,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R u60 Z3074 60) u64 64),(R Z4385 u102 102)⟩,⟨⟨Z1101,(R Z6028 u64 64),Z1101,Z1101⟩,Z2238,Z3488,Z4953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4991,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1165,Z6106,Z1165,Z1165⟩,(R u109 Z2313 109),Z3550⟩,⟨⟨(R u65 Z226 65),(R Z5188 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,Z6454,Z1400,Z1400⟩,(R u49 Z2530 49),Z3861⟩,⟨⟨Z533,(R (R Z5309 u79 79) u120 120),Z533,Z533⟩,⟨(R u93 Z1535 93),Z6668,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u103 Z2832 103),(R Z4195 u79 79)⟩,⟨⟨(R u16 Z793 16),(R Z5658 u112 112),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1945 u40 40),Z7614,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z3211,(R Z4679 u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5057 u20 20) u79 79) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1216,Z6164,Z1216,Z1216⟩,(R u45 Z2331 45),Z3620⟩,⟨⟨Z300,(R Z5210 u79 79),Z300,Z300⟩,⟨(R u60 Z1429 60),Z6496,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u49 Z2578 49),Z3884⟩,⟨⟨Z567,(R (R Z5339 u20 20) u84 84),Z567,Z567⟩,⟨(R u93 Z1592 93),Z6849,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2946,(R (R Z4258 u20 20) u84 84)⟩,⟨⟨(R Z930 u84 84),(R (R Z5864 u112 112) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u109 Z2122 109),Z7691,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3317,Z4915⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5078 u20 20) u84 84) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1307,Z6256,Z1307,Z1307⟩,(R u109 (R u103 Z2419 103) 109),Z3724⟩,⟨⟨(R u104 (R u72 Z398 72) 104),(R Z5234 u79 79),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨(R u93 Z1485 93),Z6548,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2616 113),Z4080⟩,⟨⟨Z605,Z5418,Z605,Z605⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7139,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z3047 u124 124),Z4315⟩,⟨⟨(R Z986 u84 84),Z6002,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2199,(R Z7851 u64 64),Z2199,Z2199⟩,Z3375,(R (R Z4937 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5110 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,Z6382,Z1357,Z1357⟩,(R u113 Z2512 113),Z3793⟩,⟨⟨Z488,(R Z5262 u79 79),Z488,Z488⟩,⟨(R u29 Z1502 29),(R Z6600 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2749,Z4139⟩,⟨⟨Z696,(R Z5512 u102 102),Z696,Z696⟩,⟨(R u103 Z1810 103),Z7363,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4450 u112 112)⟩,⟨⟨Z1114,Z6046,Z1114,Z1114⟩,Z2242,Z3496,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5007 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1175,Z6124,Z1175,Z1175⟩,(R u109 Z2317 109),Z3575⟩,⟨⟨Z256,(R (R (R Z5195 u20 20) u79 79) u84 84),Z256,Z256⟩,⟨Z1408,Z6466,Z1408,Z1408⟩,(R u113 Z2550 113),Z3868⟩,⟨⟨Z542,(R (R Z5316 u20 20) u84 84),Z542,Z542⟩,⟨(R u29 Z1556 29),Z6682,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2844,(R (R Z4219 u79 79) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5698 u112 112) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z7643,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,(R Z3235 u64 64),(R (R Z4695 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5062 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,Z6194,Z1229,Z1229⟩,(R u45 Z2338 45),Z3641⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5217 u79 79) u112 112),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1445,Z6510,Z1445,Z1445⟩,(R u49 Z2588 49),Z4051⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1628 u64 64),Z6870,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u106 Z2991 106),(R (R Z4272 u20 20) u84 84)⟩,⟨⟨Z936,Z5958,Z936,Z936⟩,⟨(R u106 Z2177 106),(R Z7729 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3325,(R Z4922 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5084 u20 20) u84 84) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1321,Z6272,Z1321,Z1321⟩,(R (R Z2456 u40 40) u64 64),Z3738⟩,⟨⟨(R u1 Z420 1),(R (R Z5242 u79 79) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1489 93),Z6558,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2651 u20 20),Z4099⟩,⟨⟨(R Z613 u80 80),(R Z5438 u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7250,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u60 Z3056 60),(R Z4334 u102 102)⟩,⟨⟨(R u29 Z1057 29),Z6010,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2212,Z3386,(R (R (R Z4942 u20 20) u84 84) u100 100)⟩⟩,⟨⟨⟨Z141,Z5116,Z141,Z141⟩,⟨Z1368,Z6410,Z1368,Z1368⟩,(R u113 Z2516 113),Z3811⟩,⟨⟨Z497,(R Z5267 u79 79),Z497,Z497⟩,⟨(R u29 Z1507 29),Z6638,(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2778,(R Z4151 u100 100)⟩,⟨⟨(R Z721 u80 80),(R Z5528 u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1822,(R Z7391 u64 64),Z1822,Z1822⟩,(R u109 (R u93 Z3150 93) 109),(R Z4519 u102 102)⟩,⟨⟨Z1140,Z6064,Z1140,Z1140⟩,(R u60 Z2250 60),Z3503,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5015 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1197,Z6136,Z1197,Z1197⟩,(R u109 Z2321 109),Z3591⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z5199 u20 20) u79 79) u84 84) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1412,Z6474,Z1412,Z1412⟩,(R u113 Z2554 113),Z3876⟩,⟨⟨Z558,(R (R (R Z5323 u20 20) u84 84) u120 120),Z558,Z558⟩,⟨(R u29 Z1566 29),Z6694,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2862 u64 64),(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5720 u102 102) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z7654,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,Z3261,(R Z4716 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5069 u79 79) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1249 u84 84) u120 120),Z6210,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,(R u109 Z2365 109),Z3651⟩,⟨⟨(R u103 Z342 103),(R Z5222 u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6532 u64 64),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,(R u113 Z2602 113),(R (R Z4058 u20 20) u84 84)⟩,⟨⟨(R u16 Z582 16),(R (R (R Z5368 u20 20) u84 84) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1653 u80 80),Z7002,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u60 Z3005 60),(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z960 u20 20),Z5968,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u106 Z2184 106),Z7748,(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3339,(R Z4926 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5089,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,Z6350,Z1329,Z1329⟩,(R u49 Z2497 49),Z3759⟩,⟨⟨Z460,(R Z5247 u79 79),Z460,Z460⟩,⟨(R u93 Z1493 93),Z6574,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2678 u84 84) u100 100) u124 124),Z4115⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5455 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1735,Z7272,Z1735,Z1735⟩,(R u60 Z3066 60),(R Z4351 u112 112)⟩,⟨⟨(R u93 Z1082 93),Z6018,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2225,Z3424,(R (R (R Z4948 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5139 u102 102),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1380,Z6424,Z1380,Z1380⟩,(R u113 Z2521 113),Z3826⟩,⟨⟨(R u106 Z501 106),(R (R Z5283 u79 79) u102 102),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1527 93),(R Z6652 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2784 u102 102) u120 120),(R Z4171 u112 112)⟩,⟨⟨(R u16 Z778 16),(R (R Z5554 u102 102) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1832,Z7532,Z1832,Z1832⟩,(R Z3181 u64 64),Z4547⟩,⟨⟨Z1145,Z6076,Z1145,Z1145⟩,(R u60 Z2262 60),Z3528,(R Z4970 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19001 ok19001)
