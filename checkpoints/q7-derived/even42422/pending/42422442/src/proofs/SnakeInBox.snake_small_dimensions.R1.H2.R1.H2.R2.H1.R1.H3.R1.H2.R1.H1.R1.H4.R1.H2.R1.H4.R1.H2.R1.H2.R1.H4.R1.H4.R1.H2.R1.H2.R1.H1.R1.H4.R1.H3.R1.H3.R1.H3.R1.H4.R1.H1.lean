import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s36419 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 882795691481890852) (lf 155653)) (node (lf 1368103) (lf 1008913531800387648) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 6789032397843495747592) (lf 1876131) (lf 1876131))) (node (node (lf 9731907717) (lf 3539287) (lf 828753599491670054) (lf 9731907717)) (node (lf 130303739125901) (lf 7895981161854204739600) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973577) (lf 878296495001272336) (lf 1108015258624950320) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 7527055294175667142684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1062934734277804054) (lf 14430134419) (lf 14430134419)) (node (lf 139104664330421) (lf 8560117989505461846028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838659591) (lf 1008900880973791267) (lf 1099005860212703320) (lf 5838659591)) (node (lf 2056381) (lf 6715425586424339398702) (lf 2056381) (lf 2056381)) (node (lf 1558312547454173258) (lf 138001058037816) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 70927023611969) (lf 1098959680723877908) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1335443) (lf 3440955) (lf 9002839860469435924516) (lf 1335443)) (node (lf 7046750245) (lf 138546787188803) (lf 7046750245) (lf 7046750245)) (node (lf 97926681079912863791333380) (lf 1008918473160097864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 666607514862911496) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3162467) (lf 1071947978161979430) (lf 42333143965709)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 85221547442188) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438291503) (lf 936823495189987336) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 82209907429028706310520840) (lf 954870333050617872) (lf 936849886153408568) (lf 82209907429028706310520840)) (node (lf 65424767508519) (lf 9298023790048298139676) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 1107975678689460260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310421719) (lf 666610813397794830) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101165137297544) (lf 954858789453594670) (lf 101165137297544) (lf 101165137297544)) (node (lf 8389140541) (lf 9371810776238875213870) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 1044942876092203076) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 9076861015148939018260) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8781587017975575740452) (lf 11074084997)) (node (lf 7046897673) (lf 1008923977362178134) (lf 7046897673) (lf 7046897673)) (node (lf 126457193447558) (lf 9371954913417183887446) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798631) (lf 8560027915313891016712) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293082253) (lf 3277173) (lf 1107986671322202160) (lf 95118293082253)) (node (lf 26941189365777) (lf 7896071233846752313360) (lf 26941189365777) (lf 26941189365777)) (node (lf 7449698375) (lf 85221681332238) (lf 7449698375) (lf 7449698375)) (node (lf 15973843176) (lf 9076861008551869251592) (lf 15973843176) (lf 15973843176))) (node (node (lf 10134659219) (lf 864776894657355804) (lf 8560226106682844512324) (lf 10134659219)) (node (lf 135802505322647) (lf 9298167905236374257692) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254343) (lf 1062940781927301158) (lf 65426915254343) (lf 65426915254343)) (node (lf 1024123) (lf 936826793187737614) (lf 1024123) (lf 1024123))) (node (node (lf 8117414155484147122316) (lf 963869287243235380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 9298023803242437673012) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 1071965573368102982) (lf 16980353237) (lf 16980353237)) (node (lf 3326231) (lf 1098960780235505686) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 828753594659766310) (lf 4764917767)) (node (lf 1417261) (lf 6420169578360718196752) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 1130511267736879112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908965) (lf 891787497708060680) (lf 1908965) (lf 1908965))) (node (node (lf 122891) (lf 3506557) (lf 1107994367903711280) (lf 122891)) (node (lf 16308936883) (lf 8265096187314162008080) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 936830094608564244) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 14295408787) (lf 1134992876326379548) (lf 936857582734803014) (lf 14295408787)) (node (lf 12953526455) (lf 8265006130714777223212) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 127553751547952) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548161054572732) (lf 8560181040999756775438) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 105557948629027) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9298023804341949300790) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976316444752) (lf 129752774836312) (lf 12987084341976316444752) (lf 12987084341976316444752)) (node (lf 3162407) (lf 936831194455736342) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1044925280483147812) (lf 1106053)) (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 680003) (lf 9371864829330008408128) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 630578720528236552) (lf 1892515) (lf 1892515))) (node (node (lf 2885787659) (lf 3277145) (lf 8560172046994641551398) (lf 2885787659)) (node (lf 846771849111306380) (lf 6715398548333900709904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 882790748511567884) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 8781532959386884407304) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 810727102260609040) (lf 135248521117744) (lf 5435957263)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 747687706351681572) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975031351) (lf 7674728317161321299980) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429642899) (lf 1135001672419401772) (lf 135248521117784) (lf 14429642899)) (node (lf 2056383) (lf 8264952088618760306734) (lf 2056383) (lf 2056383)) (node (lf 2056413) (lf 1130534360702631992) (lf 2056413) (lf 2056413)) (node (lf 1729453183732547648) (lf 7305739396888977145876) (lf 1729453183732547648) (lf 1729453183732547648)))) (node (node (node (lf 872488965) (lf 3350935) (lf 7674728330355460833316) (lf 872488965)) (node (lf 3825524745) (lf 1008918473160097859) (lf 3825524745) (lf 3825524745)) (node (lf 117111747289221) (lf 1144037459110920264) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 7231799291609604079624) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 9003056034351061729318) (lf 80999653353768227677749252)) (node (lf 91277957943849737030778894) (lf 9371756716550672252944) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629957) (lf 747682759824424974) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 1044909887320686600) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697043081) (lf 1008885487811190800) (lf 8707908139066776682552) (lf 114908697043081)) (node (lf 65424633159703) (lf 963856087936204828) (lf 65424633159703) (lf 65424633159703)) (node (lf 117112149942421) (lf 137999849750566) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 7305649321597894688782) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 1008901984982138926) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 8265060175009817395246) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1071964473856475204) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 1044925280483475492) (lf 13221601413)) (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964805) (lf 130852286586990) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 747672308155727880) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479093893) (lf 3252619) (lf 107758045659184) (lf 112710479093893)) (node (lf 4362477613) (lf 918813493921644560) (lf 4362477613) (lf 4362477613)) (node (lf 1504246260973486094) (lf 1062934733740933134) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 15839592656) (lf 639588116121894924) (lf 15839592656) (lf 15839592656))) (node (node (lf 1220629) (lf 85766739353628) (lf 1098986069003272260) (lf 1220629)) (node (lf 9076653869361651925142) (lf 7527055302971760164908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 1107976778201088038) (lf 65426781003799) (lf 65426781003799)) (node (lf 2089211) (lf 78073915899918) (lf 2089211) (lf 2089211))) (node (node (lf 237585) (lf 1135006073083625524) (lf 237585) (lf 237585)) (node (lf 4362592303) (lf 8265060178308352278580) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 114359611883600) (lf 16980353181) (lf 16980353181)) (node (lf 3473693) (lf 828744800714293270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3342673) (lf 91265371078694) (lf 11208302727)) (node (lf 59926403964941) (lf 7526974222785304559632) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933703852041) (lf 85221278679048) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 1062924286098276360) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 3408255) (lf 1107999865461932080) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 9298122862643030704144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 1062934734143586324) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936101522781798484) (lf 9002749775282748817420) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295474325) (lf 864785697394393132) (lf 8707908146763358076998) (lf 14295474325)) (node (lf 12953526453) (lf 963864884029227052) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 138004682096688) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70927023792239) (lf 1071934784022446094) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 8265060179407863906358) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 1130533264412213352) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375405) (lf 1107967980296126486) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3359031) (lf 1107975676205858852) (lf 1597573)) (node (lf 819750800901554310) (lf 112155286896675) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 9371900858127027437632) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 5534662808028219293704) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3473755) (lf 891803991590617126) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 7822203192758487072784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344237589254090412032012) (lf 85221547114508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 7674737322161552801800) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361882121) (lf 864770297789153296) (lf 8560172056890246201400) (lf 44531361882121)) (node (lf 6936804533563976614036) (lf 819740898920677404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 882795697320525860) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 8560181039900245147660) (lf 16577880279) (lf 16577880279))) (node (node (lf 963870385950048390) (lf 1144021519279570988) (lf 1108015259296120940) (lf 963870385950048390)) (node (lf 1400987) (lf 7896026214343152943150) (lf 1400987) (lf 1400987)) (node (lf 2056415) (lf 891820488761327684) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 7305793440084505690132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 3288637449) (lf 963886874261880899) (lf 3288637449) (lf 3288637449)) (node (lf 1026937276495052932) (lf 9298122895628379537484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 8707538817509052563464) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720907) (lf 3244397) (lf 1098969577134391334) (lf 86321394720907)) (node (lf 855780147877691534) (lf 7822239221555506102288) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707800064226900869260) (lf 137998239137806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203773485231) (lf 1107960283043397640) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114358941237388) (lf 1144003925214478352) (lf 1071957874974769208) (lf 114358941237388)) (node (lf 93696104703966975552176150) (lf 8265060165114212745244) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269653364932) (lf 1130511269750145062) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577798329) (lf 747675606690611214) (lf 16577798329) (lf 16577798329))) (node (node (lf 33537050976269) (lf 819754099167117364) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559213) (lf 9371954891426951331886) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 138001863671876) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 9076536757075279380502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 90168544133156) (lf 7231862348606289805445)) (node (lf 7181033515) (lf 1144037461594194016) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 698140414741495816) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 7674593206973476683784) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 1098986069003108400) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 1134986279256653840) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1712209) (lf 78073916514318) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 639588118806249484) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801187861) (lf 954870333855924252) (lf 8781713136357328388164) (lf 46732801187861)) (node (lf 1515577) (lf 8264952087519248678956) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713788950) (lf 101165472088112) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 70926889558125) (lf 7305793436785970806798) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 794641) (lf 864791188510081078) (lf 794641) (lf 794641)) (node (lf 516151) (lf 9298167918430513791028) (lf 516151) (lf 516151)) (node (lf 17114587351) (lf 1062963871671484496) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 8560172038198548529174) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 1098969576328527910) (lf 13355835527)) (node (lf 59926403915789) (lf 9297861653864642740240) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 1062934733338279944) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 74775381016584) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464522) (lf 3539327) (lf 130849266401328) (lf 95667176464522)) (node (lf 29140480991253) (lf 9372080975723843518480) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 85222217875478) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 7305658327697637818380) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 918828887084204067) (lf 1062958372301406278) (lf 99516339626117)) (node (lf 516147) (lf 8265060173910305767468) (lf 516147) (lf 516147)) (node (lf 53332287332425) (lf 8590942256) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 675621311187435540) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044026257412) (lf 954868679756505152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575985) (lf 9298167919530025418806) (lf 8657575985) (lf 8657575985)) (node (lf 827427) (lf 1099008061853302892) (lf 827427) (lf 827427)) (node (lf 3506477) (lf 7674593222366639472676) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3506487) (lf 828752497295687716) (lf 1597575)) (node (lf 8486322024707295297670) (lf 117660831105096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 55531042086981) (lf 9298167925027583557696) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 7674485120582419595272) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3375457) (lf 8560226090190170095654) (lf 1155085)) (node (lf 61026184060967) (lf 6715425569931664982032) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 1062934733606715404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298226494919463764140) (lf 8781541966586139164680) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288473609) (lf 107212047974416) (lf 8560181064089500958776) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 7527136358968959959068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 90170356072484) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783927) (lf 8707908114877520871436) (lf 17114783927) (lf 17114783927))) (node (node (lf 12416360585) (lf 878307492130979886) (lf 12416360585) (lf 12416360585)) (node (lf 1548349) (lf 7822284274044454305838) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1130517868833275972) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 9002893894868871446548) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 9076689887159191650340) (lf 4630683653)) (node (lf 7046733833) (lf 1135023662652096579) (lf 7046733833) (lf 7046733833)) (node (lf 98531217821732469624815622) (lf 9298167936022699835476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 7231862342004387381256) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093899) (lf 3285391) (lf 101160975794224) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 9371765723749927010320) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436432399) (lf 882783600545136654) (lf 5436432399) (lf 5436432399)) (node (lf 16040960209) (lf 9076842994153359736840) (lf 16040960209) (lf 16040960209))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 8560181070686570725444) (lf 1543675923)) (node (lf 101717107859607) (lf 8265096193911231774748) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 91269867700262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16510779576) (lf 747675612059320334) (lf 16510779576) (lf 16510779576))) (node (node (lf 846763051944411276) (lf 98960878886964) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 138001997561926) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 828744798566744086) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3539277) (lf 9076861023945032040484) (lf 4764803079)) (node (lf 15772000427) (lf 1144052854756982908) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 85221278351368) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 9002758780282980319240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1171471) (lf 3391869) (lf 1044943972181000240) (lf 1171471)) (node (lf 7717953587) (lf 8265060158517142978576) (lf 7717953587) (lf 7717953587)) (node (lf 6510223433) (lf 882790749048438804) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 738667307924226060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645083369476) (lf 1008892084880695324) (lf 936857580050448454) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 864785691287486508) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 138001997414448) (lf 135804653068487) (lf 135804653068487)) (node (lf 114852565098911132447113276) (lf 9076680867865308987406) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6510092317) (lf 1008913531129298998) (lf 6510092317) (lf 6510092317)) (node (lf 1040447) (lf 7527136373262611120182) (lf 1040447) (lf 1040447)) (node (lf 70925010280529) (lf 114359612211280) (lf 70925010280529) (lf 70925010280529)) (node (lf 3522847) (lf 8560181045397803286550) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1122313) (lf 3408215) (lf 7305739406784581795878) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 7084324422609508073488) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1107970729612066824) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590572) (lf 828737104132898824) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9346855575561) (lf 702640711203520528) (lf 1062977062656868400) (lf 9346855575561)) (node (lf 64325255864341) (lf 7895981168451274506268) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430150867) (lf 1130512368188047382) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 891789696731316236) (lf 16980549813) (lf 16980549813))) (node (node (lf 1237015) (lf 954857684640227372) (lf 1062963868517204048) (lf 1237015)) (node (lf 1564861) (lf 8265105209906579554348) (lf 1564861) (lf 1564861)) (node (lf 1549291054346960968) (lf 891813891691561016) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1148555359906676926) (lf 7674584206371291693076) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1026919682631049378) (lf 963877535526600768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115624304824) (lf 963875879145504832) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 5239505895649074839560) (lf 1892581) (lf 1892581)) (node (lf 3440943) (lf 8781397866791225835556) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3326257) (lf 891802890870849572) (lf 548869)) (node (lf 3691372583) (lf 1135012667535654947) (lf 3691372583) (lf 3691372583)) (node (lf 565315) (lf 7896125303430559924288) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 7231754255613330292744) (lf 1925351) (lf 1925351))) (node (node (lf 79174032212100) (lf 3178841) (lf 7305793449980110340134) (lf 79174032212100)) (node (lf 103915460010125) (lf 8264916043329066860560) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710789) (lf 747682759690207244) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 882780299661443080) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 26939175854089) (lf 783715955024183312) (lf 129750962896944) (lf 26939175854089)) (node (lf 93091568025196665124454420) (lf 7822203199355556839452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309182611) (lf 1071941933532561430) (lf 16309182611) (lf 16309182611)) (node (lf 9298262528114529304756) (lf 8707691942095406694412) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 1108013059601662040) (lf 5838921751)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 1044936279022436408) (lf 1827037) (lf 1827037)) (node (lf 70926889394241) (lf 1107966880112836628) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597587) (lf 3473723) (lf 9076626836764408348708) (lf 1597587)) (node (lf 3825606695) (lf 139646433034307) (lf 3825606695) (lf 3825606695)) (node (lf 97926681115941660810297348) (lf 1008922871206674504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 666607517547266056) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3195235) (lf 91268055760934) (lf 42334217707533)) (node (lf 91276186993368266130636814) (lf 7896017190651223769104) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 698140415144149006) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 8560226073697495678984) (lf 7449927727) (lf 7449927727))) (node (node (lf 79724190736521) (lf 963849490866397200) (lf 1044936275599753272) (lf 79724190736521)) (node (lf 65424767508503) (lf 9371810766343270563868) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 90170356400164) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204310421687) (lf 7231799294908138962958) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12349259912) (lf 954858784151855150) (lf 12349259912) (lf 12349259912)) (node (lf 4094074925) (lf 1008901980485648430) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 1130531062973005892) (lf 6510321749) (lf 6510321749)) (node (lf 3547567) (lf 1098959681529741332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 9002947946860493013028) (lf 13221568645)) (node (lf 10920940896786848202788) (lf 1135024762163740739) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1035945575395639430) (lf 9372081014206750490710) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6912794663) (lf 8707601867903835865096) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479126669) (lf 3342709) (lf 101163660148784) (lf 112710479126669)) (node (lf 4362477615) (lf 8265006115321614434320) (lf 4362477615) (lf 4362477615)) (node (lf 7449698319) (lf 78073580683278) (lf 7449698319) (lf 7449698319)) (node (lf 130857723298000) (lf 1062924287440945160) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 936856483223175236) (lf 12013707411)) (node (lf 135801968320663) (lf 9371954881531346681884) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 1071947981182058534) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 78071231545358) (lf 1040507) (lf 1040507))) (node (node (lf 188431) (lf 963869282075697204) (lf 188431) (lf 188431)) (node (lf 9298023808193998979228) (lf 9371810779537410097204) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832803997) (lf 1098987171132375110) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 1107967979624464406) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3490127) (lf 882796790993518630) (lf 4765048839)) (node (lf 26941055131685) (lf 6715317483540607893520) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 891797947497889800) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 936823494652854280) (lf 1925227) (lf 1925227))) (node (node (lf 122887) (lf 3539325) (lf 108860241657904) (lf 122887)) (node (lf 12282388627) (lf 9298113855443775946768) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395921) (lf 85222083985428) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727329415221) (lf 738667310608580620) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117108525670547) (lf 1144000075715338268) (lf 1044943972181147718) (lf 117108525670547)) (node (lf 12953526455) (lf 9298023798844391161900) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 138004279394352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1139548160517701820) (lf 936826793724870670) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 352291) (lf 105564055601216) (lf 352291) (lf 352291)) (node (lf 17114325175) (lf 9371810780636921724982) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095056) (lf 10402922584) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260711) (lf 1044917583902081046) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1062939679261065252) (lf 1138821)) (node (lf 127005875364007) (lf 1144019869408149568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1614019) (lf 7896161332227578953792) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8559919828922833928200) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3359067) (lf 8707745999584586399782) (lf 5033271307)) (node (lf 1062952877763674276) (lf 7084333429808762830864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928820162573) (lf 891797947766325260) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676909) (lf 9002893888271801679880) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398543) (lf 819744752043212816) (lf 7305793459875714990136) (lf 44533509398543)) (node (lf 101716973625493) (lf 810733699665920028) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972369429) (lf 90170355744804) (lf 48933972369429) (lf 48933972369429)) (node (lf 13798732086116386390102) (lf 882782498684698636) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12282159239) (lf 1135014320024813612) (lf 9076861061328427384936) (lf 12282159239)) (node (lf 1466539) (lf 9297969756748374245422) (lf 1466539) (lf 1466539)) (node (lf 1810587) (lf 1107986673805738040) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 828743701202665492) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 882795692824231972) (lf 1409359877)) (node (lf 7046897703) (lf 1008918479804039244) (lf 7046897703) (lf 7046897703)) (node (lf 1026937276964839618) (lf 1144052852273938504) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443613413) (lf 7305586267904576503816) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000833945388945089052676) (lf 3309929) (lf 1044926381605847078) (lf 81000833945388945089052676)) (node (lf 131403384971431) (lf 7084369458605781860368) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1130494775464869902) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1062924286098604040) (lf 17114718439) (lf 17114718439))) (node (node (lf 79724123619464) (lf 1134996725959720976) (lf 1044936277210497080) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 1008892084880998428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 828753601303609382) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372058511608756486326) (lf 7674584203072756809742) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 1008901980485607470) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 8265096203806836424750) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 1098986071620747332) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 738672808166719510) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 1062939679261392932) (lf 11074183301)) (node (lf 3020251147) (lf 1135030262339436640) (lf 3020251147) (lf 3020251147)) (node (lf 57729259987013) (lf 698134917183275016) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 6789149491433807593480) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552966797) (lf 3277175) (lf 1044942872669356080) (lf 112711552966797)) (node (lf 3288702993) (lf 954842291477479440) (lf 3288702993) (lf 3288702993)) (node (lf 1504262754050588686) (lf 1071941932995690510) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1990771) (lf 7231763265011608305676) (lf 1990771) (lf 1990771))) (node (node (lf 29139004465171) (lf 918820090991370268) (lf 107760730177604) (lf 29139004465171)) (node (lf 9076626847213796245654) (lf 8264925065921484406828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130538757541249062) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 7674674275065304383502) (lf 2056435) (lf 2056435))) (node (node (lf 532509) (lf 1144013272338382900) (lf 532509) (lf 532509)) (node (lf 532543) (lf 8265096207105371308084) (lf 532543) (lf 532543)) (node (lf 9298167940976408625308) (lf 138002668650576) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3490077) (lf 828744803398647830) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 1044926379994775590) (lf 13355786375)) (node (lf 26941055082509) (lf 7822122127965194256400) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 137997836812296) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 1071931485487235080) (lf 15906726059) (lf 15906726059))) (node (node (lf 783705509597364358) (lf 3441023) (lf 114357799878704) (lf 783705509597364358)) (node (lf 1482805) (lf 9371909838938003128336) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1071941933398343700) (lf 14027432081) (lf 14027432081)) (node (lf 13724904574675183108148) (lf 738667313292935180) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925125) (lf 864785690951942188) (lf 9076843028238220197958) (lf 12147925125)) (node (lf 1515701) (lf 1008900880974020652) (lf 1515701) (lf 1515701)) (node (lf 53332287348821) (lf 134150821412912) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093889002893577470062) (lf 1098956382189322254) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 8265096208204882935862) (lf 4362543153) (lf 4362543153)) (node (lf 15101313232) (lf 1071984265065775208) (lf 15101313232) (lf 15101313232)) (node (lf 3391789) (lf 747687701318516772) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 90168543805476) (lf 1138823)) (node (lf 1035927981531652258) (lf 112155286896707) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 639585917098639368) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3490139) (lf 8560181054193896308774) (lf 11476787339)) (node (lf 1062952877763625100) (lf 8264925050528321617936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 137998105247756) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127590605) (lf 891787498916200456) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3288473613) (lf 878307490117713936) (lf 882806690624864312) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 7822239228152575868956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 891802896575283236) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880247) (lf 891789700623810572) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659209) (lf 810743601377476654) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 8264961095818015064110) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 891820486613844036) (lf 1826971) (lf 1826971)) (node (lf 3260675) (lf 7674728321559367811092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 891802892078989348) (lf 2483134469)) (node (lf 7046832165) (lf 963886881576763476) (lf 7046832165) (lf 7046832165)) (node (lf 8412670172895966150788) (lf 9298167931624653324364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3260781) (lf 882806686598234160) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 7896026197850478526480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898132620) (lf 828747553117241358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203773452463) (lf 74775381344264) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114358941237384) (lf 1143993478645571600) (lf 1098979472739041336) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 9298077833243826683932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 891803996086911014) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443580601) (lf 6789149494732342476814) (lf 16443580601) (lf 16443580601))) (node (node (lf 10478164998020038557708) (lf 864790095440904244) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953559197) (lf 7084369478396991160372) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 936857584546742342) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 738672810851074070) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3440973) (lf 8707908128071660404772) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1144037459110920259) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453641) (lf 738675560167014408) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781959) (lf 747672310840082440) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 107760730013744) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1143993478645612560) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 738675560972320788) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 8559928838321111941132) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801122309) (lf 963859940924637212) (lf 9076861041537218084932) (lf 46732801122309)) (node (lf 35737953558581) (lf 9297969755648862617644) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419557713690646) (lf 107762541953072) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 114852675792889672658419804) (lf 7674728318260832927758) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 794689) (lf 954863182198366262) (lf 794689) (lf 794689)) (node (lf 8523341879) (lf 9371954894725486215220) (lf 8523341879) (lf 8523341879)) (node (lf 139653010940118) (lf 1071971070926241872) (lf 139653010940118) (lf 139653010940118)) (node (lf 3440927) (lf 9076680872263355498518) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 1107976775717486630) (lf 11208417415)) (node (lf 90671650296583557193433100) (lf 9371648630159615164432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1663051) (lf 1130533257969762312) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 7231952413996934955016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667176464518) (lf 3178881) (lf 134148203937840) (lf 95667176464518)) (node (lf 64324987412517) (lf 7084324429206577840156) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 828747553654112278) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 8560036924712169029644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108525670533) (lf 918828892922937388) (lf 1071965571556163654) (lf 117108525670533)) (node (lf 516139) (lf 9371864818334892130348) (lf 516139) (lf 516139)) (node (lf 1549291054346977364) (lf 882806692436803640) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1148555360443678942) (lf 7231799298206673846292) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99517413499013) (lf 954870336271843392) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 9371954895824997842998) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 1108015261108060268) (lf 876647) (lf 876647)) (node (lf 3522861) (lf 747687704002871332) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204363) (lf 3522871) (lf 8560118002699601379364) (lf 1204363)) (node (lf 3288653861) (lf 123156241842248) (lf 3288653861) (lf 3288653861)) (node (lf 46734412128261) (lf 9371954901322555981888) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315693605) (lf 639585919782993928) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888523) (lf 3408225) (lf 936839990548758566) (lf 24740957888523)) (node (lf 61026184060943) (lf 7084360451406527102992) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 1071941932861472780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 918813493921603600) (lf 891813889879621688) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 7822284264148849655836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632900) (lf 1044925283906158628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577781975) (lf 9003056020057410568204) (lf 16577781975) (lf 16577781975))) (node (node (lf 101165137297544) (lf 95668450951214) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362575925) (lf 7896071250339426730030) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 107762542116932) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 891794095985967124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 891802894763343908) (lf 4630814725)) (node (lf 3825606665) (lf 1144030862041055299) (lf 3825606665) (lf 3825606665)) (node (lf 127008023044231) (lf 9371954912317672259668) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986864231) (lf 7305649318299359805448) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720901) (lf 3482023) (lf 1044936275599491120) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 864770298124697616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 891797947900542990) (lf 7449747527) (lf 7449747527)) (node (lf 16040927441) (lf 1044909888931430408) (lf 16040927441) (lf 16040927441))) (node (node (lf 5570207763) (lf 810737553593761820) (lf 8707755023276515573828) (lf 5570207763)) (node (lf 135802102669479) (lf 9298113862040845713436) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653250196) (lf 137999850078246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 135256306679992) (lf 828740400520232974) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 990878240020267148) (lf 918833290969448500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091061) (lf 7822284277342989189172) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 1044943975603830854) (lf 16980386013) (lf 16980386013)) (node (lf 3326229) (lf 891795194289455126) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 1062939680603734052) (lf 2617368583)) (node (lf 11745452171) (lf 1144052852273938499) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 137997836484616) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 747672313524437000) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 3416479) (lf 1062958370958917680) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 9298077826646756917264) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436416017) (lf 891797948303196180) (lf 5436416017) (lf 5436416017)) (node (lf 16577880243) (lf 6789140486433576091660) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156100) (lf 1008895937198424092) (lf 8560226107782356140102) (lf 10182981059645553156100)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804653068439) (lf 114359611818032) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664527037) (lf 882783600880680974) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6510092305) (lf 1135007172595253302) (lf 6510092305) (lf 6510092305)) (node (lf 12953575607) (lf 7822284278442500816950) (lf 12953575607) (lf 12953575607)) (node (lf 6510288977) (lf 138002668978256) (lf 6510288977) (lf 6510288977)) (node (lf 3211553) (lf 9076689879462610255894) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 7674674288259443916838) (lf 4899086345)) (node (lf 90673421238057828838834188) (lf 774698305577123856) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 85221279006728) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 8560117987306438590472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1140973581) (lf 878287698908119056) (lf 1071984262045827120) (lf 1140973581)) (node (lf 64324987297813) (lf 8264916049926136627228) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309199059) (lf 936833944711200790) (lf 16309199059) (lf 16309199059)) (node (lf 16443547861) (lf 936825693676109836) (lf 16443547861) (lf 16443547861))) (node (node (lf 3691175955) (lf 954870334929666092) (lf 114357799944272) (lf 3691175955)) (node (lf 1548467) (lf 9298167914032467279916) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1130512370469748792) (lf 761939) (lf 761939)) (node (lf 9408965512754617893054) (lf 747678905225494548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1026915284114751620) (lf 1008911876090232867) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953567420) (lf 1008911876090298432) (lf 12953567420) (lf 12953567420)) (node (lf 1925349) (lf 6051162634893771505672) (lf 1925349) (lf 1925349)) (node (lf 3457327) (lf 9002758795676143108132) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 548883) (lf 3162419) (lf 936838887815643172) (lf 548883)) (node (lf 3154436103) (lf 1135012670153392192) (lf 3154436103) (lf 3154436103)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 7305541231908302716936) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3211609) (lf 7674728331454972461094) (lf 1138699)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 85221546786828) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307900154029) (lf 8560172030501967134728) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 783705504496336912) (lf 130850474541104) (lf 44531361898505)) (node (lf 93091568025198314593222676) (lf 8264925057125391384604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 1130534358420930582) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 828739305840508940) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044238822162438) (lf 1008900880973979692) (lf 127551939608664) (lf 10256777044238822162438)) (node (lf 1564843) (lf 7527082325669036064814) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 1062950677531951160) (lf 1810643) (lf 1810643)) (node (lf 1729453183866994784) (lf 81372450783252) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 828752499980042276) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 954875276826345539) (lf 3288653833) (lf 3288653833)) (node (lf 97926681115943859833552900) (lf 1008923970718318664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 8707529810309797806088) (lf 16443580645) (lf 16443580645))) (node (node (lf 42333143932933) (lf 3228003) (lf 8707908129171172032550) (lf 42333143932933)) (node (lf 91277957943850287122169894) (lf 8264952072126085890064) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 1130485979371716622) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735087) (lf 8707800026287440527368) (lf 8523735087) (lf 8523735087))) (node (node (lf 114908697059469) (lf 963877532305375248) (lf 1071957873766629432) (lf 114908697059469)) (node (lf 30239992635415) (lf 918820090991411228) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 90168544419876) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323415) (lf 7305586271203111387150) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12349243528) (lf 954870335063883822) (lf 12349243528) (lf 12349243528)) (node (lf 4094074909) (lf 1144009971320029230) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 1062957274601717828) (lf 6510321741) (lf 6510321741)) (node (lf 3178761) (lf 738672805482364950) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 9076734923155465437220) (lf 10000375941)) (node (lf 10920940896786848186376) (lf 1135024766928781398) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1035945575395639430) (lf 9372081019704308629600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 9002749773083725561864) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552868493) (lf 3162487) (lf 891820483057057840) (lf 112711552868493)) (node (lf 3288719377) (lf 9298023783451228373008) (lf 3288719377) (lf 3288719377)) (node (lf 7449665551) (lf 1044920335231418382) (lf 7449665551) (lf 7449665551)) (node (lf 15973843152) (lf 1071931486695702536) (lf 15973843152) (lf 15973843152))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 1044942872669519940) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9372080982320913285148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 1130534359494672422) (lf 65426915254295) (lf 65426915254295)) (node (lf 1007731) (lf 1062927584633159694) (lf 1007731) (lf 1007731))) (node (node (lf 516111) (lf 1008905283517022260) (lf 516111) (lf 516111)) (node (lf 1564735) (lf 918833285130944564) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 1107994370387132486) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 82471962411030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 891803990382477350) (lf 9597689991)) (node (lf 26941055131661) (lf 7084252365015470014480) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1130512367248523272) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 74772696662024) (lf 7449976939) (lf 7449976939))) (node (node (lf 385039) (lf 3359103) (lf 114355115524144) (lf 385039)) (node (lf 16308953267) (lf 9371900831738748370960) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 1044920335634071572) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329300533) (lf 8560027917512914272268) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 1062958370959065158) (lf 10537312389)) (node (lf 1515703) (lf 9371810775139363586092) (lf 1515703) (lf 1515703)) (node (lf 1108003719927611542) (lf 129752774836272) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9335178535360133824700) (lf 8560226076996030562318) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 105557948653632) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 1008906378532159542) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095056) (lf 16845373528) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424553) (lf 9076843001849941131286) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1071946878650023972) (lf 1204357)) (node (lf 127005338427527) (lf 1144019866924638272) (lf 127005338427527) (lf 127005338427527)) (node (lf 1630403) (lf 8265096213702441074752) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3391835) (lf 882796795020214310) (lf 9597722763)) (node (lf 1062944631225090188) (lf 783705504831881232) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928551661581) (lf 1130512367516958732) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 9076680864566774104072) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140957193) (lf 864770297587589136) (lf 7674728341350577111096) (lf 1140957193)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 46734814781461) (lf 137999715532836) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798700558169410289718) (lf 8560172032700990390284) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14429642887) (lf 1144008874291871788) (lf 9076870070726705397868) (lf 14429642887)) (node (lf 1466523) (lf 9371756733043346669614) (lf 1466523) (lf 1466523)) (node (lf 1827027) (lf 101165472677944) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 8560117993903508357140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 7046750217) (lf 1135019264605519939) (lf 7046750217) (lf 7046750217)) (node (lf 954875284410613892) (lf 8265096220299510841420) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 675614716802023432) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3178861) (lf 9076861025044543668262) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 819734301850910736) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 85221681004558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 1071931485487562760) (lf 16040911023) (lf 16040911023))) (node (node (lf 936828446616682632) (lf 1134986279256612880) (lf 9076861034940148318264) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 1144000075715379228) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1130504672680280102) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896681) (lf 738668410120208398) (lf 16577896681) (lf 16577896681))) (node (node (lf 1286173) (lf 1135002774548742190) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 8265105211006091182126) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1107993270875504708) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 8560027923010472411158) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 1071946878650351652) (lf 13221666949)) (node (lf 7181017131) (lf 1135030259721961539) (lf 7181017131) (lf 7181017131)) (node (lf 40136939708425) (lf 698136016694919176) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 7231871349203642138632) (lf 16577847527) (lf 16577847527))) (node (node (lf 6346382602072256233604) (lf 3309943) (lf 1062957271447273520) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 963849490866438160) (lf 35737416605713) (lf 35737416605713)) (node (lf 1504262754050555918) (lf 1130534357884059662) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7986913395) (lf 7305550241306580729868) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190509587) (lf 918841536836894748) (lf 8707908145663846449220) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 7084360466799689891884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788998) (lf 91269868027942) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 9076626824669780443150) (lf 2056427) (lf 2056427))) (node (node (lf 794653) (lf 1144013269854871604) (lf 794653) (lf 794653)) (node (lf 8523358271) (lf 8265105214304626065460) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 1044949473161969744) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 7305793441184017317910) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 1062940778772693030) (lf 10134610055)) (node (lf 59926672416805) (lf 7895909104260166680592) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745161) (lf 1044920334828765192) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 1098953083654111240) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174434898054) (lf 3473791) (lf 127550328864816) (lf 79174434898054)) (node (lf 31339638579237) (lf 9298167898639304491024) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206673) (lf 738675561106538518) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 747674507178983436) (lf 16980549875) (lf 16980549875))) (node (node (lf 14295408773) (lf 94562832375852) (lf 1044943973791891526) (lf 14295408773)) (node (lf 1581241) (lf 7822338316140471222316) (lf 1581241) (lf 1581241)) (node (lf 48934106603593) (lf 135250333057072) (lf 48934106603593) (lf 48934106603593)) (node (lf 14093889002893577470014) (lf 78073916227598) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 70922862534705) (lf 8265105215404137693238) (lf 70922862534705) (lf 70922862534705)) (node (lf 15101296848) (lf 1099005862830047336) (lf 15101296848) (lf 15101296848)) (node (lf 3440941) (lf 6789149506826970382372) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7305739405685070168100) (lf 1204359)) (node (lf 1035923583015338118) (lf 112163272884296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 9298122889031309770816) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 7231763262812585050120) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3539291) (lf 891803994274971686) (lf 13624270987)) (node (lf 1433647) (lf 9297942718657935556624) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 1044920335097200652) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 8560181037701221892104) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435957261) (lf 89619861930000) (lf 7674737348549831868472) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 8264961085922410414108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 1130512369127571492) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783975) (lf 1044912086343942156) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416376981) (lf 864786796906020910) (lf 12416376981) (lf 12416376981)) (node (lf 2056347) (lf 864786790799114286) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 1130512371275055172) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 882786896731209748) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8560181053094384680996) (lf 4630618117)) (node (lf 3825508361) (lf 1008922871206674499) (lf 3825508361) (lf 3825508361)) (node (lf 1630279) (lf 9371954907919625748556) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 738665108900970504) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3309933) (lf 891813885987192880) (lf 112709673787531)) (node (lf 1071952929991475342) (lf 8264961079325340647440) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 1130504671069667342) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144045712696983726) (lf 8707908112678497615880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114358941221000) (lf 774708756574732316) (lf 7674737355146901635140) (lf 114358941221000)) (node (lf 93696104730988573316399126) (lf 9371864809538799108124) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364884) (lf 1130512369261789222) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16510779624) (lf 747675609374965774) (lf 16510779624) (lf 16510779624))) (node (node (lf 103914386137229) (lf 864790088998453300) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980123837) (lf 8264961099116549947444) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 1130517868967493702) (lf 8389369885) (lf 8389369885)) (node (lf 3457297) (lf 747680004737122326) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3457357) (lf 9003056033251550101540) (lf 1543577607)) (node (lf 11745468587) (lf 1144037463741677664) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 747682759421771784) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781927) (lf 8560036922513145774088) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980775231620) (lf 3219847) (lf 936857579513495600) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 7822338300747308433424) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 747682760227078164) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 8707502790911056789516) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182836931262867980292) (lf 963856087936163868) (lf 1062957272789778500) (lf 10182836931262867980292)) (node (lf 3825655861) (lf 7084369473998944649260) (lf 3825655861) (lf 3825655861)) (node (lf 12618104419007622332438) (lf 138001863180336) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852675792889672658288700) (lf 882783598196326414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 4362313745) (lf 1008906383028650038) (lf 4362313745) (lf 4362313745)) (node (lf 516143) (lf 9372080995515052818484) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 1098992668690514000) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 7674737329858134196246) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 91268055433254) (lf 13355901063)) (node (lf 90673421238059478307651620) (lf 6420241635954756255760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 630859) (lf 1071941932593037320) (lf 630859) (lf 630859)) (node (lf 68726792429645) (lf 7305739390291907379208) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 95667109314694) (lf 3211649) (lf 135247849783344) (lf 95667109314694)) (node (lf 64324987412501) (lf 774704902646890524) (lf 64324987412501) (lf 64324987412501)) (node (lf 7718215763) (lf 882787998591647766) (lf 7718215763) (lf 7718215763)) (node (lf 16980549861) (lf 8707610877302113878028) (lf 16980549861) (lf 16980549861))) (node (node (lf 117110136348821) (lf 918841537910636588) (lf 1098987169320435782) (lf 117110136348821)) (node (lf 417835) (lf 7896161321232462676012) (lf 417835) (lf 417835)) (node (lf 1549287205854937160) (lf 882806690289319992) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1148555360443678910) (lf 738671705970737172) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125906229502117) (lf 963875884313002048) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115624304824) (lf 918839882200711232) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 1130538762238869612) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 8560036937906308562980) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 8707691955289546227748) (lf 1335435)) (node (lf 3825524773) (lf 123151745351747) (lf 3825524773) (lf 3825524773)) (node (lf 97926681115943860034904130) (lf 9372081002112122585152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 8707502788712033533960) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217674763) (lf 3490145) (lf 1044926379995103270) (lf 42334217674763)) (node (lf 61026049810471) (lf 810727102596153360) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 1098963530625744908) (lf 130305886871749) (lf 130305886871749)) (node (lf 8523735147) (lf 9076689871766028861448) (lf 8523735147) (lf 8523735147))) (node (node (lf 44533509398537) (lf 918841536031588368) (lf 936849883469054008) (lf 44533509398537)) (node (lf 1499191) (lf 7896071240443822080028) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 1062939682415673380) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 1044912087954685964) (lf 16577781943) (lf 16577781943))) (node (node (lf 10067542152) (lf 918829986596020270) (lf 10067542152) (lf 10067542152)) (node (lf 4362575917) (lf 8265006131814288850990) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 107760394633284) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 8560181044298291658772) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3260741) (lf 936838888352776228) (lf 9463472261)) (node (lf 7046897713) (lf 1008923975214694486) (lf 7046897713) (lf 7046897713)) (node (lf 126458200121538) (lf 9372081013107238862932) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927751) (lf 7674584199774221926408) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743109) (lf 3178869) (lf 1062950674377408560) (lf 95117487743109)) (node (lf 3288719405) (lf 7527136352371890192400) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 1130512367651176462) (lf 5436399631) (lf 5436399631)) (node (lf 15906709713) (lf 8781713103371979554824) (lf 15906709713) (lf 15906709713))) (node (node (lf 5570224147) (lf 819744752848519196) (lf 891820486949388356) (lf 5570224147)) (node (lf 135801968418983) (lf 9371900838335818137628) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1044926383417786406) (lf 1761367) (lf 1761367)) (node (lf 16510681272) (lf 882783596853985294) (lf 16510681272) (lf 16510681272))) (node (node (lf 990895282651873428) (lf 918833285130903604) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12684992669) (lf 7896071253637961613364) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1130531063107223622) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 936831191234248726) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3408207) (lf 1098968477622763556) (lf 4764852231)) (node (lf 15772016811) (lf 1144052856904466556) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 828747552714588168) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 828737101985349640) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 139279) (lf 3441021) (lf 1071965570347876400) (lf 139279)) (node (lf 12282405043) (lf 9371864802941729341456) (lf 12282405043) (lf 12282405043)) (node (lf 6510223377) (lf 1130512368053829652) (lf 6510223377) (lf 6510223377)) (node (lf 16309182643) (lf 7231862344203410636812) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537312403) (lf 1008892084880957468) (lf 8707800060372300988486) (lf 10537312403)) (node (lf 12416639157) (lf 7822284272944942678060) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 10402594864) (lf 135804116066455) (lf 135804116066455)) (node (lf 1139548161054703836) (lf 7674737325460087685134) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297089473536032784) (lf 1135007169977540662) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 12953575599) (lf 7896071254737473241142) (lf 12953575599) (lf 12953575599)) (node (lf 8657838169) (lf 127553751547992) (lf 8657838169) (lf 8657838169)) (node (lf 3227941) (lf 936831191771381782) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3473751) (lf 828753596807315494) (lf 9740205138888510980100)) (node (lf 90673421238059478307602444) (lf 7527046280379342618640) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053954476615417994) (lf 698136016963354636) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484331) (lf 828737106817253384) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854093) (lf 774708755769425936) (lf 1099005860212703280) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916691) (lf 1044920335768289302) (lf 14295916691) (lf 14295916691)) (node (lf 16443547829) (lf 76971719917580) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 963864884029186092) (lf 9076861048134287851600) (lf 5838659603)) (node (lf 1548459) (lf 9371954890327439704108) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 936849887965347896) (lf 761931) (lf 761931)) (node (lf 70927023841377) (lf 828743699055116308) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1026919682161262724) (lf 1008911880586788928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953567416) (lf 1135012667535720512) (lf 12953567416) (lf 12953567416)) (node (lf 1990885) (lf 6124949611188743929864) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 747687706687225892) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 90165859450916) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 7674476113383164837896) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3227993) (lf 882796792335859750) (lf 1006739467)) (node (lf 130303739076749) (lf 6641611572038928285712) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162629) (lf 828747552983023628) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484325) (lf 8707745983091911983112) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 810737552788455440) (lf 134149009473584) (lf 3288473615)) (node (lf 134702322573461) (lf 9371729701549977747484) (lf 134702322573461) (lf 134702322573461)) (node (lf 1744981) (lf 747687708499165220) (lf 1744981) (lf 1744981)) (node (lf 69826975162423) (lf 7305793435686459179020) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12282159251) (lf 1008913530458210348) (lf 1108015258624950360) (lf 12282159251)) (node (lf 1564827) (lf 7822230230848925761582) (lf 1564827) (lf 1564827)) (node (lf 1810635) (lf 1071957876786708536) (lf 1810635) (lf 1810635)) (node (lf 1729453183866994752) (lf 7231952420594004721684) (lf 1729453183866994752) (lf 1729453183866994752)))) (node (node (node (lf 1089541) (lf 3522875) (lf 7305793448880598712356) (lf 1089541)) (node (lf 7046832167) (lf 963882476215304259) (lf 7046832167) (lf 7046832167)) (node (lf 125908377247941) (lf 1135030259721961544) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 675614714117668872) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3309923) (lf 8781695105466144456742) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 9297969740255699828752) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 738675560569667598) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718443) (lf 936823497874341896) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 1008895936393117712) (lf 101163660410936) (lf 114908697059465)) (node (lf 65424633258007) (lf 954848888547246108) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 91269867372582) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310323383) (lf 738668407435853838) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286299) (lf 963865983540813870) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 7822338317239982850094) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1130533261996294212) (lf 8389402717) (lf 8389402717)) (node (lf 3211529) (lf 7305649325995941199894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3260743) (lf 936838891037130788) (lf 11074117765)) (node (lf 1400875) (lf 1144031961552699459) (lf 1400875) (lf 1400875)) (node (lf 44535120453701) (lf 108862054031430) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577798375) (lf 738665114269679624) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 3211639) (lf 936856480001851440) (lf 95118293049477)) (node (lf 35737416622097) (lf 9371810759746200797200) (lf 35737416622097) (lf 35737416622097)) (node (lf 1504262754050588742) (lf 1130531059349127182) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 15973810384) (lf 1098953084459974664) (lf 15973810384) (lf 15973810384))) (node (node (lf 7748434236364146507923) (lf 878307490923020316) (lf 1062957271447437380) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 7084333445201925619756) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1098969578946330662) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072827) (lf 1098956382188994574) (lf 2072827) (lf 2072827))) (node (node (lf 157234323701774) (lf 1008905279020490804) (lf 157234323701774) (lf 157234323701774)) (node (lf 4362592311) (lf 1008905279020531764) (lf 4362592311) (lf 4362592311)) (node (lf 14832738461) (lf 1130538759688732742) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 7674674279463350894614) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3244369) (lf 936839987327270950) (lf 10134560903)) (node (lf 59926672416811) (lf 702640711539064848) (lf 59926672416811) (lf 59926672416811)) (node (lf 57730333810761) (lf 936833943771676680) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 1044909887320358920) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 3383707) (lf 1044949469739221040) (lf 96216999387275)) (node (lf 16308920467) (lf 8265105194513416765456) (lf 16308920467) (lf 16308920467)) (node (lf 15101206733) (lf 1130531059751780372) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 8707601870102859120652) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147990677) (lf 878297596391964716) (lf 108860241805382) (lf 12147990677)) (node (lf 12953526453) (lf 918828887084433452) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553853078) (lf 130852286480432) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2089087) (lf 1044913185855569934) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 107215269199936) (lf 1368227) (lf 1368227)) (node (lf 1144019871287656622) (lf 1144014369366540342) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101313244) (lf 1062977065811017832) (lf 15101313244) (lf 15101313244)) (node (lf 3244331) (lf 9076861016248450646038) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1098968476816900132) (lf 1335429)) (node (lf 127005875298439) (lf 1144021520621748288) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 9298113881832055013440) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 630578723212591112) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3440987) (lf 7674737338654227218470) (lf 11476770955)) (node (lf 1062952877763674252) (lf 7527055287578597376016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344827939109294114947140) (lf 936833944040112140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484269) (lf 882780302345797640) (lf 16980484269) (lf 16980484269))) (node (node (lf 26939175837705) (lf 864780748316999696) (lf 882806687940509752) (lf 26939175837705)) (node (lf 134702322458773) (lf 7084369465202851627036) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158293) (lf 828752501791981604) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783987) (lf 891789697939456012) (lf 17114783987) (lf 17114783987))) (node (node (lf 14429905047) (lf 1144008871808360492) (lf 9076897092324469669996) (lf 14429905047)) (node (lf 2056371) (lf 7084369475098456277038) (lf 2056371) (lf 2056371)) (node (lf 1827019) (lf 138001058365496) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 828743703887020052) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 882795695508586532) (lf 4630585349)) (node (lf 3825606693) (lf 1144026463994478659) (lf 3825606693) (lf 3825606693)) (node (lf 1026932878448541828) (lf 8265105227498765598796) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098436) (lf 3195245) (lf 1071947979370119206) (lf 81000834017453136398098436)) (node (lf 131403384938639) (lf 7527091316375616405520) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 78073580355598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 1098953083654438920) (lf 17114718383) (lf 17114718383))) (node (node (lf 936828446616682632) (lf 1135014318145765392) (lf 1062950675720011832) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 7822338307344378200092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 882796796832153638) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896633) (lf 8781388847497343172622) (lf 16577896633) (lf 16577896633))) (node (node (lf 1946329101) (lf 1135002771931029550) (lf 1946329101) (lf 1946329101)) (node (lf 12953559221) (lf 9298167915131978907694) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 107762542444612) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 9002749780780306956310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1107975676206186532) (lf 13221798021)) (node (lf 3154468875) (lf 1135030264486920288) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852103) (lf 698139315229851656) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911047) (lf 7305658325498614562824) (lf 16040911047) (lf 16040911047))) (node (node (lf 7526974222789667537028) (lf 3342711) (lf 1071964470836232240) (lf 7526974222789667537028)) (node (lf 4362477585) (lf 1008885487811231760) (lf 4362477585) (lf 4362477585)) (node (lf 1504262753647902734) (lf 1107970730014720014) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7852679251) (lf 7674485122781442850828) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465157) (lf 954848888547205148) (lf 1044942874280263748) (lf 29139004465157)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12617969311018801217558) (lf 91268056047654) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 828740405352136718) (lf 2072701) (lf 2072701))) (node (node (lf 532497) (lf 864791194952532022) (lf 532497) (lf 532497)) (node (lf 4228309039) (lf 9298122882434240004148) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130531063778312272) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 882787996242837526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 1071947978161651750) (lf 11208351879)) (node (lf 59926672416781) (lf 8264843985735028801552) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485877828) (lf 1130531058946473992) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9224444023324234301610) (lf 1107960283043069960) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 3506559) (lf 129749620555824) (lf 783705509597364358)) (node (lf 31339638579221) (lf 9371954874934276915216) (lf 31339638579221) (lf 31339638579221)) (node (lf 123159329734800) (lf 747682760361295894) (lf 123159329734800) (lf 123159329734800)) (node (lf 16443662549) (lf 7231871351402665394188) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295670933) (lf 107213927022636) (lf 9076861042636729712710) (lf 14295670933)) (node (lf 499755) (lf 7896125292435443646508) (lf 499755) (lf 499755)) (node (lf 53332287348809) (lf 10402922544) (lf 53332287348809) (lf 53332287348809)) (node (lf 14093889002893577404478) (lf 9076861011850404134926) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 3557138469) (lf 954868685058244672) (lf 3557138469) (lf 3557138469)) (node (lf 8657575993) (lf 9371909859828724056118) (lf 8657575993) (lf 8657575993)) (node (lf 942181) (lf 1071986464089030764) (lf 942181) (lf 942181)) (node (lf 3457325) (lf 7305658340891777351716) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 7674674287159932289060) (lf 1335431)) (node (lf 1035927981061849222) (lf 116553870278723) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55530505183301) (lf 9371909865326282195008) (lf 55530505183301) (lf 55530505183301)) (node (lf 7852630117) (lf 7305550239107557474312) (lf 7852630117) (lf 7852630117))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 936839987864404006) (lf 7453250302387237781643)) (node (lf 26941189316623) (lf 9371729694952907980816) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939107644646129676) (lf 1130531059214909452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 8707754990291166740488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398541) (lf 79169669586960) (lf 891813887195267128) (lf 44533509398541)) (node (lf 9002839869819446395028) (lf 864776895194464284) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995510293) (lf 936838892849070116) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783959) (lf 1062926485121859596) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416376969) (lf 864786790463569966) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150015983770) (lf 7527136368864564609070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 936856485035114564) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 8707755005684329529380) (lf 2483200005)) (node (lf 7046897701) (lf 1008922877850550356) (lf 7046897701) (lf 7046897701)) (node (lf 5839069255) (lf 8265105231896812109908) (lf 5839069255) (lf 5839069255)) (node (lf 7986815079) (lf 6789140484234552836104) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049483) (lf 3342701) (lf 936849882931986480) (lf 95118293049483)) (node (lf 1071961176664260750) (lf 9297978747454954586128) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898083468) (lf 882790748645785614) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960233) (lf 9003056017858387312648) (lf 16040960233) (lf 16040960233))) (node (node (lf 1204243) (lf 774704902311346204) (lf 891820484265033796) (lf 1204243)) (node (lf 101717107957927) (lf 7896161312436369653788) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098995421161226388) (lf 936839992360697894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 135256306679992) (lf 9002758783581515202574) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 121506572181645) (lf 98966985834548) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 864790089333997620) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 108862053744710) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 8560036930209727168534) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 1044925282094219300) (lf 2617319431)) (node (lf 11611234443) (lf 1144052852273938467) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 1130494775062216712) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582788) (lf 3375485) (lf 108857557303344) (lf 7527046286980976582788)) (node (lf 3557187603) (lf 7896125277042280857616) (lf 3557187603) (lf 3557187603)) (node (lf 5436448785) (lf 85222083657748) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 6125057699778824273932) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182981059645553156114) (lf 963877533110681628) (lf 1071964472044535876) (lf 10182981059645553156114)) (node (lf 4362543159) (lf 8264961094718503436332) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 108862053597232) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672121417788) (lf 8560172033800502018062) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6509797393) (lf 1008906378532118582) (lf 6509797393) (lf 6509797393)) (node (lf 8523341871) (lf 864791188845625398) (lf 8523341871) (lf 8523341871)) (node (lf 8657838173) (lf 1107999867945271376) (lf 8657838173) (lf 8657838173)) (node (lf 3490079) (lf 891795195497594902) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 7231952430489609371686) (lf 13356032135)) (node (lf 90673421184014633310388236) (lf 6641602564839673528336) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7181279307) (lf 1098963530357309448) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 7674674271766769500168) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187857) (lf 734172510832263184) (lf 8590655536) (lf 1187857)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 102158438002440724053245970) (lf 891797948437413910) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549845) (lf 828739301008605196) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957683957892) (lf 954857689941966892) (lf 1044949469739286608) (lf 7822230220957683957892)) (node (lf 11585104751533025017898) (lf 8265096202707324796972) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1549291054346977352) (lf 1130511270958104632) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1148555360443547838) (lf 7305649324896429572116) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 810742502000967812) (lf 963875879145463872) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304824) (lf 954868679756546112) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 1099009161364930670) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 8707610890496253411364) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 8781478931584518651940) (lf 1597579)) (node (lf 2617548809) (lf 123158389325896) (lf 2617548809) (lf 2617548809)) (node (lf 97926090784102505085681668) (lf 954875276826345544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 9002650693891923230728) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3514795) (lf 1062940778773020710) (lf 24740957921293)) (node (lf 61026049810447) (lf 7527082309176361648144) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 1107970729880502284) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735143) (lf 891787501600555016) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436219409) (lf 954842291477438480) (lf 8560226100085774745656) (lf 5436219409)) (node (lf 31339772698647) (lf 8265006121918684200988) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1071946881670430756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577650871) (lf 9076861010750892507148) (lf 16577650871) (lf 16577650871))) (node (node (lf 12349259924) (lf 918841538044854318) (lf 12349259924) (lf 12349259924)) (node (lf 4362575901) (lf 9298023799943902789678) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 138001863344196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 1044916484390453268) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 8560226089090658467876) (lf 10000343173)) (node (lf 7046832137) (lf 1008923970718318659) (lf 7046832137) (lf 7046832137)) (node (lf 117661100425350) (lf 9298167937122211463254) (lf 117661100425350) (lf 117661100425350)) (node (lf 7986798663) (lf 738665111585325064) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787525) (lf 3195253) (lf 1098979471933243440) (lf 112709673787525)) (node (lf 35737416622125) (lf 7822284257551779889168) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747471) (lf 936833944174329870) (lf 7449747471) (lf 7449747471)) (node (lf 130857723298000) (lf 9003074032256896827400) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 5570453523) (lf 819740898585133084) (lf 936856480538820676) (lf 5570453523)) (node (lf 135802505322663) (lf 8265105201110486532124) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106587207) (lf 1130531060959739942) (lf 48934106587207) (lf 48934106587207)) (node (lf 16376463544) (lf 891790796242944014) (lf 16376463544) (lf 16376463544))) (node (node (lf 990895282651873420) (lf 954862087988478004) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091053) (lf 8265006135112823734324) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 1062958374113345606) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 82469278056470) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3440975) (lf 1107975676877520932) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 6346382602065745772560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 882790748243132424) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908967) (lf 882780298319101960) (lf 1908967) (lf 1908967))) (node (node (lf 3154255887) (lf 3473789) (lf 1098987168514752560) (lf 3154255887)) (node (lf 12148170899) (lf 7896161305839299887120) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 936833944576983060) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 7305649320498383061004) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12147925139) (lf 1008913529384468508) (lf 9076734941847163109446) (lf 12147925139)) (node (lf 12416639157) (lf 7896071249239915102252) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 16845045808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1139548161054703804) (lf 891790797451083790) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 1144014369366499382) (lf 303139) (lf 303139)) (node (lf 17114341567) (lf 8265006136212335362102) (lf 17114341567) (lf 17114341567)) (node (lf 8657838161) (lf 138004279394392) (lf 8657838161) (lf 8657838161)) (node (lf 3326245) (lf 8560226081394077073430) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9731907719) (lf 3490135) (lf 8560118003799113007142) (lf 9731907719)) (node (lf 95119232770189) (lf 7822194185559232315408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 698139315498287116) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 7305793433487435923464) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 774698305241579536) (lf 127551939608624) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 783712101901647900) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309215443) (lf 1130531059885998102) (lf 16309215443) (lf 16309215443)) (node (lf 16443416757) (lf 1044912086343614476) (lf 16443416757) (lf 16443416757))) (node (node (lf 3691175943) (lf 963877534184423468) (lf 1062977062656868440) (lf 3691175943)) (node (lf 1548443) (lf 9372080991117006307372) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 101165472350264) (lf 680011) (lf 680011)) (node (lf 70927023841345) (lf 81369766428692) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953551032) (lf 1144019866924679232) (lf 12953551032) (lf 12953551032)) (node (lf 1876163) (lf 630578717843881992) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 828752495148138532) (lf 3522863) (lf 3522863)))))))
set_option maxRecDepth 524288 in
private def p36419 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc71e903f206201743988733207a411482185410d9a14ec0cb8fa88a7718fc20280612502212444b88cd0e1a0c741948ff103ce484a29bc5370b0a14ea02ed031256a064c81e805d1fe23de450c90449ef3018c2a092b9251928667bc903d202e1cb482385eb20860c5c2ee82f9178d017681e840503ce192c10b82150686061c0c790450c7e150495c843900ba3cac5668a190102039c01252b99086234c4419299208d4ad695a8ff1202e4ade1119004a56b192c0f3821720624acc7d4903d0a86405c80283eb07fa2fe2959c71f0ac947c62058627085e10c40b0802504b602d407391f0a563102c21852af8b8606ea951c37d05611ef646987bc8f7f4a8c3df52a788160124953529f90924a7c38648399072144c46a88850af14ab6332867aa55704e40c252a98c0e182401252a7895610ba952c5570b3d4a8e08c9004a53317742bb52978e1e184219fc05925190cf619e833f072d1efe81f9299252e405c3df8ff1044a401290bc7690e151efe81e904503ce192c10b9217063a3ea43df920320611efe31f87bea5331cc494c52a19052233a451c8d5114617da94fc89711994a760f38216918b234c462529ba47e01f294cd017252f08ec80247bf80b210142a184391086211c46988b90f4a1efc03e800103094a5619d8216a52709741cb523fa47e20e2948c02f0acd4a3e3259216a51b101431f854108714a26944865ca517163c2565289912e22aa2b3c4030c3a144421145658aca16342b3528780ee47da942c4f90ac54a0e28984228fc3102c3f052818c7e152c21c434d8ca601ac221434b86960e0c1a6527f807a048c91b527d8eee1ad221ec40d087949ee45c87be863701c4220431786360dec18b52798b6e49de2e685e4a3bf01dc8ef527582d2170c29a52738bee1c2c45188d5118d2d4e1d0839b073a2d4a938c5890b060f8c3bb452b8e3214aa937c1e5008e07da936c8df0fdf22ec3f747f3906a1fca935c249054d49a631a81fea4cf14a42cf526587c20d1292cc85111b621728d2c2a70e864692927d24f24b23b3c0898f40a4c717e42fd86b50d8548de04680d08bdb0b541bb923711ad086632a82188bd717b42c185eaa4c323c4413c377106a209a92fc32f24bb23ac40ac8d11029496e20586310866170c2979194837f069c0df5259820e03ec77d5257811a033a92ac1ab034e033a929c4fb0dbd22fe46a88bea4a30234076524f8212045408f8ec8a49b07a412b8024a4970f741fa5249802e1842019c02900663912923c40500c610e2460c8b91181491616e8396a487079c3288610a48319440348214a47f23543d348019192200291ec84311a61e9291dc51b24732374438c8d110e148de473881ca46b0f241f9442188061082919c8d3108548c62c5859d095d046e086811b02323bea3a9c7410ea51b563a586d4a45f100c30a845d08411b5636a859e8e031c043b040d788ea169424840d381a6002c06b522d8e9217443948776a4570eac33b87568933173c9124493892615f424c52298b4615c42f052278e8e170437b8764a44b1d241ef8778a4471e743e947638b8a1d8a910c7470ec21d8c369862b0c210ffe0f280410c660c340fe43fd87fe0de41fe4791809a10b23c7c0070f221e3a336c66d08f9487e3a4870f0eee163436f521d91ca226290dc3e50ef54866313842aa42f079c19c8216a42b0d9439e452b87c61dd2293c5270a56167a909c64b042d48461728396a41f16fc2594889881a192422147958f2a22242ba477b8e921dea906c40b03ca013c012520b89f2167a666c25505111ede46a87b699973334665859ea41318d4027842ea40f225c41f47df8c92480a3cdc79b0fbd1eee3cd87ba812f06ac04b52059172222221fc40d087d480e2068440a403193c8ffc657056547de20691f6a3fb0df415b51fb899246a63cf87d490c346a443051f990b6235a8fbc657088147d632a8216a32f16f48cb51f3877a06f28f8c47b012d47be0b0816d004947b612a82b6837b170c0de4445881a11128f5c40d0cae11128edc1a723b547a60f386570431479e1d983faa3cb20ec3d8c8c90f6147660d391d890b7239c42d47b991721ee2458c8c91161478e3a38762a3c3235441c51df8cae085a43bc8e710ed1e7e3cf88608fd7236c3f551dd91b2226a43fc89f10fd1e763ce887aa39b069c8e651db8b8e47661d981bea3af171425a51d5876246f28e9c83911aa22128ccc5c72331474640588d10f8d47362e491cc8eeb1d243ba51cf835603b28e6c3c1037d472e40588d111b9472612a82b2a38f239446b51c586ce46728e1c34f23830e2c15d51bf83d207ac1cb51bd84aa0a3a8ddc0650106002c07651b9878e22823e2c8db0f8946de8d683f29013236c40451b5881e10442cf51b389e615428d8c2dd235f09541db8396a35b236441651ab8772059c8ca4a8d839e2a32450c2d5065d1f86318843081e7234c3f040f181e2004c079483391e20fcc3d1c7a310651ffe3d187fe8f1b1e3445085f6a34b46943b751a9917623b28d3c2a7234b23b43fdc8bb0ff51fd647387f48283050401251a389f214d246cc8db11b11f3e47387cea34323bc3ebc89f0fad239647388e4a33f0dec1a3519d875e0fd28cdc3b7051546660d380cb232f0ef40df47a18f421f2a0dec1a702d206f28cac1a70379464e33783910b3d) (ReplayFast.packedGroup 6 0x1d7241cc839106948262db853291ab00d446a44238c3a108a8fbd0070a8a40428fac379069d47c602191e98c4e10ba827c3b323293ec62a5904e9f573eac2a08fb08aef211c9028576a3bf01a4041489f913e406c7f682271ffd474e2e381baa073150c2a29038a38714bc3f051b980d610fa8cfc06b1111464e23d80969a2b344c68a859e9e5f0f848e14d1784563fba473c37d2329236e327844487ef467c1fb48d5891248ba469c73f0da61cf2468c62d085d23261f08346917702c401248a98b7a06ea453c4bd09763cba452c58d0a69227e44f900904463fd244fc22b047a3faa44ec65104291ee63dc9033088e40aa3dcc45b089e409a003c7b9000d05168da8144912f019490148958e9a464a10bc40b042d224e202928091231d0491547018e8e1c0206bc4d501ad1d663a0875883e3077c0f8441d8806107220fc403083d10962018424911f0d4c8dc420783c2081a21cc40508711dc63a187708edb1d0c3b6476b8e861daa3aac7410ea91d5e3a087568edf1d0c3b7483588c2345a40dc83510351f6641a87d88f9b20d43e64821913e2082431c89f1139215e44f88629053227c42b479990521e62401c82910051eb641487ac89ef225c27b4797912e1e5a3d9c8970f65215645d88548f6b22ec3da480b91a2202a3f2c8d10fc9207e46d881e8f27236c3c9485191b62142411c8e710452046473881084a7232412948679192219a3d7c8d50f5d0b6e46982da8f17234c3c545f7915217da446c8a70bed222e45285f68b0322542c0486b911e1602412c8910b01208e44585809043224c2c0481f911a160227bc86b09ed0dde4128376900b20841bb47e790460dda3c9c81f06ed0b6e40282da84a71f9c12940078f26001a3c5c78b000d1e5e3cb80068f331e640035197834e4aba820c64f08790d36206834c867f115c19f431b881a0c6a81fc1e524d140c63a592528cdb103c33647638e8e1d8a3c8c40b0f21405e2059218a00b069c8cb41478352051a36fc74b0dbd097e0f4825e8ee71d243b947778e921dda3bcc7490ef108560f382148427079c109447d881e11f20dcc1a7037106ee0d381ba8383069c0e041ff83ca07fa0fec1e503f907e60f281f883f707940fd421183ce0842216c40b085910ce20584328cdf1d3433747618e8e1d823afc7470ebd1d763a3875c85d307ac1744505882214120fbc1e503ed1d963a38764885f102c217442b881610aa1a1c0730685110e32984429fe301cc9474fa987c648b232ec07723d10a4e2059208842f1294217405d87160e141a34053852640c432e805d1f52018c7f88053200a08f480b833900ce079c10b86510cb61b1a795c4f90abd0a4e81f8ff11f5228f4795428d851a0df41494fa99f52474c820805d00d201848fb9030a3a7410402e865d00d247da8d8c56723a615e2814c58106ee40a44494d178072345a823c06b208b193c90150438c5a4a9a81ec3e123611f2e3e583772053227c41248cd80d2079c920865105560ab482148ab80d210c232ed03f0cb921262c2855e8cbb01747f8806900a640c481e84550c723cac21890450a824a3442488971156233432e805d00d210c482285ef0e1a0c748145043842e0cdc1cb40ab835e02aa820cff1207f401411380528f830ca43e0483fa51220fa814c05d00d210c482281e700a6085c3289041208e1da432e85ef0e153de62e8921a8f83061438692a10f8103be00580ee8687079c1a191f49e57405c029823d200921163c788448677079c19d8655042510c60f3843090df236c4374d178806185494146d5880a345a0a2c6d50b3e05142824e3d80ee47aa296c52d24cd108e2018422843301cc0f383430431017602e9004947b079c51e4d178a8610e202ec05d1c7921ee2c0887b11a2223a51ec33923bd10c632a929480bb08fc029d00500ba40fc0298649081a08942188e3c943315649524443881a01d42ae844280bb40fc0298649081a01747f848cb8ce61ba245cc5bf0a691f8e3248441881a10c6035844080bb01dc2204053a07e40c4218805300ba38f4033806900ca3ea47f88f2b03c2190c50c90170e621ccc81e90452086150c19486cd0e1a232c45c87e3040e0a5c8024a198862017471e8069256e3fc202ed03100ba115c81e48af91aa22ba218d03100ba40fc2188731207a411c82284570a8238f40cb83651f5215942f585dd17da28f419492131fe110c6818903f202e4014218864b143110c6802805d207a1124814903f08ae38f480b8d17086228661118ff08863102c3138043086210bc0f38215042e020c8f88a190e721bbc30886a90cfe1b1250cc343033d233e1378619091a4ab2421c5cf0bd12076473881d06ed017681f805d00a6210c03b807500d601c47f88fa91c7a3cac0f08a190e621ccc81e904520860ca432085450d9a1c3446588cf117220a43f187ab0f82081c0c2800101b601f250cc06b00ee3fc471e8229202d210e02e8053207e40c450c884300ce01a47d48ff10c861cc4399903d208a410c2a1928d0d9a0ca494f4ee187be0fea421d03f00ba28648188e3d0e6240f48239045067e150442188d311064a6250cca1900ce3ea40328ee09433405c71e8a1900e601bc7d48ee183863caa50cc2291fe1017602e80f7200a041c0898f2b24a23b8202ed03f0fbe01723dfc1e723bd14ee38f834a80bb)) (q (ReplayFast.packedGroup 6 0xa249aec62f03f94d6e1d88ee0a6b3059c18a535787624c3a9aac4f90ac14d4e06091cca6a3080c196534f96560304567534d89da17aa993c5b5264d4d2e2dd9306a69311d4265534782de0c529a2c06f00494d0e1b683fca683019407a533f8b764cf634791e29fd3060c7f4533b91c2218c2f05339809607f299bc691018a0a3a99ac0e5038d46a68d484caa66707340e58bfaa6630b5410187e70ff60a92930c7430e120b54930532f876a4c3a996c65308794cae07287430d4a132c42e88650f3e207c3ec88ed038e15243b8532988ea2182993c2d5264b0e9c37381510602203c40587a111ba06cc3ac8099264719c414753218d4a1dba8fdc183086e47ec0e3531ba636131a98fd1cb060121863b7886109954c76209829309220264146531b90c21dc298cc5cf25fd4c5e1b483fca62b1be43b04dad8b561054247885310e2146c278859f1b5a36a43b48daea62721c428d53118dee1d82930d2610ee14c3e1ee83faa61b10dc384856d09e61532985c5bd209d4c26384876ca60f17342f3530589e64b142475303874616ac053930182a206ca97fc5b70bcd4bf63258212a5f71ffc43252f990fe23ba97bc65308814bd641488e0a5e718cc0fc52f19ece4bbe0e18fe2a5db11f42cf52eb8cee224405392e991be215424a52e7818206fa972c5350a624b8e02688d0a5c306bc7ca519d87b60d6c8ce52df809607da96ec36307f94b6e1ec81c70eda05e43828348a5b318a40fc52d78b7a476296ac1f903ee17e40048214a5a701d421f428187b60a02968c629259b01040fd414180da050295ec14305d14a0e15387fb0fcd46462e78776a15b01c482244238a32108a7d8c7ff0b013e8626586398f3e2092156c2ad1f423b0431c90ac9d8301bc7d846398c724af4760518b903a1fa413c517d808e07ea880c63525a10ab688082ad215a18e41128ec0a2a7012c95f512d808e04ba82cc3970daf1b5c1744f6f8c6a013c9524f1f809618cc18781fc9beb21e42a64337809210b2184c635009e10ca156c6391d823dbc8808fa10ca24b4c8c586bb22fa464496a912d2506085435782ad04624162156cdf51be63e84328929d066e085415682ab072e45f431c8ec11ede44040818629254e4b34184804722a612c40fc8f1f025e0ec41df848915ba2b6c3bf8abca50701dc94152d58c7208ec76052d38c7208fc76052d1809e4ac2967c627042d4b3602792a6a59701348e142178092085a964c5ab09e64b1e24a92c590aa2092960c1850a7a111295fc629061607f28c6c0770fbd461e03a87dea2df11e43374fe78c920c6a7d0c6391d8246347f38fa11e3e011c95f4fe7a20218e4760823120b2013c8a98463230d3e86960918b004e002431c8ec12202089411d8231021e42b489690590c963fc4025929d1fce3e8418e8055027201f43d287bd030a14f4444916f0a86461a960c63925823b02961c65704294b0611f9100a31b18e4760918d257f41641189100a31b18e4760918d215a4af61129100a31b463431c8ec11bea37cc880823f23164a9c03b806f22de13147b7523da47a01f295dc51f255f21c443552ad8c6607f2940c2dd07c20d225b4c5830ac518e631c806b16d24164020928103fa4a362fc9202a503440431c9281251a462a94fc3b723794a3611e8227225a42b41ae87bea5031f8c31c518f818a12c236ac189028d18e631c916f2502048c094928d1edd18e69578b6920b2010478f863903fa0edc94f4639a30e45bc956918b08aa18e45b490590c6a18cc8a9918f0e7600d42b3883724661b540cb8fe6a53f4abc8de828f255a462c5b490590082440494f8385071601a4108821506ba0d24303818724994ab68b78b6920b24a048c392ad0892113c8a9917d09d60a4a956cdf31bea2da482c92b9215a010431481fd2502440495d8f6f02464ab478f92af076e45bc5b49059230e0c2c0cb8fa103723f9c2b281af0a862ca295dcdf31bea2da482c92b9215a44040e182231fce065c89652b9808201a495352b78c5207ea957cb6920b201040fb81fb0c5218cc1b5873aa55b088c8964b69a5024abc093917d024607b414691011e3e09ac95b8b6925594ade03290450fbe1b0a957d101255e4ab695b8fe696d305e48c3916f0aca150c2278b688bcb16342f25281a502019c8808df51be64adc82c8041032e44b411e822325594ade119821b045e462c8568ff122594ad60338082a5033f9c94092af83863dba94fc22721594a06940929f1e3d10e62a1844f08714a7e0329250a503461c94f8f6f00ca02648808083008601048a99059051a09ac940811314f54a0623084492502462a956d18b215a4a9e3258629254b4a7410a81fd207a07ea950c63503f94a7e0e18fe6a5330e1414752958c6a07ea3cac6d50a861e544234845880a211436a528f808207da946c4bd22f94a260358082a50712f48b752818fbe45ba934c0430105499e0b383b90b8e465225bc813065d12c62588587096d3ec6157889c9f573eac2a18fb08dab018436a428186c20fd212fc2810cd6097a929c27b24831fbc3f3522f85ba0c42916c655042948ae12e86108e1b151438650398a5e10ca12fc08f04bd3e9e81c8fa6a3cb1864043803504de02b48f284208157089c82440398072042404384890155486e2dc85e2a4330f8c1cb4577a51a15042bb52138b76) (q (ReplayFast.packedGroup 6 0x504a421d34327f616f40e78acb28364d344218ad2a8372b2c0e785bd270213b456952c9891a444a566c7050eed2b2e0e78485269a29ec2f584d10e86073c2de84e71592179c98384750b1a2b349648ad10efe19dc2d8889111ae237c411885509e6123c5658413283305a429952c9878247340de91e301322b2c33892c8a82f017415954158a12208aa09c3e50ef150462de91aaa81f059ca04540d81864732a05c5bb108550261e09194a80b0f04a0291cca80f0b249e4538b8b764e045ff874309da179c9c585cd17f150162538762a8070394a00c6a5054d4ffe06181baa7f74d349fd53fd90aa1f529fdd3fb162e073c53353fb8392072c55d53f987be47129fbc5bb23c5469e35291a70ee14fd632a8212a7e702640dc53f1857a4f229f7c6e706014fb62808146a7d700fc04153e9876a0a029f3c3dd23cd0fe61b683f8a7cb0ed48f153d387b21c249e953e380de08429f0c44323d60d1a9c9d39311b94f7e1ec876ea7bb202c17f53db87be0fe29ecc16703714bee15392fb09954f5e1ee91c4a7ab0e5c169824923154f4e0c187712342071a9e8c81d0fd209d29e7c6f906254f361b483f8a79701cc10853c987460b541aa81ef05fa4e8c13e53c78c5e07e29e2c7190eed4f0e12482bd26c7080c3f3c3d1100a1f9c40a87fb26c54f063eb87fca77f080c15153bd87660a029ddd1cb05fd4ee62db9306a76f09d41ba82fea76b05240dc53b38c6618bc3b251db8186476a9d8c3b5275f1a343b153ad8b820ed498853ab83de0bfa9d4c6770b621d629d3c3c123c54e962d88890a7370f040de4373873a4e6c41683f306e60dc413c83012747202c3f6539b8fd620249cd426386ea098c17f53a18dce4c7a9cfc6af0a554e7623a8494a73709e41ba8300a72721c428f538d841249929c2c68b26fb1a04308537b810204d29b3c3cd0ed94d3e1ac9234961713542f04919874e1b9c3aa4485a6862c2c48c89e7269e0ef48cc91f317ea2fdc9b38bfb26f64e140e88bfd176e2aec9be92e70182161c0dc816502ba1e449c886e7074e1d042d581a3271a2fe42b584f30a3e21b4438882311ba1d6424184851e154e461de80c1037205740b2807f249a4d829c6c3a713ce278c0bc818d031e00949268bd7012e0f4416a80d9038e1f4440488d906061d640f6867105214d9e9a791f317ee46641de89e713c64d9c2de9383232a05240b38bb7273a2ff49c88bf9031a068c03586e725662f5c1aa938ca7231b9c3a0938b89e62aec5fa85ab0bd6179c26885cf17fe037423a83d910461604412886d0fb21e7c28f81c70a8613229a7cb1703924d3c55d538980ea068a9bfc0bd26fd4cfe1df933ea6ff02cc012536d8b1e12ca240c4810a3524660e781cb1232299c9a1934fa69a4cca588c62d25612a3641088e09233073c0e58b0b26860ef458893670b7a46549cf81672712246455682d506a64d3a48cc1cb039e4d0c5858b1126ce4e7c1de85bd232a059c8f98acb2712466448a891926fe0f2c9b682d303162b242d5839b034601a4932834506b22a341f182c315a64cfc568877f236e1d529b6d36d27131b849c8939915a14db61ac934fa7364cfc5684b11a3320ef40e781d30796072c50f934f159e30840df91cd037247cc2c185a1184e05240b3816502ba1e446118bc70dce2c441ac83a10eaa238c3d188dd1016286c98f830507e60b540f68be526da0b0c5d14b119846309c5e386e70efe0fbc1f88c29217e42cc77b8489091a42dc85e868b0d721c0c369877296174d0c1a88b1107a24e2c0e581d3039e2c2c999934f159e0ef48f991cd0372308c613814902ce1d041d08bc705aa4e22585d38b039e072c588939305aa4e7c1b58b0aa73f0ef49b385bd232a059c54e539386d64e4a8d6c3f3235a1d5a9c9d38b039e072c9c9934d14ce2b449cec3bd267d4e4e1a89393269a4e6e5338a9d077a46648f985bd232a2b2456581490b564c7c3bf85e70b9e2b4a9c9d34d2723299c54e91f30dce2b2a9c5cb1107a20d449a1836b176e0b549c593910dc24e645fe86e727254e661df85bb0ec14e5e97a848ea72b0cbc92e876ca7230d441e8836b176e0b549c59395077a4e429cac35107a20dac5db82d527164e5499f8bfca72b0d441e8836b176e0b549c5938d27272fdc8f99391962e07249a68abaa71f11d4247538d874e1d0416a83d126fa16b418088070f9e2074123938d264a2c5a9c6c3d126ce16f455d930717f2060c06e81c6a7172edc9998bfb26f60ef48f981d117fa2fdc55d8741074e4df49c4c6e70602201c40e824726c14e1e0b78534a70b0edc9998bfb02ce07440dc80c115754e0e2de937ea703173c2f3537b877e4ccc5fd85c925ce4dea9bfd005232a011405b815d00494df60a48151162e0ef48ca81b90b7a03045fd937b83a22aea9bcc2d5263f0e9c98f8754a6ef20543e953758c6210ba9b9c65104254dae46b885b09954da635783e505664d9603782b696234d0c9b28b11039e0d945565367877a4da2588d34326ce4d941de8b10a6cf4d0c9b3936b26c94dc627e8146a6df087c835536d84aa0f8414480b3004a082407482b0a6d74da4588c1cb06ca2c429b4c5bd25cd4cce9998b1703a62caa9b3d36706ca2f929b3c1d326cb0d945eb4a1f93ce074c50f536181824d829b1c32b03860a8a9b0c1b9051e0a240b2935ca6bf) (ReplayFast.packedGroup 6 0xa3c0d481ab17ca09b4137942319012f967fb837f07220a3c8e1859d0352162c0d58be5096a50244b9942126664edca11c1fb03ca17fc0124973835206ac4b9897500495086a10848b090e3222a10cc8f091a365aa04c39103520e1c0d582b112ce506c012940912e5506e4ba940981ca32dc2468c7ca76f4edc10d823118a94ede683822518a54e2e9c58233044e341a9c5cd1b043634f25f2c37f07220a3c0d581a90816009430091c30b3a162c21784b317ca08cc10d86bb1a792f960d381ab0352102c0128935241a341c5f291cf09d207344c14be5835606a42058025241a0e1c5f28ca7052e259a999c127239d3fde1bf8391051e470c0d481ab1a823fdc01281e526653fde1bf8391051e470c6a08ff72667086c68e40eb824e03aa8e1c59d0352162c0d581e7004a102c2ff84b52386326499981fb1a394cce2058da504d625d42448dd104661aec6f351c38b16167420584b5238609b44ba9333271608cc64a538b8b16167420584b504da25d49998c89090e1aec6475333881612342458d9725d308cc35d8da0a38717fc20591c304de25d424681fb1a21470e0fd8c8092df0dfc1c8828f193232144b78c85044e320a4b3c1a90356259c4b2802492df06a40d581e7004a102c64491c312de472e1368c80a387079c0d481ab047e312c02080251fef17fc0fd496f881a322c225896e8e0317041dd87009f470c340fc4f818d5a480a344c67f0d121842611c62d0c5614c250dc3c10b92286c8f186ed10f920be40a882e97cb07a40f382b0978f47340228508943f096c15b48918b4a4e7243ec6870cfa18423b2d1cd0b920f048ca80450866496c343876490d31324421c79f10f91b4e1eb86a523490dbe31892cb256203240e0427d8b2a163c2b1427784fa0dbc13b4485839a29920ebc94303ae243a0dbd1411d4611348ad413f8b624ba49d44033a68612144219333027e074c0e78b6b159e0e7401981b7178e1b4c04c80c301763084a1282c906b207bc7ff86e106ca2f9416a82ff101a202c3f788dd04fa4ea433893a7184d1b4e4f08c23239a309c2d686e1073a21a41ac81ef1842171c27581bb029205948e183050962202c33888dd0eb114262e49408836f1b841ce83b902ce4f640de91950132030c61185a10b92308461386770e824ea446b88df10aa11d49c58497104614241648f7e806704fc9998a1f006506d60b383168067074c5b5839d039e2b3c0198099018630844488faf184e1d042d886772752235c46f8855036a170c0db8c2327163e041f88fa2836b074c0e78acf1f5e309c0618c210da6074c0e78acf0132030c61088911f5e309c33b839d2752237c42a88d70b621d040da84751046125c27884130a72308c9c58ff6a0430e7415f93fa9fef0b247c046d3837a46543698c229123074c4488c271f5f172450dc3c10ec122460e981cf159e030c61080bb0162286c33b8891184606f40b485c307722f1c29a853709fa0a4c821842f004a198403f819d00e607bc774ce4320a608b47fb48918cee16c43a081d3039e2b3c50d83cb0dce2f1c1dc816706d60c548ca831705a60e0c16f858303da009403f819b031a30942798ee928362242774c741073a0fc43bf93d1185209243bc86af174500ce5b58033184221a68e68c270cee2784611839d05921b4c0dc83b9178e1b9c1ac81ef2752237446f880b0fde4eda369c39d0292059c5e386e706b207bc9d491cb060900ce4f08c23239a309c5678b6b08fe171c27581bb02ca059c0fb8bc706b207bc37390211dd2014c0ca819909ca3ebc722803310d201543d6807c827f4ccc50f8b5917f6074455d9421027e2fd42e380c3037647344f0816502ba059c5fe8bb728461b4c27581f703de014c2ef905c8da72ff42d391c328521d6446b8bfd0e822fdc4f184eb095e12c423985950b1e11ec3448823004a1c0c279807f0da62fe4096818d00e215a2a14c671284f13ac258413fa6662d64a10813f0ce219dc5fe93a78b924e9aa12c63303fd50861d583a317fa2edca07c5c9281d04fe5fd85a516b24ccc09f8bfd0b920f048e69409281e02640a48bb709aa11d424a885310b2202c3f9942103de09ec1ba8302a8431b843b0484587ca0ae638b85d10eed04fe5fd8b59266611d409f84d510890ad615c83850569211642287410b4a235c46f882310aa123c24a809913c22fdc284941f0efa2ffc35783e509e61de42e88bf893c305a48cb48458e82169444893a90efa508c5ff86af07ca14ac3bc8bd70b060f448ca81bb06fa026415b849501b22114427413f8e8216944f08b9507aa1354072813f0efa2ffc42287e9284121163e7885b1046071c26484f102f2151c5fc85d10e2e158a09fc0e509aa09241ea87410b4a2244a0f88d711be1f3c42d8823103a21540e384c9099604fc247849500c21a8c01a809d1089508e0b3816917ee1b9c5db542184920af413c8275013207bc5db93d987724f62a0fc5a526762242a0ec2bd27f7092413c538b88ea208c286849690874d0c24293fb10864d349c5541b88ea2a32a09c4f310454e2e2de8abb28260f048e69409037a478c3b081490bd62fdc25386e12715504e2f58bfd0b7a4e045ff83d90e862d64268930717f2139ca098bf5109e215406e84750b621f3c42d84c9104a151c0e3541389a2139c5fa80a30cee16c49ce4acb8d5e)))) (q (q (ReplayFast.packedGroup 6 0x32146b2848d12720dfc1c8828f0f1a012c66b84130b1616644c58d5c900718cc7d1478d8b16167420984b5091632146b2848d1272009c1bf8391051e1e3462c80511006316468582351aa1200e2468619032a3574678846300aa043494d84208f1b069c57b803f035e335a245c93906fe0e44147859d0b16122c64c878d096a36944018c710082472c4b38dbf12de33249998dd10912111c5b34af594f62bd40508b6692df00fc67481a701fa31fa4b3d045091624e44018c71008234741c88387043608cc6a08de70c96085444b82b69007122c1bf8391051e200c11f8de6900708c468e8629044a08ec0fc8d411b0a192c3eec35f25391e36027804328363472245c93906fe0e44147878d1006122c2c58043007e167425a8b6d04de1f74246899119c6327c8228cda8fbb010c137896f25d2365ca10811717c9122e1bf8391051e24e43c6880316da122c3ee848d12de1aec4b347dd90061e3449c837f07220a3c5b6904518c631a413780270356327c4b78c5f009a313c64e87dd0f6232846268c8701d9328604380fd0159327e2ce858b0826112425a8b6692cf08cc636448b84de0dfc1c8828f0b3a162c2598c670916045c4b34c9d8c3609bc0f8822f04660bec62e8c6d0e6631da643c1ed025650a415793b698ff06bc0408a5e9323069c4c84b6d8b3a162c6258043008200fc25a91cb190208cc64a86bb284231fc644858b0b3232444c5c5330a262db2401c8030f1a08fc64a8645192a0dfc1c8828f044a08c411d8c831902321c94e862906be07e24b8d429055e089464148038f1a24e4401898b12e208fc6629429055e2dbe1128d3c92e308fc4b88da1009e2d261188d1a92e3043c22689709317411411f8dba92cf04d453e48038462200c03c93b704de24e41bf8391051e16740d4858b0b3206ac906804b0c5212d411d89671f4614e41128d2f19aa351c246851916d9259e1128d2a900708ec3c6864512720dfc1c8828f042a259c354880292e312348f249678c8a4a741b28d0e900700441bf838d009618a496c924310061bc418a4803871a16642188c9e8f1b24e4007801106fe0e44147859d0b260e1c2c5838d0b3222544b382b3131608c411f823b12e21e3468f8deb1006361a4b8c38d0b32320464a8c87100718a4325843119411e362c5859d1272164c2cc889507220e1c4b382b3131608c411f823b169212d415b8027001e00441bf828f04de043c3c68971100612347f38d90900709bc2c9859914fa200c6b98d91147a10c42b191ea900709bc0d38af7119e22dc4018c9c92e3069c68d8da1009612344c88ce48f1b1e346d08619119e123422688ad916a481c210478d8c7a101413786650c962dbc6878d730c521864467848d0c2222b44b886cb0f192dbe325838d0b323fc42188b6f0c5232863088c9f9f461b7a5b7c593086a16642b48d1119da3484246854b16dd2d260078011071a16640278d1b193e343a4c5c391070e259c159858b0b2616742cc88951272003c008838d1692262c209896f046608bc6368c5d193f192c31384310c221ccc36f498b9692312c137837f07220a3c49c838712ce0adc4c5859d034e162c0d584b518be233c24688b715ee200c0768c9d852a03dc0e582d0969324e404081ab07220e1c4b380ed056d262e2ce81a70b16326c63a826f008600fc25a8da919d612344c8496f92de013c0218c5292df317c0208d1092cf259c4b7898b18a64edc11f82150c96346a4c5c96f12ce4edc1188233042a192c636496f92ce25bc6408233043632544b98c8281d706ac075496f8b16167449c8043096a0dfc1c8828f12ce262c8e58043193a34442468b49053225bc6834c9d808608cc10d8c9d091a36844b98d2e993b2d241628be5810229f24c5cd1f0466086c4c54b7381ea332a4b3c93906fe0e44147859d0352069c2c581ab241a012c25a89671b52326c675848d04de26460d78af69317350c6f589738c9608524b3c58b0b3a06ac0d4920d096a24e4020837f07220a3c4b38c4b044a320c10a864b047e32524b3c1ab04de259c2468b4912de03d4a15496f9692164c1c382150caa1dec3528b7292cf317c1128d2f042a192c11f8da092730dfc1c8828f23862f941bf8391051e06a42c983870b1606aca119409239625cc4b382b70566079c012840b285a508449c8c9b12de3254650877923c626444c587690ea2327c3968c9c9273069c49c80a1120213b40e68986a85b472c0d389390816326468e8da5014212244808dd1024e506e1188c7092cf472c0d481ab12ce506c6f782991a82079c01286070429506e4b381ab01ea06a40d5942b03ce0094205941aa39750b48e58c98a813508c5f2837f07220a3c2ce81a9070e162c0d584b5081600940f382b3285250ac4b3942d28123262a16c26b04de3472a15d42b05360a5c6a1542b8b3a164c2c5859919520a646655429835603d2a11cbe506fe0e44147859d03520e1c2c581ab1aca32146b38d0b285209c425a840b004a079c1598d2712ce0a8407a8cac97cb0dfc1c8828f0b3a06a42c581ab17ca359464294231a1650a425984b5081600940f38d2704421aec6b054299a1609c40d481ab12e612346a9840b004a18042175425843e3162a11c37f07220a3c8e15409990631f4640829704da259a8e1c1a90356508a7fbc21b00a52f967fb837f0722) (ReplayFast.packedGroup 6 0x122c2ce81a90b26162c2cc81ab241a1adc0d884bb0462347a210c421191500b60d481ab005a483466b408b8116145e0138c630a1a12ec63a450d867e122c2b38615004e1adc04d408b867e009c2ce81a90b26162c2cc81ab0116114c22f8d91241a06c61188d1481170cfc30a8567004e026c04581b11915108625d8c9a883f12f44b88c7c8363122c25d91ca829b364435b842081170cfc118833f0c2a159c013809b091616742c9858b0b32022c68a84bb083d022e0d8833f0c2a20d42b38027013605340d581a9241a36446238029044a08ec6998d790c96085494e8ff122a60a5418e8cf70116336a16dcda905b632da0a6c61503620cfc41a8567004e026c245823b02990b6e7608d2e829b0b6c0a684bb097a1adc2ce83910b260e1c2c5859903560acc5b9414d835606a490680290c96085494e8ff1052a0c7435b8421097605346818c490115108625d8da885b7016401482251a560b6c3d78ca119663b0425d8d86836300a419f86150916159c013809b0c46098413581b10f4e1e948f092330842143435b81ab035248348e1804b0a2e12ec6bc8d9119b63e8c2118dc28a2f36a40a68d8708463e8c6fb450d8b3a164c2c585991a2a343c02c93b71fe210c467688931a41108611d833e883f1adc68f41b1867e18542b38027013606c402c805700aa34cc67b8ff105a308ec6bc41b1867e00a430a883500f9053668f8d8722a633aa04dc59d0352069c2c581ab192a31b46e68dbb005220d4229840500b206c4168826b1a36079490684af1b422c945088a15013600940258ce5029a0b6e3d3807c829b47843c7814d083d0b4664a8c6d1b9a36ec41a81b100b2114c014859d0352069c2c581ab0462346c0f2920d095e36845928b67142a009402581f319ca2f140a8807d247e107a0d8c1a9035612246ae8da0804f159c19f81a903561f7c6368d5d067e159c30a87df1b9a31b441a81ab035210345b781e7004a009c32b8da108be08c468d804b19ca06c467e82d1063a1efa168c055027201f43d287bd258106c651e8d068117015409c807d0f4e1e943d491e10f5e2004210841f015a02bc16885ef0be2145c2868151011602240d883cb05b640a2641c6ed0ec1317e37686de974f1cc42b14b6f9906315430a8c6718962dbc324848b081a0cfc2ce839103520e1c2c585990356088c9db8c5d03ca48348a984af18be313c2998c690912144c66a82b318ea0a645d34cd58c460e342cc86670c221ccc39886de99072dbc30a833f0b3a06a42c58599035620d4112823b276e320c69b8d2b241a454c2578d2f0a66335469c84890a2604d456a51cb8d6e326a6a9c26b16cd2dbe2b3833f16de31b230ac567108e31b46a9833f0b261664112823b0c2a34f46c18657147a30826a9c567108e31b419f81a90356354c6aed20d1691354e6dd8c6d1b42351e22680329a0f08ec6c14ce39a8634cc2628ca899af00a40178c88993f2d84643c1cd15e531fe1f583f11b1931de118823b1a1d20fe1af83148d331a6422b844d1b351a666c884631b6d00b6016802919011856112823b1a7a10c46c1456789161a6435c8567067e06a40d5883f241a185431b483f907e11942358d96907f319c22e8c5e8d330cfc11f86990c6e0cfa34cc567067e0e440d483870356483430a8c5f0896318c34c82b7044e4b0c62a469987220e1c0d580f523fe0c6a2b3c33f047e159a305c60b0d3120d608e810f191d159e634833f035206ac2b3861518be483431bc23318a5185611f833e8acf0cfc11f823d0c2a312c62e80350466089c6298c550c6e20d42b38c4f1e3e31da31bc43118f218dc41f4b6d8cce490a19fc33f1ac231fc6a88b6d067e35846ae848b006611846438c9e98ff122c19f8d611aba31fc64f803298ff357419f8d610b26166463f8d270862335c2b1803308aa47ac6ab4cd78352164c2cc8339032228f42af4c9f88c2119c6a98d5b193b18b457c4c878086354a63fc221045a342c0208c589843158c2224c1f8472342a5f2d23d11252dd60f9828896db090462c4af9894610ba515cd0b0442349a19fcc850b3a06a42c581ab067e2be4012840b1aa6211c6ad84af091235746ad85930b1635bc2f185d914552d3e6ae840d1aae102c6a985930b16166439987311ad614c46b6855f0a2215045194af99aba122c1bf81a70b260e1c2c586bd1ade178c6ad85d912b60fec57bc1cb13f9262e2c585990e664ac40cc8534927306a40d592a8867f122c35e833f1aa624e462c8d5d08c632146ad92310912356c6ae85930b1635bc2f185d9184124e6245833f127235724b7c4470065259e30186989273354c01f8cd7190a162c2cc85130a661af46ad92310912116c60f48478d7a122a19fc04f008601346858c59067e335a3c6c46900650cfe2c98599046a087c6a88d2708623fc4325929d1ada33c418e80551aba158c2a292ab24f6211c19f88891aad122e1c8837f051e24e42458d65190a1e346a9804318b2013466b8d5d009e342c13881a70b26166411c8235043e259c6b08d511a4e10c47f8864b1ada158c678929d0a8a2be45ba815106ba2d3a4b3c04318b2013c685804d0b16166429a8239046a35843998d508f1b122c6428d65127216742c585990826123425a878d04e2342c020804b18b2335c6ae853308c6144c60f478d8b16167420984b50916)) (q (ReplayFast.packedGroup 6 0x13442ce858b013212cc22f82931b49015e4f38c7100ae08040148111134a3324114894d1b0a02bc038806d1b7e340403e87a52466224c3988df2815f27b48a98ce90c52279c6388029022206a40d5920d1b4a12240d7807d0f4e47843d78423015e37c41308fa293db2694664809913da28466a0806f004d27b668e89e7043e31c24f3c9a519920264032848a813706a40d5809a934b269463884bf097a37bc8238dbe92a307944a849a5813225c401380771335267e7f8864b0b26166403b84311841266e25e8dbe92e325c46a04991861614d24b8c2251ac924e649c920292a3088468e494d9a8208b46f348d5801203d2453c06f01e9225e2da83ad0ead211e6b782251a9920d66b382251a8520c6075806b0299200603b92c28fbb1fbc41847b1897e12f46e047a98b3a164c2c58599197e332c25d8cba8f1f1e3c693823f1a791e3e112822d1ac1159e5d28bff0586349c1018be68a2f08ec6954039804e002462c8039189a01bc2b3837f0722145c14792b7276d145e2b3802700723134038806f00da315462c8391070e088c62e85e918ea0acc14c87310a2d17a600b80190c8a33522b3c027007231340378c5518b2089c636451798a231546318593070e0e342cc8c79069e15a42a583291721001e0038158807303646258c590072009c0048391034e0e1c095851700e63154158829714c24edc1138223035e31b462e92bf189d145e0e18c5081171c5c2af4039804e00e4642810d01f631640328cac8073046408981071896019463e40278916009c01c80eb01150cfe0d388fb0396244a16dc033029b0b6c0a6844b08c236da16dcd911b4211546cd414d829a36ea075c62d00862be2045c08b067e0b6c0138567008203ac045833f0066145c11984611a31159e075833f035606a401285ff081a022c113823d127200cc2b381fd0bd2112c69787dd1ae517a669987dd1af1159e11985170896344a075c0270ace107c075456781160cfc16dc1e503ce4e2a075c03909161ae4075414d88923772075c08b004e0cfc245814d05b60e441c382b701d50b6e01c9333004d03ae0458deb0072009c07592c3198a13146dd414d9bd636841c881a9070e162c2cc81ab1a7a0acc14c938b044618bc02081fd1b0600941ff830b1bda14e467285191349022e42380398916053401c808b0d6e3732045c027011600e40a68651067e122c94e82db0c5e01040fe823d06be35f216dc0390ace0cfa01cc0390116053434d802703ce107c10085e91b2212f416d45e9835606a404581e70f1e009419f814d1d8217a408b859d0b16009c20f84af091204c448e478f80720cfc3c7808b004e053476080410466329c25e8d1280730cfc3c7848b0116009c0f3841f029a1adc76085e9035206ac2068025008200fc3d488d510761ec41198ca70072334a3d4c0410a2d1e3e245808b0b3a162c01381e7083e12bc0a686b71d820cfc2f4839103520dfc0d58da109121e3c2068025008200fc1448d1b19ca09ac4c8478f998a12f46dd45e9829a122c2f486b7192917a619f808b029a3b0463e802703ce06a40d585e90082009420684bd191517a61198c808acf08cc029414d829a1b1a28bcda104663442210c04123850536013808b03ce107c19f8391070e192c10a82b7112e108413092d1029a145c4b78c8f04d6014a28bc567191114361b2818f0e3e0d22210c1ab07220e1c045864b004e085415b859d0b26079c245929d112e03b42c5841f095e0cfc1bf83fb0bd210841b286230ce2069c63f850d0e26145c2f7ca01039a251a28bc1a70c221a0464f450d883e06a41c3858b071a16640d5873906921b840c98533010200941c385930ef20e542ce858b13da279c50089f313f2283c23a84d50ada36b2210c5930b3206c638f855e829b16742c9858b0b32322c1358d1481170cfc045814d271616742c9858b0b321f7c0d8441f835206ac2058043004906c6699821b1a29022e045850d03620e1c1c8850d05621674210837f029a0a240458027067e122c2c585ef0a2e12bc20f84891aa6185228bc38707220ac42f781a90356010c01285171335185625e8ca68bdf06a40d58447083e010c01285ef0d6e50ac4b2826b114d17c65648a67014e29ea2f7c451089e3772210c4210a1b0e440a6848b067e0e1ca14850d0565159e1358d1088430e440a6848b0b3a162c20584af01160cfc1c382b10362108428bd42b0a1b1adc9c54421933e122420fc4bd196d06c625e8c7c829b022c0d581a9241a16742c584af03ca009c0208025029a0cfc24581b112de32220d8c1ab035207940208025241a18bc0d88d2f0082069c2c58599083e0ffc6d581fd0616336429c81af12a214546cd441f844635ca0d8c489088e28520a6c40d004e0dfc0d3838719163644244894d035e072c66d89ed03320fd204dc1e500820092045cd37191e009c19f81a9034e162c2cc81ab044e086c1118dcd00a635f40f2920d0082454c1ff80251b2e337c6ea85390a3206bc4a8402d889600ca013c391070e06ac30a8027011636cc2868dd3005a0acc07a84c5197d00b630a808b18ce009c6d9802d067e20d42b3809b00b206a40d582310476014c6be920d1fe210c46cb8cfb1bae11345f2408b8a2e022c19f85670c2a009c04d848b036205342448c8b083e10820d8c517067e18542b380270136) (q (ReplayFast.packedGroup 6 0x1abc3ba43718e2a4a5a143c047050e07fa199c49d0952167a198c33306e20cc22cec4f310d2153a0acc51505f605620a1c1430dad164e317828503f5159e02690388a2f13ac8ef442180d219547b7441f9e4e3cc410f8e12813706a40d5809a87eb0024901438d839630121c3c3871b6e36cc22d8d90870f0e1c6cd844f1b2d0e1e22484471b910b6e34880ce85a30064924409b83ca011c012403980ae0b4401c878f01360cfc013807705a200e404d833f004e1e3c03782db047e33146dd84c5097a37ac35c8dcc85b70b4401c878f01360cfc013806f1aae32b426284bd1ace1ae46ad409b8136307c6b0409b847e2d2201cc2d1013600e462c8c6d067e18da168c6b705b60cfc04d8039070e0b446b3823b1b0d0b4604d82db067e00e41c38027083e01dc168806f098a0e32168c2d11aad0e36659823b19590e1e398838d05b60cfc01380090c4607f404d8039070e35b411d82251b1635242f4864b06be145a1c6c09b05b60cfc01c802700e601d4036841f0bd220d41c684c51aae0894699438d995a0894654438787ea0e341c3864b069e164c322877b05b6188c19f8027001207f404d80390c96107c18691530c8a20d41c88387056619242c5859906d214d458888470d321da42b343f585b60cfc0138009256e188c0fe801903ca0e342cc8421061a0fd228bc391070e01bc15b82128843188c16d833f004e00240fe8019013600e40f28391070e0e342cc8349083e01bc10982b70cce184437886de883f107c28b8d26883f08941148d5087eb1b7c9be433f808e0fd216dc09b05b60cfc62c8c53045e31747f8809b045e317463d8c510b260e1c2c585990e62158c6348c790eee151435e86b718ce178c63a85d90ed2310219fc09b05b6164c2cc833f1a1631dc7f88ced0e62158c68c8d210a8a346469185930b161af402985e308d21764612433f846a08c46a8841f067e0e441c3833b26ca10c219fc3870b26107c3bc8d6f1ace3fc467881df0c96079c311838d0b3235b44cf87330c761da46ab85691ad61b7c202854b0d9a187c19f441f8c96079c5a78cd4867f49cc52486630c210b6e9db8d27284a342a066c18f033d026e04d82db067e01940668cf3038632ca066c33f05b601a403280cd038632a41118cac87eb18bc14381fa867f009c01e8421035206ac19f802503ce18543d2433f804e0e1c04d837f07ea103420f833f025200cc2ce8437034e162c3d492770bdf17bc0e581d312bd1ea64ab81cb13f1167604d859d1af1107e0d3889285b706a40d58067004e00f421087a90f4a079c20f8025081a0b6a3d4c067004e00f430ac4210136020c05786150d6e1f7c3d487b100a635f41178d5a8b3b16742c9858b0b32355c013822f08423452066ccef044633c204dc5930b32065c066809b03ce10c420f8563106247ac16d48938392073c4a348318c960aee1b2929c8137065c2c985990576026c5d3919e8137033415d840d01361e9215dc0cd0576473c30ac123004d0aee06682bb0c46065c2c985990ac20e441c3838d0e620d3c30a808113161adc158889312a234cc69c848b1a5d185630a8082857703340cb82bb0842009a15dc2bb19da070c65342bb92720aec0e18cee857708840e18cfc819b00cc0cb806500d201ac15d80090332162c2cc8831029a033458883ff0a6925c622a80328577164c2cc856107220e1c1c685e90e620aec1a7889319c625464a88cbb1b8a37046db82a1065215145c84951870e164c3bd859d0b1616644a881c3199525462628cc1199e150c1948b910d4a2fba449cca3112633da210c2870841224e2628d028c2b00f401340cd8c2a224c49c84bd019a34ca49cccc5044232a230ac5930b3a162c2cc80530c2a3452449cd37044237323d2d38b14563582245c449006503366dd82211a25015e02b80330916332403880650199122e0198057038634040338075019b31c46df84571bc1015e24580cd1bce015c6e8839103520dfc0d381ab0f4a04a4638803308ca36949068049094a224a3d2c0cd1bce015c6e887a51b4a24e401e8c71129b11940194939819a379c49c8dbf081a06a40d5894d004a25446a04939819a379c49c80328f4b01243d2493980ae374422c844b18e2369401e87a5894a4952211c39106fe069c0d580cf01a6011c14540cd8916015c6e880cd18e21f7c9678da51a8e36fa066c48b015f04a401e808280af108c664899b0f4a015c64c8049015e01ac49c40af884602bc02b8c9909a20e441bf828b026603324a6c1a90356079c03b80248f4b108c664899b015e13442c5859d095a108c02b8c990f4a04cc1c8837f034e06ac01e8893851603523d2c4d10b16167425680af1a3a015c64c9255007a31c410f8239046a35046f3899f1b09108e6b280af1a3a015c64c84d107220dfc14580cd0246506a066c59d034e162c0d580d3019a012425640af80ae3264268859d0352162c0d58047015e3504211920d095a49546b287a50246089463847a580ae32640d580470352108c0f28025081a1e92211c8931b7e108c6b2806518e202bc1128d40912701ac6388971015f02bc03780770f4b266c66440af80ae326402381e5035206ac012840d1b7e02bc211c4bd199102be02b8c990356011c0d481e5004a10346df8ec1097637ba02bc099134a33240578057142102be4f689e718e2) (ReplayFast.packedGroup 6 0x9548de920d8516011c905c62903f947fe17291fb8dde40c28f5c04103f947962a2876ca39f1c7c0c7853b100215928e5c6290519470e0a893eea367192c63151af8c8e1caa8d0c04f254145f63e3880b05f9454e8a98bb506b22f7a8a9c35506ae2efa81fc6fb0c2140e6147828b008e4ab27f8c01d001e033a44ac89505a10116023804506213e8e1dd93cc9ef30e7413a4c4d8d6231327b7c2b7056601bc9284f458026002406845398b7e12d42ca85389e830ee477d4f318c6601041884efb82ce37349ec4ec989264bd49d24e33875e492a70fc22b1cb512f625e8f4e9bef096c05c91929be7104c24b4df18c52189418b4def8efe2df265bc77f196d360e32f8d8294a327f43bf8a509bdb07a40f382b29bd742f47ff82711ded379e9bb832a8c670c4431981fa9bc31c243b84ddd85ba1bf43788ba49baf1d349494dd58d364f7a6e9cdd100e60ac26e8c2b70562194494e411187764c5207fc5bf241503e607f811101f2041477d4345854605e410083449b9b18cc8be83109b930f8c9e24633862218cc18a40df87ae037c35284d708ea4bea166c85110de12442bf851a858f0b341638b9c9b8b052428443778fae0dda6e1c3130c5e32226e0c0a30cee09da6dfc439070647126ddcf4504e23c9a163c2c705822d826d6c201068d36ae12482729b531a6c2954da587ae037ca004da18756279c9368b669b2f08dc8354d919c9638cc11b8e549b171aac3ba467f8d4e19fa6c3c5830a653616437851e9b07195439b4d6f9ade40249b78e669adf35bc11682391fd535f60328069056135e60c5938c9ae739c483a821f202535be71a82211c9110ce219830900920a226b6c23b047e089483f4d6b844639326b3c65f0e79322e27f87110de2322a6b2cebb0466391a6b0c44b1d21357672d8e71044e3aea6adc2dd0689355e20a914a9aa739c40328f489aa339b473887511cd10b6e16d82889a9b0edc0b880c70371352646b88e5142904467098ec902223d0207fce131bfe03fc7314d4387160a2268ecd1d1cb533f667e8f0481df019407780828a0b14142cf4d419c3e1d4470e4d3da102396c11a8ffc9a730b7438c83469a6f00f41444d33a6e64fd43ba4d2f856e0ac43288d2b80d24a72693d1a127bd31ee1f28c7a9a4714448894d219ce2313c83a4af98d162be268fd3f50cba084403985649a3b391c1108eba9a070b7466d903d0e96340a68dc2a306ea0caa68ccec1068d056e0ad8bf09a2b0e843aa477b8e521dea689c0d904020ad266cc7f109c23362688c3bb0df21a5c3438c889a1f0eec9d74d07873e0e7457d4d0385ba40f41f0874d174919fe33f916e9a031bfc0b7831699fb03e473e4c7b8d661ac463d4cfb8d1e1a5a67bc691051933ce63886550565056e1018bae82af1bc421c400182b600040ab4cf1886e1672677c1eb18f933b612a83e50d5e12746388655239133ae1ab89d499d3036415b4ce582f20d22671c58326d9337e3a68259072d336e1db81f50dfa0c4a66cc4151052124a393c0650105032e065872699af080c7994cd583ea1bf418b4cd38ada46ca667cccb086e15fc2aa4ccb89b6332621b84c8998b069495a819e998313e493a4cbf83520b7c8d74cbb85460dd419a4cb7a74a4bd46254cb39e764f8c8304cad83da0c42654c81b11c5329e0f9925699471b843aa4ca180e60852625c5b10cee312a64dc38b06fa0e446364c9987160df41894c8f82be0092645c2e10dbd32261898315009607ea4c3c983130e1842642c2e10de2487a640c5b10b6a2cc263fc7171ef131f616f802498f70edc8d791bf05c2184263cc031181931de1608249075616c433b80a316ce1fc44148c4898eb23643ac47278b8e0702391c7270e4531c61598c63056d31768ca8c5d037d31b68df922b072d0b3616382cd16952dce1e48b7298cf01bc2184c6380de4a7262ec04501a12dce1e38b9286332dcc18c4c59872e46fc62ac2590c21314e0fa828c98a3012421946d98db21842627c0690421313635986108e471c8c3084c4b8146312626b939c96cf19dc5b34c4784b245ba612c6e10a6d30861de80cb051d307e35786c097df1fbc8104be784b219ba5f2c16f0a6d2f163898a66974f1c1439d4ba58c222dbc105834696e70e2c1484b6f8e261c743084b67814609e25a7c279092a2d2641487f096230ee48ca4af9876e07d412a828a94cf1aa4356861094930f448fd4159906a4e4201bc03702b1098e1d182629073118441c41758dfe05d21b7c63106dd28ae1da83f8912313e4a0c44f789aa224221cc3b926b10186030843884a7102427b41e383c6094a50ac3d326111a5e1dd8696942301ac05749198b5a24624f6c4632521279e1d593a8934b0ef49734307876606f2143c62f050d050e18381428acf18c42b3499f809e4a524cdc3b527ed262e027903e92bf05e42b149578526410c1444951837e2f1c068417585ba05d441f494787b21db249cc7130e3a1a22449c5cf07c61dda434c5b909ce178a1b7c42b0b8e0dba423c3bd270520d606093d89063030c4f047b18e320d223d4c38506f20a2a018c3b90379001e0438031000d1e962b591b28f1f11d42d585808ec7160c2c686d78dfe4e1a34bc6f90ebd198e15982b7011a4d1231bc38506f21a4414746158e2e1ce22f4c165256117662e381be89531a5c3b1449d87ca))))) (q (q (q (ReplayFast.packedGroup 6 0x112471d54cb889a40aaa64c5830a614faea2393eaa40f481c21254c780d20852a62ce3d29871c7c3df51b18a2246c2a60d14922961d448a354bf9d563acc3a88eaea97b16dc29894bb8b1a179aa5cd03b089240baa5bc5bd038152d62db91a2a68f0b741ae9346a9671a3481154b186a60fcaa57c3e50ee952b6a1f94ab83de014aa54c64908794e4e48c86e7272501be0378972a94f0f640e35491a922119422c90c4a94b07dc0fc80090bf24a7269cc35f1a7136fe1b38dbea8030efca00524187a24902640c5a719014c861eb932082eb0ee40ba450385ce140a998c391007219c41bf828ea64b16b49924ded879e4cc2331cded0cc549861e99260a6570f649955361877a4d829f0c07527c1528e1e98b8ea13308cc10d9098a8cf394ca3354a19d061174754431386264b2c18852b3831e4aca2f7c5d50bdd527e9d28af2a8c3074ca30545583e65152680c36b1a0128ce2b7857114651b560af86d4a93b398c10f90669ad735ac83b82251ce535ae11d8d6a9c0f397c83182292165042e0a4819a81fb03e408180fd0216381aa4dc3e7072d526608e81171bf1525e03a84448caf195c3084c51809210ba255c4ab18a152561a1855ea92739cc2258e74a923432c22690d8a91f4444226911882e305c4216548da8ee51e674194791d51522e7338e5f08963982a44c5950b0e14d2a43c2c116c952161c183790625520e0b381a4a903028c09f547f80360034068547d843608c4728547b83ca51ea653c3b70516329c14746f385c21bca835c465227d3fc67f882889adb35b48355477a8ee45142269162a8f707a4145547988963a4aa3bc45908ca44daa3ac5a50b463002a39d10109611b5628086d4a8e30a4c21587910c620c5aa37c5c9239a02344a8546d9cc608a483346258c4a18a4189546b82f2158208dc11b085951a631392b0a847169c2d18c0ea3bb47743aa43198b5216942d18b2e82e3013c18c411b877205c402481b8822b508c08d8115023e37faa33d00720d2087c7324d6d9ada519c113823d1c95519e6b68e55044639ea305c5fd0c15394ea338e53043638faa33c231044a3fcaa32c42f001e184205fc0bf0049518e31792cc8dab0b7c36a49678bf2259a599c5a70b52169459946f38de640c262cc3b718b151860e689429677169c2d485a31675517e1c18146a8bb45648bb84591d41516e0e981cd163151661618d6ea8af18b42154c518c5a3142647c03f191d51560b58050a43301ac80dc04101053fd602087269c831d2416e92189b23390480d8ff5044208e46c8501b9c8209041158d909feb38dc1168fec9c8339047fa821d046a36427fad07f043e39ea720d01b1fea08a47205453a8a6515411082391ca5515671f822d1fe5514e8248ea9043e427218cc3b70092013418c506ba8a6418483582411c91514ea298e6704563972a29c22d045242eaa25c06d00de356a242c1d103a6121253aca75289551462d385a5180d31f68df8c7d072d513e0358132a897512c5a382cb151529d61678a748bb3030c2ec544da1de449677e8271200d0cb61e3832c853342e483e829922494d461e7935094eb0b0c1648a74827f19dc1d5813ea8970b1415e8a78a893170c4d25447802a00240bb52418306071a81fc6ef207d408e2e09240a03f407c3b49022a88b0de43bb5441857a5102a21c28f00964d72a20c249054950fe4cf93c7287b49bc258543ba3de0692a1cc027072d50de8e38756a86b0b549885433831608241a55431a4de4b7c0dc53a3a7460bf2770c3b31dc122462e18890a85f170c0df542d8c5e07faa15d2cb095d4afe95f8bd0a50709249415429818e50960b281b899fb33f47a754238236381c0898e62a843256c0ea89fca8370b54941541980160024076540980f64d6236cd1b50db2167aa00c6950db71bd43af42e98db60ba29fbc7191b5a0d240bc81c6841f083c1a55301874a16bc98053ef8422313c039819a9fd31c247f453dd8b8214c298fc6e702924c7a9c1c5c702ca4e0a9e6c1cf03922c7a419c83314294f1648c84f315194ede37f9346a753072458253778306490a177d377038d0bb617682ef0365032e1de80caa73b08b483a4de187a6378229cd2f3278e49bc4c592df0a714e4697993c70ebd4e3604c91cca7170e6c180538786f606fa9c1c0c903754df65c4835317254dbe1d08756a6db1c1439a53658e2213fc2af53599cca399c22a8e60a68b1c4438d938481bf092416080dea6670f441ec8bf2a62309241d1879298431a4461042f3874e1d6213ac7eb0f260bcc13a4dad8fa21f543c987fb05a636b415144a9877e12a2641c3bf19054c2638b92848dbb1b7428082e8a5d31a3c81c875ea5cf0b941a342ff85aa0bfa961c6b90519140e28186dea58314cc29a86fb085d4afe1a98bf0a56b1c7c39e4a5194a2292a955c5c126214aa623a84d709954a861718348a5370ec41fd52978d1a1d7294ac709111d4a4e1e383cd17e54a469ee88048d271714349527b86fa3dba93bc6f70e711a4e349926d8dea1d723bdc3e30ef549563248610a4970dec1a452418dee1d72177c2f705de490413942ed87460bb2178c2f104e50fde1ed871907ed492633886c09b4b1fdc6d242ed8f861f2440e87ef06ea0bb4139524387a61c2492f8a148297052c0a78798a47f0a2491ec62f23d548c610482b0a457) (ReplayFast.packedGroup 6 0x2aea272cf19044e3bd2081c4ed09ce034c35d86b9250e040a25ec4571e29040e76084bd1e3a3c647698eff1e22040c118823b1dca3c0414988031e1a3c6c226875124262b4225ec23f1df2127e22c8032890f0ecc0dc44218e9231ea082c3bb0b764c52056c3df0eed018629b84f9032614c42c19354806b00d42438e9e809f1564996402f8cc21cb4323802f002200240078061009a010c02794c5042a4a740568b6f0d7a1aec12e916f0cde522480b404f805200bc03080430e62013c04340ad815a04148b3845322f5041622b846922c102b67598ea7089e3a7a043cd3d04520874723407d815a458489e845b22cd0186017802900c2010403e94c5010e08bc20e407d805e018402080090052041403e8086883b43dc871844921a50416323920280c3191c0178009006a04149018486805f1984323802f083a1cb401480610e62041424394c5084235ac869442188c610848514487a27a118c8b344798446396a20ec6470e5a1984014802f00c210747599167231a08a48514421844a43da20ec661085e191c3968029005e01840828469083a128c8b090eb231a089484d441d8cc24ac421785bf0052107435d849b084208ec87144218cc2191c99687df0e22155c2ac8894883b08ec87541059d3e463472d8029044639c2030c03508164ac4217850708fe018422784571d8e3a9c9678c9d0d76383c7618e711d8a09bc30b86650cf622cc460822f1c8e079490581fb05d60edc375828f0d963152030ceb3047643da01ac0351d6611348a540358892115c747402f805200bc01a8061089236c46d790d3045e088c81792b9211902b6056914b088e45ea056c435089e537a043d4b920a101f610e822f29a241a201ac02f0c8e00a401a8441227a459c22d94df015e438c0348223212900d6017872d00fa44f48b391751e26187422d8511006a537c35e86bb21c645c48b988cf091a481c45a407d8c8e110202acceb13f900be330802908164ac4217802f00fa021c02a92d1020a08bc056405589d616fc33086470d2212cc362828d08f2079402a4087a512477c84a808700510b4609c800680fb00bc03e40ad8fc6438a03ed2cf0cc210bc2058647005202b4062807d25a204141178117843a41d2082c7e3207502b694491df212a021e11190e2805f00a4017806180c243da03ec1e700d234ac91687131272299c36240619bc63794111822f21464ae4828405586e2482c94f86b4805f113c0178dd91bb600a403080530842015484d4061845e43aa02ac22321d500be330842f00f200a428b86bb09d649a4393802f215e131479c402f8446354c2629104805319843989127005e00a402a842f00c239f43f1911b089e448435d84eb22621c9ca72406188ae446c8c690c3044a420202ad1270012010c73e84570fbe446a014c02f0e621cb489991270cc200a473e85f300aa01847e5806723e211fc93484eb2242176c2bc84e510ce221a030c731005e00a473e87e322361984893872d226617cc205864700c201a484086430f2901863ca86430c7a420489881e71a562f1491640558e6200bc0148e7d0fc6446c33091270e5a44cc2f9804301ee477c840864300aa1e547e5405581ee00bc39880291cfa019c93440298e62045c7e5805500c23c14014808700fa043c86140878e62449c08b8fcb010e446c2a1802f0e5a44cc33087ab240a17cc2ba40618e62021c88d802f259e448425e8731005e4b3c8909127022e3f2c043911b0a861cb489986610be6121c4419233083a0184840863d1d8244c2043c731005e191c04380ad259e4484082831b1e9d02b603c8fe719f9021e398802f00f2045c7e585f523d211fc02a866105a2448410b8c9d1fce3c148978f4f0052021c03e87a70f5e02b413790c285a3191c39687310cc200bc08b80790bea47a426887ad256236346c782d1093e20dc29642d1805e1984396873100f2045c2fa92b10c8e47a43d685290b7e36346c782d1066620de2ac843c85a3198432384b3265a1f7c23c871105a11eb603c85f5256216fc8d1843c8beb01340d045f38a0e1454958804d1f1d045e398834321021cc411290c2805f1cc408b8e7d2186046401744878a8615d2017c7312186444c893872d2266045c73e89ed10821eb401794d5044a420403e805506863f2a08bc73121861cc489388ad2242176c08b441d8c86491a08bc72d0e62449c691913322261874a6a88ad2242121c7828489083a20ec433811709c9121e39888ad224253543969113224e00f4243912f22660cfc812803b0bb646c2243c731115a4484a6a872d2266444c30e91271a46121c20e883b107a22c446094e70cf617d437582eb0be6482c81245f38e5a1cc48938d232266444c30e94d5115a4484243841d107622c4a73867b0be620dc9198647043642041a18d2b1f961c7c03094d8a9cf098413692d1204922b6a6a87310e5a44cc889861d0d7a1aec8979131115a3c1409494e6915b123401a88ad119d539e01e8a110e4e446ca72c4c51e9d53563989113224e191ca6a54e3a236112488954e1a22a112488654dfa28611248b054dd886e3a4aa6dc463200107c601d81f0a9b3467c88d54d786b20fca691cd232265535622484631cfa110488d54d38b6e14c2a68d09508924232a67ce5f299b11247304e759ce6112473a4e4d9c9e11247264e399c72)) (q (ReplayFast.packedGroup 6 0xfc43d5430f881a102c01a801f0f2a13b473083f1061e1eae9a18912861f10342768019020e044c70b92511c09007e205840d0c3a1ebc41d8035107a13b4206840b003e44dca3b84e721ae04641f8891d122610541fe89210e661eaa00fc40b081a51dc0118011003e113442085b70b7216ec2de84ed019e3c2c086892f11f6247497080a702ee240435e94c1061e0a32420c40f0822167c2e684ed089a0064205801f01da3d540808840907b1034749840b1d0618743d78867107a0064732859102264944704486789da20ea41ec83d108310dc492483da772173449091b5082a16e448e483b881a102c41d8e831d26111c750483b881a102c41d845308be44da41dc40d081644fc22691588f5f1034205869918d106c6206841103611e563ca840d08161eba41bc4651ac11ebe3d78e7f089e3a023d7c45b08923a423cac4630f29022e206841101151eb623a93968f57102c20894d28f1f1f343c747a79ad6381a3cac40d081611a422b91348d97113486b4001835e000232bd0f50a963efa322d2b90d7a0a322facea91c7e08cc73245918b2217ce08c81071c3516467a181011cc915a6a48948a855f08cc15744bd89fa517a1c4c4df28b50d3e1a78389097a119c7ec81c31ec112f67eb81c31ebd0e26227845125e10d3e1a781c31eca3d8c22a8f5c869f3f7c7ea84551fb90abe14b8237216d0a5e88f822f21cd08ae07289a883eb3d9c87693d9010207d49b081f7209208bc891819725dd07d61be8255037250c40cc9049045e448a09bc5bb055d016e8d086ff2201001e019800700b60a4c2f9861c80b704dc8d0910102de016a09bc13709ce04dc275838907020fec2c48579233246aca1841378b361624257833f0959016e2c485970dfe14d2003c5f30082016c90591a1000e12f46de400780b64684020920b000e01a40fa81371b4507d622584491bbd04de69882271aa9016e1c4800700ca019c03480190be61d341c9874b071e079403f805b197a34d467c81371b7a18a430882b11ab2191c14b834f1b8e0ca406e8a88826f001c2f980691a6a08ac09b405b800e01a402d8455026e08ac69d41378be616242cb84bd0bea44041ff899080b7001c1c480650b22019c03485f30726165c158813700b6191c322856906d607d46b484c5196107d61c4838f069e07d468284c5194907d60fa8cab044632d20fac1f51a5a352c6a2854b06460a6c5c841f5898a088c6c4413787120e4c003806500d20ac403f80190e9a1d2c0f286110c5207d46b191c514e9001e02085f307260e04003840b0bfe07ec32b80af051e12f435e8ddf1b7a11246d1405b99fe070c66340078082020c1c9859b000e1e540578127012d001e02080830be60e4c1c08389071e165c0f28025026e1e5405781270d960bac6478147032e061c7988dd1051e4fbc07580071abe36041118d3a800f1e9c69a8c8d197a365466e81e100b6100c28980068f4f11246988d55044635da3cac5f30b12165c32b91a10dae440232bc6570f2a36e42238dca8f2b116c2248db48caf36546cc844f1b3d17ce32b87ab008201ac90c840d0726166c0f285f31422049c04b80250d961b548dc46cb87260e040fb81fd0c5e0a3a2f9c7950cae1eac3d385f30cae1eac90c839307021b2a3d3d2190f4e0e4c1c08da30d97267c99b82928caf1e543d387ad1b461e9c0f286350cae1b2a3d6c795047e08b43d692871a611eb60f286350cae34a23d5c1e50f2a318431a865718ae1e9c3d78c6e8f2b1e543d584610f591ebe1138c5a8f5b079432b8d5f044e34ea3d5c79508c21194946806b18d51e563d3879518de01ac94687a70f2a31bc0358041243210340f2865703fa34fc3d58dcf08b6377a3d5c1e105d6100c1c9859b024e04a46638c97012e016c0128c8f026e339c00385131bbd1e9e0f286290cd91e562318dde8d9734fc1128d628caf1d343a5840d0cad19ee60b86a5173519b63a6874b081a495230ec61d18d636e42268d9e8c3b187463084571b291876224846318c917ce2f98d9f08ba372a2facd8108aa35ea2f9c46108ce36622bcc485279a2b0c0e58a6e89cb1c6c2af44bd897a112c22a8d9e897b36e42308d94855f0ed43b0410389ce13b435c86bb01a6040c25e8f191dfe382c8238f11055e3b4c2bc8ee504da13940838a7a89cb034c77285f30086139478645f38be6477c77945f384363bfa2bcc4e705263c3401984e588923c52157c6bb097a13b427380d30206382c15780d31fea3bcc77f821b1dc912f608184ed09ce034c25e84e5006615e470284551c1115e69438575844e37f2294c5290896115478545299e0e118478744e589ca13b427380d3020612f401990470a520a4c11982271dad14a6294844b044e3bba294c2271de1139682384ed09ce034c08184bd006614a422584e48ab309b477145298a5208cc76f452980d2406a272d1df0082010c1198edc897b12f46ff42af855e03c225ec033208e3be422a8efc820713b427380d30d76040c25e8eff045a3bb225ec4e709da1aec06984e50066116425e44e589da139c06986bb09ca14a43279045087a004c00485cd0cda15d464b8c951e2a118c2ac8f0c8aeb119423685cd1e16324c6488559885a10bc29685578c6252d2294cf1108da3c3a272c10309da139c06986bb0d72046453d8ac909ca19dc568899b0592) (q (ReplayFast.packedGroup 6 0x1a3c3af461d877e4cf230cc1ef05923ffa303d3a70bff1a3c4a8440b8816523c73d44b58ce212d22f7c68f27c9167e35782b68a530f040e0441d8b8e4ffa207c3bb0629103616e83e30f61102ea49845908ca442a200d00f1ff6089472243ff874e46dc48c43ed89aa507a1c3c89b10a24e3a185c3e31a710b4690e85e0853311d426b932a820303ec0808e0c821b38740868ed483f71c0c39f407d88ea5202030c2330436427200fc65721ad00662e68560802300cc03e8061003e00640088083269a4d0c2f741f187d6435203ec061081a102c03e81fb061607c20f0c3ef03c107ee0fd82d105310c2e00f8019033200440cb808300c2103420587330e6213b429b856510790b462308449081a07ec1f890d885331034205829908aa0fc4862429987e2432a0fdc40b053107c60f881fb07d6107214cc299089211548a74299881a102c89e846122d907ee206840b29c507d62de85e683e3018420683ef03e20fc485a41f1881611240f0c3f12165053686c8461218901f6030814d08c21034224845b22b6102c03e81f107de44520a6c40d081601f403081e1029a07c600f8061081a102c0cb81990e661cc42b285370bd620f20a6c14d07da431422790c683c3103420581e12272119c89a41e188aa113c8a0414d881a102ca70844f2215018630385ff081a00640088061000e07f40fa836b029a36dc88b92a5044642420a6c5ff002201840fe8019003e05341b581f503f60edc003808303c202bc09386bb0d7a0ff40138645237a07c4111912705320fc44cc41f1a142131479a41e18022006403081f50bfe07f4303836b03c2111c003840d08160e1c88e92a50446425a0f0c5ff0022181c00380190816366c88792a50446421a0a6c1f500c2001c00880190c0e17fc206840b029a4a940f09145044e421a0f0c01f00220064041840b081e07c409380af00c2001c2ff8607081a053495281f503fa0bac200844b213a3c547b381e100c6088c891819707fe0c2c7f191811f3e1464168440f8022018400380190bfe181c205840d029a4a940fa9163044e42420fac40d081607d41b0c40f21ad07d60088019003e020c206840b21ae07d409386bb1e8613148784061881a018486b840d00c240cc303840d0032086c11790910576445a030c40b00c20d84207d0ed089643221b0c06108160d840fa80110032007c041840b015e1af4275828d1dfa432430c90ee86c3018400c801f06c202bc35e944c86c3102c0fad0e5088e4322030c06103ea1af430e41f5803e004400c8083081607c4093859f209208bc891819725e101860088019003e020c303840d081e102c03086cb029a07c40578127051a14a42cf8ddf228a41248bf8f15043608bc246909d224625d494e8215119a0d748eb836103ea0f0a294c40d08161e54225852904de451a3cad04904da45fa365c0610d76187600c8607081a102c36584470f72187410d8365253a421a365c6070032014c10d822f212e0aec88e4061803e006436280af051a018230ed02b045e443a030c6070816167c30e80110032007c041812709d61b2c10d822f00c2421c15d910e8d9741342628f2c80c3086c117806104da1a661358f1680c3181c00c801f081a102c4ba8437082a25fc4bd92b300c24a74399907c8c3b004400c801f0106102c3619145209245fc05784eb04da0a3478a8619891a25d22cfc44b046640aa0f8c1f1227e112c8bb41f188a2111c8a2401f803e167c0f882310c3107c6205840d003e17fc303859f03e21a6430e801900224a94365844d044a4242365c40b044a421a30cc1f1003e103420594cb2065167e0f8801f081a102c208c6cb219107c600f846308ae102c206808b0d32187400c8011218a08941189083254e409a045d47708ae11b42319138804717442cf401f81161d3c3ca85ff00460044205883b003e3a0c44386bd0d764e9c34b8eab1cca3ab40fe81770c32199471f8e2304da19e445b879b03e208bc17d8e790e663aba00fc08b081a102c3ca85ff0022104435e801f0d2e07f43998e391cea1ebc224822f1cbd1ebe1178e608823103420587af0363112422a8e84803f007c045883b107a1e5430385ff081a0064008840b08221af434b875d03fa160c71c855f03621cc494e8e75043a393241dc6f71081022e3ca801f081a20ec4338a5501162904a6e8a41081a102c44a86bb086e1eba44aca41081a008c00c840b0a5627640c881831c5611247144867803e20ec527840d081600d43ca889510ce112422a8e850d7a1aec7438e890ea21da4745872d1d19225600f883b149e103420580350f2a221c35e86bb297e3ab439687691d61219e206840b1cfe118474a86bd0d763a5c74c87510ed23a6c3968e9c907720ec9a1840d081600d43be8783141e022c4fc856f29b920ee206840b006a4d0c504878114ba20ec2b7886690771034205803507e239921d7c3af27b51e563ca883a910f1034205947890cf022c5224841881610449ee483d946629042b68a368117174404545ef881628042b7857113f227cc44885ee861f10dc33d401f8816007c1878457089210343ca803508aa3a1420884ed1cbe0fc441e891307fa10dc49285cd0e62157a41ec4ed0816006408381131c2a494470147af9cfe1eae2308e94861f007c3ca840d081600d418784ed081a102c23190c50232) (ReplayFast.packedGroup 6 0x45e8098117218532760f381e5057a080c0f78fea95ef1a9407293d2937f207440393aa8f971f2c981483d83ce079441e48c19dda37fc10f8ed8880310044609071043e39b2055c0ab1fe5089e0f381e5044d09ae80e90bd04d63c0a4a9c2291fd524f645b892b9cba087c8304915868224549a18af6922b4d0ca3048f7868206941b688c9a8c22bdc4ad48c18462086c72c44e9885e14ca16dc3b1001e07a40f2801d05b651ea1a0c4e906da23041a080f711ed13a646085eb068203dc304860103ce003c00b81e5003a13a4983844509ce03b4041842f019e364435d86bd2686164415a87a7051a00cc53a8463299913a61a080f7001e005c27480830349230600785eb09ce1804217834101ee005c041801d0b7a03b43049307088a00cc03d88c9077a01ec0f381e528f6164435e8e3911825022464c0f7001e007462e80d106f20ecc07b81e703d207941588a751bfe03ec20f4035806a00ca086c1e703d62322080c10102190d061a0934d2686243a274c00f004224521a0c34109d24d3449549158b6e16f40bb44e9a69a13a41f488f70b7a182400b9307088a17ac300800f002e139c48a842f010600d2274c3e90efe4d3447b8ca512610d062dd8341078206fc9a6800f003a4cfc9d780d086830d049f489ba868316ec9c09307137e0db41a08953039627d21a0c5bb260e4e044df836d0c12183c3958021002e064422285eb0682003c0f481e5127a13a447b9399077e1bdc0bb819d02520a2249ec93d12ef10dc019493d9fae060c4e781cb127913a60f280170b764c1c3048445139617ac47b84e9006633f42b681ef12ed272e7d58fa7206527061aa8359139d26fe304800f002e008430781910e56067c93b817693774d3447bc9bb0396073c47b49bb92860724487493b8b560a6229dc9e9082a278a253c18f0a750d061a083510b76003c98393810bd6272c25390230dee3274a5e44a78b761d0c2f584d1138226fc279893b07824e9c0df86710132129c4dd8d2d8b5626de23a92c69277003c00b8021127605dc0cf819127d2072c4d943418b76182400b80210c1e4c1c9c089c10682272c1b2844513621cac0c8870903063f6c21b89b6868334b495589bf13820d042b689b6868327042dd8d2d23c617ac3a381e9002e00840f58d7f072e34c40c883410d7a1cf2698cd2d03ce41f40f290190b761d847e4818313620d2c3968221224534b61da89b30782072c49d4d298abe158438281792729348e2e893089a2b480c2b24d0d8d5e0aca087c7150e1e21f481140fd8cfa03f43bc85830b1e478c1be866e81fb0de41c291e30b0e19ba07cc0f901fa526470c810f1d9d2db615b8b6d056134160d88e7e9a07004c00480ce99ff1e6c1498d0099fb16dc37b875d114a4b8ca5e483f85ba20fa67cc7410b5a207a677c4910afe1472675c4db086e1332673c2bf246933762d58415092d331e0e18f54890312044114cbd925e2462392c5b105311c8639287210c2109d613a82f2996b0dac0cf40ad8b9e02b2658c5d10ee532ae2bf854e994b16f49c04c9f86460c7c8394c9b9f860c847da4c978ec2160c2c58777237e0dc25b7c60306be0b7430285f916dd320e1df8c832802478c3418610992b1c644494c9380e210fa333c6670c9e1842648c4b11316014a647d2ab20460dec1bc921f0eea1aac43e4c8d8e32485263ed12723120c848514c7b89e6153a637c5cd1e55229645292fe98db061c0c580be8cd3049491b4141847e08e419f9006812319a4048847c802300440a04c6b8022519262cc01118b131a60088cee98cb0044a1d4c61802231f262dc011207d315e008934498ab00446ee4c4d80223132210c01108412f960088c6c978b004464d4ba58022340a391c0110e45198e008866286e300441b84939802224e25b6c01116d9211e0088846972300449c24b6f80222e92533c01114cd2b260088b6e94f700448f74a1b8022286a43ec01110f91a26008868894bb00449bf41598022056252ac0112499293e00892208c230044308402580220092522d2030c0611f2520c5d10e2e1dca51bc1270e4d28ce27985ad2725283e021842c925f24bc46b4a0989464b8a2bbc64b1a55016602c84570aed28060038d0c93f34c4441649f388ce00ca10ac0690bf208524f6c4f90a6106ae00883e104aa0b7481e8cbf03564cc40228025289648c24ecc991193e26660e58afa917707bc13b40bf802202d405f409b802202ec45d40278022026c013438da8b60e345984991839a074c579497f86ba4a024bdc87110a525d63708fae92a30efc3479226925f239499049258ce24e9a490c5cf0ee524761d681b29227030414449018efa4e9245acd1d043e08e4855489f913e22d41178233043641fa45ac8b5043a365a47dc1970ac9233e228846b1cfd2336029947d29392306118821b0466395245bcfed1ffe089471b48b5a0c2088485d48b391660fbc1f590ea916744841f890b6844f404c82b82271ff922c699d8754912b3a3c44a8e9e915b50dc9ef489588963aea443c4591d01219e21b84c69083026427b459f8f063452157c3e50b3d0a5e1578296907b4174883821b216120ee1f183630e321ee692582808f631cc4364435b86b60eba3d7c00725491e6e37f8be48f2b1a3c9d346cb8d1a4e9a32bd2af0a3917fe2e483c1274e4ebc2ff4645877e)))) (q (q (ReplayFast.packedGroup 6 0x79444f872d1b32278a02fc2db125500a601b805f08021eec115802906ca273a014c227019e0d4401481e703ca372c0f7905f1ffa0ca41128fb3032e391a200c03705920fc4067422b8dca24aa02fc03703d2079402f82cf05920b0c4b289031226256a02fc037132a0b14487934d03d22654162890f03ca0af44b480559226232201bc0370f76017a01bc055006e18040f3800f19fa08ac49585cd10d210bc3e087a7068235640b7853b13dd08ae02a8037002e007415c83e501ea18240f381e5113e480c52086bb0e2e15940c985eb026634f202ac0550f76015402fc03703ce005c0f2801d033235cc49586e501ea107c115805f0f06352a02fc0e5135901563048017088a33f402f8401118624ac16d80551079230e6ac883d93c610dc4fa4401806e22dc0c98fb919fa10043e0c00f002e4d340414401802e007449586e501ea070c79d405f83ce07948019065043a42d201bc017004200dc02f840112560b6c3e08379057206423e0c2db0dca079c00b802103ca00740c88a4101ea1f044d8883d113e42e479d86bb0456176c85b483d802e007407a81e703ca065c6b7841f0d7604cc6ee47c183d607941b5831088030d041b5834100be079c00b802103d6079444f8311062e34e41bc83b90e5a0d1c4ad840110d217340c84401801e007406a89e91aa9017e02f81e503ce227c20087bb86d60d02200c1e500be00dc0f4892b0dca0b6c20087bb119234f448987c1132a273c64e89688f83074c68e8d6b193a2752200c1e703ca227c17589c480bf00dc0f381e500be3dfc8039069043e0874732883d2171017e01b81e7001e005c0f2805f1eea3dec10f821d1c423df43988de301060d949a685dd13a9017e01b81e508023e94461805f0e66403a02fc1390e6207940f38feb00be47dc80886410d9a1f02461c1e51ffe272418b900f05f2276a200c037080227240f2831711860bec4edc3410f7527260f3872d0696326c4e789db1ab21e0c4ea48c383ce41c410e90be880300dc0f381e511862724399840093930bec4e2cdcb06d635643dd48c3806e20f60078017003a020c399934d06d624ac37280f50f760bec7a381c31f811eee4d989c90f06271201bc1e703ca3e14809822719fa35cc3998731107a442487b82fb0a2a187c36686eb11861eec0cb8fc5027200da6f1c1e71ef63e0c1948f709bbf0f5c8d24ddd81ba03944814ddb8f0626b216dc3e305b537667748dd9214a087c75a4dd98472088472b4dcf83de0c126e5c36b136501561ab80550f06276a623c3b90bb1292e5258c47138935661a0941112b5352e07289949a230dac68842db8e320b6a043c0872102409410f8e7c9a3b074c4d449e992d2250c05389e8916b22d468e8ffd045a415a528c5cd10d124ae4958a5094b3169c99d8918940b0f946a5492b94b2282c3be8a04916f079c0f288b71ab224aa6e3c4f9250a530c2b04dbd933e36e602585369b6f1e045784db58f7e52526d8d37327ea1dca6d7c71305ca0d226d1c5af02a2147a6cfc5c10dee408c343867d0ec21cd41bd865f206218422c0c5b108ea16026cdc6771d91366639c802f0e7d365e27385ea861b0c349564d95835229749984d91a34212c214bc29700a5363e355852a991f14ac1b287190d4e1aac62d8738821f043c37b8c8e9b1b0f841c582e516d931561af8c5498f720d49b048378ad631ea0d8c4570361117622e88369ad3001c9534c47877635a2253c365094d27b62db89ec881b0d7c2064393870a0e4a250c0072571024625080908c5318a48f546858d0a311a176c3a905d932ee1e78cba98ab0f8462a4171a8ae05c26c4c3ad23852d9e1d58b66974b0d7c5d24d8187ae469a08dc031023535fe0e893cc978b0dac9db43f786ca4ad21b1c36307ed0e4e1c98bc49af70b9436f4d778dee3302651c3df0571308627e85329343095461049939a02267c3cd42db83d6079c65141d785c6061c93240cf9aee357c6bf8d77019e0ec41de83b71af60b6c1a081d685b7256c48740cf819e36040f481e50512030416d8307262e26844d686010c1e264c38186e7107936060f481e50512033c0608d3d019e50441a040cfa8f61a440f481e50512003c00e80cf268635ea6afc3bf1abd33de0628cf69aff35dc9a18d7f05860b144874d7fa68607a40f289131af74d3446442dba7ce0b6a489c3bd122535de9a189691aa623f49a68d6b83a6260a6b4c1eb03ca4f3a6b1c2d526ed23de007802111ed089e0f382271ac641d411090fe9ac7086c11990aa9ab3079c0f288b7043608c472548f782ee23da303cd590d9635641e085c901ee00743034d6186a60b549c54d5f8d1e51ea6acd3431a7e075ea1080f703b6075a372c1e703d21b924e0c9ef0ae2278a4d8c9c113660d5c4d84d5583ce079476c8eed043a3bda6a9c2cf059625a26a5c5cf0ef1351635c82b49a7f04141a04d3d9a7a074c0e8890e9a7b27f40e789269a77393c1108e949a1b0d948e746e587ca3432371c77d142917de37286e30bed34e60f581e5076e0c42651c365068d256e0e5895a98d7173c56549bb91b2328a4adc9bb03a6256a4ddc3e9137514be30686090c02183c297841d18d5167e2d3859e9a6b171494b4a598f061e0452c4d31877252da294c5c90a51326e6988c9f19363ee264fc329193e4182698d0c1193e3f0a67ec1e703ca) (q (ReplayFast.packedGroup 6 0x4eb448784c901ba23e2487c85d11ee139c48749d5a68627524b2c3dd12c927561b781c9122d274e3a1895a92f716ac248897b0a3923e627688f8939f0c1c51249a38806101c2d89397274924162e681f514a217341b784030812101c4e7890513461d0c9a1894513ca27ac27080a1124d268e482836f1346328c0e48962934707244a249058b9a294448289a3269a17ac48d88f912664d6c91288ff014e040a4d1c36f122d24161b78905122f4d3448849058e86173452889cf080610242028407269a246c48b84d3134624b447b882510ba2154263848f09221a943388677013224148ea88fe939f16842f3490f921e25842d98a2c92b71024202895a93931734942442983ce0094214853286df4d341b749c5a446153a4e0c6c513631bb40f547e180921f821b7cd9706de073c48d49ad887a10fc2fc8009085d26a621789ec86df26b4652836e93071e4419b94b692db10f4996898286df17ac4b6836f09da4e6c4d4496d86de25b42f584ed039e24ca4b6c9ad13c247cc04c896d0bd613b40e7892c92db1dfc2d88743080610242038821104a238442a93a50922134c4b649a38b76179a4cac40308122464373923a86df26541b789a3135a4d343a18407081216ac411884f0b7a100c2f5930709a2123c248867101324e9c80289b1136715b401949b19486248c65b897c935b4d344d4c1cf039623e21b7c36f1347073c9a6891e86df26543a184030812101c2d5836f1046213c436851d269a17ac2688491039e06bc47c436f8b7a16ac4ca874308061024203836f104621b446b851d0292073c9a68b11125a24243bf8918932b26544b181d5269a24ca4caca3b144616f44ca856d260e291a4caca3b0b56288c2018409080e0dbc52d874109a6208c427886d0922146c28e80990dce052469889cc86df100c204840707823ebc370836f0a363674957498d8e0a15324c3c8f71be9260e355892092d3216c4364965880e274c4d180e514924c1c518495b91ee21e42a7494391be215424b493990da146a49ac1c3099d24c6202840709ae1322495c9f127362512493d2c5092124564f585b111ed1ca63948564921f16d42d8894a9217258c5178831126515ee20181370dc202ac0a4930b2762252a290d31310d509fe26885ea815714842bd852480c3018405540d184fe0342483d12b1d7608a4855446584aa0dec171828b237a011c012444d88ca453c226916c88cb119422c913c920711d4995440f85ba103a47ec255207123de2038409103d232655581d117bd22260388888918752146ad48b782ba026a1c4c389006521f610e822f20cd211e2dd84a324da10aa41ec4610892118c895911b0fc639f2251c4a328ad1f061e0946e8f7739c411490748eb7012c9054723877a06fa390c2d527411c361c191c08dcb0f948e44065825200f4032805f24ad1b66366870c801f003c6cf410f801e043a344c00f1b2919b60078c8e8ccf003c6364611801e199a307c00f0e4118360078c828c13003c5b741ab801e06aa04dc00f013502fe00780be8023003c0084607801e19b2300c00f0db114ee0078c648a5f003c62d44ad801e315a20fc00f18a910060078c4c86e3003c5d24341801e1c8a16dc00f06e108ae0078938844f003c5c841eb801e299a0f4c00f1591079e0078a7a83cb003c50d41d9801e21f2086c00f0d11033e0078a5c80bf003c4234055801e293a01bc00f0c2100960078024805f0dec3ad86de805307bc819402188ea332a00ecabd039629a200bc1ef09b2014a007c0291abe4d0c0f58017001e344428489151285003e0148d3f1abe4d0c00b89fd12d2003c0f381eb03ca06640c98d11136607bc00e82bd132a49944d880550bba406200ec1e519fa17748034017805234fc6af874f0c1a1824300860f03ca005c00e8cfd07de3ffc85c85dd149607bc4c3401d805234fc00781990a124d0c46440178592033a007c0291abe4d0c69f800f12d2260c00b81d91269003e0f381e5006e35cc0148d5f2686181c0f5800f121e249c3c089310dca0b6c688890312163274483400f83ca079c01b8d6f0052357c0f58d11002e003c35e902311ed003e00b800f0269005e0f281e7006e35bc6b9802926863ebc9d387330d7a22dc46685df07de27f2007c00f03ca079c01b8d6f0c0200a401792b103d6357c68887470c1a182400b8021003a03540bb85c50d1a4ebc27584ad0eba1b141bc85950b1e1cb4399920324fa157c0868191034100de0148d5f1a7e033c1648037268627f40f381e51382394a01bc0290c0e357c02f8701006e4e6c9a680cf296607a2067d34312d2033c4c182c30f022594372898c83d34d0c0f381e5059226cc4f481ef1bf6089476b405fa686243c16488fc806f00a4017cd5f001e00749cd94b301a900a69a181e703ca00dc014802f00aa088c1178ffc80ab079c0f2902504364202017c037005e4d341f881e903ca243c6a983412822466c1db86911fe100be01b802f05920b0c067822b1bb626a2017c1e5005200dc02f802f04562654162890f057a25a40f48054805f273c0f381e5113e033c16582bd121e26543728a0b13c600bc11384011fd227d2200c1e703ca227c4f1802f002e182468a422783ce079444f89e3005e005c4e789fd004206446cc8c7d11922704297889080bf00a401b805f019e0af44ca810d03ce) (ReplayFast.packedGroup 6 0x15ee3558a4087bf0f7c9a1894487bf02b442143dd87ba21344a2857b07be258c3a189d3121e0db40bc81830e0a24fc1ed87b887bf0f74426894507be15ec96e893f0306256c3a08a2b12c1213605683dd1087074c4ae457b87ba02b44ae85a3129e16944a585a7296625821eec0ad109a25241ee857b1252210c9cd8988908702b4514884310b6037449848438b92100c203884f10da210c4298994908702b42018409029205a428e8a348af721344a481d107ba246c26a8509029205a448f938d0af50f7649689af11260f7442181d11222246c3c184d50806101c2f0941f113623fc42883bd27e61242421c3dd015a210c49448f98806101c4a1936e90a702b404c80a303820ef44c243dd912624b44d780ad0806101c243809907ba24a4514885309ae1242429c0ad060e28d4201840910a621c428d86e10dce36fc4e343dd9126121c04c892d135e100c20381d11236135424888511dc2226c1ee85e0912724b44d7874108061024203814902d223e448488930132269c4e78a2509c6249a4e7c9a70e82103a4d3c0ad146a28a426b857a91f3059c0b4893702d2059c47c489382d205244968741015a24244498a29081e2892484c16702d202b4494891f1212148477083dc91270ecc0b38169029226bc05684030812074451a89c70a3a1b9c43888dd13ce0bcc4c28671112524b649680ad03a229324a4c84d015a2524183939b23e627844d389af145a169452649af815a169c2d88a28934f026405684030812101c4d38a4d145226143a086771046213c24b49a78132102420389050e82074c411884f12a926760c3818b01352626056898d146a16ac5144987815a100c20493d90372271c1de86e7130a25ee28d923913cd25264268403081210144a48987131226744bd8a2d134e121c04c89af0a9e21e442880d6935f060c9de89dc934f052420787431dc2296a4bdc987131a100c20491cd0a121d940a488b70a3a25ec436499d931221344c3898d1292100c2038a39139e47342848765013222dc4bd884f132b249424b497b881210142038877104625ec2a74989909a261c4c4898d8b4616945124989909a261c4a4898910da241420184090a12052428e81d3125526264c389490812101420388771046153c4c6898903a627aa4c6d1cd120926264c485091209262604c8149116e25ec3b284d50af628e24bdc403080a25ea4c3c949015a100c2048405080e293451a8a29239a14243b285ab116e052428e886d10ee208c2a7897b9b26070c0388cb8929302b42018409080e1d044a491ab27b220d42d080991046213c98b895503a6261409b8a2892ab100c203896b026e27aa4a4c937268623e249bc0ad1291213605685c7109a20c48ed80c32356473449b8a4d129328d424c89c6926f23e4482c1d3140d23e60e988f8909b1b2c4268905060e074448bc1d312212416426890503a224b2482d26703a2247c24c890891f327c424c89b4909b02b44948a4d109a28d424c9267138d213605683071087073c4ff45218b5a265224cc7410806102420385ad0dce1482207c4030812101c2d1865687bb24b43be8932826f19dc24b410b86be103a056c3dd0932275409b827f021623e420380ad1446258c2de92d7209e0ecc04c81490af628bc2ec893301ba292414089de8af7100c204840712f502b624c827f015a042a24cc9d5026e23e41ee856d144632944a443dd93aa04dc4828a47194a25521b7c1510a3902b624c8843015904de019813707ba23e42d7896510da212c13f810b08061024202856d08e2274c28e807902f205241b6819a826f365c2bd83dd04fe23e409b836f122e284c4a5856d0b7a213248bc57b04fe042c201840712ca213c24784910ce219dc04c92d7126e0ec4449d29925350dbe0858403080e28b44b092d7013212444b2884e826f0f7447c89b3021604dc37088f9080610241b7851a8af70f7444988f90b5a16ac0858405080e245c4a58a2d27ce15ec4ce886d01ca1a9442d84ce922f042c47c85ad04fe101c9d889612332476c9f38989125a26bc1ec80dd05821a9448ac24925f5224e47c85ad0b5615b42f58a211292501450943dd8e86042c47c890507ba25541d988930b5616b451393af1485224e482810b25ae026413f84030812101c41288550922365c51343dd8e8609fc08588f9120a101420385af11ee217426484c701b21a6c35289a707ba47f4987484d821623e42018409209e052428e836f92ca21b2085c36f122a24144fb8893141a1d0c47c89e50ada100c2048405080e17ac48b881f13a62594426810a922f23e41b785ab0b5e16b44f58945280a281a48ac36f13ca136c48b410b82f2060c436847113a2147403c83650215224e1b78915140e502c26888f9120a27dc4f2856d112603944cb83e5140a4644421c69b0e0a210a449c90506de27dc48a8a072816134447c89e50ada102420284070992292442f89d10f3a2634449491591f216b43a0890506de27dc4f2856d12b6060c48a49658812101c3a1882291f34d0c1b788f9141a4c644f84915992a2742421c409080a101c26388430a99243e2048405130d23e64ea836f11f227c44a2836f2736281c48289f713ca1d0c203934d122217ac06e8ccb09ce245442e48f98bd6134447c85bd07660c1c8f3828112ca285a47cc4d113aa1d0c2028407129e))) (q (ReplayFast.packedGroup 6 0x195e40887f5078e0b0c1018d1a8c6b026ca12461189fe00da2cfc3bf095210aca2b86310ebd0016318842a8007000c0e6800489331cdc3308d7b006d125e38c8dc90b1a103c938852b0d561a9c0ec926d006d103e1728c5e8813322c34b86f906d6076438d8738880f1d1c088869707761be42c285830d0e19f464b82db07061b7c3b986ab03b110161b5879b1a021bfc31a873905b633fc3538685133d100e00786870cfa077638d8711006d04de3389022815b1a9c07e4005815a4d0c4ff81cb000702b40028137146a077451f80030ada28720eec0ad000a04dc51a8403149a16b43a081dd015a001409b8a35080629342d68409080e259467c88d711d24d0c4ff83a10efe24643aa8947138e1b84382836b0e71100e00280ad12ba1b2c0568005026e28d44ae8403081210142038a2913121d9424b8a3f0932294ca078ee1138e3ebc9d3840f13fe1bb437a88231b26184429589d703060d4c67a8d75032a142224cc0ad000a04dc51a8989145225744b2840e892f04dc4c48005015a28a451a895d081e2594529857b03c9103e9d386711f5e1b842018409080e213c43684970a4602640a4852887bf25d46b041db8316032209bc005015a076c52680ad000a257418389ff039e278449480990e8202b4002895d0806102420380c3018228a44d7813683bb224c52941db815a00149cd895c800b00141ef40d7a4461552002c1d103b6001400180d7147215c451040d783b6000c0e98509239a035c24c840f116e0db403f938903b9035e0e9859f01ae24422cfd1cd0a12000c45b807f031a068c1b6892b0ae227921ccca410c9e07920eed3a7080610148e684ab0bba44f2064c0b9019200920edc00527360c1c482400583b6169c3a080030812101c54685dd0b4e001418381bd07321d543708cc103a627dc2b789e4800b00140e981dc800b176c2d3874108061024203800502ab026449340058bba176c2cf85a7000a27849ec865702aa15c448c89b882ab27844bc935b02a9195e51d89cd131e0ef49da840308121b9c48c92390a45148635382da83bb077429085d10b4e1d042018409080e328c4f889eb0b8e499c4da88230e2e1b9c4368523029251148ca4521947615c451141dd881e3b84523856b1475076e00181dd03b614842b5877d0bb64d0c0e989f113d647cc002896a8a43076c2b5852103a2126418389168a43476c06181d313c227c20edc77d0a42289c2cf81db1246476c0e989f683b7076c4fb830724ce28c448c89c28b3f169c3a08409080e2a32290c5a70e8210242038a8d0efa176c002897d077a169c20184070a42124404c87230372170c518891902ce270a290c5a70e82102420392c48933248c2b5891e881f27dc2b589f083bb1df42d387410812101c0ee81bd19820e643708a8d0ea90776001836703b90f760b386d527b2026c0c6807f03390d9e2b8803283bb4d0c0aa40058cee268a001c3df07ba000c00281dd0b4e1df43a787430812101c0e981d11046244444c89090bc2413c2e384d5123507760ee841d0b4e1df43a18409080e074c41188d706ce0e641de83b30eae25ac33b89ea86cf1df42d3840708121d0c41188990bc2213c0e9841d037206f404c80c112aa13545128521262e26f20eec74302924d0c0b487b902ab074c4f840d786da210a002c00507ba000c1ef815502d205243a184030812101c0e8840f123e28e44f891db239a2634512809901ad05563a184030812101c2848a07209e121c2d085c7013228b406bc823109e035a002c1d300070f741ef80ad000627fc00281cf125100160568005149a1dfc4298a29135e05540ee898713c228d20eec0ad013203042cf88f882ab02b40b381691099001605684030812101c28491cd273650340a48099146a28a44c4851d10e621544ca4003815a0f7c1ee8743000a000c1f48307146a0d9c49481dd23b61f6c32b87b702920554284849914990d9e05683070e860d9c526850902924ec432b4367815a0c1c51a87430806102420385ad19f224dc41187d106ce059c93393d9109e28a404c8491033e042447bc179294d195e05684030812101c51a89890cad210e0f2871b1acd04de4118985109e04da3dcc409080e16b49578403081216b428e459f8cee26121eec3df07ba02b43dc859f108623dc47f8a3f194627fa47fc8ff1dc227da47fc5a70e82102420284070ba2328c5658a41132e1a6c0728639099d23de5218ca3140d210e42180ad03a62932421c0ad0e82073c0e98a3f1252210c4d788938ba202b42028407159629044d5869b01ca23dc42e84ce90a702b44189267109b28d429089c690870ae41bc85d88b3f0f741ef87b914b6167c5178843126602b40e88a52908702b452985a70e82100c204840710862834412886b10aa21c442691d9090e170c0a4851d147521360568a530b4e100c20380990182125c33b898e908702b40e98a528b3f0f741ef87b914b611fc2cf890b0b3e02b4529830703b628322cfca3b0b3e1b9c93389cc8b3f28ec0568a530b4e100c204851b10e223742cf934314191ee63dc93a710861a3451748438f72210c3658a2690870f049558faf274e210c9d7876490871bb43158403080a290430891368f7311fc05684030812101c9d3939b1f5e079433889890dc21ee428d887310aa123c26a8a3f0af6294a3dcca311476) (q (ReplayFast.packedGroup 6 0x8c482b44658b7e109c299428994aa0a221cbd09920ce0884873402784121194013839688cb0b9410584648e53200468f818f0e51008e3a4802293ff188c8e549fd8b064a2a0a3c38b028e29523bdc5d10ef527de021803f0a6527c6033806b26a9086610c856080c301848039069044243b2341c7110d0516662cc8562936b48341474917936a51b411d89f089cb16142c184e48d071c6c3978682920f241c48b8e7d045a4202341c6830ebd16668c3855e8b2f16642cb49f584aa35f404180411a6d13a637d84e883f7234c0fd45758aea382a4f8c2231ca11b76147862f0511165e2cb86dd072d27be01280c7012d250e12b894293d70e9c1d28b2093d34eec17949e5980e1df460449e397861df45e049df88da118474049dd8af602b401b493797b62f6420a8bd683e709541db929f0516329c3608d0303e624da4edc6c70d8a197c11349d78dfa198439f49d5878e0f245444171885618c40b8460f8c1e32c24e9c47509aa13224e7c293051916a627c85d10e2e348c4e78cb08b4716a42d18b1a93a3158c4e7c55f031a41124e6c65f0d7631c24e3d1010519270e7bf851921911c0e3818734937b0ef40638a5502ca07024dcc35906ae2a624dace7720f6089485b49af85ce4fb2306c5c90e3618324d5d2b3250e129a4d3cabf158a246454d4995932a22424d1c58516d1265e3378036932b4dd46604917922e241a443ccdb18b106de0db845d110e44d24c7c3cd07ae528a44aca55012d11362268894931b17e43814989a50e42b48e44987803614049764985816e25824bfc18f12fd25860c68960818f02dc063497d831a1584035819c92f3301c600891917710e662ea839912d74d0c2bc494589f216fc36b4399873225ac9ab81d103a625144228ac692eb11d4a0a848e92d70ef41cc930f077a07440e99199157a06f455f879512962b1454d896389aa258a4b2c4df2451258e1b38a5892c3062401247db87aa03943ed4955831205740cf494b9a9a252a4a7ca55072d0e669a1891f03a6252c4aa81d1128a2b1c54d83bd037a2afc54585dd0bbe29041cc82b9158a0e1437380f101ca253a4aac91f129625524aecabd158a135452c4399923e0e624aac1d1077a06f48cc879512aa174438b87730d36074c5458abd158a2afc54d891901ca256e26a847526d525564aa81d3158d25560e98a8b158a2afc65e8a9a929f3d8c7b586b92071252e0b386d527b202dc012818d19690e6628491cd02ba02dc012818d0e2e0e642b2494987ae1f6a4a2c7670f2a24aa4a1c0b7012e161c391492b92561e0c6db492b958e1df4562488b870a40e241ed343011919ee7d781e50e661ab4363434186821272046c287011a073c495408d911601b414391cd0bfe004c04681cf274e19c436591cd0132300c06e939b181616ac624884f10b64aa49cd8c0b0d96300c1e08faf178e496c9d381e5194a20f460b867b006617ac3b484151a8a19547ac493fa80a17aa47ec3bf0d1e23f432240fd8d5e03f45658583093a1c54387868503b249b249bcd69056924b6a0082da8d2b05246b0468585b652ba178c7eb07360f2412482f12621031e06380248d071a54341803680db4d0c49b806d050e1a149a182cf05962d7a494c6550e551a169a1806d050e0b3c0368929125a0a1c0838113023e17ac2738bf9180616c423a81c9163a50441de91f3177a302c37384150922213c42a885b11be4aa4179869b0d0901b69a1806d126f0a1c0e78c149267169461849239a064942036d34312520a1c4918d971256300c2de94110bce2ef42f5858d09a2037423a806d16be028c09f86e10dce49d4605406d97f250445de85bd1806247c8f9805f0e4610b460586e7082a3cf4868806d00ca324c0d187330ad124b64918929050e24b449582870b7a305c5cd85eb17f2037426884e70cf6300c95485b108ea037c42e8b5f10a247cc3918c0b013224c620a8490925b24a41438ca51257072458e4929a686222e4458923839e0a1a48fc3bd2851246e8e3891891170a1c0e88c128f2f1e5c44641e383c6222a48bc2411c3d24463a59210921f051c01245f78f32000e00185f68297000c0a5479980061e623c5c0030f15222e001888a911b000c44648a38006228a3cbc0030f2d242e001927292131b1c32f8c7085030ec414048938b5a1b9c179484d858209245b3476b866e1e4445445678d3e1dac31f84c689571df43c18c16850f2134143933f0ace4d0c56081cb14da4e6c8e693a70d962b7c2558ad70f823d1441ec5eb006610fc35c841522ae44f42628f5a8acf0a1c426933f26862b041f883ef039629b49cd91cd178e0f047d786cb15be496c56b8f450a120794019843f0cbe10542b4819921650a1e426890912162134484941115464d0c560835915d22134487890928222a8c2de85eb0066139c56b85b10ace0d9455982d5050e2a041de91f3232a4c7c56f4287909a2ba42f584e715ae2424487941115464d0c56088930cee0b240f78adf2206404c14389e08acf449c6cc883d2226159c31882171151243e4848ae926862b04426877f121732945754909a6862b040e58a6c920b444c1f590d291ff19dc9d288f9a5ea13da449c353079a214e16483fe88cb089c232484d95ce4d0c0e98ac08fb71a9426a93288f73080c1ab82c320c11b7e0fb92f31b791a16338922b0d81) (ReplayFast.packedGroup 6 0xafc1e487f710260a943b4832c89130e6c17585c9078246548e68faf0292026437091530912373a3eec4891ac10f7e1ef82eb0e8e0f9c38581a70b920f048ca91cd274e3ebc0ae825f20b11c2e3a18249057e0e6c58a82d506a64d8a1efc39b16862fcc2e483c1232a47340a4809907be122612482bf101a1fbc492827886e7072c1b9440b88ea1d0c2d9815109e6504c40f87c310da23a442e93010ee2132c26784890a8214721cfc2bf073e1f1417881b286e70a8c1b9840a8c1f2beca078b508817083c5608b0c86e70dcc57d820f8b920f048ca91cd133a22dc9d3867d0d0e07941b2820e86e70dcc6868b4318be0fbc205434986ca408c1a4927688170bac15f81ef06ca3ffc1b292df133e4a3c9c892d903360dec1bc93e108162caa1b9c5c9078246548e688b7133a02640a4839b274e3ebc33886e120421fb44058dcf0d0e19f41a881e5041f07a410742a3892e0a8c5a5839d19ba2e4c2e4939b281e0f048ca8faf239a2eac9be8b8902921b8404c82d50602203442a893117450a8e24b82a316ae26642e4939b281e0f048ca8faf239a2ddc5a881490dc202641cd82d506a60c04406885512622daa151c373092e2dcc3078cfd03960a8a351c1ef04e50a8e58a835305aa092415f839d0ece1d3c3c288f308ea0394462820305461f9c3fc87fd0e8a20543eb8857065a490438586a30c7e133a307c2bf16e602b42e4940f07824e9c8ca8faf239a19c434381490dc202648a990210fd21fb43e787f51016314c5da80e5248249ac3078bcc86e7125c3ee837319bb072c582437396961724a0783c1274e46547d781bf26fa2e2433881490dc2026416483728fbb125c3ee8cdd19fb101c67ac1cb1619337624b8b730fba341c0e589d9162a0afc124835305aa48d44158d7110391f768e685092736503c9d38faf0132052433886e122a633743ee8b5099bb33d45ab8b771ac211d4406885519ba2daa67ac2bf06e5339e12a8c7a999302cc067896100fe068a65cc14902a2042c5df436f89e60dba65bc56d10fe1542419c3cd1065329e16a835326ed327e4f08169133a067a32bc65706ae0b0c415923499370fc464d4c97992e440a64ec183111d326e1f790bc992f0fac8974c9580fe00920b5c15f02d60092647cb61014e2c7a641c0dd27a531f633b88ac8a8f151c2674c6d89e626da632c4e1086e11d462580dd24b21322630c475104a215466e46d384920afc3694bef8cee2fbc9d249158d4a039448a4c4d8d4a313262fc249057e28fa62dcd4927492fbe5f788de926316ac23a84d312611f7681087dd0f950c9619294a698b3197c11389b498af1abc24e871518e1098e131882690cf11d4269886698ab0394920478fa60613cc3c74c53873a373a307c69b0c1d28fe3528a3e989b03944304c4982f236ba618c6610d161b225d2c7d90b012b7e67c8ade86eb05241ba4b9186fa096c62e4b45968a10f25bfc0e519912dd6269932a96df134c524429186120a425b4d14122ee118c7514b67a4060c6ca274b459926193a575d48d01163412574c56d1aad2b9e7c290d321ee20e487f464f8c9e4a1c15a49218e2e2482518c661006d20be417888e861714ac1858a3108192b7e43c855095af10dc5eb4ac9857a36aa560c3bb0df21a5c1af82dd1b85137626e86968a532e8429493fa956719c41794aa389563052496d29b070a4ba23b9c0ad0c3a19142c19401125a1bb43b98a998d5600da54bc6af0a5633b241dd49f16410d8e1b187190a5620ec328849d19412a263a483e5197e09541db82af26d2039c34480cf16ea31821bac39b059207bc7bc837505f9042e37c810a872b35149d3437189aa0b421a4c6870cfa07a21a3c73d06920d1c32f8ca083570dc41ca81aa94f71a6c3548a7a95032a045b2878316fd2a063c0877d16c529ee3b8852f26d929b61ce839b14ed29a639789a294cf13fc62f48bb859622ea52ec8551895296e52387831689294e53c87811509244e1f09244841b083415a4173834e0ef412a80c106e2244c36e93390371058e0b98163149f039c0748024949b104c9c74a4b882a4e3a013c007004d291e590877d164506ae1af81aa81ab04c4099803d01a923e633b88f894870f3c1019440947f03946ef4a3b8ae22962243d1e7070a4c5c1d980c11226510c2434a3987ae1d0ca1a4a358d16314a518c651194128be1da86f90d2e33ec8e2836909bb0e0c6e142198432157a0ffc4dd03fd283606e8a0c8d070efc34149ef94aa27ba32bc3570cad18d6006863480cb019493f45818e821602516c705193d0ce619c8d1e945713549a449eb873627aa47eccfb11f9103e389840e8c130f8430443d387a634a2452c5b7114906ae1db81aa9453135426c8bf4944f2ffc3be8bfc944b30443be8c0e8f2f2f8c3be8be08833106c20c879694472f849d28b5494430a4c6dc4a1d98ee2d9206fc0df16c5286e5cf877d1741100e20190228f970e7467343a987520b543e542d185a24c8250bc2d10edd284e5a380a3172d14a6a438ba083ff135455e404b99161bf401b404783fe012c0238528804f09540134a0d81ca2a5a3ddc2e5006d11e623c90c32102089473e44798f7608ec23c433b9a1a347a19cc80106760ce42b24a0b8472404a4c6c98d0e6d0e5e1cb8052929f0ba44a749578526255c1454a07847e08948554a05847e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a1228ccea328ba11547484489a9423a82205c04d085d0bb6755917f045a427a151c00b11a90a463bc87750b1a160c397853484ef515c1484111822212a408883bf04ee4c5c4964277822233ec088935304ee1d0c130874f12a223f4322861d0dc21684176898f05462e745df8b1f17be30146068bfb074a0b540a884750d4a134c20a80e510c2132c3c4885d11ea20244288793115e0c0c24782510c3619e2176c11111fa25449a9827713560f641518b9d177e2c7c6028c0d1826039417642a3822223f49a982a307190f7e0c58187019d0eee16a877124ba4d42192c073034509de088877304ee4d0c60d4277822212a41f4811111fa1dcc1518c34822309dc6878110826f0f643a182490d4a03943c98325055104460888b7104ee4c5c09b8b60822309dc98b940f071a09dca07840b262e122420487430222168434b867107764aac0538137182630341ef8bfa89132c7c09b8b30881709dc2038c35262e04dc60d430580aa195415a429b9e62066a13bd34304ee0a6c36589d885374d0c13b8b61026e2dc213bd34304ee2efc14d86cb19e90a6e9a18bbf026e2f2213bc277001e408c33894b3021e215c955837d06f20d24201939b26861f0c6028c1317be0b5414d8b9d22a61a8c34d8cf285370b541ec87430746092451c92610d061f4414d924085db1a94205427787464d0c28c874304ee1714365868d0e8a1d7437082ed131e454c1828bdf173a0b5412489be860b072c3858b0485db09dc2e2868d0eba1b849d7837906f61b2c3a284eb0a321d0c1d193430a1a12246068b1f173a304c65c85af07b209240f782bd09e60c141768099096611cc7d884dc860b0c143f3880689130d942758805073f0d6430c42778a321d9c1d19343124a0e7c6068c0517be0b5413b8b1f22a6183a13bd34317be08344cc8276873f24949a1813717d20e349a1820d09120e7a492d343041e24946068c05163e323c98187c910aa24c45fd4925841e1f0e9a18137071914669a187c30d961464056c5c50d1a1d7437693af06f21a4c05682db1b1600da28cc51918351f0e9a1885701fa125c4928c0d180a2e745ef83d501ca266458f93030f861f3c92081c7182605e438b82b90af6268c1c183790f8e478a4ccd3a70a124734338814901324fc2492d343026e2ea41c693430911215e9a18c1b026e30d2402c98b28791fe632792028fd7039c50f42e385c605849b847e78fea137213bcb9d04ee2ea23e3c67d0d0e07640ee8a668f432cc42698b2a8e8b171434684eb0d2627043ae46f987c2408c955867d0d0e36341be81e923f62db2374c437216913761eb9402876b49bc947812a86d30da41da8fa30df21372351c3d903061c2492f8de08d072d84647918a8c272ec41018bf28ad342ec96c8ffe8753099440e4047878217249d9804686e7488c92042a3826e072c30e85a10b0616144a8877326a62c1459c8b2b1686105426984750d4a0f244a8859f01ca4cac4308b3f07e2078434189d1219d04de09b82a306e6072c10680fd07522d0c58687430222102438085a1167e2ce459584f308ea21ec986437383960dca1cad30302a245f21b9c137041a0dcc57d420d8b920f048ca91cd03ca22dc35680e904190dce0e582eb054604dc8a9861305d60e540f782c90d46100c1b986e90f421d1407485691c6a401c3e3876900b2403482290028ad34b7c4cf92f325b2067439a855d0ad22caa3e3d0110e6210c46b747a196720204947842d165610548004745825649bc71a900716560cdca6d46e9a0264b7c4cf92d915cd1a8e58a82eb167e1c240c1888f103220543eb88eb2482378406c869b056a38f4a52867b898a400a309c0fd16fa2fcc1a983950a33072c5a143958b920f048ca91cd03ca0e5433d88b70d5a04941064055815a1274565858300a90e5617583c128621862151c13705460d941a48ac103960dce57d8b39161a07bc16483591ffe4b7c4cf92f31efa42cc28c90be854717241e09195239a22dc03f80e904120e540994137854604dc5d88b4b0e860dcc5c9839f160a16cc053827717121a5c20487010ce22eb45d583df174509de5c98b4b073e2c141ce82d506a609dc2018bab0c1f4c0c0a887c7101607bc17e427797262d2c1cf8b0517621d0c5d6878f1756408c37b867108ea0b245a58b05014e16cc5c981ef279209dc0a487f10a6e20a46f9439f969617241e09195239a503c9d3814901322e24338940686e7083c66e413786e604dc0e5839e87bf13cc630439f8c1e0ea4151839f057e0f7c58683bb06d64aac59c8b2b28e210541ab90b287bf473404c93a70ce2408435287e90fea290a1d4cb15281e2ed21cfcb7d17a60eeca078b43014e1a5c9558671187630a481087f1105224c217ac475282504de1b982a3026e090c4cc42a585aa1d0c6f688050ed220549a842438e8e069c2e483c1232a47349d38faf04be050e0a1949a826f0e6c1b983c905460afc12483df0b66029c09b8743073e0bb441687cb04860b5410182a48487029c2d982eb03de09cc3f487f1103a1e8498181b317d60bd481186f7278e403a09bc0a704920afc1cd83c90e9e2fcc16a83530d461e1447a88bf04860ea48c581371875090e05382490e8a080c0f782730fda1fc43f2880b0f42090c17f93030c261ba2351c249057e0e6c3e5882d065b1fac35142a58492) (ReplayFast.packedGroup 6 0x7340438c170746226442d84d508ea039466884cb103a504c34d82d517461dec587467b839a516c0438c170baa27641c480330dc61784590889911360c14472885116464f7c34d82b5082a07bc1da928712624e3c338826f0cf636ea182c2af06fa0c1268ec1c30a9d346e0438c511a2b13640194cf383de1f9a629caf309d6215ca554c5189d630f660b85d5295a276260bc1d3039a2c225d1c1cd03a62c7259dc36528660f843e1802496530b541a99242958305a42e192750a661bec62847b58b4e15bc6cc8c3d0bc104863da8120946711d409f49f996b64c445cb49518a5e1cfa480c3c9079a2c1a47fc2bf06a620ca47cc56b146518ce2b58a5886d31784914856b1651021e0e98993010e16848d58b3b06d2168a0cdcb6513f22d7a0afc4eb017d02d61c9866e8097499c9ec8f4528fe059c1b58a0b009606440cf408786d618cc05a93d92356160c0b3819b0772057c0e981d111f2021c9ec8099174623fc55e48f986d602d49ec91ab0b06059c0cd83b902be074c0e88a79010f267405d80b115964fbc0438efa8c6702d49ec91ab0b06059c0cd83b902be2b040e981d1158a267405d80b106d62b2c31993ef010f31a403f8086816b066c0af8ac103a607342ea848513b22c844c98b1b0c2a2c742b580b501a20c2c587820303061b8c2758a1f21364f2c7f040b5890a0f943578c85016a1b8ea2d8389283d066e9fc815f82be00c49a18ba31582074c0cd88f9133a0f744808b5d1802303c5ed86e3181524060af8ac12686066c47c83dd133a4f6404c8ba303a624044a88c1713f215ac3d285e109aa2f6260bc1b1180525465aa87a516bd24065f087a5182923e69ec80991746074c0e88ac5157a29e40d8c8f91201066e0188ba303a6074460e8b65158e302460883dd12a2305a0afd34303a607341758b2313262c6c0af80d1026e15ac629415f83a607349a1848513262c6c1b58b231582345427580bf0352057c36a8b1d0f4a2c3c1f087c30362061c0eb822b062e066c25086c8817f025c67980e9017e4dec0124d1583a60734a2d883b1a232384431896500652b06203940f145e074c0e68b2313262c6c68887a515822c3a3d2c1830f4934460e981cd08122c72683cc1503062f82505c1670772069c16e83e1141620fa4cec35d133931fe5ae856b16bd0c163578305295d1ace35786c48d630f949cf8c5680970dac645871718fe1acc3588401009637c439d4d05980615ac600497f8e3e25fa680c04926e930f637091dc948f1efc523929c9857259c3604aeba53a0ad252dd3d924ce51fc7a28190944b41c4736822d21f9107e1c9916e84b728943c1841e816b13ac13d409784b6039c23d80b5012d291e32a8564944f289c3c1878118551eae0f5827a8c13296c3c08a46883f1e0461e41b18c121bf4378841f072604340f5916e81175234575808b03621eaa67ec45322c532267588e2d0a963a4a505cdd7083d28165058a051ac9282e87f8a0b1ce1281e6ae8a07273a43fa312c6251911241e020912c810f241c95b8086974b060c395cba5115d17f62fe85f90e5533ce099813100fe02fa66ec6d502ce4f6405880bb0136258403f819a99730b049354cb78ae20b42656c081192904de98b813698a700cc26c82d084f71b1436381ed8cbe043209bc41b026e314c0e9808d18060f541b581cd163a0ee4a078167106a4f6460a8b5f01321d0412483ab0cee09ec4f386e1036a10e40f682d324a509ee46b88df103a1fbc1698cad04f5314e09b841b03a618542048c5318c20f740e68a4698c307444954c538c2a314c63081cd19231f6c5914c6183a218541ee87db158d314e0e98c4707ba516a623c1d11579086632e8218826f04dc0e981cd17462c7209bc1371a1e07340e98ba30c2a291a614c249057a4efa09bc41b1a1e07340e98b6b17462c846868945161e18544cc8b2313220eac99088e911da23bc3fd87d7026d2666275899897ab095c098934102692e8e6238b6a96e748a40194b6ba4ce121220dc0d103a64d0c5c1402b883600ac28e40d1a68603443a085a703a607340e88afd151600c49ec883524ce0f745cc8099168e2e5c5cd856b09e619dc1f685df136d267616e83b902ce4f6414dc99d053518561b5857b0c2a2904353804a81a3074c0e68b9f281e2bf2022c045011e0342573ccfb1581290e06e8a8a944710dc8ac4a1f89b22c5a4fcc8991136239446c8a1514462f624efc56b0ade2fda4e0c6e11b0526fe370835f0e6d2666062869128e633da37fc3b70dfd1e963848a1525f21e924a8c56b07d91b8e48091c70dc524b638991fe924b1e043c18bd48dff0dac37f8bc5268e1ce439f82e1235d243e27580c50d22364467b4789a70610742ec815d06f635e43c444b785aa0f3c98884b691ab13ac0618130915f0f5499a45758d5e1b1a159c393056510a62df8428847f15d4112823f1de5215e275943e900f02040cc890e900b4f1c96c86c08ad315a47ff865b251e4b546b6414b829606ca3f3c053278e32423e5c1831bce49023e1c187254109d61d3874111b209d225ac473082612d23c4c02501ce37da3bac9f90f951c2e40c84f3196d186630c8e4520aa08b47fd44898c1e122234bc37b23e91a0e0068009032119e66f78b7a8c33186411082391cb11866854821f1d6d183e30789df16d1183e22d846708d2)) (q (ReplayFast.packedGroup 6 0x6920cdd3430335008606e80208337074c1078087169a0c0c5ad81b1048a2d8c0cd85db12c62d720cdc20f03a62d7c1228b6303a229e41818b5b0b4a021c5a681b10066137c2b78a3b0bc22d7444c81690a0a06f48cb887716aa066c1bc8ac1030613c42c68acd0aa1091610781d306062d6c0d8939b0a1247345ae814901321b8a107c245041e0bf40e9830303620ea4240853f09c605a44489197082602640ff8d9a8a7f0c0c0e982fd048a083c1d48677274a237c42a88d70e82169404381d1153607fc4ba895c89030bf40e9820f048a0ea49d288df10aa19dc0d88087090214fc271c1d1157d120604693a511ba21c446b87410b4a15ac279941f09c62a6c373848087530744562424585fa083c0d883031076176c0e98841181e4e9446f885511ba1f9446b867707561d04043803309be507c26f8bbb0b4a07bc4d5938f09ee2f6c231846107a20b541aa83a90489210617e884103a6083c0d883031076176c17e85a5010e00cc26f9229082a15c444d8851271e2f040f788b120560cdc803826f1dc522c64c592df25e649bc785914904de270a41dc1b105fa074c043883b11624e9446e880b0066137c47c941f0ade302c0b48505232e2f7404c8d9b05fe104c61248f989be2ef42b7941e91630bf441d88419a224e9241dc1b1041e074c0438bc1182a0e8c41d8c0f02d214140de919717c20de41be926f05aa0d549bb81ef183a315c6928b9f04920af41c4483b85fa00cc26f9229101f226433dc4df09e615ac23a84370cf5083e17e81d303624e6c28491cd0292026410781d10dc62afa107c1b10a12473404c814927360bf40e9880f041e1b8c5ed480f836214248e6809902924e6c04382fd03a64e9c1068671006617b45dd93f1173112e627b93fd115d0bf60e98303188e021c0e9830303620bf425c880f13562f62407c5db1772301c60089790dce1be646e880b05ff0e8c0f782fe8973074c18182fd180e06c40438bb909722f642828c011a0a28a452c44b983a60c0c60182fd180e1d040d8808717720e8c18e82d5097206f41bc837d06aa4ddc6048c5727862e5a25ccc0303062ee41e88c070e82514460089791a0a13cc46b88e114b220843e784b9038d0bf60d88509239a22dc03f80b102920c0c0e9939b18021d94a3a8bc7010e011c5dc83a3041e2f6416a86f912c2068c1a881ef00660bf42b8880f205638fc431845f0bc11be618181d3180251d46018d0509e6074c18181b103061e9460480fd172e3ebc45786e11b0a1f42371c0330bdb169426f84150ae217b444d85e08bdb21444378cee8bb705a444891970092265229fc1691082465a292c3c7296114362d389328a0b0d9464f44d58592535a257c5d5012314240ae91cd0b921d1c0d393a703ca174c04886050a090dc66e2851e86070dc418184a583a6074453c430386e2074c0e884af158a169c0438a9b074606c49c181f703de0c0c04c80b909aa2afc0b4803309b2014c25288910a6e0234370856f116113560e88a9b03de2b141d185d50dce246446b88dd11be239440587ef15922a2c26a808d108a2b1c4a387051676232417fc35505fd13562b5905086072a6c0f78ac50746171c2ea89e123a606fc4d38abf02920dec1bc88dd0dce202c18182d51192143447c808c895f1b2c0d8447b86f249ea1b8c1b1281a20c40e994230bb20df41bc841d02ba05249c180c3010e13545a68b6316ba246446b88e111ca218c1b8812d149e2d1c9908b6508f6104c25782b918fd13560d8940d1062074c2ec837d06f210740ae93830186021c26a84eb025a036429f8d150bb512be37389192472149223dc0c3270610740ae84eb0b8e12bc23d802500fe04d22edc1b10186021c679453fa8462eec20d83d504920af451f8bc30a7e34542f0856b05722ef229fc2bd11321fd4614926b1b522eca26ac1b107db17641be841d02ba4e0c0618a4f2326009403f812a86e313445b9412da326325409641b1839a121426a81d306e22c6457981b101b2176c590883b11ae216c3a085a508ea0fb44e98a2b10461a6c29f8a411745176e26a81d315e6021c58481b101fa125c57e8b0f04920e8c9f182bd0406353c1c444d583a62c8c0e983d906e22c640d880d909aa11d4430869b03a60dc458c84d515e6021c58481b1010e20140f7901300a6049c0928a051dd61af4137905a87130b541aa936286e3074c50f81d3010e314c58442e3830e0b8a1b3c4eb0d5e1274387827a83631214043836703a606c40e6837115fa0e24a2d85d513b209241ea8c1707460394087866d10762c3c66885ec8713305c2ea89d918a2176c42b80e503de3cb21b8c1b118460d9a0d8cd1b03a6516c0d881cd19222bf20d8c1d31a360d9c2ea89d9010e305c1d181cd164600cc1c4945b0b4a1be4590883b0cee1b8c45681b111be15bc34d809910aa2e8c15a812b271e26ac94383b50aee1124230837098470abc12e8b6d8d5e2b2c2c685830d0a198461186c08df3170400790230dee1be420185fd25560de41be8b6d09f64b92585c0e51ed9288e26c8a228ef70d940c581a08cf7216c43b8d1d09910dc60f7903486cf074c0e68b1b06ce074c33d81cd15fa2c6c68d945b0b46073458583710ef62c8a33dcd1b03a6168c01981cd163615c433d45758d5e15d435986230d090dd61ac83748ef70f542ea89d90492) (q (ReplayFast.packedGroup 6 0x4d0c0158a2705a20bac018815485a34d0c0158a270ade015416891f30a0a05a44f083ed016202ec27e86df004a01fc0ce93cb28cd0b460159343144e15bca2889e500aa14f412d84f3082a0bf40ac80c1077a04ac0dc80d9029214744b482d085fb4d0c0158a2704b6278c3688a80825b1b9c4bd402b805613ac2e380c31dc20154418938324ce26942ec841d06f60de41be815d025a036418281d305f90c3e38a8d8a85fb277c17e430586ca14ac38c8d1885fb0c1426c8b9517ae0bf45db43058fce03445aa81ef176503460c192410fa600cc3ce843719562922015c1d31dc201542ef802b27b200c437180d1013200cc04ec53d086e039420b809d109e0c3c0c19241244620da015c5dd0e9201540d38033005647cc2e181bd0a0a27841f68379016202ec937858d0b2a13f43bc87771a66009435586a70c0205f603f866128a500ae2ef85dd1dc2514402a853d005605644d280c1077a160c09581b91b9203640a4841709e60274436851f0a3a105460386e7177100ae2ef85dd28a21d9c015817d06ca0f8c2958dc90e32363c34d86a70b1a1264370830518022d7443391f913cd0c163a08437038a2d6c5cb824907560f5407284cd10ba217c3c9879d05a6339441b41c589e619ec20a893882fb14f40be8b9901ca105a0bec741086e0274436817d17721d7c5a6417d89e61d04373851b126e10541e882d5030627e443c8836813b10dc43b867b106e060c5ec402b886e177c2ee8b9f180e280c3c38c0f16c6039423a867b082a23cc279859d1096213c436847102fa0604498802b013a1e2a02ac387038a0f0424e86af060a015432386c7024a47320e2c1d303891ed623a9413109e292a0e2c3871596160c8d58ce70b1a4f9c1b3945114520fb40e28bc117722d345db8bbb0e821d7e23a84150cee4c121f6cac113c107164ef8a29006610dc9cf849d0e0a1abc1f2853d07da105c6078bdb01b207140e18741074e0b5415b8553048e209c44043ed886e51449cf8acb0b061274382853d09e6153443c888110de206c1f686e70a3e052447386b087db2f8468382d507a20d54197438783a608341c393e7144e278c018926702ab096c4f2847528a2136427984150c9a30745e1874102aa4f621c3c3ed070d19a620e815d017d0e1e10693e70a7a289c5a28ce715021b4412d81bd0a0a05a44f0837906fa22c405d81290cd20e1a368c9e508ea5144279864d183a1d0433b8a8d1125193627984750e86207c42e887909e615ac43384370ab31da42a644e9a642078c47844df8b2a161c2749488824707340914487876e2f12240c98f17420f3c5f143879ba60672187cbdb12622f62168c9d3061e28aa091c1d30336048c1de85d923e603040dc8159026a1e4409580d909a226942d085830b0a4d4c67388350066121c1688dc9070e0f4c20b8a3b24522ee44078bbc882f30045ed8c0b08ea29221e9c71713a229021c3cc07181e10542b8914a85a30e1c1e985711476106c1688bc287a730445cc894918010e1e60e8b9f1292301a0f1c7a303c50da63df8d6c85fb080c0f341e387360b0c9a741238336048c3b98a972686016c019945b03a6137c5908afd08ea03940f18b1b0cda16a45878a491745079e16a83550f95078e26f8a3b12ca2c2444c867b026d05be67f81708247048c9a1819b00b6074c5918afd0fb62c6202dc69119ee1f944cc80c509d6463c907805b02de5222091c03326860da40cd84810b3e2ccc1c3945b0c9a27ac1758255052a156426f8a3b03a6250458d847502460d441b28b0f05aa4ddc0f18b1d0ce2079c1bc82fd08260a4c1468099017a1244217884f0bf223946ea8c7085fb09541e941e789f2167c12a8957237a48ac81c80bd016614dc29889610332160c6e38a0682474d0c26f8a3b163625040cd859f04aa0a542ac86d113562c3c16a835503c619c420b837905fa34bc0f38123139d105e0cd859f04aa255c20b46d18f6a2c7220bd34309be28ec58d894105d6066c12a82950ab20b541aa9377163a078c33891bd207202f429b81611991078e23a84df07b21d0c3ab88ad11ae237c34f869d11ca208c40e88550eda1b4424784f7082e02240f143d383ce34bc09991ed05621aec943844c83cf13e407380e91312079c6c383d28bdb4a1c50343878336167c9a1945b182e0da40cd859f166612049a18cff070e074c58b43878e860e1c338929f0132074c58d847509be15c491484150bda226c166850f124d0e1e0e98b1b09be48a420a83868c9b074c590459f8d2233dc3f280c5253d12069a183bf83a62c8a1b4d34303361a3c1df875f0dda478c2c18585244e167ca0084a9063233ec47e853f04b200dc32f86c90d82134434d864d1266120448083d70ede23b4477879f10c627441b48b2710ce2cda480cb23167a2cb420a82c321a5120657e8b070902240450b493386322c0459a8b2f196e2c9247cc43528d522c62b78a228f970f443e5402b8b5600aa13bc33704ed215e1f094168e4316b4390452587361492420c8310bb520ee1e78c288fcb243c42b46e3906a267234cc71114cd169620d8b888ab309840cd413785d604da178c2bf05e114fe1df92e8835306a44c34481960615c457f4303824e34ba17ec1a5034605b40b08a4f1ba5091657887a5156d083e107912504de1562107d04b0d3243ba0d8d2df251e) (ReplayFast.packedGroup 6 0x1d6c29940ad83de29fa048d34303a6034400783c501fa1dcc0878497015a02340789475012207445558a79157e2af41ea80e505aa0e8c124856b09e611d46619028825b1054096420d887a4cb4302898c83f31c5c39e40d185d6003c0688399108a1c5c39481e70e6a4bcc0fc41e794821a9c2bd85d10cc218441e940d1837603440e985dd001e01b417585d5090a23241d485c72332055425281ef0066079c24e932d086e40ca0f3c00f094a0e9c239809081a3003c0dd80d1090906ee29586a71b1e0d9438c83e3273e32341a386610f7506a60078ab70f062aaa068c00f00da175406881d31191034600780d1152e0f9456585831722315a0aad26f25be06ea068c00f0122080c07281e68123074c0e88a8a80ab119445c86ef0f55003e9a181d3001e034404880551746102460b40918122015447e874501a20554201899105d607340d491a125b24a3c0fb880500122c5c7c0808a83532c642578b1b162e15c420a81a882ab03440078ba280ab015426c80d181220154007820d154603441ee851a81a301540078aa305d602444208ce704b62a040aa89e5144e15c420a82eb03de06a440292d9076a42b406841a9a056515c19b820e81570e8c17e409183a602440078137015606a4322868f0c3a500437685850b0614fc12c803703ba197c4e886c0838b0b5412481ef04060d546849290835301540488d0d0156090c0078137182e024468680550156090c1df80911a1a01540558243190e01540488d0d0156090c24081a9039a2c3a0d4c3a304920e5415e8355054905f61d181ef069102ae0488d0d001e04dc02a8a1b0f2e02ac48789e509b2003c09b890f0122343402a8841134a247c12d85850b0610b451384150ae208641019086815701540078137150202ac0aac1c50a3502ae02a89e51502015404889ab143603941ea800f026e146c0aa87f710ba28ac352883b17c5024602a800f015617540488ba2815712ac55187811885015605583e500aa134442280fd06ce2b2c2c1858d152e074c0078c1518062d7c33b800f17f2300c60a850d17460fb48d58c0b035210543d688928157003c09b80ab182e02ac007813702fa0f140e98bbc82fb02ac20d800f026e05f20d4cbbd0f062f3a0bec00f0bae074c5e08bbd0e82174438b8a4105721a6c1bc80e50bb212cc5dc856308ea05f2055c00f015606a45d183c58af60ae41c183790d321f1c36d89dc8353074c055800f026e06a402d84eb0bbe30f20d4c00f01562e8c520869b05720f142d487170ba217541df838d039a2c6c59080e508ea28ac42e886519f21f64278895f038d02ae00780ab274e4d4c24b81e5239a1424338857b013205240e98b5f17ba4fc45cd40ab801e02ac7d48d8f0a56372438c83650d361a9c2c685830b1e12644d286e10962074c5cd8c1516be300c07281a88963030c275942b083906a64ad89e68157003c055805b0bb20de40e982b9035102ae00781d3015647cc42081a989622f72055c5df0bae1774007813701562f745c78be117b2174438b8a4109661d0434d856308ea03940beca2b09e218e2055c2d502fa269406083bd0b0a160c0dc814900660f4c5cd8c03181630541ea84150e820e9c37380ab10da21cc40e8855048e4c8c9c7417d8e9212c42e887170af6290415c86a706f250c425989a30ac61ca40d481bf09fe00dc0be809a89670ae41bc85d10312063404d81bf0b0a0f4a258cb9b182a2d7c254c3a708e500be2c6802e88e70af40f782490e820f3c16a835527a21d4494843bf839a2bf21cac1cd16450dfe1698ce5115d0a861508334801f4d0c007434985aa0d541ca402b821a00aa18cc2030f9501569cf80550ae90c2615e82031fd50a8e0fb82a307690346184928f011500ae36286c9002f1a9c518400f839a13dc00787010056343c18c80170f022c6428e8b1a802f00ac06883be801f074c00b84f70b82187429e80d10692003ca5990230dee4b9427d89290dbe19f42c686870e8e4aac1bf85950c02197c0fcc5dd00c1005e27b851f0b8a1a343ae84a909d600ac34981f90ade168c4ef801709e61b842ef8c1702a2368c43688750f9a4c0404c84b109664b2c2398ce11045005e5dd8b5d002e2fda2b7cb09143e314a28fc1cd0056168c0688b1916362c8c28ec64d162d146e49289e289ef034401584d9839a1822266c23b1d0107162ef84eb0fca52aa068c1c501fa125c01585df03a603420e2c1d3038a016c1b3802b0bbe03441b384eb061630f20e2c4cd038a4e7c182c3e50609133601581c50cda074c51480d18bba073457e80d1161d12be57981ef16110e1e16a83d50e82060c98887d1115d07160e9802b166617742ef945b039a2c8458d8b170e8207143a887b4860b2db402ac25d18ad00ae015853d0baa01547708091a736024202ac02b2736015429e84ae80ab00ac9cd8054813b0e6c8e68509013205243ee405580561b2c9d385c90c3a19c47d786e100aa503c8e68099092e074c5148387060a02745db438793be51d45cb8b95038a2e62182ca2913be0e1c182809d16b10c161d18304870f28a45ec80d181ca0342182c3050fe25072182c82909ed0bf6373867713d10b463a086e7257505560aa8c1d173e28e45f041558e821df45d0943517c500ae0e9934300560554275926723321f944f18a8103de014c26c8a2682ab)))) (q (q (ReplayFast.packedGroup 6 0x2bbc3bf91f313c22a0c04c88ff17de2ad456c836503b50a7600783cb0cda2ad48f98a830492097e072827883c702740e7809d010a1d040f1825f054a0a7454884f30b5a246446b882308ea17ac2738a8e854b1dfc2f58ae509ce03c45068add0ed60734569429d84be078c04e8085053a2b941528ad50b6217ac2688902854b466462f8a7e853b03c4019856d1615097e00781e3013a02145708a9315de1dfc65e41e3801e02741e58085194a2b8454981e301e2039412f8ad923322a0c124827903762ad213cc3a70e820b541bb924084bf003c07284f308ea1cac67c818310ba2ad41f783650e3214ac7a6869b0a96133a0f1c91903c6238a0e9c70503fd02769a1809d010a32940fa85eb01e2163427383ed0ed60a9406e829d03a609e45cc41d389a21b9c0e98b47172e284c51941d38b5a074c14c8b5b17ea0b0412f429d89ce1dac2de83bd232a052414e42a595162aec55e8abf0ada10540728f54853b03c412280dd053a2e645ca820f172d0a7613c829d18122fd421b86a50ada097c7af8f69208e17ca14ec1cd006509e660887251801097e2b68f42848b2aec55e8abf041f15b423a85b109e60b420ffc9e1037a05a417180c903160674034869683a72874604409da6860272043c00f010d0276007808515862e7406d83d503a6306c04e8b61058209240ff8bdf06ca09144f08c0d09e61b9c6d08c050b8e474c0df814906f60de410785ad0dce21bc13a8cf9096a148a122c2450109076e17181db033d09160078099173a2b0c0e98c1b013a2d841608249074e0cb46d2420f8fa21fdc1a281c6813b003c0e98c1b173a0ef40de9199181a027460241ff87aa0e9c3a0818305aa1c2492093d30fa21f543e987930ff6205414e8cba83a7003c5ce83d501b60e9c3a081d316c20b0412481ff0f260b4c16a8bdf06ca0f8c9fb41ff801e0f543e887f724820a9c6d48bde83a7003c0e8800f173a13cc8cc8c05174a06ec5ef41d1a3e630320d4c7d10fa633e43ce84c10aa9066e16a8809074e1b9c1aa8300813b16b414c4085813a073c042409d801e027404283e905d62a4c0cd8a94813b02140e781a9013a07d42f58ad10b1a03c408784e707da2b6c571876b039b10542b68f548353027404283e905d6066e6528091a39a14249d3825f012102760078085013a06060e78aec813b02140e7800f010a0bac04e8aef0e861e540238a8303022ad40c1870906a612da0c0c00f15060d941cf409d801e1e545418faf0dc2125c04e8ab482871344696412389a219c46964085a686021206fc2cb2791021e0f78b56810b02146cb800f010a1b2c60c4085810e02145628b9f180e048c8f980de810b1d9c17585c907824e6c8e68509010a4cfc62e808f01234e9c33e8faf0c560f043a381a703ca1bb432f8219012105061248d80810b003c2848149239a02642e4874313f630145618b9d181a0f6406d84f30b563ebc9d385ff0c3a1b84338808516c20e8c1608249231609e416c82d70fd21fb43e787f5104621c40e38cb908ee148c0c086a10831048e603893b181d024695e949a810f003c04880871dc24ec46cb8c44810f003c04386cb01234d0c0078087274e19c43ca939b239a02640488ca5158e30446048b6509ae11d42d583a3092a2d242944091801e30145618b9d181a2d8426b84750b560e8c1608249169d021e60c8ca51839003e0e981cd001d012e1aa8d62801f4d0c0078123010e17540258d7f14c9012e0e8800f033647cc09184e323321d3c1cc806d00962b1c3d28aab03fe003c091874f03360e6403691f3157e13cc2b59199157a0ef42d387410352178454d88991136059c9ec882311b220fc04c86e1059a120c3a9408783a24d0c043800f02462992043c08702820244025800f03360c1c1cc8ae3107a4ef41224141810e003c0918ac4810f003c043410d821a00dc33086c2826f05a4a1782e3018e35f43bd40878f2a066a025c00f0baa012c1078087026e2a240a193d90af104de107804b028217540078137024615e40b38b110b063724a078087076e06f48cc841b03a2074c55e83a909c62324121c4f31749083e00781230282012c0e981d1153506a6007863282830504025800f0baa048c2bc410f81ba043a0a0c1d30122003c0a0839903350506025808d001e066c8cc91f328ea07fc271856b09e629642f083a90282226a0a1c25507ca1abc7b74091801e048a025c00f26b6066a007c1d100964d0c007892b0122503c2424091a68602440078a9b0f022aa2025c1d1001e4d0c0258399011a050c2038a97080a090c27981a90122106c0e9820f07521cac55e404b8286101c9a18091001e074c24284a5041e4f641d48abd0096026433b841b026e06a425c4243a686003c5718783157d083e9a1800f16d506a69a18179030610340d44143a686024400781d3153505067d7886f0dc20dc2048c1d104860a940f2865f05d62f1c3ca93a7285a003c36587c1239a14249a185df0bba024452981430d5a074c0f78ac700a635141058655041e0d5480f8199032a4bc40a085f48287090c15280912686003c0f2865f239a14242ff808f274e19f47d786f507821d1c0d3821902850a969a18091001e318212dc4372005090e00793430909070693792df038108661b281e90e79083e0078ab90f022aaa087c0e5152903462c1858d2342) (ReplayFast.packedGroup 6 0x66e3a08abd14f22afc55d81438cee16c43da41378e8230245638b65182219dc2d880a318d903be02f808503ea16342f584e707da1dac65280450a7a3ebc07793a703ca14245e391cd008e1f0437686bd02ba3d146a2864f0322020c494808b139607bc5ac405f810a07d42c685eb09ce0fb43b585bd194a011429e83bd00be23f48ca8b45029204dc0a1819b03a2073c3bf89b91ac62abc558820f155907460e78add15ca083c569419b808a14f45a288fd03ea16342f584e707da1dac0e7818b95a22b8c0e68ada8287050c0c0824503161c240cd41cd882a15b421b91368337060c06e92410fa21f543e9879f0f3a333c0cd8bf6831724dc5ed8ad717ae15b489b4181980e303c5fe80df086e105489b414398122ffc608820f183904de1f08365031627d40d140fd81ba0dca06fcbfd0ada303a06bc1cf15e102160078045010a4f9c5df81db010b01149f380848097003c5ab804b16f902466258b491b81021604281cf01ad021600780d7012202143bf80df008a2ad45778a9715961274541858d0e0a060c447881310120bfc37086e724ea2b82042c0d7039e003c06f80d7008a2ad416a835301fa2a0c0c1937715de127438282c9010903f60078045152e4ddc57740df81ae024402280df0efe073c007939f15dd037e06b81cf001e011406f89a101ae4e7c1e58091074e2bbc541835905920ffc1f98ae1105623940e9936681bf035c04881cf001e01149cf83a70e822b6457785b101be2a0c33b93a5115a235c46f87cf11ca21549b384751046504c278854915c2529c2e18169097e293429940df801e16c43a0847523e64f1457040d7801e02440228ac301fa2f7c0c180df0dc21b9c606927517f613c42c68acb18361c2406e843701ae490206fc00f01fa2f7c56180df16c2037492087d110120bfa07ec00f01be2d84561809101fa30140f781370dc21b9c60681690a7214dc5fd842709b6014c10b89e0826f003c0228ac3273e306c1ec8365026e050c46b87cf10b621dc06e81c702f206040b4819e8303003c60684f317f610dc2b6855919d5050e00780df16c2024456180fd180a07bc1b2853d01ba050c0b4853917f601ec21b938303fe06941a681808287003c56180dd01be2d8404880fd180a07bc1b2874f0a7a3034449867102862fec03d8437270606040d4c43d0c9208320c0ce3b0e4e3ca20a1c00f158603740fb928f25e650645fd807b1a8104de007804501222b0c06f8b6101fa30142e3939f18360f641b283e1026e235c3e788e50eda1c14a1987c3019203749c392da826f003c06f8b61008a024456180fd180a07bc165939f18360f641d38755123215f4606853917f6037466588650f3e1f64476900723ca071a07ec00f0cee028c52e88df13ce224c3708c0d02d22fec29b84e10826124c42c87f31175037e0078ac3012201141de8a971342306c60285b101be2f7c09b80fd0dce074207ec00f03061c2416a83d901fa48ac8a98671065e32a417941378d36320a07ec18305aa1b0433882f311ae1f3c40892411a260cd206fc00f008a024412a83bd07c2037c37381371819037e00783bd034e011412a83e11222024462c89a1180a11d42d88741123e47cc606941301be235c559828a81bf4d7427786c88123003c06f818101be024407781cf001e2ad40c187091f5e223c37088130a12202434a40df801e306456180fd17be050c5b093a70d9619c460280a30a12052406f4143801e306447e804481fb003c60c80ef9f5e4e9c0f286f50cfa197c10c4091801e01140488181001e011407e81cf15dd02460078c1901fa306a042c82f0a490116042804528220244543814307660c1c7708b87171a13cc0778b8b07f20f6c5c081830e120374a5381a927a5050e0229411010a024454381cf170503be0428045282202449cd8b8709e6473404c8ca5171a1d0c2f593a7127e13443388d2d170902469a18143008a50440428243012203bc0e78af7176502461218091008a02140e79411169a31dc6cb8bb881df0d9412180450b7a504404283bd00be46648f9919503161e440d180ef01b6073c5dd8bb9039a2eda121c14301220114a08808515361dfc07286d314ee0114a088085077a46648f98a9f1542260c5748a9c828701146529411010a2f0c0228ca5010a50440e78aa881234d0c0a180452822021404881cf1781024665294110121050e0228ca5282202145538aa9273647343a18aa1274e24fc2f5809909e619c40a18a9e808b003c0228a93001e073c9a18b9c808b4d0c02241759a921d52085c00f15862bbc56c8a830efe2fba022c085008a0a940ba83b924ce06f408581cf001e23246028243181905d60078085008a0a94085836b02ce14f455a81750533296c0cf4175801e060c1dc919915b206f457084f30e55042ea0781e2808b4ef404282a50772059c0ba883f02161b840f18045054e073c0078085054a05d41dc8167107e1b8408581e3008a0a9c8d585a124ce306c14c8c04854f003c5618aef15c20e843bf85ad125e1d52022c3b902ce0d9416e922f034e39049ec92670089078e007818103c50a9600781db177d0a760078c7883c7003c60c940f177d076e00781cf1549027648c8ae0810b078c14e800f010a02740e78a92810b078c04e808503b60a760fa85eb0b1a139c1f641db839e003c0b483a7053a)) (q (ReplayFast.packedGroup 6 0x29b4010883d01922bbc05bc8451f5202dc4ea8a9314822ad412480e501ad03260078047004220f403b8a8301222bb433b8aa5079a1dfc9d288d711ba237c472880b0fde1dbc990869b1526032404e81bd08f6278204ec00f15da2a9457086e7156a0d4c04e40c986ca0dd40664091808e1424010883d0b924c1c365800f004220f46bb87651f5e210c399819909de04245674047804220f402380b90196024205cc169198213e40de89e1025a0dec05c80c9032e4fb4214872f00d61592048c00f00ee073c02386cb18321d045b083ab177e008441e8091108a3ea405b80dd173a29045ef83d50492035e34d941a8123003c0e78c1b001e008441e81cf00ee011c3658b61183230345df86e70e820eac1ec80dd13562f7c5fd84db0122224c0078bbf17be0b545b080fd01b6454c03d82ff2522203413481208123003c5df8c19181a1b9c37c8b60808f008441e80cb001e011c0e7807716c2301460c80fd01b60242023c00f039e008441e80770b92011c98384ef01ae2fea0aec00f16a22dec48c8b7682af003c33c413782d233044f088911a0204b69c1819d23a602e44b0409d801e2a945618a6d15062bb404e8ae1156a0f2c3a088dd11c60ffc16a880b04c503262e1816909f227844fb899512aa067c0c680c88247003c5a88b7b07fe2dda084c4890c1e04245b4845f22890426235906a81fb003c5b081ef177d02de05b80df801e0b1a06dc00f16c20b2c56140d7801e2d845618bbf180a07bc2708052816f003c5618a83057e2a4a03bd343004220f40658021107a01dc06b8255123e46641de81bd01b61c1438b860d0e36037c25691bd051602dc07e84ef0f6103f60078021107a25840d184ef08821c9c314915301fa0b3c79d8109216d03f6007834f17f5037e0078aa515862bb45778ae10efe246c4a340db804220f403b80d704aa247c8cc83bd037a036c3ca80df024605240ae8195033203f42b289a30f7e06fc063812d085a13bc15a85910066183c35b89b48247247c1de9195037226144d140df804220f403b80db0f2a247c06b8255077a06f44aa80df016e1c8c0dc89a30292064c07e91bd0dba045435e81fa81fb003c5528ac3156a0d4c0ba40df92c200942b281a30876110206dca9700ed035e48f83bd0e3e063c59d89a3016e06fa03bc021107a01dc065c5cd03e901de010883d00ee1c7c38b83e7095a1c6c306891f23320ef40de80f112862584065873101b6037c06b9195037206742c1856114221ec206dc3bd034e00541748cdf0d6a13bc35f40cb801e008441e896101e2067c0d18149189e454c0ba81cf024501de0788021107a247c4a1896113464c1c010883d123e250c4b08565134609f41de9195019601dc035879503460d444d581bd233210b40a484ef02ae05d407e8733039e036a07ec0fd026d05d60078aa515862bb45778ab515c21dfc3904157804220f448f894312c209f41de89a3232a032c2b2843b034e174401184ff0eee079c39a82271115050e0078bbf18322f7c1d382d513d104de00781cf17f504b60c680710ac9036e0078b9d177e30645ef8c0d0406036c3738f368247003c5ce8bdf01b6335a07ec07b091103be00792be81bf0ef40d3816502ba032c2cd894e81af0ef42c28501137a165a04ec00f154a027457640cb82ca05744f7404597ce00da010c04500424f5c02fc05f00420dac0228a0b02ce14f414c40ad86d60b840ab405f815a073c0078021282202b40d3804506d6059c66a93d91a9a46ac2c480d70196017c505829d180a232460d84f3030603742c087d9294d035e12a83e5084232fc33140ad801e00840b380cb008a017c1b58a0b28222b0c56c8ab5074216c40c180ad15de1dfc0ba86e108720b4c1ab9242815b2a5c022407d8efe285202fc05f0042504417581e280bf503c010c04527ce02146cb80850042017c03e80ad03ea17ac2c684d107da073c5538a9f14ee2a745508741028502b60428ca50042011429e91f3168a073c5538aa915422a743bf84370ada459a03ec04511fa01f202fc0850042011454d8bb900be2f040568b4d18ca2eda056cbb90a7a0ef412a91f3177609dc5db8b450399017e6528bc30e864e6c8e68bbb274e17ac04c84f30245008602293e7010a329402281f50bd6163427383ed0ed6017c010807d015a073c06b803301be2b9456a8a7f15621dfc62d40df8a7a2d14279856d01de2a140968adc81af14f406b8ab703162b445718adb0e12060c02792d3082a3f4a056c05f00fa008404281f50b1a17ac27383ed0ed616f4652853d06ca06a40aa81cf0316037c57280ad0efe0d6481240df89e600cc2b680df025a2b74077c4370efe459a06fca7d150a10543bf8359222501f604281f50b1a17ac27383ed0ed601149d381e5178e47343e086bd1e8a193c0418029811600ca010c05f010a07d42c685eb09ce0fb42688ca501de00a406f813703361d0429e818109e61b9c2d6802100fa15b40968bd90e1203f20c0cbf701ba105a07ec1830e8213cc37385ad004201f42b680fd0aa1037e5f08c07181e2b145fe80df08ea060c06e8cf0805303bc02f808503ea16342f584e707da1dac26885bd0a7a0d940d48181033605540148c0117ee31945ae40298e8213cc37385ad004201f42b68437005104b62d6812c80fb01f45fa402196b62d6423a86390041) (q (ReplayFast.packedGroup 6 0x16941ac826a814703dc9ec8046813f027c23280a70531027e051809f0545166e130859b0be2027c59245a3935227b402694b48b3b3c3c8b2848d226d112e2258f911f3a11847cd459b8afa17c2225c44b1f3e11247cb444b88aa112c7ca45979092179a2cac59504d60f5c1314595879a0f2412145918cbe19840e9457d8142028c16345738e861d0412d457182ae0b4226bc4d7090115be051867719b22132116c22d2126087c81a422d847208b47f7445188ce114475444678a3211a4233844f1d2911a6235846919f9146628c945d08da115c8ad445d8b0a1792223c5410a863f920dbc447036e1174467456b8dce18622b1c3d501ca071c3528d2682ef1f7c8c380150012068c0ce836b02ed111e0db856308be111c74a45639d0a114c89c455981ca46a4457454780fe02040948127112a32b229fd413127114e664d8c968a53072c16341c58b7a00840e244118822533c73244118822118c22b90c488b34d6422c90d708da436222cc45708b243b2292c5831349148ea2b89c68a3f0b5c08882e8892f13b453c43b3831205849f643a38e0a268a163d34315e60b1c9a681cf14bd0c96695832525390e3e0e4829c868b072416343118dc231d2139c1c905450716983828683830e3c003831080ef01dc13c81c1265e124a0e0c07704f2473404c85090292172424b834505aa0d540e085ef05d107061d18249057a07bc9d1827280ef125c1e8834507661d3c1d38077004206f4174806d080e1b9c37c89e708ca4c3c2e384930382347c0e240ab8b5a02aa28ec0e50b490a6e16e93d902ce20d41dc829a8a37189c31686c88a1b0dcc0e584808a0302f4a2a428b84d6080c20b41478a024fb40a3837b051504b60948501010201fc9f6814706f604b414744ff86f6350a27dc197100d13de1d091ac89c7104c088879b09b709a420a83c489b30d5c20c44d785821dfc15342e18e1e1bc464282e10e6e0de431244cf818a1a44a1344c180864ac225cccb10879003e00787a0896f003c3094111801e044225ac00f191d016600780588967003c8a944b1801e4cca257c00f2525056e007815a8957003c41c44a5801e2fb224cc00f1301125e0078ab48927003c5494489801e2d2a242c00f175d120e0078c328903003c5a04477801e2b0a232c00f15b110ee00787848873003c2b94437801e30da214c00f172510860078b148837003c5da4419801e2fa220bc00f17bd10360078bf08813003c5f94407801e2b82201c00f18590fe60078bea87b7003c60643d3801e2eaa1e2c00f18710f060078c3a877f003c5bc43a9801e2cfa1d2c00f185d0e660078c12872b003c61f4377801e31021bac00f13f50dce0078c1886e3003c602434f801e2d421a4c00f17910d160078aa4866b003c5e5432d801e2f32183c00f177d0c160078bd085fb003c5e942e9801e2a0a16cc00f16ad0b5e0078b7a85a7003c5b842d1801e2d82166c00f16ed0b1e0078afa8583003c58f42a7801e2d0a152c00f12b10a8e0078b308543003c586429d801e2ce214cc00f14dd09e60078aec84ef003c5d4426f801e2c12136c00f175909ae0078b9c84d3003c6134263801e306a12fc00f1869096e0078c44848b003c5774243801e2ec2107c00f16f902be68180ae841b003c0fd8ac51832072459081ff8b7a46ac02341fb801e4d3460c41e383d60e4c15b41db91de1f5c476879f01ca1a9445788f9099d074e3a5874d006d074610181831f6907361bc92988377003c9d441a784d609b41378eda832b003c0c5811118322efc58f8c13173a0f540d381bb16c209240ca825f17bd06560078b61022230643a0866d181a1e3c0ca8c048377003c5ce8c1303762f7c00780e5121e301423a8b6f17f5069e007818b163e304c0d3800f022230642da800f18362e744878c0508ea2dd45fd41a7801e062c60d8b9d07aa044460c8bbf163e0e946098b610492069c5ef82d503061c2451c827924c2204c15041a78316003c60d8365001e2e7435280e516c209241ea80fd05460af4793900d24d6360476087fd0e0a1f5c47b834a8337003c5ab870916f1062e007934d0222062c007934d19ea003c06b934d03962cfc0d3819b1672003c3368b3f060a003c58a8b3108ea2c1407287a114922caa0d3c00f09e61b9c2d6874103362cc423a941319f2235c42e89e715f62a5c3d08b2b16fe2c120cdc00f07960e843a0836709d6243c5828afb01ca0afc1248279162a0d9438c83e31b1e36b40158c49115d0656275836706ca1c641f18d8f005636bc65092e68317072c5a04181801e33d206bc00f03024d3408880d717a230fc6228c33121e13ac5bd8c270fca0e7c16481ef06ca401c0298bf108ce1c2480487312021035e9a681810396003c5868b3f16862cc43bf890f0fca13a457d8b2b01ae2c120c0c1cb001e4d345868b4302222d043bf8b3f194e2c541b280c9160a0d640078b4302222d043bf8b3f16562d1421b911a82eb4b4c21f91b9288e0672096c129247d04863e180be819316c43a08475264223a447688ef103e1e7c3eb80c881af2d1416481ef04b5032e03888da819322bc35280e50a8d02de3468d3513fa1f84671409d801e011c0488aed0e8201dc5528a6d004220f40648ad9017202dc577877f1356027205bc00f1506008405b883c8193003c023809115da1d0403b8a83154a) (ReplayFast.packedGroup 6 0x15a438b857b03ce028c39a88031add112622387290e2e15ec0f3873d0e6a028c4019458888f328c6868729022218541b9841704d60b44183828b01be0af4239907487470e8c2d2441585920b0c244440f811a4f94036440794d6072c55f438f9556072c531434594e6072c563429f83922c6200fc01f0a8615047e14273888e3f8c2a5918284d33eec00f854521c105d67ec91630a8a45aa04fc5cd0b2d02769a180f7013e059c588809d039e009204fccff06d60d1407b8033013e034ca38817504d20a7c270841509de3c220bad19d04e605d41c7856f01b50fde13782c305810f9e0db90ad0d8d0ee60298e77046242da1b0c0cf0513293c098401b819e0a2200ac01b002a03d2084c10900650c36466830d122d0c4e088809c85d3001c1499101093603fa13cc97f1a19091618386e70b5a0d44449814311ba03f440591991b120b020f2c35f06250766019844d052628120ddc6fd0de2078a0c7c51b2561042e15082c1054e108459483a8813b1d3c06d940f27d215e2048c415006501de048807712d6063c0dd4091837601dc30a809104f2091404e877f08ee4c5c03b409da68602741748245012209e423b83a112d601dc1dc8031080e16b40dd816706d6499c9ec91ab196a069423280990b0a160c93f8677021622b4249869b07cd027603b896b129606ea03bc07712d6027423b407792d64ef403b41bb92d6008414341759c6606ea0a6c4f31f410416279847515bd02de2cc873c81171a0435386c4810b1c0c017c74f03ca036c2dd80b7010a197c398873324261d8435e81d9005e178a042c0b706da1d3c0f280db0b764d3408280850aae4c1c046802102ea1b043a780db267e17ac25193c707ee00cc010808b029a4fac0cb88ab23be112c4e5941906c208cc97843f78bd600cc045814d07ee29d205bc0b70e9e079406d85bb269a4cfc08280852702155c983840f11a61cfc39e86f5265a24a42159343011a0084019808b0b364fac15a94191989103e3a781e501b616ec2f3858f0bd60214330865f0d7a16ec20740b78e9e079406d94b309ce02dc434440fa426478c376837d132d0fde15a9419146d0d862b6836103062ac40e48b1286c30d847e884491fb10d8625584551f9907961b0867d0d0e08640f285bb06c21af432f81d90bca103a0f2d3e9022212d40f2865f00420fdc04644b5822215e21b0d3a70b160214360865f0cc216ec90991e30dda0df401b866f0207163c2f3408582060444042865f03ca25aa042c74f0206036c9f48ae702220fdc046808512d5040e08185ea836f06dc01941038d724e9c3a785c901b6139c276933f02060d842dd90230b8e1bd4215899b0b121aec25a45c98b8e1bd42c486b9274e408c35d93e90b9216ec27384ed267e040c2158361096b12d42cdca75029912d6983904086c3166c57a414d896a05341b045c982221ae49d3896a8b8f1ae49d392130b1704444b545898dea26c22bec65f0e3a1ab410586588aaf1bdc81188a5297a28242f54519885e155c21644e3826615e2228c451006512d621a83610892115486544018e8211d454689e68747073c24981cb04de14141e9891911ae0e8c17583cb07d21d0414c8d0d07fe0b24136848909e62664411847504ed0e8e2da826f0b5a16c41e9883104ed01de03b896a87134d7c0e64339896a0dc206fc3a107560b4206dc0db01be0ce49a185a6810f021c20d4339945e503c6bf429f853a07541ed409f81ee027a134c37103aa0a8a0adc8e50ee1037e06d9343039e0dca06dc09126860dcc13c840d01b6037c1ab836b0a1a20d466e82d7072a2d1413482c90dd1037e1b9850d24ce120c206815b06ae499c0b3836b09c64fbc08d907681b702449a1827901b6037a0edc1cd056103be61881eb13b5037e1ca850d06e60c1420683c701be096c2b9884101de121414f890f018205644d28483026a16142c186a508ea13440ed85590ee205e41d1429f87360b5c0d8c249057e0e22077c3c5060a339c16b82c903de03bc0d890070672402414f8081033209a420e8461085a400219cc7330cc2403c28a85111eea17a4800429f9c6a4024236826883630ed4402928f23424b640749045005103be0d8839e81bf0dcc4228485057215ec0f3871706f20e1439e8339014631eca18945881b70244206830505aa4d0c1b980ef04f20f1c29e818b0306036c06f848518aa1f4c40a815b0655037e1b38acb093a1634134870507da223c38583c481b7060c16a839b078e096c2b987090d464a5434d881310321e4c3eb887f04d2091c9208cd301b20a7c1e28485037a0de415b4091a68604442bc940f0121031e16780da813f15f404f82d2815b321401540a3888223ea047c3e508020aca02fc3a10e820afc941402586e614642e383710b0616143a08477008e028c02f8167077202b41b58099073218540c786d5196a275c4be81a5018e00f4168927f004a19dc1d5808f01be07ac1f3cdcd1b6a1c3206fc2d10962162c2c4826b07ce037c9ea45199afe11da0c7c167031e32d227dc64f088111a697b89a288cf01fc27d44518a32119c23484511d251716900920283a7074c5f242e3869e4e941a4415f85c6057a0fbc1f724de010409a41a7834e37aa2e0c5c10b8a402c11e90528b8b08dc11790f88b8342f4894823320390aae155805c8b4f03dc0238d7e8533))))) (q (q (q (ReplayFast.packedGroup 6 0x52c00140d1851a034436042f391b221442c1858d091e0bcc20983098dc214c2181c0a70cee1252173c1cd23d90a7e2d885b307024e6c53241ad80ee173414381ad03bb008453241ad957a00bc1c085b100ee060455f84750b9e2b1c1ec85cd050e06b41d6819901a617ac236932b1516077482192cf04074c74360884f11ca11520eec2550132160c2c692090a62052437d86ef036607ac3e4847b10aa31649248494838b1a0410c419983021d8c55f418180ee173c56387430b9a0a1c279802114ca16bc6cb85eb13662af4268847501222094435932b124e21544388a8b0132029c247818114f219c494f8a9a830316cc048836e82af0e1491f81cc81430db4050415193464c1a096c0430a31033e983858513464bdc00c40a182ae04b4067804b032e0664050806b0106010c01e818103aa071413e8091040a26cc046934b0392072c106836b15361b9c0a88f9914d24c1a0e2c157014201ac041804b0b6e52ec4fb418182ae02840358083009606042db89f709f246e20c0c04b019e055c0cb812d0142080c11989b3011a11a498340a182ae04b4067804b032e06640e280af0302283c050823305ce0a7c0ee801c853f073c0ee829e85cf0b9c11940a183aa09f4048830301423c2c173c9b305cd0c0e181815103960dac54d43039ee63e547c8854305cf086c046427d8392101a0eac01d03aa0a7a0d7cf97035e3c32122c1cf053d08ce58d81cf14d5086e2e685610b0a179a102d2e11e15080e5078203003a07742034203941e073c14f8b1b03bb02447e791bb198d060602581990b6e0604a5d85328303012c2db812d0332010ca5d818083a30ad453a41c58bd6012a0c0c5b7258105f68249035091640b2081c5870205055e9a6804a828f432c86c848b21d9050e8648971218904b66cb804a819f012c06781990b7a46541bd88a9025202c422e8466819f012c0ff81c481470b0c5304061870a0de41c4404b86ca00561b6801508e201dc03f819700960564051836b031601d40408a55019e01842b287310e361c4409685fb0dba0de40a185930d8230c418186b48287089c146412d83fa0774340828c80c3012c238807700fe033c0cb815901460dac0c58a4701021f8c97b844104fa17e42a381fd00c20e5c14689f3088e04b448788d0825b4224865821b20590056238807700fe065c025815901460dac0c58111010206649f689af025a0e0c1c581430fc62d9c97b85c50bf2268c00a81fd0262051c38190431841050e0cc847100ee012c0ac80a306d6062c0cb812d00fe02042b2871b028648f43d84143935e089c0a34139a0d241942459062814711c403b804b082e056403f8081032e0d441b583070272313c0ca826b051601d41e782630d4a0eec382856501461f8c82285f920de429c0fe82331ff104e61b5830708e201dc0258159058204441c0807f0102065c0cc8351121e0dc4236813909be050c1b080ef05ce4dc20a1c255032e06642a384bd060504e61b88255082e0f6c2168151264e02441bc83031f25012e23880770222065c1a8813906d64a3c0258381082e0b4418380fd0e82037c16a81d107a2050c0ab83db0dce0914133929082870d440cc82d1060e105c16a8181058216d4088808106e20ce433b817d08da050c1ed80530dc204a429b88d11dcd060620e837108da02ac02983db0252465a0abc199012e13ac65684fd00a9012e1b5813908e201dc088819703320d441e58b5302ae012c1a7830505920fcc41688d905c610740c0404b8332065c238807702720dac0ab928f00fe020410282d906d604441e583510406036c2b9804b041e0efc52389d9083a2104169815d059a10b42d8847511ae2384390809110422394285876d1f9e0ca48434157a51e044406d877f04060bf40ab820583de0b240e8420380ea2b2c225818b0b06239a0e8d0071f4a070c793812700a627cc22790090fc6400a0c2c977200504e6238807700fe065c0cc836b189e04441a88079251e124c1e5841503a2103404384290836401c7ba8fa51fd604e410282030a7a01d40c284090f7a1dfc44183ff0871080e80384a50a8647dc1a6900283a310540e8834f0912080c7da90691ef63fac17d90710e5e41d483981570a8a01d41df41d1861207bc18285a50406074417e877f1a41074603a81d106590c2618490071f4a3fac242832920221cc480990090efe25c425b900300ea1c542224493882e0b4413580fd061111c61b6836b0b4d00ce238803288df11bc019446388c600ca230c461006501ee03d803288db134c019445f88be00ca22bc4570065114e2298032889f113c019446b88da00ca139c46b006505d6139817483cb0b740f24477892e0b4205cc0b90bb5031e07b80c688e70cdc2914465810214020ffc0f703fd011e07b804688b7002431a438183f62b120e0c3810381116631384c088ab1ab453d444d817a33221ebc3d71229112e1f28c56804f0f840134449874e27a2208c6270815079e0198411202e116203ac1e712421c5c983809f134601d4822444788b600ca219c1cf00ed079e651861503ce01dc0238ca30af2079e42281e68573372406d41e7888e16a40f341f98b5a16d414e41e78c2a1c5c2bd890f03ce290415c81f90e6a0de41c280a320721a2c35c84330211111e30a8ca31a1a1ca42598447082a112424485a503de) (ReplayFast.packedGroup 6 0x9844c9431f8b6211d41818c4b00ee19dc9c78091063e0a72190ccff03150c7e23f934319fe062c06a416b88c2122c8b440d58b620b0423a8302811f0dc408881fb05a219dc19c82c1075a1d042d98acb108a16342c1839908ea023c268813f060626dc370885909e61f341ed81b3029214d2047c3e5093a1abc3f5874906e204440fd82d10cee00e436286c701aa182c4b38623011e0e4c0b583c3067a46ca0b5c0e902d6319c1a1819e85e7434c8718d471ce10b3e7538d4722c10b2e072829e858b3c947918d471c210a1e2678cf7061e13ac05691a0847f25dc87141ff936625dc2a741479cca351c864414388ae122c72f412f828e050c016846121ad04761bc92a2808b089c02240c78596031c0ff81c9058d045658d8091163103ce4bb9114804b00949a181ff01ee047408c810702260b3c097811509ce0a1c0798df9283208fc0ef8e031fce1184705423f8226041c08c8df909ce10bc2fc862718c608fa143d1bb09f63b44766897109163b4c8f88eca822b03dc92791bb022908a675d84611d1d085e75c84611d19081e666837923d9076e6a2825503b5077e7018e050916382208ec025268607fc07b811d1246009427385eb00490476012934303fe03dc08e803d0106365c681411f823e3d547af802d1ecd047e08f8f5108c23d8208fc48b12e23d5a08ec107004a4d0c0ff80f7023e04740ef84e71a06081c10b846308ae11ac7a887df1ead085e7aa894d1a8e3d9c3ef8f5e840f4b3c10b85f92406081c7b3849f1ebd081e22b846b1ec1077e7b1846308ae11ac7a98f5d1eca01248f48a512951047e70d8025268607fc07b811f059e3864273812f01a6340c3fc82551c2e3744245837912ae38520c2c1851e2a3c442458f0c830b0614785802d1e1d06164b884611e0d00969a180248043008441e4167808e499c04e4025804a35fc0b38046825f07241628afc81ff00f402084fe804b03dc6bf82cf008e46ac284802481e704640898e0881d7098c3848416802b05ac0cf819d06ba0052031d30123a2362201dc0eb295203ac079805900c603fc3249203001251a472f862100764a1c72491871c4e39a40ef87311cde04bc3998e6c825f144419486410d9a1b6446391e1117e228c465842481ff1924901800928d24a1c231821f20c5018e0759287230e018c07984f901fe1cc44d1812f259e1ccc298412f939213e414688c1025e1ccc1b6927513b104be02c8271043e41b207fd287230e3f9c3988e1309f2268c4e487332046354429a853101b6104435d8f2f09d6043a031c0f301d603e431380ff0f1a04bc0318049256249e43998d511356036a097d4a901d503fe07f80ea80c703e403192790b9a486c80b406380c642b436240ffa31a233207cc0f90f1a111c72f40f99cc6118c86340f381d61af4324873101fe398c73784471cbe03cc82186230c0e19c401c864901f103fe31186070ce200e4324878d08c643a4863904301fe03e607c812f0636018a097d27908ba1734199945681f3222407c812f050d03fe29e8545292e3ef2079c53d0a8a525c71340eb81e61af407540f381e6115c075805903be39a430d87310e6639bc7388e6d0a8218fc36686bb1cd619943b4890a81e703ac39886bd21c201640ef90db0c36438c39990df0d9a1d4435d90dd0c7619943b488a311ea10ea075c0eb1cc6115c86a40eb889e1e3473040cd9ce21e34875406381f204bc03b4059a00e008c71a80cd2022016480180631ffe4a1c4a940cd80c63ffc0118e35200e08a47f58457298a400a031c0231c6a401c23590090e62018c7d291f72022008c71a900708d6402406690030c921e3402986bb0d7a1ccc806900b201e404c25c802f0c76199430b87510d9a1da452b890a819b008c71a8457200d018e0319009004638d48038457230e400a031c0231c6a401c32d8d6f04820d0c7ff9011147a01648014023a00e0bcc8018971089e122c8048053200247c4273804b200e0bcc80189712012113c02986bb201a404c245900123e213ac27380430a2e3fac22c85bf093603ac5008d0b1ffe03348088063081e008c07f831f0ab63e92031c2f30309008e80382f3200625c4804844f00a6122c800804301d611648f885bf0a2e3fac27386bb09d6403432180630a0e126c685840f09f2008c21c888301e6081c14a86a51a1a12da066c7050a821da4190840f0aca32c40c980cd08110c662e680fe85e7110418c805300d6401c2fc864920121184800804305e610ba18cd00713e61f8c80442f389d6020a14fc9b309e6060c4bb89c5248109fe12488af278213720eec2d5063106b670082371c1506662de8021260e20f20c0c4ad1ace089a0a5c11107d21b8c28640e383960a72070c3c10efe0f6a068c0771b2e06b403b827f00ee173414381dd00ee173c5638abd08ea17341438181157e0a7c9958a8b005e0e040cc8a9b0b061634070885105e60c0c3388a7901a24c7435486ad0a5e14c2070c0770b9a0a1c4bb85cf158e2af423a8181157e0a7c9958a8b0332160c2c6885d098e132434d80d901c229e412a80d123da4b941bc8ccd12ae3c7c90440e180ee11d42e6828712ee217426481c30b9e2b1c263869d0d3e066454d802f070219dc1d58181157e0a7c03b84750b9a0a1c2e78ac7121a0bcc3e894a701c603840108a650606029c42c813f0f9a)) (q (ReplayFast.packedGroup 6 0xcce19982ca869b022c19cca9913b50b2e20b83db07320b2c135433381c602440f0890480c301d41de80c1106a26940ac845b1332160c0958c9308e604d401480610d761de2140cdc90502160c4d280be85730ccc1a6833901b60fa405f852505710d3619980db069a1e549f480be869b10cc199935b06e50cce06d8333086600bc19ed2dd06e50cce19983398222036c1b18372866701d4088839501ee147c06d82c9273e0c2c1b281a9066325dc194d0b507de438a134c2c905b1027603b92670042252c04e403b9c9201646b7821d1cba00ec732401f803e09a2190c39b074e0dca18fce732216127c888412386b207bc09142bd841e07bc17e415585a209ac15e830701fa016496c815525e64a3c96a85c3144a1b9c1ed41ff882e1dfc204416b8d76411c18f816b03fe25c489d431fa28e45fc016916485430a8486342cf859e450a189d0d321c6122c87b4309a19a436c24590ee85d743cc86f848b21a10b0685990b5091642e2153cf431e7a122c79f42a583922bf20a3c14721ad09f650c932c846709f411942a19cc6351c86a40cb8d8e032c0db41d7881614b42fc81d70026480a14eceab08a64592143c0e50da614a210fcfad1c5e087c7db427984f225bc2298e8e84f33a7c22f913c84cb099413c8971093e3aaa13cce9708d64592137d3190e6a22942fe840a84cb3ad48bf845722d1070e0e18fc684c3094c7558e8708c23ad2129c253228e11ac8a64253929a118c8bf423f847e3a5c755848b1d0d08fe11f914708ae44ea11fc4631a8e45920ffc16b2299075e2fd842708f905ee19b8a0f026903e607c90c921ca117c73240b78b06161405b415f87b602441b8410b882a09ac15e82d081930e8c24240bf80ea4e7c18581950af102f6088807680b702f40fc80bf058e016c544830b001d016e05e800f268607e40888481017e0b1c15384d7035609bc02d82a3019209e41d440bda6860b040fc818b1356003e9a182c103f2044424083a10842075c0af83a903fe0a9c1e58741017e0b1c05e8179021609540bd876f128e1a6c382859f0aca268c1518c81001e10d49438475056a47240e180e901ce0de4264801512ae217415088d9103e24643aa84f106120a720bdc8ed0f3e23a446c8179021605ec9a182c103f2044424083a103ae057c1d481ff054e0f2c3a080bf058e0a940e1859f0546320400784750eaa1d5c2648861103e19c433a8673086a18f434d84f10d9e15842b2888d0b1e1c6c388825317ce00dc48c8af90541042e0eb81ff054e09bc99088f10f46042a05ec42103fe0a9c0eb80bd0ac609ba05ed343058207e40888481074210840eb815f075207fc15383cb017e0b1c05e80d901ce071c3e887d50fae1f642cf885111b21e7c47782a31902003c3aa8757128e11d42c084c90dc219c438284f1086a4c742af85650b0625842988465053a246415040bd8842075c9a182c103f2044424083a1047e0a841a982d5017e0b1c12a815f075207fc15383cb121e3204130804b09c604ac05e80b312c206740a4872126f20a7437084f904ca47b415a83791b8e255ca6442658d76281c3df81d884c3095413082b5023a1a6c9ef88ad11d619c440a922b20722e9c197426184020c94195871b0cbe204c4dd873a847f07e40af83a9017e0b1c36a836b19162be422681eb03020b9a0afc1ff054e4d0c16081f903ae02fc1638a150e12060c57b88eb11da23bc13788150f3e1f5c92080d906ae0cc410082b50b3e1a6c0af41ffa6860b040fc811109020e840eb80bf058e01d41d4818b03062a2413780e50cad075e0fc8111090202fc16393430582135c54b807504de0ea40c180c505461cac27983210539031614380c50c6d057e151847512ee003c263410b84de4d0c16081f9022212041d0835707ee48d205fd3430af2042c210815f05420d749a1831304c2135c16081ff0592099417580bf0daa075c1d48e3d047d0bae9a1815f0542042c21081ff04c20c4c26b848105464e9446f885512fe003c18f4265a686057c150810b084207fc130831309ae120426884eb05464e9446f885512fe0c7a0ffc15f05424d0c189826109ae0a9c0ff82c084c3042c2108261273e09ba130c295021610840af830b0541057e9a182c102be10cc1759343058201d40c5415fa6860b0415381f90222135c0af81ff98be09ba0afd34303f2044426b82c1054e0f341ce815f11c61e8c26a415fa68607e408884d70902042c2108919274a0a740af82a283f34d0c21982c082170c7406d833300ee1d3c9a182c1078e0c74085807509ae07fc1b586d504c207e41328329054613ac05f826f1a3e1ee2194d343058219dc16484f684cb4d0c1ab82c084c30ca40ffd34305821d3c085807509ae0ccc03b8741078e0a8416a835304c20a740ff877504dd09869a182c106a6042c3a7807509ae0f1c42941ff80ea4d0c3a784d70e820b041ce8055054632049d2867708ea235c46f84f7103a2154132846d0929015627c84eb017e058402a410b866601dc9a182c10316042c130836b080a0b8414e81f902160ea40c1833300ee4d0c16089b303fe21e446c833907e20fbc85c4339a6860b041ce93a50eae0a8c33884eb0056197c36441ff89e607fa085c3a903061d3c18e934304c2135c153810b0e12285447589930f3a0a7427989b30aa10cce9a18d7e8653) (q (ReplayFast.packedGroup 6 0x1aec038c3e10fd601cc15a8209041601c2047c6bb056a0adc105838b06fa0e44496866103a501ce07380e9024e0d9429d4071857614ea013c6b109da09745b6802280234bf44b9800924160d7c140400780e2001c00886bd0d161a0408e834119d900460388a970022001c038836506d6023c08e4011800e01c40088c1f02390046039800700e2004494f875b03490046008864b00e202cc1418027064901ce003807104aa0a343d48125055e47b435d811c800f01c400884ed024e04a402580812662024c2508007253e4ab439f400782524cc40088071024e024c275800704aa0204276804b00d201cc02d934309a219c4345828526ba1ebc48980db19020eb467f80a513821d62052c38d01b6320402d88df10aa4e3c0e5815e81274b0c103407399ce01c62769343002201cca6385f909d6180c0348973043201c2039c4ed09d600449a18071012625cc03983650345024e052934309da13ac0088071012605bc6868194814b004494380288127030409588a7012631ea038d2870422084c9f18c4f001217e4095842f0182016c052805b0396313c9f193cb082e0394162818306760e62008c071262e01c41d880110252055c1fd407189da01c402d8011024e076c055804b032a129c25980a500b6031483081cb0515031606280e51e6502ae27680110252012c0558a35076e01740a6828e80bb09640f4805c829b1af40e240ab89da01c4275838d03b60044094804b146a0204217807f076e33fc19986d514aa0a3c645818080e30564008c4ed09d6076c008807100b64d0c052c1cb04d501c69a1826b0222121406083bd106a06e4a2485a505320524011847301560f4c12187a70efe0d943908428802313b49a181db022213ac268820306e20dcc2d884750e82039405280c1077a31ec4d2845b0372512409582570b0a160c008802307b603d4123814d00e215841cc40a589da4d0c0ed805b014a008c09ec40500ea0652052c4ed02224d0c1018373075a03941ea874109d60dc423a85b106ea076c268824704c6132c2ac932b10ba21943cf817907321f14404881f0ffe23b4253813d0ee2068c0ce828b082e0c8c383832706d60524154817f060e24741808251049e02942fb4203840609ea158c405004509ee27682ca84070b0c0ed84eb018231eca24812b04ae03d403881e68403098c4bb80eb2635076e10081270252076a100c20304020472101c6af0dc9080635e86bb23920ad409281cc823b13b49a182e104c60f64673805b09d60dc42d9847502220dcc12a84d103b208046b6835106d60d940d8841705aa080c13d80290526255c1bc811d23920494961427b89da339c02d83ad09d6134421a8b4504f60e0c1bc83b3056203640928a4f099207346668a2110ba19c418842b184aa134415a8d450d3640e49b6931a84f709544c482b08407095423983db00524c941bc898902390806100835105f90806943934304c60dc423a811106e6080c17e83650402105a101d34306d633fc0b7827a84034a1c10081d907b2339c02d85b304aa4d0c0d8802905aa11cc4ab837905de0674971820285df05e46e9832b01b20bba17ec73d0686068a0ecc5ed03b10b862768ce70597072c02d408f84aa1af404789cc81af339c0d589ab01ad0ae623a8c4c83530dac67f816f08f206a43d3428185ba4cc435e864b0b2207346508daf110d09ee0af831e84db057c0d4c0bf0efe06a2123c2630d4a09aa0dad32105f906c617e877f060d06a626d8482817f0f04048825e815b02441e28677059902ae13b809107a5027616b82bf0909018603b8061008e15e2047c3792455011e023807680474d0c03a8023004215e2030c09d1afd008e15c874f00ea0184011801709d602ac1d79471017e275c056802b011e038c20a844b0d5e097434240e385820fbc18940bf887a4104a548c2a80574f640949482802f008c030802b01560b8436286c90d56005a015c02b00460d6c056c6e3017d00ae055802300c24fe41708087015a0e0c7a0802b28ae038a015c02b0d5609ea056c02327f202ac043830f015a515c07193d923560cfc2c181b50ef21ddc37e852081c701840478415071a038c048846d218d023e0308075011e0b2a055c36b0045021e225866b0ae9008e1408ee100c20ae403a802307b60e6418382d10b5a13cc373840106e20d9c0aa405f8352446c1f883288047091c03a828100c20ae477080df0e9e008c1f183650e324e7c29581a90d36017c20a833080bf0f2c3a083bf04da092415f80e51b5a0dfc02f40239dc2037c3a080ab00460efc252832d036209b2011c02309e616b4043829f08360b6420c86e70801021e2d6851d01ca1b9c244840104ed008e27580c3287e235409a84150046036414f8086815716b43a08367093a1c140558335077d02ae1ae84a5065a0d4c055435d8b5a1d0419a40ab894a0cb41d282d503de02aa19ac4f3136625dc2a688791102207c40d84750692327420c424780ea0a0403082b91dc2037c3a08437059a0cd41e5835d07f20b540c1836107a61abc1f28367093a100c382847508da25dc4478813102e1e4c3cf824719d213221b0c075086e0e1c15c435d80ea10dc15c874f06ca4e7c0d483d312ee0afc194428180ea062c0309343032a0d9c04740c585860a2a030c06126860a0403a8a97018a06541b5838d08e6) (ReplayFast.packedGroup 6 0x1c402d93430056003c08884eb000e134400181ff039600cc4d5815f0f360652039c4eb09da00ac0389343001e044400384d100e6009c001c3d1063a016c64080df0e8215c41c681cb014e19dc1ba80d504c626dc23a884f10b213c409f88e510b620443e686e103660524287813b01c233fc183853505aa053c17c8583103a0934125800304021dc426383990e0a10d4795400385aa0f443b4869f065e000c0bf879880e713b4038805b268600ac3a0800f022213ac00380f7004e15c40ff803306ca26ac0ca8cff071a072ca3880930cee091c04e402780e24d0c2768023004e04f2038d34300561d0400784ed09d6001c268807105a20dc42d884750cee01cc04483db02be4e3c427885511be224c0d8941307ba0e6204ec6bb0d7a4542044d34300e213b404480b9073102269a1807109da01cc131802b000e0b4427583710cee11d42d8874109a24cac044826a80e74d0c276800700e200ac011802700620552038c02b0e8213b4275800709a201c40398023004e122413b85b108ea19dc04e884f014901ce015800f0efe4d0c3a084ed022213ac00384d10ae2097c2d88677015202fc1e08073271e0ddc42a88df11260f740d840a98056003c3bf84ed00e2090c9a18007022215c4275825f0cee11d42d8874101130224427809d8152208a039c25f08ea02fc98283c080e300ac007877f09da13ac03880310236008c05f836b03c101c600783f107920a54015877f09da001c9a1811109d601c42b8825f036209242d8867700e6039413a8d0d0fee20ec0ff407380564d0c00384ed0222003c038857109d61dfc12f867708ea16c412481b107e20f24268837712ee09d442e80e5099101c627680230cda001c27584ed00460a540de816913c20fb41bc8125025216340d28291076a36c435d9458805713b408880db067a001c276811105ae036c019848504920f5407284eb090611d4268809d07ae4bec6d4825a801f13b408884eb000e13440159343001e01cc16b83730906121406d8475013a14340a5830500e2039412d8fa902d227841ca8099024a25dc6578f2109920bc442e4073801e4d0c01584ed09d6001c039848913b2039416984750b621d0426889e1025204dc1df89770992217440f80a989e20fb2039c4ed268600ac27584d100e60dc423a85b10cee4e9446f885501aa029624a809913c101ce007802b09da13ac268807304ee11d42d88677274a237c42a849506060292039c02b09da01cc5f781cb014b02644f0805a80e70afc9a1802b09da13ac072838d13c204947a4400f89da4d0c0198027005613ac007837104be10640e582a313c200c40948349026e329c1d2400f89da00cc06d802b000e134400782d900e619dc9d280a50841003e276803301b6134400393430152003c4ec93a50396237c42a80d4815313b4003802b2686009c07b8031015211dc107834f194e02e41df40a989da00ac01980db0cee4e94052c8df10aa02262e184ed0066036c2d884d108ea4e3c24a84130132465c0df816306f20df409582b70d7205aa039c5b301b60b6423a92ea80574d0c015407187b20ae2015c4ed004604442758007005600cc2ca80a500e601c420a8089041e122427482870dc60d3a044c5b10cee4e9427b88d706b2072c472805b0dc606d42d240718b62037c13182d1048e31f2015c4ed09d6001c26880db005601c4168402b89a2001c27584ed01b600ac05582d8805713b401184af09d6001c06d80df06ae00ac16483f3105a23649d2825f0806072c41983ff05460e941ee82e28057134427684eb000e036c1ab8023095e04442b9820f05a60b34048808902ba0dac01589d8811311d42d8849901be03dc46b88dd11be239442d94131046202c42a89d903961dbc2b383bf09ea4e3c24883dd0cca19d41a7888d0dce0b5418081530f66207404480a880e30dc40af85b100e102ae1fc84190b5a024403840a584b60b5c1b98c5f090901ce12f827705a6317c1b84071a74a19dc3d6403380e24b7401384ed022213ac039826d00e6134427684eb0222001c01392dd00e226ac1b28b45006602ac35e9017015a0b241b98399014a25dc89d40ad89da43140f08977073102ae03984d109da13ac0888007004e4b7403889ab06ca2d14019857301ee024c16481e10946031408e407389a213b42758111000e009c96e807113560d945a280330ae603dc03980ab01260b2405640c5941e0a4c19b85c100b208d413881ac815b434c50781d881571af480b91550156434a039c0c509a213b42758111000e009c96e807113560d945a2803307c2104c0af82c906b2049c35e910305e602b40398348824f134427684eb0222001c01392dd00e226ac1b28b450066057c16490e3005a43fa062c4d109da13ac0888007004e4b7403889ab06ca2d14019811d018a057c16490c2823b128c1498337034d03161b29112806715cc16982cd05ae15c41df85b1012211d44d989772826212c46b803308de057403c865b048251c418f40ab85920dcc052c2c90cee0dc2049c4d108ee0dc41b9815f07b616c433b8475091e213c42a941311be0e6444989e70e3e26fc183408f8ae20b2402c81ef03620c12039c65f0d76001c09392d1056e06ec64c407187c201cc047807300e213ec1f0892d0afa078c2fd80a480e3024c03886ad0d5202961b289508127)))) (q (q (ReplayFast.packedGroup 6 0xd94018871d0d5a215a018c3e100aa00c433086b7056500c61f08055009600c202ac71325cd012e0f5862f113d00c6030807700061b1a015c05f006200ac3bf804700c201dc00181cb00b6015402588b308da19a412f405580c201dc02380310396016c673802b017a000c099813501d2039c05d805524de023a02ac36b18d23d02015c04700c201dc001803100560fac0e5805b00c201dc67383510966264c7a0926719ba4f6416f84d928e22d14058846d195a0a82015c04700be00c4258802b00aa1294204806100ee000c03e882b00c6239406c93df026613ec25f84c50096445203ec3a100c201dc0e583f300b6339c13440638812018403b882b0f461f3c47281c7128e072c2a4805b0b0219a420c405580c201dc00183a10396016c673805501b201f41f9866900c501f603e82c9077d01f692087d711de01f4164820e80ab018403b83a10006072c02d8ce7026604c427d88d50096018c1f982c900aa0efc23680f280c720ac41688e511b202fc4a3807d03364e941d2402b80c6018403b804b000600c40e58133026a016c05d80c3132a05ec0154063808e018403b80030062072c02d8063031a062404d8131026a0204527406380c201dc02380030346067c4aa808100fe22dc144404780c201dc001803100be02f402381ff0efe090c0728063096e0b0c1ab8cb306d606c425481dd0ae20ddc487833b0075018e0258c4f0f71011e0308077000600c402380c10595011e031806100ee000c023804b189e025c44f809da59a518c931409780964b4408b404780c6018403b8003008d018e085806100ee000c060805b039600c202ac06100ee339c06182d28063018403b8003082e01541cc803100c6141c04e924101b2138c02a83990962105c0c1806100ee018c283809d0006490406c81310132098c57b826b01d6017c018805b0b6a46e44bb80971bc223a447587c510121e7448e8555029215fc278820108da0dc42df859f11721b5c16886e105fe0c1a04ec41700aa0e640c180eb04c612c402f87d30fae2054477876d014e0c1c25988a0812f1a6c06c84bf056a3f541a1915e80c7105c02a8399030603ac02f803100b616d41318061017a15cc1ed84f312ee26cc14f8553013a130c43d405580c201dc02f803100aa000c02d809706e2018c1b580c502be11b4a38910d06e2018403b800301f2057c23684cc818b0dc450780c502be11b4863823d044645042bb9084818b03141b8406386e20f6c20b806100ee0c1c25982d500c6026409a804b018b283c0af846d2219025e030807700be098c018805507b6000c02d85b5082e12c404b8307121e12cc16a86e70189025e030807700060dac36a8c8b1332033404b8cad01aa0da422840d58cc2197c0f681eb083e0432066c2d1082e042c13580a904fe0394516814080ab03344a2806100ee243c001943f01fa016402a810a819b018403b8371000633fc066816d02c20354236806100ee036c466833b149e138a06dd1a10eb6042206ac06100ee012c03f8193195a12cc2368a47038641ec7a580e705150336030807719fe0dc427c80d50df603342c1853301b6020421740db89f2160c299806100ee000c25991a101b61efc23688cc81b7018403b800308a211b439983b8819b018403b80030df6036c37780cd08da0c34466891700160024401890701de03d206dc06100ee012c04084b303fa033423690b71fee41ea06ac06100ee000c1b891a30a6e160c149846d019a0e5c8f888cc819b13e46da8dc68063018403b8031019a21041ed40cd8062105c258805f00c201dc2d6800307ba0c1c25982d50dce0314060cce718f603045ea40c580c202f4183832100be15cc03b82d101fa07dc224929104ce0162018c41700be0e64075803107b60e640c1806100ee26cc14f810501b223541b8403180c201dc20b826315ee09ac01881bd060e0de41be82d500062424259869b0d4502fe10793a504bd02e603080770096000c02c889f23e202e405f84472172087483440bf90fa42da05cd0b3043a418a01dc0f9052600ec466878d28cd017e02f8061017a01dc0fd80db00c2052c03b405f8172016c03080bd00ee07ec06d80bf07de0d9428289ab072a25dc02f40bf81b6018405e807703f60c1405c805b04b6000c27480c919ce147c1b281f7073d02e603080bd00ee072c0fd40ad88da0dc2055c2c1043a04e2054d2fd0151008e0218022815319746278450814f038437f8992814b4d7490586c880c34d0c07b8060813b0f643b888eb11da1e743cf854d0aa615fc49a409381220236122801c8113511c901407388d6118c8a7404984523aca015c02b1fce0f9a023c0cd21ed00ce88c8459221500ae13c82ce803b01dc9a181990039008e0248134801f09bca5e4007800e31ac011800309de00ac987837d001d00ae0038c6b000601dc54b8167039207e2007c67f16d9001e9a1800f0006001c07884e7263208cc01581cf0392091415280dd022a16ac23a8047041a31dc163807302e201d40194073841a1d041198b090dce01c403a808c80e313cc4d9853e8057003c0018007263208cc2e780270055011e98c84e7000616ec4239307006725b404689771ea100ae03a8dc9011a0a7c1c7402781ca29840e58a42801f000c0cc8007800601dc01181c900b600c477080468007009c039841309da) (q (ReplayFast.packedGroup 6 0x3a9400d865b00ae01ac01592870106014c1748dd88107103c96985451c6101ae32d8293250e3762034c06b00d101ce0eb879080d711ac32d806b1c7a0bb2035c46b04e645e402b805305d208e482540698cb6094a018c06d0062103a033c0671d3a25c475c406788ae11ac8b54035806a0fc400b4049809201cc8c2894d229500ce016803280b34b2c0d2403f805610aa016c02d2246122c888403d807a0d12016c435005a029a01ec1cf03922c8a019c033223100de0498232803300dc0f580b480030004029806700d600642c2803a8067442c2309116800300cc03480a10036020c01e803f033e000402c8f891f0e3e2c3f184611f19016602c80ab0aba442c059911681571cf43f1807e80030284041803f033e00042ae87e30e79000601f803d00b226ac020803300d2006c0008577015602b48198f770167144c058d343046502b64d580010aee087411790648157409c10e9082800300fc01e8041006614f400080ab08c208dc81340ab846e40ca000d13922c605f47ce8f1105ee144c00087b7110a10e2041c01b010501a6029801b00a213e44f889f7010500ce029801b006627c49344033a202116400d80ab008602840199035202a020c0348d16806702b4209801b015602840198043010601a41109078815b116400d80ab008608dc0418069043a424a055c043251102a6230916c8027002c0098082814f443c4b8910a814b00b42459184813f25c48a7409d8466045404881d481370fc41f592c91e0900560678014801f003c00a4097825a005204ac21b0029023e0a880148033006400a408b86320052043ca5100290206081801480ff027c00a407d8a32005203bc5a3002901be0fa801480cb019400a406392da0052030cc6f0029017e983801480bb4ee400a405ba5fe005202cc8a90029014e2e6801480a316dc00a404b89ce0052023c5eb002900ee2f38014807316f400a40318b760052015c5b90029008e93c801480374d3400a4017828e005c0a190c4802f051c0a184631cc1005600a806100ee000c099806100ee00c400b802b2686008c00d804705ba121c1b580bd1332336c21580150006032c649806f0352014a00dc017056200aa00bd343004601d46868046802b00c49a1802300c201dc0018015002e343400d402b80624d0c011806100ee000c00dc0c10329005e00a80312686018403b80030056005c0458c3105b600e437791fb0a060dec07f80a500fe006a01ccc3106990056018934300c201dc00180150056005c0458c3105b61bcc19c4015807200c4030807706be008c18582dd076e000c05e829b178a01fc2e989990b9600ec00a94c7113a18144ed403b80fe1a2416e83b707be064c0c381c1062a32b4098809502890056018835f05ba336c02e806100ee01fc1db834b0e3a1c4c113828f0166005201cc0231a1900c69a180230072011c68680312686008c01c804706be042c0308077000600ec0258051013a35b2028c99f25a203e2025c99f1002012c0db92b7001225ca025c215259900ee0189343004600e4023835f0216018403b800300b200ec11b823500a220040258e67052e4364a638651097643ea025c02300a2018403b8003009601bc0994051a686008c08580590076087411a80310072011c1af889f1c92012e9a18023021601640188039008e0d7c16e865f233e531c025872d068e01441bc81e480a300c49a180230072011c1af810b0155012e18b8193118500ee0189343004600e4023835f00c201dc001810b216e00ec49e8e5d1002114c85a403b807600c49a180230072011c1af806100ee000c08590b70102063c8598447217100ee4c9803080730ac4018c03100ea018403b8003002e4d0c011810b0cda065441881f7015202e401d4031a686008c085806100ee000c05e804700be165468681950a0a05540fb808f00b2032415e812318be0d3a011d3430096018403b800300461acc01583650f12167c01886a907c202f401c85910cc203540f4873905ca1bc46d7943305560f0c33394388097018403b800300461acc015805f06ca012c018869b00a22d14029806300fa25dc043846d04be0b4c3bf93df0592072c47490b500b623641ac86e305c5021e0308077000607c488a407d87420ddc1d283bf0efe31f2031c1ab02e6062a029c06100ee000c1cc80ad12ee36cc86a8053222a088c847405180c201dc00180230d6626ac015403980c201dc00180230d9100c6030807700061b14011c02300c201dc0018087268600aa011c9ab0046018403b92dd07320d94018820904160f843388039000611144bb805308da01441b84053a1aa4454117823b047a014c74884a122b5008e1b2803100c201dc96e939f00be02f4011877f135638f41bb80d70ae225dc16483288047018403b836500c6008c28282ca80c70f84001805184560482011c2cb00c201dc96e939f00be0e84338836500c6235c01188e50796012c0188209017a15cc00186e3018226ac9e3945700a20f0417a837680a30f8403080770ede4d9c34d87050fd61f0c59d8cad01360594028402391ca018403b92dd273e017c1b2804b006208241f086710006097c45689470d360e3438287eb0dc603043e18b3b278e32b404d816500460142025c06100ee16c42da804a80c7018403b936f112e16c4025c5ad00b614143c484028063) (ReplayFast.packedGroup 5 0xcc00383ef002a459c054913c802b02940204007808e00048dc83fd0e7e1b84001802f00da00840258007015e46ec0c280fb023d004e119809d136644da003c04b00060344003805b007d001632581d08003014c02d803900a601bc01780871356006c0008a0f202e0a4c002842d0856515c39f9343001217e4011929d06d6013400a8013116900560e58a7080271d4430c40018002017c0278013000200a40c680608003004c023803900a601bc04380750036000421a805f002a01fc2d0819703261c141fe802d007a00dc00c83ef0083027c8a540198036007423a843509a229941ec801901320194248811f109e13140ad4019835e25c41024013808e00e44d5801b00a6197c33086bd0d764d0c02b87e30142004c040801500fe4d944b081930e5a0064022804114ea0c5c02882c080af014c03780570e6205dc03f4057a686197c043805300de26ac00d8325006e1e9a028c9b915560d5454d40399356009402f805300b600e4028818d00ae0174030d203088618142fc80b706d6021202ec03900a6016c04381e680af014c02d806f010e05dc0f3403980a2014c01780871356006c0008193086a017c0238081012e01fc9b284e5004a46ec02b86610d7a1cb400c82eb054e0c4c01c830880af10d40974051802a013e0d1836b00a601bc02d8095011e067438d8088809b2afc1c0856b153500fe0468233007a11d404885ab0e8601c201dcd3b1c7500e63a8810e805738b471484611c5d008e01580390046114c22b9178804700e4011802b22ba1e3414e403980463a5c0158ea5089e0a72015c02304ca008c11f80390056189c02d803f007500ae01191650006160c029802a807300e40258292807300e422b8023206e08c486d40398006008c74b823f04ca3aac01c87330e623b0c75f82ad009e1b3431f8541220251a4721804d0c3e389428a82fb0dd622f435d88c5242e3af2027c051055a01842a0840e8073008c11f8265009610440d2402b92ee103a011c0230826098402780f72952192418d87df0202017c01c802b1a05013ea548053004601740238003007600e4015801d012202c2011c04f00d24a1c01190a5044a43e2011c07700e6013c035805729521f7c004802328d101de039804f229a021ca544073809e01ac0348057250e01cc8458225219901ce4d6805300e601f40058009240629142fc842b0a4e01da035cde91b4e189c3034069809e3a1c75a86270c9201a41fa842e80d3189c639805729521f7c00492b10047022c24d8022809f01a47438eab13e63a94639805700d60ab402780830ca64cb40399203001201f2041c02b093609f2035ceab13e6))) (q (ReplayFast.packedGroup 4 0x4023800729521af400180210096005c189800f015e028401482c1003a0fbc00a4011808e001c04080130d761af400180230032028400780270052009453a89ff051a073432f801100aa0112014c001008e001ca5486bd0612000402394a90006008402589771df243142468244804f004c0118019001e00040508047000e52a435e804b0006007400a80e30002011c00180210396028a00cc0130002011c00394a90d7a000c025801703be00d408980190039008e0008047000e52a40018021009602bc00b934301e2008c08380268047385470d848b1c2d006e21180d304aa07cc23d89b48027011c02580030002008400394a900f2005c01a811912ee4d0c068805b002500669a1801581a225dc02d859d13662afa007c0a107f9001e0008007001e1cf439f932d00b200a2007c0070002011c001802f00da0db41b58365001e00a40248e3d087e4cb4031843d25a600242fc81fd28a600642a2821700f6060c00a4019a8a600ac235821e802b2aac55b877f1571003e1b280070002011c001802f00da012c4d680150032003c21640198e6a0a4c004843112ee08b401d4015935a0a4c3978631085e1a0c0ba89cb002a127c4b88c88802b05d400a82391d250056033846b0a8a38aa003c0a1008e012c39f800700864dd2003c0012372) (q (ReplayFast.packedGroup 2 0x1044313800129520014008819106ca0692008c1a10e62007a002c6bb00064d0c002801115d629d2008c92d14ea0f840f1400fa686003c0088001008e001c35d86bd00060084025801b0031003e00780110002011c00394a90d761af40018021009602bc0508013018e46ec1734013803a005404d8538801f) (ReplayFast.packedGroup 1 0x470006000400386bd0062011c003804b001e47a40058003202e002407686bd05264b3c146800d23e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36419 : (runProg 6 (evenMask 217) (s36419,get4 s36419 0) p36419).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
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
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h76 h79 h80 h88 h100 h103 h108 h120 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36419 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R Z7502 u88 88),(R u1 Z5 1)⟩,⟨Z936,Z4536,Z936,Z936⟩,⟨Z1659,Z5718,Z1659,Z1659⟩,⟨(R u113 Z2510 113),Z6720,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3724,(R Z7587 u128 128),(R u76 Z178 76)⟩,⟨Z1131,Z4807,Z1131,Z1131⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u120 Z2764 120),Z6840,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 Z358 16),Z3992,(R Z7680 u88 88),(R u16 Z358 16)⟩,⟨Z1330,Z5106,Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6274,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2991,Z6986,Z2991,Z2991⟩⟩,⟨⟨(R u15 Z530 15),Z4349,(R Z7820 u108 108),(R u15 Z530 15)⟩,⟨(R u93 Z1488 93),Z5509,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6508 u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3274,(R Z7235 u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7519,(R u65 Z31 65)⟩,⟨(R u20 Z993 20),(R Z4583 u100 100),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1735,(R Z5756 u100 100),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z6752 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3765,(R Z7614 u108 108),Z262⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨Z1960,(R Z6098 u128 128),Z1960,Z1960⟩,⟨Z2805,(R Z6856 u108 108),Z2805,Z2805⟩⟩,⟨⟨Z376,Z4024,(R Z7711 u128 128),Z376⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2160,Z6394,Z2160,Z2160⟩,⟨Z3037,(R Z7041 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4394,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1504 29),Z5541,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3337,Z7285,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7542,(R u65 Z64 65)⟩,⟨(R u20 Z1009 20),Z4676,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5856,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2590 49),Z6800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z287,Z3847,(R Z7641 u88 88),Z287⟩,⟨Z1204,Z4853,Z1204,Z1204⟩,⟨(R u39 Z1989 39),(R Z6142 u108 108),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6876,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4145,Z7742,(R u65 Z434 65)⟩,⟨Z1405,Z5185,Z1405,Z1405⟩,⟨Z2197,Z6430,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7110 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z722,Z4446,Z722,Z722⟩,⟨(R u93 Z1536 93),Z5606,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),Z6586,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3430,(R Z7340 u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R Z7567 u88 88),(R u1 Z103 1)⟩,⟨Z1095,Z4754,Z1095,Z1095⟩,⟨Z1832,Z5992,Z1832,Z1832⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6820 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3878,(R Z7658 u88 88),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1287 93),Z4884,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,Z6203,Z2043,Z2043⟩,⟨Z2946,Z6951,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z489 76),Z4183,(R Z7775 u128 128),(R u76 Z489 76)⟩,⟨(R u76 Z1445 76),Z5459,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R Z2237 u108 108),(R Z6470 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3207 u128 128),Z7139,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4513 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5661,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u47 47),(R Z6634 u108 108),(R Z2456 u47 47),(R Z2456 u47 47)⟩,⟨Z3498,(R Z7376 u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R Z7506 u88 88),(R u65 Z19 65)⟩,⟨Z979,Z4548,Z979,Z979⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5724,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6724 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3729,Z7591,(R u1 Z200 1)⟩,⟨(R Z1142 u88 88),Z4814,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1937,Z6062,Z1937,Z1937⟩,⟨(R u120 Z2772 120),Z6844,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z362 16),Z3999,(R (R Z7687 u88 88) u128 128),(R u16 Z362 16)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨Z2138,Z6351,Z2138,Z2138⟩,⟨Z3018,Z6993,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z542 76),Z4363,(R (R Z7832 u108 108) u128 128),(R u76 Z542 76)⟩,⟨(R u93 Z1492 93),Z5516,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2316 109),Z6520,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3290 u56 56) u60 60),Z7239,(R (R Z3290 u56 56) u60 60),(R (R Z3290 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z7523,(R u1 Z36 1)⟩,⟨(R u20 Z997 20),Z4603,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1756,(R Z5782 u100 100),Z1756,Z1756⟩,⟨(R u113 Z2552 113),Z6769,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z268,Z3774,Z7620,Z268⟩,⟨Z1174,Z4837,Z1174,Z1174⟩,⟨Z1967,Z6118,Z1967,Z1967⟩,⟨(R u120 Z2817 120),(R Z6863 u108 108),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z392,Z4031,Z7718,Z392⟩,⟨Z1380,(R Z5151 u100 100),Z1380,Z1380⟩,⟨Z2171,(R Z6404 u88 88),Z2171,Z2171⟩,⟨Z3044,Z7086,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4402,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z5554,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z6554,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3353,Z7312,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7546 u108 108),(R u65 Z68 65)⟩,⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1820,Z5939,Z1820,Z1820⟩,⟨(R u113 Z2604 113),(R Z6806 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z291,Z3854,(R (R Z7645 u88 88) u108 108),Z291⟩,⟨(R u20 Z1212 20),(R Z4859 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6150,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z6889 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z459,(R Z4151 u100 100),(R Z7751 u108 108),Z459⟩,⟨Z1409,Z5422,Z1409,Z1409⟩,⟨Z2205,Z6442,Z2205,Z2205⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7117 u88 88) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z779 15) 16),Z4462,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R u29 Z1555 29),Z5620,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R Z6602 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3455,(R Z7346 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R (R Z7571 u88 88) u108 108),(R u65 Z117 65)⟩,⟨Z1105,Z4759,Z1105,Z1105⟩,⟨Z1836,(R Z6002 u108 108),Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R Z6824 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z3882,(R Z7665 u88 88),Z332⟩,⟨Z1304,Z4892,Z1304,Z1304⟩,⟨Z2071,Z6214,Z2071,Z2071⟩,⟨(R Z2967 u60 60),Z6956,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u76 Z498 76),Z4326,Z7782,(R u76 Z498 76)⟩,⟨(R u124 Z1452 124),(R Z5467 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2241,(R Z6480 u88 88),Z2241,Z2241⟩,⟨Z3216,(R Z7154 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,Z5675,Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u128 128),Z6656,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3527,(R Z7397 u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7510 u88 88),(R u65 Z23 65)⟩,⟨(R Z983 u84 84),(R Z4553 u100 100),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5737,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6732,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3738,(R Z7598 u108 108),(R u65 Z227 65)⟩,⟨Z1146,Z4819,Z1146,Z1146⟩,⟨Z1946,(R Z6074 u108 108),Z1946,Z1946⟩,⟨(R u120 Z2776 120),Z6848,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z366,Z4007,Z7691,Z366⟩,⟨Z1354,(R Z5128 u100 100),Z1354,Z1354⟩,⟨Z2150,Z6362,Z2150,Z2150⟩,⟨(R u124 Z3028 124),Z7003,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z564 u79 79),Z4368,(R Z7848 u128 128),(R Z564 u79 79)⟩,⟨(R u93 Z1496 93),Z5526,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6534,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z7248,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,Z7531,(R u1 Z40 1)⟩,⟨(R u20 Z1001 20),Z4651,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1762 u100 100),Z5805,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2556 113),Z6774,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z275,Z3813,(R Z7631 u128 128),Z275⟩,⟨(R Z1195 u88 88),Z4842,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1973,(R Z6124 u88 88),Z1973,Z1973⟩,⟨Z2828,(R Z6867 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4046,(R Z7729 u128 128),(R (R Z403 u80 80) u88 88)⟩,⟨Z1384,Z5160,Z1384,Z1384⟩,⟨(R Z2183 u108 108),Z6412,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7095 u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z688,Z4422,Z688,Z688⟩,⟨(R u93 Z1528 93),Z5580,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),(R Z6568 u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,Z7318,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R (R Z7551 u108 108) u128 128),Z87⟩,⟨(R u29 Z1057 29),Z4706,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,Z5966,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6810,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3861,(R Z7649 u88 88),Z296⟩,⟨(R Z1225 u56 56),(R Z4866 u100 100),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2030,(R Z6167 u128 128),Z2030,Z2030⟩,⟨(R u49 Z2907 49),(R Z6894 u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z478,Z4164,Z7759,Z478⟩,⟨Z1413,Z5438,Z1413,Z1413⟩,⟨(R Z2212 u47 47),(R Z6450 u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3169,Z7128,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z4471,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5645,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u109 Z2420 109),Z6610,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3462,Z7356,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7575 u88 88),(R u65 Z127 65)⟩,⟨Z1114,Z4766,Z1114,Z1114⟩,⟨Z1840,Z6010,Z1840,Z1840⟩,⟨Z2734,(R (R Z6828 u88 88) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3886,(R (R Z7669 u88 88) u108 108),(R (R Z350 u79 79) u103 103)⟩,⟨Z1315,Z4903,Z1315,Z1315⟩,⟨Z2083,(R Z6246 u88 88),Z2083,Z2083⟩,⟨(R u124 Z2976 124),Z6962,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z502,Z4333,(R Z7790 u128 128),Z502⟩,⟨(R u29 Z1473 29),Z5476,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2253,(R (R Z6491 u88 88) u128 128),Z2253,Z2253⟩,⟨(R Z3237 u47 47),(R Z7176 u88 88),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z908,Z4527,Z908,Z908⟩,⟨(R u16 Z1626 16),Z5700,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2494 49),Z6678,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3533,Z7493,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7515 u108 108),(R u65 Z27 65)⟩,⟨Z988,(R Z4568 u100 100),Z988,Z988⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨(R u49 Z2528 49),Z6740,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3758,Z7606,Z247⟩,⟨Z1155,Z4826,Z1155,Z1155⟩,⟨Z1950,Z6082,Z1950,Z1950⟩,⟨Z2785,Z6852,Z2785,Z2785⟩⟩,⟨⟨(R u16 Z370 16),(R Z4012 u100 100),Z7699,(R u16 Z370 16)⟩,⟨Z1358,Z5139,Z1358,Z1358⟩,⟨Z2156,(R Z6374 u108 108),Z2156,Z2156⟩,⟨(R u124 Z3032 124),Z7022,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4380,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1500,Z5535,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6540,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,Z7254,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7537,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),Z4667,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1789,Z5845,Z1789,Z1789⟩,⟨(R u49 Z2578 49),Z6796,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z282,Z3823,(R (R Z7636 u88 88) u108 108),Z282⟩,⟨(R Z1199 u88 88),Z4848,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z1981 39),Z6131,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u120 Z2869 120),Z6872,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4132,Z7735,(R u1 Z408 1)⟩,⟨Z1394,Z5173,Z1394,Z1394⟩,⟨Z2187,(R Z6422 u108 108),Z2187,Z2187⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z7106 u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4431 u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z6576 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3417,(R Z7332 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3679,Z7559,(R u1 Z92 1)⟩,⟨(R u93 Z1077 93),Z4730,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,(R Z5982 u88 88),Z1828,Z1828⟩,⟨Z2626,Z6815,Z2626,Z2626⟩⟩,⟨⟨Z300,Z3874,(R Z7654 u88 88),Z300⟩,⟨(R u29 Z1261 29),Z4871,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z2035 39),Z6194,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),(R Z6947 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4169,(R Z7769 u108 108),(R Z483 u12 12)⟩,⟨(R u20 Z1424 20),(R Z5454 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2232,(R Z6460 u88 88),Z2232,Z2232⟩,⟨Z3183,Z7135,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z793 16),Z4496,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5654,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2452,(R Z6626 u128 128),Z2452,Z2452⟩,⟨Z3467,Z7364,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7579,Z141⟩,⟨Z1119,Z4802,Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z6022,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2756 u56 56),(R Z6832 u108 108),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z354,Z3979,(R Z7673 u88 88),Z354⟩,⟨Z1323,Z5096,Z1323,Z1323⟩,⟨(R u109 Z2110 109),Z6260,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2985 124),(R Z6973 u88 88),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z512,Z4343,(R Z7798 u108 108),Z512⟩,⟨(R u93 Z1484 93),Z5494,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6498,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3261 u128 128),Z7207,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4532,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5711 u100 100),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),Z6713,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3539,Z7497,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3551,(R Z7503 u88 88),(R u1 Z7 1)⟩,⟨(R u20 Z941 20),Z4545,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5719,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6721,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3725,Z7588,(R (R Z190 u84 84) u100 100)⟩,⟨Z1138,Z4808,Z1138,Z1138⟩,⟨Z1930,Z6050,Z1930,Z1930⟩,⟨Z2769,(R Z6841 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z359,Z3994,(R (R Z7681 u88 88) u128 128),Z359⟩,⟨Z1332,Z5108,Z1332,Z1332⟩,⟨(R u109 Z2128 109),Z6278,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2997,Z6987,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z531 15),Z4350,(R Z7821 u108 108),(R u15 Z531 15)⟩,⟨(R u93 Z1489 93),Z5510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),Z6510,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3280,(R Z7236 u88 88),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7520,(R u65 Z32 65)⟩,⟨(R u20 Z994 20),(R Z4587 u100 100),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1736,(R Z5769 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R Z6757 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3767,(R (R Z7617 u108 108) u128 128),Z263⟩,⟨Z1169,Z4832,Z1169,Z1169⟩,⟨Z1962,Z6106,Z1962,Z1962⟩,⟨(R u39 Z2806 39),Z6857,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨Z380,Z4027,(R Z7712 u108 108),Z380⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨Z2161,(R Z6398 u128 128),Z2161,Z2161⟩,⟨Z3038,Z7058,Z3038,Z3038⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z4395,(R (R (R u76 Z616 76) u80 80) u108 108),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R u29 Z1505 29),(R Z5546 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6548,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3339,(R Z7291 u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,Z7543,(R u65 Z65 65)⟩,⟨(R u20 Z1011 20),Z4687,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1815 u100 100),Z5862,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2591 49),Z6801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z288,Z3849,(R (R Z7642 u88 88) u128 128),Z288⟩,⟨(R u20 Z1206 20),Z4854,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1993 39),(R Z6143 u108 108),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6877 u128 128),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R Z7747 u128 128),(R u65 Z440 65)⟩,⟨Z1406,Z5186,Z1406,Z1406⟩,⟨Z2198,Z6434,Z2198,Z2198⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7111 u88 88) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4447,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1552,Z5607,Z1552,Z1552⟩,⟨(R u109 Z2362 109),Z6590,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,(R Z7341 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R Z7568 u88 88),(R u1 Z104 1)⟩,⟨Z1096,Z4756,Z1096,Z1096⟩,⟨Z1833,Z5994,Z1833,Z1833⟩,⟨Z2681,(R Z6821 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3879,(R (R Z7659 u88 88) u128 128),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u93 Z1292 93),Z4887,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2045,(R Z6206 u108 108),Z2045,Z2045⟩,⟨Z2953,(R Z6952 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z492,Z4187,(R Z7776 u108 108),Z492⟩,⟨(R u124 Z1446 124),Z5462,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),(R Z6472 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3208 u128 128),(R Z7145 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4514 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5662,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z6650 u108 108) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3503,(R Z7377 u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7507 u88 88),(R u65 Z20 65)⟩,⟨Z980,Z4550,Z980,Z980⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5732,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6725,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,Z7592,(R u1 Z201 1)⟩,⟨(R Z1143 u88 88),Z4815,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1940,Z6066,Z1940,Z1940⟩,⟨(R u120 Z2773 120),Z6845,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z363,Z4002,Z7688,Z363⟩,⟨Z1347,(R Z5117 u100 100),Z1347,Z1347⟩,⟨Z2140,(R Z6354 u88 88),Z2140,Z2140⟩,⟨(R Z3020 u60 60),(R Z6994 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u76 Z546 76),Z4364,Z7835,(R u76 Z546 76)⟩,⟨(R u93 Z1493 93),Z5519,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2317 109),Z6526,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R Z7241 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7524 u108 108),(R u1 Z37 1)⟩,⟨(R u20 Z998 20),Z4604,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1759 u100 100),(R Z5788 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2553 113),Z6770,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z269,Z3799,(R Z7622 u128 128),Z269⟩,⟨Z1187,Z4838,Z1187,Z1187⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R u120 Z2818 120),(R Z6864 u108 108),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4042,(R Z7722 u128 128),(R (R Z400 u80 80) u88 88)⟩,⟨Z1381,(R Z5152 u100 100),Z1381,Z1381⟩,⟨Z2179,Z6406,Z2179,Z2179⟩,⟨Z3051,Z7087,Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4403,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5567,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6558,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3355,(R Z7313 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R Z7547 u108 108),(R u65 Z69 65)⟩,⟨(R u29 Z1050 29),Z4702,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6807,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z293,Z3855,(R Z7646 u88 88),Z293⟩,⟨(R u20 Z1213 20),(R Z4861 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R u39 Z2001 39) u47 47),Z6154,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2893,Z6891,Z2893,Z2893⟩⟩,⟨⟨Z465,Z4155,(R (R Z7753 u108 108) u128 128),Z465⟩,⟨Z1410,Z5426,Z1410,Z1410⟩,⟨Z2209,Z6444,Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7120,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4466,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5633,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2381,(R Z6604 u108 108),Z2381,Z2381⟩,⟨Z3456,(R Z7352 u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R Z7572 u88 88),(R u65 Z118 65)⟩,⟨Z1107,Z4761,Z1107,Z1107⟩,⟨Z1837,(R Z6004 u108 108),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R Z6825 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3883,(R (R Z7666 u88 88) u128 128),(R Z347 u79 79)⟩,⟨Z1307,Z4893,Z1307,Z1307⟩,⟨(R u120 Z2072 120),Z6218,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R Z2970 u60 60),(R Z6958 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4327,Z7785,(R u76 Z499 76)⟩,⟨(R u124 (R u76 Z1455 76) 124),(R Z5468 u100 100),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨Z2243,(R Z6482 u88 88),Z2243,Z2243⟩,⟨(R Z3232 u47 47),(R Z7155 u108 108),(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1623 16),Z5688,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6658,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3528,(R Z7489 u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R (R Z7511 u88 88) u128 128),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),(R Z4555 u100 100),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6736 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3739,Z7599,(R u65 Z232 65)⟩,⟨(R Z1147 u88 88),Z4821,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,(R Z6076 u108 108),Z1947,Z1947⟩,⟨Z2777,(R Z6849 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u16 Z367 16),Z4008,(R Z7696 u128 128),(R u16 Z367 16)⟩,⟨Z1355,Z5131,Z1355,Z1355⟩,⟨Z2151,Z6366,Z2151,Z2151⟩,⟨(R u124 Z3029 124),(R Z7008 u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4370,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),Z5527,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6535,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3323,Z7249,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7532 u108 108),(R u1 Z41 1)⟩,⟨(R u20 Z1002 20),Z4652,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1763,Z5809,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3814,(R Z7633 u88 88),Z276⟩,⟨(R Z1196 u88 88),Z4843,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1974,Z6126,Z1974,Z1974⟩,⟨Z2831,(R (R Z6868 u108 108) u128 128),Z2831,Z2831⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4047,(R Z7731 u128 128),(R (R Z404 u80 80) u88 88)⟩,⟨Z1385,Z5163,Z1385,Z1385⟩,⟨(R Z2184 u108 108),Z6414,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3093 124),Z7096,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4426,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1529 93),Z5587,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z6570,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3378,(R Z7319 u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z7552,Z88⟩,⟨Z1065,Z4707,Z1065,Z1065⟩,⟨Z1825,Z5974,Z1825,Z1825⟩,⟨(R u113 Z2615 113),(R Z6811 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z297,Z3866,(R (R Z7651 u88 88) u128 128),Z297⟩,⟨Z1254,(R Z4867 u100 100),Z1254,Z1254⟩,⟨(R u39 Z2031 39),Z6178,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2921 113),Z6895,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z479,Z4166,Z7761,Z479⟩,⟨Z1414,Z5441,Z1414,Z1414⟩,⟨(R Z2214 u47 47),(R Z6454 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3179,Z7129,Z3179,Z3179⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4487,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u29 Z1566 29),Z5646,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6614,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3463,Z7360,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R Z7576 u88 88),(R u65 Z128 65)⟩,⟨Z1116,Z4767,Z1116,Z1116⟩,⟨Z1871,Z6012,Z1871,Z1871⟩,⟨Z2742,Z6829,Z2742,Z2742⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3887,(R (R Z7670 u88 88) u108 108),(R (R Z351 u79 79) u103 103)⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z6250,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,Z6965,Z2982,Z2982⟩⟩,⟨⟨Z503,Z4334,(R Z7793 u128 128),Z503⟩,⟨(R u29 Z1474 29),Z5480,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6494,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3258 u128 128),Z7178,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z926,Z4528,Z926,Z926⟩,⟨Z1628,Z5701,Z1628,Z1628⟩,⟨(R u49 Z2495 49),Z6682,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3534,(R Z7494 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3579,Z7516,(R u65 Z28 65)⟩,⟨(R u20 Z990 20),(R Z4570 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1730,Z5746,Z1730,Z1730⟩,⟨(R u49 Z2529 49),(R Z6741 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z255,Z3759,(R Z7611 u128 128),Z255⟩,⟨Z1158,Z4827,Z1158,Z1158⟩,⟨Z1951,Z6086,Z1951,Z1951⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z371 16),Z4015,(R Z7704 u128 128),(R u16 Z371 16)⟩,⟨Z1359,Z5141,Z1359,Z1359⟩,⟨Z2157,Z6378,Z2157,Z2157⟩,⟨(R u124 Z3033 124),Z7024,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4382 u100 100),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1501 29),Z5536,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R Z6542 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7258 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R Z7538 u128 128),(R u1 Z45 1)⟩,⟨(R u20 Z1006 20),Z4671,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1811,Z5846,Z1811,Z1811⟩,⟨(R u49 Z2586 49),Z6797,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z284,Z3830,(R Z7637 u88 88),Z284⟩,⟨Z1200,(R Z4849 u100 100),Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z6134,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2872 120),(R Z6873 u128 128),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4138,Z7736,(R u1 Z415 1)⟩,⟨Z1395,Z5176,Z1395,Z1395⟩,⟨(R Z2188 u108 108),(R Z6424 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7107 u88 88),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4434,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1533 93),Z5601,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z6578,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3420,(R Z7334 u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R Z7560 u128 128),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4731,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,(R Z5984 u88 88),Z1829,Z1829⟩,⟨Z2628,(R Z6817 u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R Z7655 u88 88),(R u15 Z308 15)⟩,⟨Z1278,Z4874,Z1278,Z1278⟩,⟨(R u39 Z2037 39),Z6198,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u113 Z2934 113),Z6948,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4170,Z7770,(R Z485 u12 12)⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨Z2234,(R Z6462 u88 88),Z2234,Z2234⟩,⟨Z3202,(R Z7136 u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z797 16),Z4506,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1580 93),Z5656,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u16 Z2453 16),(R Z6628 u128 128),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3470,Z7368,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3719,Z7580,(R u20 Z160 20)⟩,⟨Z1120,(R Z4803 u100 100),Z1120,Z1120⟩,⟨(R u109 Z1906 109),(R Z6026 u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),Z6833,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u16 Z355 16),Z3980,(R Z7674 u88 88),(R u16 Z355 16)⟩,⟨Z1327,Z5097,Z1327,Z1327⟩,⟨(R u109 Z2115 109),Z6262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2986 124),(R Z6974 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4344,(R (R Z7802 u108 108) u128 128),(R u15 Z524 15)⟩,⟨(R u93 Z1485 93),Z5501,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),Z6500,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3263,(R Z7215 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z932 u84 84),Z4533,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5712 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2507 113),Z6717,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3540,Z7498,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3553,(R Z7504 u88 88),(R u1 Z16 1)⟩,⟨(R u20 Z942 20),Z4546,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6722,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3726,Z7589,Z194⟩,⟨Z1139,Z4812,Z1139,Z1139⟩,⟨Z1934,(R Z6054 u88 88),Z1934,Z1934⟩,⟨Z2770,Z6842,Z2770,Z2770⟩⟩,⟨⟨Z360,Z3995,(R (R Z7684 u88 88) u128 128),Z360⟩,⟨Z1333,Z5110,Z1333,Z1333⟩,⟨Z2133,Z6280,Z2133,Z2133⟩,⟨Z2999,(R Z6991 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z536 u12 12),Z4351,(R (R Z7822 u108 108) u128 128),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z5512,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),Z6514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3285 u56 56) u60 60),(R (R Z7237 u88 88) u128 128),(R (R Z3285 u56 56) u60 60),(R (R Z3285 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7521 u128 128),(R u65 Z34 65)⟩,⟨(R u20 Z995 20),Z4595,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1737,(R Z5774 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6759,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z265,Z3769,Z7618,Z265⟩,⟨Z1170,Z4833,Z1170,Z1170⟩,⟨Z1963,Z6108,Z1963,Z1963⟩,⟨(R u39 Z2807 39),Z6858,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z383,Z4028,(R Z7714 u108 108),Z383⟩,⟨Z1374,(R Z5148 u100 100),Z1374,Z1374⟩,⟨Z2162,(R Z6399 u128 128),Z2162,Z2162⟩,⟨Z3042,Z7059,Z3042,Z3042⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4396,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R u29 Z1506 29),(R Z5550 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6550,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3351,(R Z7308 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7544,(R u65 Z66 65)⟩,⟨(R u20 Z1015 20),Z4688,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R Z1817 u103 103),Z5868,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2602 113),Z6803,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z289,Z3850,(R Z7643 u88 88),Z289⟩,⟨(R u20 Z1207 20),Z4857,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z1996 39),Z6146,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z6880 u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4147,(R Z7748 u108 108),(R u65 Z447 65)⟩,⟨Z1407,Z5192,Z1407,Z1407⟩,⟨Z2199,Z6436,Z2199,Z2199⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7113 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4450,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨Z1553,(R Z5608 u100 100),Z1553,Z1553⟩,⟨(R u109 Z2363 109),Z6594,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3452,(R (R Z7342 u88 88) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R Z7569 u88 88),(R u65 Z115 65)⟩,⟨Z1098,Z4757,Z1098,Z1098⟩,⟨Z1834,Z5996,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R (R Z6822 u88 88) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3880,(R (R Z7660 u88 88) u108 108),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1293 93),Z4888,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u56 56),Z6210,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2964,Z6953,Z2964,Z2964⟩⟩,⟨⟨(R u76 Z496 76),Z4314,(R Z7777 u108 108),(R u76 Z496 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),Z5463,(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R Z2239 u108 108),(R Z6474 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3209,Z7146,Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4515 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5667 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6652 u108 108) u128 128),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3510,Z7386,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7508 u88 88),(R u65 Z21 65)⟩,⟨Z981,Z4551,Z981,Z981⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6726,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R Z7596 u128 128),(R u65 Z221 65)⟩,⟨(R Z1144 u88 88),(R Z4816 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u120 Z2774 120),Z6846,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 Z364 16),Z4005,Z7689,(R u16 Z364 16)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2145,(R Z6356 u88 88),Z2145,Z2145⟩,⟨(R Z3023 u60 60),Z6995,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z547 76),Z4366,Z7844,(R u76 Z547 76)⟩,⟨(R u93 Z1494 93),Z5520,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2318 109),(R Z6530 u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z7242,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,Z7525,(R u1 Z38 1)⟩,⟨(R u20 Z999 20),Z4615,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1760 u100 100),Z5797,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2554 113),(R Z6772 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z3810,Z7625,Z270⟩,⟨Z1192,(R Z4839 u100 100),Z1192,Z1192⟩,⟨Z1971,(R Z6122 u88 88),Z1971,Z1971⟩,⟨(R u120 Z2820 120),(R Z6865 u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4043,Z7725,(R Z401 u80 80)⟩,⟨Z1382,(R Z5156 u100 100),Z1382,Z1382⟩,⟨Z2180,Z6408,Z2180,Z2180⟩,⟨(R u124 Z3080 124),(R Z7088 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z671,Z4414,Z671,Z671⟩,⟨(R u29 Z1510 29),Z5572,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),Z6562,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z7548 u108 108),(R u65 Z70 65)⟩,⟨(R u29 Z1051 29),Z4703,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1822,Z5958,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6808,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z294,Z3856,(R Z7647 u88 88),Z294⟩,⟨Z1215,(R Z4862 u100 100),Z1215,Z1215⟩,⟨(R (R u39 Z2002 39) u47 47),Z6156,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6892,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z466,Z4156,Z7754,Z466⟩,⟨Z1411,Z5432,Z1411,Z1411⟩,⟨(R Z2210 u47 47),(R Z6446 u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7126,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4467,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1557 29),Z5638,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6606,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,Z7353,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R Z7573 u88 88),(R u65 Z125 65)⟩,⟨Z1108,Z4762,Z1108,Z1108⟩,⟨Z1838,Z6006,Z1838,Z1838⟩,⟨(R u113 Z2719 113),(R Z6826 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3884,(R (R Z7667 u88 88) u108 108),(R (R Z348 u79 79) u103 103)⟩,⟨Z1309,Z4896,Z1309,Z1309⟩,⟨(R u120 Z2076 120),Z6238,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z2973 124),(R Z6959 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4331 u100 100),(R Z7786 u128 128),(R u76 Z500 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),Z5474,(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨Z2244,(R Z6486 u88 88),Z2244,Z2244⟩,⟨(R Z3234 u47 47),(R (R Z7157 u108 108) u128 128),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨Z1624,Z5693,Z1624,Z1624⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6662,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3530,Z7490,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7513,(R u65 Z25 65)⟩,⟨(R Z985 u84 84),(R Z4556 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6738,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3741,(R Z7604 u128 128),(R u65 Z233 65)⟩,⟨Z1148,Z4824,Z1148,Z1148⟩,⟨Z1948,Z6078,Z1948,Z1948⟩,⟨Z2778,Z6850,Z2778,Z2778⟩⟩,⟨⟨(R u16 Z368 16),(R Z4010 u100 100),Z7697,(R u16 Z368 16)⟩,⟨Z1356,Z5133,Z1356,Z1356⟩,⟨Z2152,Z6368,Z2152,Z2152⟩,⟨(R u124 Z3030 124),(R Z7016 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u76 Z594 76),Z4378,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1498 93),(R Z5532 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z7250 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7533,(R u1 Z42 1)⟩,⟨(R u20 Z1003 20),Z4655,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1765,Z5810,Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R Z6794 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3816,(R Z7634 u88 88),Z277⟩,⟨(R Z1197 u88 88),Z4844,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z6128,Z1975,Z1975⟩,⟨(R Z2839 u103 103),Z6869,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4130,Z7733,(R (R Z405 u80 80) u88 88)⟩,⟨Z1386,Z5164,Z1386,Z1386⟩,⟨(R Z2185 u108 108),Z6416,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z7100 u108 108),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨Z714,Z4427,Z714,Z714⟩,⟨(R u93 Z1530 93),Z5593,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),Z6572,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3395,(R Z7320 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3675,Z7554,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),Z4708,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,Z5978,Z1826,Z1826⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z298,Z3868,(R Z7652 u88 88),Z298⟩,⟨(R u29 Z1255 29),Z4869,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z6182,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),Z6896,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4167,(R Z7762 u128 128),(R Z480 u12 12)⟩,⟨(R u20 Z1415 20),Z5443,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R Z2215 u47 47),(R Z6456 u88 88),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3181,(R Z7130 u108 108),Z3181,Z3181⟩⟩,⟨⟨(R u16 Z791 16),Z4494,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5652,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2435,Z6618,Z2435,Z2435⟩,⟨Z3464,Z7362,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,(R (R Z7577 u88 88) u128 128),(R u65 Z129 65)⟩,⟨Z1117,Z4799,Z1117,Z1117⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6014,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2751,Z6830,Z2751,Z2751⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3888,(R (R Z7671 u88 88) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨Z1317,(R Z5092 u100 100),Z1317,Z1317⟩,⟨(R u45 Z2089 45),Z6255,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u124 Z2983 124),Z6966,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z504,Z4336,(R Z7795 u128 128),Z504⟩,⟨(R u29 Z1477 29),Z5488,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6495,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3259 u128 128),(R Z7203 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z927,Z4530,Z927,Z927⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5708 u100 100),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2499 49),Z6684,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3536,Z7495,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7517,(R u65 Z29 65)⟩,⟨(R u20 Z991 20),(R Z4571 u100 100),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1733,Z5752,Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z6743,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z257,Z3762,(R Z7612 u108 108),Z257⟩,⟨Z1161,(R Z4828 u100 100),Z1161,Z1161⟩,⟨Z1956,Z6090,Z1956,Z1956⟩,⟨(R u39 Z2801 39),Z6854,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z372,Z4016,(R Z7705 u108 108),Z372⟩,⟨Z1360,Z5142,Z1360,Z1360⟩,⟨Z2158,Z6382,Z2158,Z2158⟩,⟨(R u124 Z3034 124),(R Z7026 u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4387,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R u29 Z1502 29),Z5537,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R Z6543 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,Z7259,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R Z7539 u108 108),(R u65 Z62 65)⟩,⟨(R u20 Z1007 20),Z4674,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5852,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2587 49),Z6798,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z285,Z3842,(R Z7638 u88 88),Z285⟩,⟨(R u20 Z1202 20),Z4850,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u39 Z1984 39),Z6136,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2878 120),Z6874,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4142,(R Z7740 u128 128),(R u1 Z421 1)⟩,⟨Z1401,Z5177,Z1401,Z1401⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R Z7108 u88 88),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4435,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1534 93),Z5602,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z6580,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3422,(R Z7335 u88 88),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3682,(R Z7565 u128 128),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4732,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z5986,Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6818 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3876,(R Z7656 u88 88),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u93 Z1281 93),Z4875,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2039 39),Z6200,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2939 113),Z6949,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4171,Z7771,(R u76 Z486 76)⟩,⟨(R u76 Z1442 76),Z5457,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2235,(R (R Z6466 u88 88) u108 108),Z2235,Z2235⟩,⟨(R Z3205 u128 128),Z7137,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u16 (R Z803 u12 12) 16),Z4507,(R u16 (R Z803 u12 12) 16),(R u16 (R Z803 u12 12) 16)⟩,⟨(R u93 Z1581 93),Z5657,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2454 16),(R Z6630 u108 108),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3491,(R Z7370 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3721,(R Z7581 u108 108),(R Z163 u12 12)⟩,⟨Z1121,Z4804,Z1121,Z1121⟩,⟨(R Z1920 u103 103),Z6030,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2762 120),(R Z6838 u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z356,Z3990,(R Z7675 u88 88),Z356⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R u109 Z2116 109),Z6270,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2987 124),(R (R Z6975 u88 88) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u15 Z525 15),Z4347,Z7810,(R u15 Z525 15)⟩,⟨(R u93 Z1486 93),Z5502,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6502,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3267,(R Z7227 u88 88),Z3267,Z3267⟩⟩,⟨⟨(R Z933 u84 84),Z4534,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5715 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2508 113),Z6718,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3542,(R Z7500 u128 128),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R (R Z7505 u88 88) u108 108),(R u1 Z18 1)⟩,⟨Z962,Z4547,Z962,Z962⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6723,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3727,(R Z7590 u108 108),(R u1 Z195 1)⟩,⟨Z1140,Z4813,Z1140,Z1140⟩,⟨Z1936,Z6058,Z1936,Z1936⟩,⟨(R u120 Z2771 120),Z6843,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u16 Z361 16),Z3998,(R (R Z7686 u88 88) u128 128),(R u16 Z361 16)⟩,⟨Z1343,Z5114,Z1343,Z1343⟩,⟨Z2136,Z6350,Z2136,Z2136⟩,⟨Z3017,Z6992,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z541 76),Z4352,(R Z7825 u108 108),(R u76 Z541 76)⟩,⟨(R u93 Z1491 93),Z5514,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3286 u56 56) u60 60),Z7238,(R (R Z3286 u56 56) u60 60),(R (R Z3286 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z7522,Z35⟩,⟨(R u20 Z996 20),Z4599,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1755,(R Z5781 u100 100),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6767 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z267,Z3773,Z7619,Z267⟩,⟨Z1172,Z4836,Z1172,Z1172⟩,⟨Z1966,Z6114,Z1966,Z1966⟩,⟨(R u120 Z2815 120),(R Z6862 u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z386,Z4030,(R (R Z7717 u108 108) u128 128),Z386⟩,⟨Z1376,(R Z5150 u100 100),Z1376,Z1376⟩,⟨Z2170,(R Z6402 u88 88),Z2170,Z2170⟩,⟨Z3043,(R Z7083 u88 88),Z3043,Z3043⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4399,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5552,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6552,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3352,Z7311,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3647,(R Z7545 u128 128),(R u65 Z67 65)⟩,⟨Z1042,Z4691,Z1042,Z1042⟩,⟨Z1819,Z5919,Z1819,Z1819⟩,⟨(R u113 Z2603 113),(R Z6805 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3852,(R Z7644 u88 88),Z290⟩,⟨Z1209,Z4858,Z1209,Z1209⟩,⟨(R (R u39 Z1998 39) u47 47),Z6148,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z6882 u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z455,Z4148,(R Z7749 u108 108),Z455⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨Z2204,Z6438,Z2204,Z2204⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7115 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4451,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1554 29),(R Z5612 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2364 109),Z6596,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3454,Z7345,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3691,(R Z7570 u88 88),(R u65 Z116 65)⟩,⟨Z1099,(R Z4758 u100 100),Z1099,Z1099⟩,⟨Z1835,Z5998,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R Z6823 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,Z3881,(R Z7661 u88 88),Z329⟩,⟨(R u93 Z1299 93),Z4889,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u120 Z2070 120),Z6212,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2965,Z6954,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z497 76),Z4316,(R (R Z7781 u108 108) u128 128),(R u76 Z497 76)⟩,⟨(R u76 Z1451 76),(R Z5464 u100 100),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R Z2240 u108 108),(R Z6478 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3211,(R Z7152 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4516 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1604 u79 79),(R Z5671 u100 100),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6654,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3521,Z7390,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R Z7509 u88 88),(R u65 Z22 65)⟩,⟨Z982,Z4552,Z982,Z982⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5736,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6730 u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,Z7597,(R u65 Z226 65)⟩,⟨(R Z1145 u88 88),Z4817,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨(R u120 Z2775 120),(R Z6847 u128 128),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z365,Z4006,(R Z7690 u108 108),Z365⟩,⟨Z1353,Z5127,Z1353,Z1353⟩,⟨Z2146,Z6358,Z2146,Z2146⟩,⟨(R u124 Z3026 124),(R Z7002 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4367,Z7846,(R u76 Z548 76)⟩,⟨(R u93 Z1495 93),Z5521,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z6532 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,(R Z7247 u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7530 u128 128),(R u1 Z39 1)⟩,⟨(R u20 Z1000 20),Z4619,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1761 u100 100),Z5802,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z273,Z3811,(R Z7629 u128 128),Z273⟩,⟨Z1193,Z4840,Z1193,Z1193⟩,⟨Z1972,(R Z6123 u88 88),Z1972,Z1972⟩,⟨(R u120 Z2822 120),(R Z6866 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4044,(R Z7726 u128 128),(R Z402 u88 88)⟩,⟨Z1383,Z5158,Z1383,Z1383⟩,⟨Z2182,Z6410,Z2182,Z2182⟩,⟨(R u124 Z3082 124),Z7091,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4415,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1527 93),Z5579,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),(R Z6566 u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,Z7317,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7550 u108 108),(R u65 Z71 65)⟩,⟨(R u29 Z1056 29),Z4704,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1823,Z5962,Z1823,Z1823⟩,⟨(R u113 Z2613 113),Z6809,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z295,Z3857,(R Z7648 u88 88),Z295⟩,⟨(R u20 Z1218 20),(R Z4863 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6162,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u49 Z2901 49),Z6893,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z476,Z4163,(R Z7758 u128 128),Z476⟩,⟨Z1412,Z5437,Z1412,Z1412⟩,⟨(R Z2211 u47 47),(R Z6447 u128 128),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3158,(R Z7127 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z4470,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u29 Z1564 29),Z5641,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6608,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R Z7355 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R Z7574 u88 88),(R u65 Z126 65)⟩,⟨Z1111,Z4763,Z1111,Z1111⟩,⟨Z1839,Z6008,Z1839,Z1839⟩,⟨Z2731,(R Z6827 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z3885,(R (R Z7668 u88 88) u108 108),(R Z349 u103 103)⟩,⟨Z1310,Z4897,Z1310,Z1310⟩,⟨(R (R Z2078 u100 100) u103 103),Z6242,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 Z2975 124),Z6961,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4332 u100 100),Z7789,(R u76 Z501 76)⟩,⟨(R u29 Z1470 29),Z5475,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2247,(R (R Z6490 u88 88) u128 128),Z2247,Z2247⟩,⟨(R Z3235 u47 47),Z7165,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨(R u20 Z894 20),Z4526,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u16 Z1625 16),Z5697,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3531,Z7492,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,Z7514,(R u65 Z26 65)⟩,⟨(R Z986 u84 84),(R Z4563 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1724,Z5742,Z1724,Z1724⟩,⟨(R u49 Z2527 49),Z6739,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z244,Z3756,(R Z7605 u108 108),Z244⟩,⟨Z1154,Z4825,Z1154,Z1154⟩,⟨Z1949,Z6080,Z1949,Z1949⟩,⟨Z2780,Z6851,Z2780,Z2780⟩⟩,⟨⟨Z369,(R Z4011 u100 100),(R Z7698 u108 108),Z369⟩,⟨Z1357,(R Z5138 u100 100),Z1357,Z1357⟩,⟨Z2154,Z6370,Z2154,Z2154⟩,⟨(R u124 Z3031 124),(R Z7017 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u76 Z599 76),Z4379,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1499 93),Z5533,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6538,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,Z7251,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,Z7534,(R u1 Z43 1)⟩,⟨(R u20 Z1004 20),Z4656,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u39 Z1770 39),Z5838,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2577 49),Z6795,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z281,Z3817,(R Z7635 u88 88),Z281⟩,⟨(R Z1198 u88 88),Z4847,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨(R u120 Z2867 120),Z6871,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z406,Z4131,(R Z7734 u108 108),Z406⟩,⟨Z1388,Z5172,Z1388,Z1388⟩,⟨(R Z2186 u108 108),Z6418,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7104,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z715,(R Z4430 u100 100),Z715,Z715⟩,⟨(R u93 Z1531 93),(R Z5598 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R Z6574 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,Z7326,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R Z7556 u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z4729,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,Z5980,Z1827,Z1827⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z299,Z3873,(R (R Z7653 u88 88) u108 108),Z299⟩,⟨(R u29 Z1260 29),Z4870,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u39 Z2034 39),(R Z6186 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u113 Z2928 113),Z6946,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4168,(R Z7765 u128 128),(R Z482 u12 12)⟩,⟨(R u20 Z1418 20),Z5449,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2229,(R Z6458 u88 88),Z2229,Z2229⟩,⟨Z3182,Z7131,Z3182,Z3182⟩⟩,⟨⟨(R u16 Z792 16),Z4495,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1568 29),(R Z5653 u100 100),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2451 16),Z6622,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3465,(R Z7363 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7578,(R u65 Z130 65)⟩,⟨Z1118,Z4800,Z1118,Z1118⟩,⟨(R u45 Z1879 45),Z6018,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6831,Z2754,Z2754⟩⟩,⟨⟨Z353,Z3978,(R (R (R Z7672 u88 88) u108 108) u128 128),Z353⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨Z2107,Z6258,Z2107,Z2107⟩,⟨(R u124 Z2984 124),(R Z6971 u88 88),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z510,Z4342,(R Z7797 u108 108),Z510⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5489,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6496,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3260 u128 128),Z7206,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4531,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5710 u100 100),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),Z6690,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,Z7496,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z7518,(R u65 Z30 65)⟩,⟨(R u20 Z992 20),(R Z4572 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1734,(R Z5754 u100 100),Z1734,Z1734⟩,⟨(R u49 Z2531 49),Z6745,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z3763,(R Z7613 u108 108),Z261⟩,⟨Z1164,Z4829,Z1164,Z1164⟩,⟨Z1957,Z6094,Z1957,Z1957⟩,⟨(R u39 Z2804 39),(R Z6855 u128 128),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u16 Z373 16),Z4023,Z7706,(R u16 Z373 16)⟩,⟨Z1368,Z5143,Z1368,Z1368⟩,⟨Z2159,Z6386,Z2159,Z2159⟩,⟨(R u124 Z3035 124),Z7029,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z4388,(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5540,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z6544 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R Z7272 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7540,(R u65 Z63 65)⟩,⟨(R u20 Z1008 20),Z4675,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5855,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2589 49),(R Z6799 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z286,Z3843,(R Z7640 u88 88),Z286⟩,⟨Z1203,Z4852,Z1203,Z1203⟩,⟨(R u39 Z1987 39),Z6138,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6875,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u1 Z426 1),Z4143,(R Z7741 u108 108),(R u1 Z426 1)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2191,Z6428,Z2191,Z2191⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R Z7109 u88 88),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4442,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1535 93),Z5603,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z6582,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3427,(R (R Z7336 u88 88) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3683,(R Z7566 u128 128),(R u1 Z102 1)⟩,⟨Z1091,Z4753,Z1091,Z1091⟩,⟨Z1831,Z5990,Z1831,Z1831⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6819 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 Z310 39),Z3877,(R Z7657 u88 88),(R u39 Z310 39)⟩,⟨(R u93 Z1286 93),Z4883,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z6202,Z2041,Z2041⟩,⟨Z2942,Z6950,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z488 76),Z4172,Z7774,(R u76 Z488 76)⟩,⟨(R u124 Z1443 124),Z5458,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2236 u108 108),(R (R Z6468 u88 88) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3206 u128 128),(R Z7138 u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4511,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5658,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u16 Z2455 16),(R Z6632 u108 108),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3496,Z7371,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3722,Z7582,(R u76 Z172 76)⟩,⟨Z1127,Z4806,Z1127,Z1127⟩,⟨Z1924,Z6034,Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z6839,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z357,Z3991,(R (R Z7677 u88 88) u128 128),Z357⟩,⟨Z1329,(R Z5105 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2121 109),Z6272,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2988 124),(R Z6976 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u15 Z529 15),Z4348,(R Z7818 u108 108),(R u15 Z529 15)⟩,⟨(R u93 Z1487 93),Z5508,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R Z6506 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3268,(R (R Z7231 u88 88) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z934,Z4535,Z934,Z934⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5716 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6719 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3543,(R Z7501 u88 88),Z3543,Z3543⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36419 ok36419)
