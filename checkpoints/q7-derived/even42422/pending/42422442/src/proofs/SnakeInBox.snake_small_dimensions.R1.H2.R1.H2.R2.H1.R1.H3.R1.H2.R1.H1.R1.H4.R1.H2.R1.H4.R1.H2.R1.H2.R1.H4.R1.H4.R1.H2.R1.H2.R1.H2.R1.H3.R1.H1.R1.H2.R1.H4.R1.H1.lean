import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s40295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577880279) (lf 130852890460196) (lf 57349)) (node (lf 84122774184073) (lf 1008913529518686238) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526425) (lf 774706000950558750) (lf 12953526425) (lf 12953526425)) (node (lf 48934106603545) (lf 14496784472) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1122313) (lf 3514795) (lf 8707610890496253411364) (lf 1122313)) (node (lf 1368103) (lf 14228414548) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 1080958476085542956) (lf 141300197728433) (lf 141300197728433)) (node (lf 12987084341976450695256) (lf 1153040260453302299) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 9731956875) (lf 3424567) (lf 8781623053369664536624) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 98965710602256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 972891882010476680) (lf 8855392017465150701620) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577847527) (lf 6493893502061884063756) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190509573) (lf 3228009) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030833297) (lf 8265096191712208519192) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101206673) (lf 972862740790706184) (lf 15101206673) (lf 15101206673)) (node (lf 62129856913489) (lf 101165002326036) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597579) (lf 17248985273) (lf 108863462883376) (lf 1597579)) (node (lf 1286299) (lf 11544059948) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 7084360459103108497438) (lf 1548459) (lf 1548459)) (node (lf 15101272277) (lf 1044925283906158628) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476770955) (lf 3440913) (lf 8560181053094384680996) (lf 11476770955)) (node (lf 3825524745) (lf 6346364587667236257808) (lf 3825524745) (lf 3825524745)) (node (lf 1613893) (lf 8855401020266358947884) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 6051198663690790535176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9346855575561) (lf 3178821) (lf 8781695128555888640080) (lf 9346855575561)) (node (lf 91277957880799342247591950) (lf 131951059927056) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551661581) (lf 1080980466318344246) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 6493992581253686394892) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235077) (lf 3277173) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 7895918118056491204636) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916691) (lf 882790748511567884) (lf 14295916691) (lf 14295916691)) (node (lf 132507192107241) (lf 7969822183543728963604) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 10000343173) (lf 17249001711) (lf 135252279214136) (lf 10000343173)) (node (lf 10551816850382935736334) (lf 963869282075574307) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559221) (lf 8855301933377975222302) (lf 12953559221) (lf 12953559221)) (node (lf 680011) (lf 1071947981182058534) (lf 680011) (lf 680011))) (node (node (lf 86321394720907) (lf 3440925) (lf 9445525690541763067942) (lf 86321394720907)) (node (lf 1400875) (lf 7822122127965194256400) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 140746616209416) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 3178833) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651726) (lf 7822194189957278826520) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 8265105220901695832128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057823917) (lf 91268994875406) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 107212047826960) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 8855220867485170778140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510599237781) (lf 738675560972320788) (lf 121510599237781) (lf 121510599237781)) (node (lf 9445818464107210014928) (lf 8707601875600417259542) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 2617368583) (lf 17248821441) (lf 129757942218856) (lf 2617368583)) (node (lf 1400995) (lf 548918) (lf 1400995) (lf 1400995)) (node (lf 1581247) (lf 7822203208151649861676) (lf 1581247) (lf 1581247)) (node (lf 6241755165) (lf 1044936279022436408) (lf 6241755165) (lf 6241755165))) (node (node (lf 6346382602072256233604) (lf 3457321) (lf 8560118009296671146032) (lf 6346382602072256233604)) (node (lf 90673421238059478307651620) (lf 7822194185559232315408) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077639) (lf 918833285130797108) (lf 15638077639) (lf 15638077639)) (node (lf 16443547845) (lf 7674638242969750470664) (lf 16443547845) (lf 16443547845))) (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (node (lf 7583703085) (lf 864774695634255896) (lf 7583703085) (lf 7583703085)) (node (lf 53331750395921) (lf 8855446079352376918102) (lf 53331750395921) (lf 53331750395921)) (node (lf 1974511) (lf 7969732108252646506510) (lf 1974511) (lf 1974511))) (node (node (lf 1253401) (lf 10201096216) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 8855301932278463594524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 1153003976569872406) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1675403390463148084) (lf 7969822184643240591382) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249001717) (lf 96768163708966) (lf 77978150488493595035746308)) (node (lf 101715094446217) (lf 783720904101576748) (lf 101715094446217) (lf 101715094446217)) (node (lf 499755) (lf 7895981169550786134046) (lf 499755) (lf 499755)) (node (lf 1549287205854937112) (lf 15973179502) (lf 1549287205854937112) (lf 1549287205854937112))) (node (node (lf 84122371432583) (lf 3211529) (lf 7305703376888051138596) (lf 84122371432583)) (node (lf 95668720124038) (lf 14362001443) (lf 95668720124038) (lf 95668720124038)) (node (lf 1153027620231151800) (lf 7896071249239915102252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345441489) (lf 1108013062084804712) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 96217938927759) (lf 3359035) (lf 8707908134668730171440) (lf 96217938927759)) (node (lf 8707709974640019669132) (lf 9664118800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766004360) (lf 8855446060660679245876) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16577781927) (lf 6789077436038792790028) (lf 16577781927) (lf 16577781927))) (node (node (lf 83418980840614172431630340) (lf 3244397) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1080961229026328720) (lf 8855401009271242670104) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 1071931486360158216) (lf 14027432081) (lf 14027432081)) (node (lf 62129856716849) (lf 135249863294996) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1089541) (lf 17248887001) (lf 129754184122416) (lf 1089541)) (node (lf 1286173) (lf 918829992434565166) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 8264952079822667284510) (lf 1564827) (lf 1564827)) (node (lf 14564368537) (lf 1107975678689460260) (lf 14564368537) (lf 14564368537))) (node (node (lf 7453250302387237781643) (lf 3178773) (lf 9445777891021384646692) (lf 7453250302387237781643)) (node (lf 3288637449) (lf 7084234350616960499728) (lf 3288637449) (lf 3288637449)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1876163) (lf 6493929528659879837704) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3293509) (lf 9445795934007196483672) (lf 44531361898505)) (node (lf 97318524510351) (lf 8264843990133075312664) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 1080987063388209206) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 6494001588452941152268) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136348821) (lf 3277175) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 6641602571436743295004) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1044920335097200652) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363561) (lf 101165136543766) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074117765) (lf 17181884606) (lf 134153572876356) (lf 11074117765)) (node (lf 86441664369572064459407374) (lf 12080930868) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 8855355976573503766558) (lf 12685058205) (lf 12685058205)) (node (lf 1810635) (lf 882802294390292528) (lf 1810635) (lf 1810635))) (node (node (lf 112710479093899) (lf 3359007) (lf 8707691956389057855526) (lf 112710479093899)) (node (lf 11611234443) (lf 6420178585559972954128) (lf 11611234443) (lf 11611234443)) (node (lf 12027736550504384708614) (lf 112161863598126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 7969732104954111623176) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697043081) (lf 3391829) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288719405) (lf 7084333434206809341976) (lf 3288719405) (lf 3288719405)) (node (lf 14027382927) (lf 123158187999296) (lf 14027382927) (lf 14027382927)) (node (lf 1080994218402152620) (lf 114358739402766) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118207768879251) (lf 10939924496) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8117540287063797563540) (lf 891797948303196180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818464106941382832) (lf 7674593214670058078230) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 4765048839) (lf 3162371) (lf 130857722298476) (lf 4765048839)) (node (lf 29140078338053) (lf 1008911880586788928) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 810742494550982700) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 972885282054144068) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046286980775231620) (lf 3457325) (lf 9076626843361478115376) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 94567664025616) (lf 97318390292645) (lf 97318390292645)) (node (lf 15637995657) (lf 7527136372163099492404) (lf 15637995657) (lf 15637995657)) (node (lf 1892455) (lf 9002803816279254106120) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 4362477585) (lf 10200989720) (lf 4362477585) (lf 4362477585)) (node (lf 1513262256791060496) (lf 698134917183275016) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16040943791) (lf 9445471634152094990350) (lf 16040943791) (lf 16040943791))) (node (node (lf 31337759301641) (lf 107212853133340) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655861) (lf 8855355975473992138780) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038389123694614) (lf 11141341222) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662549) (lf 9445705825730765193238) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1335429) (lf 17249001705) (lf 127554489745446) (lf 1335429)) (node (lf 972861642219094152) (lf 918828887084204067) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516139) (lf 7084333437505344225310) (lf 516139) (lf 516139)) (node (lf 14564384981) (lf 17181139072) (lf 14564384981) (lf 14564384981))) (node (node (lf 9731907717) (lf 3178765) (lf 9002803831672416895012) (lf 9731907717)) (node (lf 1035923583015338118) (lf 15033172003) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 7822338316140471222316) (lf 565315) (lf 565315)) (node (lf 140752589652176) (lf 76974940848136) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 10671480971) (lf 3350935) (lf 9445795912016963928112) (lf 10671480971)) (node (lf 26941189316623) (lf 8855301925681393827856) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925323) (lf 963875879145439286) (lf 1925323) (lf 1925323)) (node (lf 7584161895) (lf 101164465455116) (lf 7584161895) (lf 7584161895))) (node (node (lf 117108257235091) (lf 3244399) (lf 117108257235091) (lf 117108257235091)) (node (lf 1466419) (lf 131951596797976) (lf 1466419) (lf 1466419)) (node (lf 16175079633) (lf 698136016963354636) (lf 16175079633) (lf 16175079633)) (node (lf 70926084186193) (lf 8560027921910960783380) (lf 70926084186193) (lf 70926084186193)))) (node (node (node (lf 4630585349) (lf 1153056760913527000) (lf 140749300564016) (lf 4630585349)) (node (lf 10478164998020038606860) (lf 1080959579020197934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 855787295240175770) (lf 918821190502891550) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1777817) (lf 828753601303609382) (lf 1777817) (lf 1777817))) (node (node (lf 24740957921293) (lf 3277079) (lf 6789194543922755797030) (lf 24740957921293)) (node (lf 7046733833) (lf 8855121781696298680336) (lf 7046733833) (lf 7046733833)) (node (lf 13758931077) (lf 864786790262161454) (lf 13758931077) (lf 13758931077)) (node (lf 1892515) (lf 91268592222216) (lf 1892515) (lf 1892515))) (node (node (lf 44533509398541) (lf 3227975) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015240155279) (lf 8264852997332330070040) (lf 105015240155279) (lf 105015240155279)) (node (lf 121509793800333) (lf 7896125303430559924288) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 8707691942095406694412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7822230220957885309074) (lf 3187075) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973740181) (lf 7895981168451274506268) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972254741) (lf 10403037198) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 127553416003606) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221798021) (lf 70926084087873) (lf 140750776959046) (lf 13221798021)) (node (lf 104464276209814) (lf 105557613084726) (lf 104464276209814) (lf 104464276209814)) (node (lf 4362592311) (lf 116558836432926) (lf 4362592311) (lf 4362592311)) (node (lf 1663131) (lf 972874286937866288) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3490079) (lf 8560262118987189125158) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 7822131135164449013776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15503909063) (lf 116559910174766) (lf 15503909063) (lf 15503909063)) (node (lf 6778560549) (lf 9445471630853560107016) (lf 6778560549) (lf 6778560549))) (node (node (lf 936828446616682632) (lf 3424599) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362477615) (lf 8855220865286147522584) (lf 4362477615) (lf 4362477615)) (node (lf 16040648847) (lf 8855401037858544992332) (lf 16040648847) (lf 16040648847)) (node (lf 1080994217999302828) (lf 130851414065166) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 118208171532435) (lf 878297595049787416) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508519) (lf 98966515908636) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834291348) (lf 10403102742) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 111830139851395719213236274) (lf 7969786155846221561878) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 13355786375) (lf 3227907) (lf 140753461313646) (lf 13355786375)) (node (lf 125906229502117) (lf 13087801408) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601592) (lf 7896017206044386557996) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510338079) (lf 1107993270875504708) (lf 6510338079) (lf 6510338079))) (node (node (lf 25839664226311) (lf 3408175) (lf 9445615768031868780592) (lf 25839664226311)) (node (lf 130303739125925) (lf 7895990169053459496976) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143173) (lf 105565196386356) (lf 15638143173) (lf 15638143173)) (node (lf 7449927751) (lf 8707691939896383438856) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944596496403) (lf 3490145) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783085) (lf 8265006119719660945432) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712333) (lf 10402988040) (lf 1712333) (lf 1712333)) (node (lf 16040911023) (lf 9445525677347623534606) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945329673) (lf 10940022812) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655833) (lf 116558702215196) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 12348489755) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 96768029491236) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1335431) (lf 16577798329) (lf 135251071254566) (lf 1335431)) (node (lf 972878684850651272) (lf 963877534184423468) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1007667) (lf 8264925058224903012382) (lf 1007667) (lf 1007667)) (node (lf 123709622509721) (lf 828752501791981604) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 1138699) (lf 3211535) (lf 8707691955289546227748) (lf 1138699)) (node (lf 7046750245) (lf 16107462768) (lf 7046750245) (lf 7046750245)) (node (lf 1614019) (lf 7896161321232462676012) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 6493893499862860808200) (lf 942181) (lf 942181))) (node (node (lf 11745222791) (lf 3473729) (lf 9445705851019532632132) (lf 11745222791)) (node (lf 61026049810471) (lf 8855391997673941401616) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 963882476215304246) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908967) (lf 129751768203276) (lf 1908967) (lf 1908967))) (node (node (lf 86321931657349) (lf 3539315) (lf 86321931657349) (lf 86321931657349)) (node (lf 16308936883) (lf 711654506655629340) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 738675560435449868) (lf 1728595) (lf 1728595)) (node (lf 62129454063665) (lf 9445480644649884631060) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483200005) (lf 1153056760108089528) (lf 118759604551736) (lf 2483200005)) (node (lf 990895282651873428) (lf 13087653934) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575901) (lf 7527136360068471586846) (lf 4362575901) (lf 4362575901)) (node (lf 761883) (lf 936839992360697894) (lf 761883) (lf 761883))) (node (node (lf 42333143932933) (lf 3490073) (lf 8560081975002093977638) (lf 42333143932933)) (node (lf 7046897673) (lf 6420169578360718196752) (lf 7046897673) (lf 7046897673)) (node (lf 125908377247941) (lf 7527136368864564609070) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 118756383326216) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750796) (lf 3391821) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403384938639) (lf 6641602569237720039448) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 7896161332227578953792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 82472901722126) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 3211649) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7084333436405832597532) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 828747553117241358) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 135249997512726) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1543577607) (lf 2105569) (lf 140751448047696) (lf 1543577607)) (node (lf 352291) (lf 123158389325878) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 123155906297886) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 1098975076504469552) (lf 6510321741) (lf 6510321741))) (node (node (lf 95118293049477) (lf 3309861) (lf 9445831935316424818726) (lf 95118293049477)) (node (lf 59926672416805) (lf 6641602564839673528336) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027382981) (lf 8855446057362144362542) (lf 14027382981) (lf 14027382981)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445))) (node (node (lf 936845489248239752) (lf 3277145) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62126769446959) (lf 7527082313574408159256) (lf 62126769446959) (lf 62126769446959)) (node (lf 130855843971214) (lf 131955086458956) (lf 130855843971214) (lf 130855843971214)) (node (lf 16175194347) (lf 6493992582353198022670) (lf 16175194347) (lf 16175194347))) (node (node (lf 963857191877664914) (lf 954852741401444376) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 93694038668630720082395158) (lf 10469425180) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 882790749182656534) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 9002803823975835500566) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 6494001601647080685604) (lf 11208417415)) (node (lf 1026919682631049378) (lf 13691543628) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115691389105) (lf 864785690750533676) (lf 106115691389105) (lf 106115691389105)) (node (lf 70925010329681) (lf 1062963871671484496) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 9961448974183116652550) (lf 3391797) (lf 8707800048277673082928) (lf 9961448974183116652550)) (node (lf 103915728511117) (lf 810727101388193808) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564335753) (lf 8855355988668131672116) (lf 14564335753) (lf 14564335753)) (node (lf 16040927463) (lf 9445777875628221857800) (lf 16040927463) (lf 16040927463))) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 7896125281440327368728) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843409) (lf 828747552714588168) (lf 1843409) (lf 1843409)) (node (lf 70926084202605) (lf 7969669061156398088212) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10330573011789929414664) (lf 878297595452440606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543129) (lf 123155772080156) (lf 4362543129) (lf 4362543129)) (node (lf 1108004270018969750) (lf 13154345028) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1684411689229664342) (lf 114360215797796) (lf 1684411689229664342) (lf 1684411689229664342)))))) (node (node (node (node (node (lf 90117) (lf 2023655) (lf 134151425392676) (lf 90117)) (node (lf 101715094462613) (lf 10940039198) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532881048) (lf 7084324430306089467934) (lf 105565532881048) (lf 105565532881048)) (node (lf 53332287348761) (lf 14496522328) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 1140924423) (lf 3547567) (lf 9002758795676143108132) (lf 1140924423)) (node (lf 3691372583) (lf 14227767363) (lf 3691372583) (lf 3691372583)) (node (lf 141300197695665) (lf 11543167020) (lf 141300197695665) (lf 141300197695665)) (node (lf 12987084341976450695248) (lf 1153040260453589080) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 87420906365063) (lf 3473719) (lf 9002983982254581809200) (lf 87420906365063)) (node (lf 8707709976289488486564) (lf 864770297587744784) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1044949476048404616) (lf 116560312827956) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16040911047) (lf 7674485122781442850828) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801187861) (lf 3309929) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607889) (lf 8855392002071987912728) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174948497) (lf 1044920334828765192) (lf 16174948497) (lf 16174948497)) (node (lf 62129856913457) (lf 107762072190996) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1335443) (lf 16443580633) (lf 114361021104176) (lf 1335443)) (node (lf 1302683) (lf 11543273516) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 7527082316872943042590) (lf 1548443) (lf 1548443)) (node (lf 15101272277) (lf 1062939682415673380) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624254603) (lf 3457297) (lf 8560262117887677497380) (lf 13624254603)) (node (lf 7046897703) (lf 6420151563962208682000) (lf 7046897703) (lf 7046897703)) (node (lf 11953940565911115702338) (lf 117659287601196) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1892581) (lf 6789068426640514777096) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3195205) (lf 9445777915210640457808) (lf 26939175854093)) (node (lf 91277957943850287122169870) (lf 5829873772398985314328) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 14227767350) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 7231862344203410636812) (lf 7449976939) (lf 7449976939))) (node (node (lf 117110136316053) (lf 3309941) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 8855148809891132719132) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309215443) (lf 891797947766325260) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363565) (lf 90170020102166) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 11074084997) (lf 17248936127) (lf 140749837434936) (lf 11074084997)) (node (lf 10551960965571011592206) (lf 963877534721294388) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559213) (lf 105563719991326) (lf 12953559213) (lf 12953559213)) (node (lf 1007699) (lf 1098969578946330662) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743115) (lf 3473693) (lf 7674674288259443916838) (lf 95117487743115)) (node (lf 3154485291) (lf 8855139796094808195088) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387742274) (lf 7822338317239982850094) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7047258181) (lf 6125057697579801018376) (lf 7047258181) (lf 7047258181))) (node (node (lf 97316511015049) (lf 3211601) (lf 97316511015049) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 8264916047727113371672) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027415751) (lf 8855401031261475225664) (lf 14027415751) (lf 14027415751)) (node (lf 132507057627309) (lf 96766553096206) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832447049751) (lf 864780748316999696) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759972) (lf 95667980976156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307415701) (lf 747682760227078164) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 6494001593950499291158) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4764852231) (lf 17248952545) (lf 130857453863016) (lf 4764852231)) (node (lf 1466531) (lf 1597494) (lf 1466531) (lf 1466531)) (node (lf 12819226783) (lf 8264925065921484406828) (lf 12819226783) (lf 12819226783)) (node (lf 15101305045) (lf 1071957876786708536) (lf 15101305045) (lf 15101305045))) (node (node (lf 7526974222789667537028) (lf 3375405) (lf 8707691961886615994416) (lf 7526974222789667537028)) (node (lf 90673421184014633310388236) (lf 7895981161854204739600) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027382921) (lf 1008905279020384308) (lf 14027382921) (lf 14027382921)) (node (lf 16443547813) (lf 7969786148149640167432) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3440987) (lf 12013707411) (lf 12013707411)) (node (lf 35737416605713) (lf 954846689523843096) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843418129) (lf 123159664394326) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194287) (lf 8560027918612425900046) (lf 16175194287) (lf 16175194287))) (node (node (lf 13745439023113) (lf 13087473688) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730988573316399126) (lf 105563585773596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 11006148635) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 8781478923887937257494) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1106053) (lf 16577896681) (lf 101166210285606) (lf 1106053)) (node (lf 119307280490633) (lf 878297596391964716) (lf 119307280490633) (lf 119307280490633)) (node (lf 499739) (lf 8855211861385427648542) (lf 499739) (lf 499739)) (node (lf 1549291054346977304) (lf 16375832692) (lf 1549291054346977304) (lf 1549291054346977304))) (node (node (lf 9731907719) (lf 3227913) (lf 7969786163542802956324) (lf 9731907719)) (node (lf 126455515504802) (lf 14362632278) (lf 126455515504802) (lf 126455515504802)) (node (lf 1153027620231151792) (lf 8265006130714777223212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214430691536) (lf 1071986464089030764) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 10671497359) (lf 3391803) (lf 8781695110963702595632) (lf 10671497359)) (node (lf 8707709976289488437388) (lf 7527136352371890192400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 123157382692916) (lf 1679563) (lf 1679563)) (node (lf 15503777959) (lf 90169349013516) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237060) (lf 3309933) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8855301943827497320592) (lf 117657945423896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353741) (lf 1098963530357309448) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186217) (lf 140747421515796) (lf 70926084186217) (lf 70926084186217)))) (node (node (node (lf 872488965) (lf 17248886969) (lf 130853695766576) (lf 872488965)) (node (lf 10478020865789331144716) (lf 963877534318641198) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466539) (lf 8855247890182446678046) (lf 1466539) (lf 1466539)) (node (lf 1843417) (lf 1153011674963247140) (lf 1843417) (lf 1843417))) (node (node (lf 1155085) (lf 3195157) (lf 9003074047650059616292) (lf 1155085)) (node (lf 7046832165) (lf 7526956208386795044880) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943859833552900) (lf 8264952088618760306734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 6789077433839769534472) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398543) (lf 3342661) (lf 8781713156148537688168) (lf 44533509398543)) (node (lf 105015240155303) (lf 85772107743256) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 15033172022) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 9445480640251838119948) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 117110136283269) (lf 3309943) (lf 117110136283269) (lf 117110136283269)) (node (lf 93089501971846011145191444) (lf 774704901438930972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 1062934733606715404) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 108861718052886) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221601413) (lf 17181819070) (lf 135253084520516) (lf 13221601413)) (node (lf 105014031999119) (lf 12080144436) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 112160789856286) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 891809493645049904) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835723) (lf 3408159) (lf 9445561719338782097446) (lf 112711552835723)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 7896161322331974303790) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693605) (lf 8560027915313891016712) (lf 7315693605) (lf 7315693605))) (node (node (lf 114910844559501) (lf 3424597) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622125) (lf 7822203197156533583896) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730767) (lf 131954281152576) (lf 16040730767) (lf 16040730767)) (node (lf 8855504637150434525356) (lf 118756785979406) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 87421443301511) (lf 9664225296) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424645268) (lf 7822230220953321111580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 972862741596012564) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445818463007429755056) (lf 7969741119849947774998) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 135255768875116) (lf 9597689991)) (node (lf 55528894341157) (lf 1080969474624847936) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862534705) (lf 7084360466799689891884) (lf 70922862534705) (lf 70922862534705)) (node (lf 14832803997) (lf 1044942876092203076) (lf 14832803997) (lf 14832803997))) (node (node (lf 7527046286980976582788) (lf 3506477) (lf 9445561724836340236336) (lf 7527046286980976582788)) (node (lf 97318390292621) (lf 783705503623921680) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335813) (lf 7822284277342989189172) (lf 14564335813) (lf 14564335813)) (node (lf 7449944167) (lf 9445525674049088651272) (lf 7449944167) (lf 7449944167))) (node (node (lf 14161436819) (lf 3408225) (lf 14161436819) (lf 14161436819)) (node (lf 7583834161) (lf 7527136356769936703512) (lf 7583834161) (lf 7583834161)) (node (lf 1513271052884082704) (lf 698136016694919176) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16040943791) (lf 6789194530728616263694) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945346057) (lf 864780749122306076) (lf 48929945346057) (lf 48929945346057)) (node (lf 31339772813337) (lf 112160655638556) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415315) (lf 11811553307) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662517) (lf 8781695096670051434518) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1597573) (lf 17249001689) (lf 129753513033766) (lf 1597573)) (node (lf 972878684850667668) (lf 918828892922937388) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516123) (lf 7527055295275178770462) (lf 516123) (lf 516123)) (node (lf 14564384981) (lf 17180917883) (lf 14564384981) (lf 14564384981))) (node (node (lf 10268778629) (lf 3195149) (lf 9076590807967389319204) (lf 10268778629)) (node (lf 3288653861) (lf 15033720928) (lf 3288653861) (lf 3288653861)) (node (lf 581699) (lf 7896125292435443646508) (lf 581699) (lf 581699)) (node (lf 140752589619408) (lf 6493884492663606050824) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 11745222795) (lf 3375425) (lf 9445831940813982957616) (lf 11745222795)) (node (lf 61026184060967) (lf 105562780467216) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663115) (lf 1008911876090232886) (lf 1663115) (lf 1663115)) (node (lf 1621357445551800420) (lf 107761535320076) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 99516339626131) (lf 3285391) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 6346391615862070296604) (lf 3691421747) (lf 3691421747)) (node (lf 15101206673) (lf 698139315498287116) (lf 15101206673) (lf 15101206673)) (node (lf 62129722499121) (lf 8707601874500905631764) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 1409392645) (lf 1153056760913526968) (lf 107764488110136) (lf 1409392645)) (node (lf 85837127663780156267462668) (lf 11677319203) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 1008893184392478750) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 828753599156125734) (lf 778333) (lf 778333))) (node (node (lf 42333143965709) (lf 3326231) (lf 7305703377987562766374) (lf 42333143965709)) (node (lf 3825606665) (lf 83572547584016) (lf 3825606665) (lf 3825606665)) (node (lf 15369674949) (lf 1008901980485500974) (lf 15369674949) (lf 15369674949)) (node (lf 1990891) (lf 96766150443016) (lf 1990891) (lf 1990891))) (node (node (lf 44533509398537) (lf 3260743) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221903) (lf 8855148807692109463576) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 9445705820233207054348) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230218758660702340) (lf 3219847) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 8264916049926136627228) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 738675560569667598) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 129752439291926) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 7231862348606289805445) (lf 211114890494048) (lf 127557308317776) (lf 7231862348606289805445)) (node (lf 104464276209806) (lf 116561319460918) (lf 104464276209806) (lf 104464276209806)) (node (lf 4362592303) (lf 8265105202209998159902) (lf 4362592303) (lf 4362592303)) (node (lf 120960373571738) (lf 1044931880975925296) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 95118293082253) (lf 3522847) (lf 9445705834526858215462) (lf 95118293082253)) (node (lf 1417261) (lf 8855148803294062952464) (lf 1417261) (lf 1417261)) (node (lf 14430036103) (lf 8265105211006091182126) (lf 14430036103) (lf 14430036103)) (node (lf 15906709733) (lf 6494001586253917896712) (lf 15906709733) (lf 15906709733))) (node (node (lf 7674638247921714299016) (lf 3490135) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288719377) (lf 95667712540696) (lf 3288719377) (lf 3288719377)) (node (lf 130855844004038) (lf 117661435084876) (lf 130855844004038) (lf 130855844004038)) (node (lf 1957999) (lf 135249460641806) (lf 1957999) (lf 1957999))) (node (node (lf 118208171532423) (lf 810737553325326360) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508503) (lf 864776894657511452) (lf 65424767508503) (lf 65424767508503)) (node (lf 1761367) (lf 738675561106538518) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 8560081966206000955414) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 135256305746036) (lf 10134610055)) (node (lf 125905692565637) (lf 954875276826345507) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705601584) (lf 8264952087519248678956) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 6376054815) (lf 1044943975603830854) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3440943) (lf 7969885249331675054128) (lf 25840603766799)) (node (lf 103915728511141) (lf 8264925050528321617936) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564237449) (lf 7822338320538517733428) (lf 14564237449) (lf 14564237449)) (node (lf 7986798663) (lf 8560262102494514708488) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318524526737) (lf 8855301930079440338968) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206733) (lf 738675560167014408) (lf 15101206733) (lf 15101206733)) (node (lf 1958063) (lf 9445561706144642564110) (lf 1958063) (lf 1958063))) (node (node (lf 48932092846101) (lf 10469531676) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362543157) (lf 8855401011470265925660) (lf 4362543157) (lf 4362543157)) (node (lf 1108004270019068102) (lf 12349300792) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443416757) (lf 101166076067876) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1597575) (lf 16577667257) (lf 140748629475366) (lf 1597575)) (node (lf 237595) (lf 1080958476085461027) (lf 237595) (lf 237595)) (node (lf 94905178124558540946620442) (lf 8855220868584682405918) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777879) (lf 882795697320525860) (lf 1777879) (lf 1777879))) (node (node (lf 1006739467) (lf 3244303) (lf 9445561718239270469668) (lf 1006739467)) (node (lf 3825606695) (lf 16107044931) (lf 3825606695) (lf 3825606695)) (node (lf 1630403) (lf 8265096202707324796972) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 7674485120582419595272) (lf 827427) (lf 827427))) (node (node (lf 11745353871) (lf 3506497) (lf 9445795923012080205892) (lf 11745353871)) (node (lf 61026049777679) (lf 116557896908816) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1008918473160097846) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175145189) (lf 134149814779916) (lf 16175145189) (lf 16175145189))) (node (node (lf 99516339658901) (lf 3178869) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 7084261378811794538524) (lf 16308920467) (lf 16308920467)) (node (lf 5839167571) (lf 747682759690207244) (lf 5839167571) (lf 5839167571)) (node (lf 70926083956785) (lf 6789194534027151147028) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4630683653) (lf 1153055660596461752) (lf 127555697705016) (lf 4630683653)) (node (lf 990895282651873420) (lf 98966985687092) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 7822284265248361283614) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 972868789379727398) (lf 778315) (lf 778315))) (node (node (lf 42334217805837) (lf 3522841) (lf 8707655927592038826022) (lf 42334217805837)) (node (lf 10920724719606016802824) (lf 702640710331105296) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 117111747289221) (lf 7896071250339426730030) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 127552476479496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605750792) (lf 3457357) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7010555477762724118670) (lf 774702702415675416) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 8265096213702441074752) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873069) (lf 6051207674188580175886) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 30238650343447) (lf 3277185) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702591025301) (lf 7527055294175667142684) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 1044920335231418382) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419314353) (lf 140747555733526) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 2617319431) (lf 2105537) (lf 129756868477016) (lf 2617319431)) (node (lf 417827) (lf 131952334995510) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 131951999451166) (lf 4228243487) (lf 4228243487)) (node (lf 6510321693) (lf 1107982275759226928) (lf 6510321693) (lf 6510321693))) (node (node (lf 112710479093893) (lf 3326245) (lf 7231952435987167510576) (lf 112710479093893)) (node (lf 59926672416781) (lf 774698304369164304) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564253893) (lf 123156980039726) (lf 14564253893) (lf 14564253893)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3293529) (lf 1204243) (lf 1204243)) (node (lf 62125695688721) (lf 7822230218754297856024) (lf 62125695688721) (lf 62125695688721)) (node (lf 130855441318030) (lf 117661971955796) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194347) (lf 6789140487533087719438) (lf 16175194347) (lf 16175194347))) (node (node (lf 963853893275631750) (lf 954870333587488792) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 7822284264148849655836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 891797948437413910) (lf 65426915254295) (lf 65426915254295)) (node (lf 1108019665060905138) (lf 9076590800270807924758) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 6789149506826970382372) (lf 13355901063)) (node (lf 1026915284114751620) (lf 13690830915) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744817) (lf 954857684640120876) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010280529) (lf 1071971070926241872) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 9961448981879765196806) (lf 3424565) (lf 8781587024572645507120) (lf 9961448981879765196806)) (node (lf 130304812916909) (lf 7084360451406527102992) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638077577) (lf 112162266251316) (lf 15638077577) (lf 15638077577)) (node (lf 16577798375) (lf 9445795890026731372552) (lf 16577798375) (lf 16577798375))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030849681) (lf 8855355973274968883224) (lf 132503030849681) (lf 132503030849681)) (node (lf 1974481) (lf 882790748243132424) (lf 1974481) (lf 1974481)) (node (lf 62129856946257) (lf 90169885884436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10330573028832560988180) (lf 864777994370547742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 131951865233436) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108003719927611542) (lf 13288824902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1684411689229664310) (lf 118758262374436) (lf 1684411689229664310) (lf 1684411689229664310)))))) (node (node (node (node (node (lf 155653) (lf 2023639) (lf 135250937036836) (lf 155653)) (node (lf 101715094462601) (lf 10603749406) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 7527046288075924013086) (lf 516157) (lf 516157)) (node (lf 53332287332377) (lf 15570526312) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 1677860873) (lf 3383707) (lf 9445480653445977653284) (lf 1677860873)) (node (lf 56628540203047) (lf 14228676692) (lf 56628540203047) (lf 56628540203047)) (node (lf 869299194305118384) (lf 7527136367765052981292) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12987084341976450662480) (lf 1062977065811017832) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 96216999387271) (lf 3506487) (lf 9076770958549554233392) (lf 96216999387271)) (node (lf 8707655931444491223180) (lf 954842291477331984) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044953874094915720) (lf 8855401024664405458996) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015))) (node (node (lf 83418980732527781374738436) (lf 3178861) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864788446912544912) (lf 116558433779736) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 1062934733338279944) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202577) (lf 118757188632596) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 1597587) (lf 16443580601) (lf 118759067680816) (lf 1597587)) (node (lf 1269907) (lf 13087637548) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 7822230222052832739358) (lf 1564851) (lf 1564851)) (node (lf 1777877) (lf 1071946881670430756) (lf 1777877) (lf 1777877))) (node (node (lf 11476787339) (lf 3490065) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 7046750217) (lf 6641512492847125954576) (lf 7046750217) (lf 7046750217)) (node (lf 11953868503918561476612) (lf 8855446056262632734764) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925349) (lf 7969660047360073564168) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3227973) (lf 8781713142954398154832) (lf 44531361898509)) (node (lf 91277957943850287122137102) (lf 7526974227183351070744) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 1008923970718318646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 8560027917512914272268) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339626117) (lf 3162487) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 86871887822876) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430134419) (lf 936833944040112140) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 91269531746326) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221568645) (lf 17181884654) (lf 114362363281476) (lf 13221568645)) (node (lf 10551960982613777399830) (lf 1008913530995081268) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559197) (lf 7822338308443889827870) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608356753915930) (lf 1153012774474874918) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112709673787531) (lf 3490077) (lf 7969822193439333613606) (lf 112709673787531)) (node (lf 7181033515) (lf 85771570872336) (lf 7181033515) (lf 7181033515)) (node (lf 1468220762288046086) (lf 7896125293534955274286) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7047258149) (lf 6493992579054663139336) (lf 7047258149) (lf 7047258149))) (node (node (lf 114910844559503) (lf 3244369) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959233624260750) (lf 8855211858086892765208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730827) (lf 117660629778496) (lf 16040730827) (lf 16040730827)) (node (lf 130307497500845) (lf 101164599672846) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84023517546404981246148614) (lf 963877532305375248) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 810733698457960476) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206549) (lf 792718756500865044) (lf 134705007206549) (lf 134705007206549)) (node (lf 8892402629997261095088) (lf 6789149499130388987926) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 2617434119) (lf 17248952513) (lf 135255500439656) (lf 2617434119)) (node (lf 1351717) (lf 918839888039215168) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 8855220876281263800364) (lf 1564847) (lf 1564847)) (node (lf 15101305037) (lf 891820488761327684) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046280383705464964) (lf 3391789) (lf 8781478938181588418608) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 8264916043329066860560) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143175) (lf 1080962874132054068) (lf 15638143175) (lf 15638143175)) (node (lf 15369543845) (lf 8560081958509419560968) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161191059) (lf 3539291) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 963853888912801816) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192721) (lf 131955757547606) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 8707601871202370748430) (lf 16175194287) (lf 16175194287))) (node (node (lf 31337759301653) (lf 783715955829489692) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 7822338307344378200092) (lf 1515577) (lf 1515577)) (node (lf 103367511405016791359471638) (lf 11007123492) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13724904574675183108148) (lf 9445561710542689075222) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1138821) (lf 16577896665) (lf 114360350015526) (lf 1138821)) (node (lf 119309428007049) (lf 810742494416699427) (lf 119309428007049) (lf 119309428007049)) (node (lf 1007677) (lf 94568603549726) (lf 1007677) (lf 1007677)) (node (lf 1549291054346960920) (lf 16510050422) (lf 1549291054346960920) (lf 1549291054346960920))) (node (node (lf 10268778631) (lf 3260681) (lf 8560081973902582349860) (lf 10268778631)) (node (lf 1035923583015338118) (lf 14362001475) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1153027620231119024) (lf 8855301941074556616748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123709823844560) (lf 1108016360619688046) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 11745239183) (lf 3473723) (lf 9445777897618454413360) (lf 11745239183)) (node (lf 1433647) (lf 7822284257551779889168) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 131953475846196) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321931657363) (lf 3342701) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880016) (lf 8855446045267516456984) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 123709085556881) (lf 1107970729612066824) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 6125057704176870785044) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 1409359877) (lf 17248755897) (lf 134152230699056) (lf 1409359877)) (node (lf 10478164980977407000588) (lf 1008901984982138926) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466523) (lf 98966650126366) (lf 1466523) (lf 1466523)) (node (lf 15101272217) (lf 792724804284579878) (lf 15101272217) (lf 15101272217))) (node (node (lf 15944059559947) (lf 3277077) (lf 9445795905419894161444) (lf 15944059559947)) (node (lf 3825508361) (lf 7822104113566684741648) (lf 3825508361) (lf 3825508361)) (node (lf 14295867589) (lf 8855247898978539700270) (lf 14295867589) (lf 14295867589)) (node (lf 1925351) (lf 7969669054559328321544) (lf 1925351) (lf 1925351))) (node (node (lf 26939175837705) (lf 3162439) (lf 9445795942803289505896) (lf 26939175837705)) (node (lf 97318524477583) (lf 711652307632373784) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323533) (lf 16107044918) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 6789194529629104635916) (lf 1941613) (lf 1941613))) (node (node (lf 6641530511650192507012) (lf 3342711) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337364) (lf 7527046286976412385308) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369429) (lf 1071941932861472780) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507192074417) (lf 114359276273686) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 11074183301) (lf 16510730430) (lf 140750642741316) (lf 11074183301)) (node (lf 855771350710796430) (lf 13087703092) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 7896161313535881281566) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1728715) (lf 936845489918836784) (lf 1728715) (lf 1728715))) (node (node (lf 86321394720901) (lf 3440927) (lf 9002947947960004640806) (lf 86321394720901)) (node (lf 11745452171) (lf 711647909585862672) (lf 11745452171) (lf 11745452171)) (node (lf 1761479) (lf 8265096203806836424750) (lf 1761479) (lf 1761479)) (node (lf 7852564549) (lf 8707601867903835865096) (lf 7852564549) (lf 7852564549))) (node (node (lf 114910844559497) (lf 3359063) (lf 114910844559497) (lf 114910844559497)) (node (lf 26941189365777) (lf 7895990173451506008088) (lf 26941189365777) (lf 26941189365777)) (node (lf 13624729743) (lf 8855392030659290234956) (lf 13624729743) (lf 13624729743)) (node (lf 1080994218401956012) (lf 127552879132686) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 118208171548823) (lf 13087408144) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772796967) (lf 8264952078723155656732) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1044920335634071572) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1990771) (lf 9445480645749396258838) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 140753327095916) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 12886237248) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 7527082324569524437036) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 1062957274601717828) (lf 14832738461) (lf 14832738461))) (node (node (lf 1171471) (lf 3522861) (lf 7969876242132420296752) (lf 1171471)) (node (lf 130304007577771) (lf 7084333429808762830864) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077637) (lf 8265006135112823734324) (lf 15638077637) (lf 15638077637)) (node (lf 7047274567) (lf 7969822176946659196936) (lf 7047274567) (lf 7047274567))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7583703057) (lf 7822284261949826400280) (lf 7583703057) (lf 7583703057)) (node (lf 12396716473473078755344) (lf 698139315229851656) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1958119) (lf 7674638246268285353998) (lf 1958119) (lf 1958119))) (node (node (lf 48932092846103) (lf 918823944650850332) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362543159) (lf 8265096193911231774748) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748119) (lf 11812429872) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 9445795897723312766998) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 17249001657) (lf 130853024677926) (lf 1138823)) (node (lf 7969822186296669536392) (lf 918841537910636588) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1007679) (lf 7822203200455068467230) (lf 1007679) (lf 1007679)) (node (lf 119311441764505) (lf 747687708499165220) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 10268844169) (lf 3244301) (lf 9445525689442251440164) (lf 10268844169)) (node (lf 3825524773) (lf 15033172035) (lf 3825524773) (lf 3825524773)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 843877) (lf 7674476113383164837896) (lf 843877) (lf 843877))) (node (node (lf 96217938911367) (lf 3408193) (lf 9445840948013237714992) (lf 96217938911367)) (node (lf 61026184060943) (lf 7822338300747308433424) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 12885426230) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 114358605185036) (lf 16175145191) (lf 16175145191))) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (node (lf 7717969971) (lf 6420178592157042720796) (lf 7717969971) (lf 7717969971)) (node (lf 16174948497) (lf 698140415009931276) (lf 16174948497) (lf 16174948497)) (node (lf 70926084153425) (lf 9002749779680795328532) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 2483134469) (lf 1153056760913395896) (lf 108863999754296) (lf 2483134469)) (node (lf 846763051944411276) (lf 11678277678) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575925) (lf 1080950779504148510) (lf 4362575925) (lf 4362575925)) (node (lf 761939) (lf 882796796832153638) (lf 761939) (lf 761939))) (node (node (lf 42334217707533) (lf 3375385) (lf 7674638259462424887334) (lf 42334217707533)) (node (lf 7046897713) (lf 5829873768000938803216) (lf 7046897713) (lf 7046897713)) (node (lf 14295801989) (lf 1080959575597170734) (lf 14295801989) (lf 14295801989)) (node (lf 1925315) (lf 101164197019656) (lf 1925315) (lf 1925315))) (node (node (lf 10035244958226898321416) (lf 3293511) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384971407) (lf 86871619387416) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 8855355995265201438784) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429734148749316948012) (lf 9445777877827245113356) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447589) (lf 8855211860285916020764) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 747682759824424974) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 130851950936086) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1105927) (lf 211114890494016) (lf 129756331606096) (lf 1105927)) (node (lf 303139) (lf 117658683621430) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 117658348077086) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 1062946279485440048) (lf 1810525) (lf 1810525))) (node (node (lf 112710479126669) (lf 3195173) (lf 9445777892120896274470) (lf 112710479126669)) (node (lf 59926403964965) (lf 86871082516496) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503909063) (lf 8855401021365870575662) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 6789149491433807593480) (lf 16443580645) (lf 16443580645))) (node (node (lf 936845489248256140) (lf 3539287) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 7583703087) (lf 810731499434704920) (lf 7583703087) (lf 7583703087)) (node (lf 114362766901390) (lf 8855446073854818779212) (lf 114362766901390) (lf 114362766901390)) (node (lf 1648379043718709350) (lf 140747018862606) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 711652314142883974) (lf 89620398653464) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 30239992635415) (lf 918820090991263772) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587159) (lf 792718756635082774) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880275) (lf 8707655918795945803798) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 140753863966836) (lf 11208351879)) (node (lf 125906229436549) (lf 954875284275494988) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806492703664705568816) (lf 8855247897879028072492) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1843297) (lf 1071965573368102982) (lf 1843297) (lf 1843297))) (node (node (lf 25840603750411) (lf 3457327) (lf 9445624775231123537968) (lf 25840603750411)) (node (lf 97318390243469) (lf 8855220860888101011472) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637979273) (lf 7896125296833490157620) (lf 15637979273) (lf 15637979273)) (node (lf 7986798631) (lf 9445705818034183798792) (lf 7986798631) (lf 7986798631))) (node (node (lf 46731190509587) (lf 3539297) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849709) (lf 105563317338136) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948557) (lf 747682759421771784) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 82473304375316) (lf 1974385) (lf 1974385))) (node (node (lf 48932092846089) (lf 13087506460) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542169) (lf 117658213859356) (lf 35737953542169) (lf 35737953542169)) (node (lf 972895731106496662) (lf 12349038648) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1103514964915290292) (lf 107763145932836) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204363) (lf 17248985321) (lf 101166881374256) (lf 1204363)) (node (lf 253979) (lf 1080958479508570156) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 95668115193886) (lf 1564861) (lf 1564861)) (node (lf 14564384921) (lf 891802896575283236) (lf 14564384921) (lf 14564384921))) (node (node (lf 5033287691) (lf 3375377) (lf 8707745998485074772004) (lf 5033287691)) (node (lf 3288653833) (lf 16107724912) (lf 3288653833) (lf 3288653833)) (node (lf 1663171) (lf 8855392013067104190508) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 5534689829625983565832) (lf 843811) (lf 843811))) (node (node (lf 6420178585566483398790) (lf 3522881) (lf 9445795924111591833670) (lf 6420178585566483398790)) (node (lf 91276186993368266130636814) (lf 117657408552976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1080976068271767606) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908965) (lf 135249326424076) (lf 1908965) (lf 1908965))) (node (node (lf 117108525703317) (lf 3195253) (lf 117108525703317) (lf 117108525703317)) (node (lf 1089970077883973778) (lf 7526983236581629083676) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14430150867) (lf 792718755963994124) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991999184944) (lf 7969786154746709934100) (lf 111225898279995991999184944) (lf 111225898279995991999184944)))) (node (node (node (lf 4630814725) (lf 1007731) (lf 129754720993336) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 864790095440904244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 7896071241543333707806) (lf 4094074909) (lf 4094074909)) (node (lf 1007711) (lf 1044926383417786406) (lf 1007711) (lf 1007711))) (node (node (lf 81000833945388945089052676) (lf 3375389) (lf 9002803832771928522790) (lf 81000833945388945089052676)) (node (lf 10920940896786848202760) (lf 7084252365015470014480) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 125907840311429) (lf 8265006131814288850990) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 134149546344456) (lf 1876069) (lf 1876069))) (node (node (lf 10035389090457605734408) (lf 3490125) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715651750) (lf 7084324427007554584600) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 8855392024062220468288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 6789077437138304417806) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 47830836387863) (lf 3309953) (lf 47830836387863) (lf 47830836387863)) (node (lf 103915996881045) (lf 7822203199355556839452) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 1071941932995690510) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506789224625) (lf 6493992586751244533782) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 4764803079) (lf 17248952545) (lf 135254426697816) (lf 4764803079)) (node (lf 1351843) (lf 131948912074806) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 6241820749) (lf 882806692436803640) (lf 6241820749) (lf 6241820749))) (node (node (lf 112711552835717) (lf 3375401) (lf 7305739412282139934768) (lf 112711552835717)) (node (lf 59926403915789) (lf 7084324422609508073488) (lf 59926403915789) (lf 59926403915789)) (node (lf 15637995717) (lf 131953073193006) (lf 15637995717) (lf 15637995717)) (node (lf 15906676933) (lf 9445480638052814864392) (lf 15906676933) (lf 15906676933))) (node (node (lf 1543675923) (lf 3342681) (lf 1543675923) (lf 1543675923)) (node (lf 4362477613) (lf 8264952076524132401176) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 7231862345302922264590) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191877664902) (lf 963877532842246168) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1044920335768289302) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 9445525681745670045718) (lf 2007157) (lf 2007157)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 7969741127546529169444) (lf 13356032135)) (node (lf 1026919682161262724) (lf 13691805772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 963864884029079596) (lf 106115557171377) (lf 106115557171377)) (node (lf 106390194929471084095537232) (lf 1044953871208480856) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 87420906365067) (lf 3359031) (lf 8560262124484747264048) (lf 87420906365067)) (node (lf 130304007577741) (lf 7527082309176361648144) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143113) (lf 7896161325630509187124) (lf 15638143113) (lf 15638143113)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751766673) (lf 112160387203096) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712273) (lf 891797947497889800) (lf 1712273) (lf 1712273)) (node (lf 62129856946225) (lf 91269397528596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560988168) (lf 963877533244899358) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526453) (lf 6420241643651337650206) (lf 12953526453) (lf 12953526453)) (node (lf 1777753) (lf 13288562758) (lf 1777753) (lf 1777753)) (node (lf 13798700558169410289718) (lf 127554355527716) (lf 13798700558169410289718) (lf 13798700558169410289718)))))) (node (node (node (node (node (lf 155659) (lf 16577781975) (lf 140748495257636) (lf 155659)) (node (lf 119307280507017) (lf 13087522846) (lf 119307280507017) (lf 119307280507017)) (node (lf 499763) (lf 7822194193255813709854) (lf 499763) (lf 499763)) (node (lf 1549291054346977364) (lf 15838961772) (lf 1549291054346977364) (lf 1549291054346977364))) (node (node (lf 9739988966106397196292) (lf 3178761) (lf 6789194542823244169252) (lf 9739988966106397196292)) (node (lf 127005338427527) (lf 1008923977362178134) (lf 127005338427527) (lf 127005338427527)) (node (lf 9445602264933595545776) (lf 7822284272944942678060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12987084341976316444752) (lf 1071984265065775208) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 9731956871) (lf 3522871) (lf 9445705840024416354352) (lf 9731956871)) (node (lf 8707709976289488486540) (lf 963849490866290704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044953874766020744) (lf 117659824472116) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16577781959) (lf 6124994649384040972300) (lf 16577781959) (lf 16577781959))) (node (node (lf 83418980840616371656237074) (lf 3195245) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1080969475564880044) (lf 8265105198911463276568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174948557) (lf 1071941932593037320) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202545) (lf 134150351650836) (lf 70926084202545) (lf 70926084202545)))) (node (node (node (lf 7158066364012550996100) (lf 16443449529) (lf 127555160834096) (lf 7158066364012550996100)) (node (lf 1269899) (lf 107214061092910) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 7896017198347805163550) (lf 1564843) (lf 1564843)) (node (lf 14564368537) (lf 1098968479434702884) (lf 14564368537) (lf 14564368537))) (node (node (lf 13624270987) (lf 3358995) (lf 8781695104366632828964) (lf 13624270987)) (node (lf 3825606693) (lf 684626311821590544) (lf 3825606693) (lf 3825606693)) (node (lf 11953940561512599404548) (lf 123156845821996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990885) (lf 82472499068936) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3260741) (lf 9445795929609149972560) (lf 26939175854089)) (node (lf 97318524510375) (lf 7895909108658213191704) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 14362001462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 9445471633052583362572) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 6420241642551826022428) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309182611) (lf 972862741059141644) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 96767089967126) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 10000375941) (lf 140753999085758) (lf 129755526299716) (lf 10000375941)) (node (lf 10551960982613777399822) (lf 1080962877555081268) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 7896125284738862252062) (lf 12685058221) (lf 12685058221)) (node (lf 1810643) (lf 828759098861748272) (lf 1810643) (lf 1810643))) (node (node (lf 95118293049483) (lf 3522845) (lf 8560118003799113007142) (lf 95118293049483)) (node (lf 11745468587) (lf 6346391609265000529936) (lf 11745468587) (lf 11745468587)) (node (lf 1468229558381068294) (lf 8265060175009817395246) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7852630117) (lf 6789140484234552836104) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316510998665) (lf 3293521) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 94568200896536) (lf 1450033) (lf 1450033)) (node (lf 16040730823) (lf 8855446067257749012544) (lf 16040730823) (lf 16040730823)) (node (lf 1080994218402152652) (lf 108861181181966) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 87421443301523) (lf 9663963152) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406084) (lf 828747553519894548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464107209818288) (lf 7231871356900223533078) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4764917767) (lf 17248821441) (lf 140753058660456) (lf 4764917767)) (node (lf 3557138469) (lf 963875879145463872) (lf 3557138469) (lf 3557138469)) (node (lf 1564831) (lf 95669054717996) (lf 1564831) (lf 1564831)) (node (lf 15101304989) (lf 936856485035114564) (lf 15101304989) (lf 15101304989))) (node (node (lf 7527046286980976582794) (lf 3440941) (lf 9002839867066505691184) (lf 7527046286980976582794)) (node (lf 90673421238059478307602444) (lf 8855211853688846254096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564253833) (lf 12080037940) (lf 14564253833) (lf 14564253833)) (node (lf 9003074085041038983332) (lf 8707655911099364409352) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672337) (lf 1008889885857595416) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513271053890756684) (lf 131956428636256) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1958123) (lf 9076536752677232869390) (lf 1958123) (lf 1958123))) (node (node (lf 48929945346069) (lf 810737553593761820) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215052822) (lf 11006861348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675403389523623988) (lf 8781587010278994346006) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1204357) (lf 16577896633) (lf 118758396592166) (lf 1204357)) (node (lf 828746454143238280) (lf 864785697394393132) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516147) (lf 783713200205316126) (lf 516147) (lf 516147)) (node (lf 123709622509781) (lf 17180917787) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 84122371432581) (lf 3326217) (lf 8707655926492527198244) (lf 84122371432581)) (node (lf 126455045701766) (lf 14362894422) (lf 126455045701766) (lf 126455045701766)) (node (lf 1153027620096901296) (lf 105564659515436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 140752589652184) (lf 5239505895649074839560) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 96217938911371) (lf 3506491) (lf 8781713125362212110384) (lf 96217938911371)) (node (lf 26941189349415) (lf 8265006115321614434320) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 918839882200645686) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 96766418878476) (lf 1908841) (lf 1908841))) (node (node (lf 99516071190675) (lf 3162479) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863632) (lf 123155503644696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579089) (lf 1153006725885853704) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 6493992585651732906004) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 2483101701) (lf 15638143161) (lf 135251742343216) (lf 2483101701)) (node (lf 10478164998020038606868) (lf 1008913530592428078) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 864777994169139230) (lf 1400987) (lf 1400987)) (node (lf 15101272217) (lf 792724802137096230) (lf 15101272217) (lf 15101272217))) (node (node (lf 24740957888523) (lf 3162391) (lf 9445831934216913190948) (lf 24740957888523)) (node (lf 7046897701) (lf 7895891089861657165840) (lf 7046897701) (lf 7046897701)) (node (lf 15369609413) (lf 98967723868206) (lf 15369609413) (lf 15369609413)) (node (lf 1892547) (lf 90169080578056) (lf 1892547) (lf 1892547))) (node (node (lf 44531361882121) (lf 3211591) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403519221927) (lf 7084261376612771282968) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 7822338327135587500096) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662957) (lf 7674638245168773726220) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973740197) (lf 7822194192156302082076) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 1098963530625744908) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363505) (lf 118757322850326) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 13221666949) (lf 2105473) (lf 135253218738246) (lf 13221666949)) (node (lf 87421510402190) (lf 105564055535670) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 936845487771353136) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3473695) (lf 9445669805729839185958) (lf 95117487743109)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 1630343) (lf 8855392014166615818286) (lf 1630343) (lf 1630343)) (node (lf 7852564517) (lf 9002749773083725561864) (lf 7852564517) (lf 7852564517))) (node (node (lf 792713258540826760) (lf 3408215) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 62125695688749) (lf 8264925054926368129048) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 116561923440716) (lf 16040681615) (lf 16040681615)) (node (lf 1067481769849749676) (lf 129751902421006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118207768879239) (lf 734172511369134104) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772698647) (lf 8855247889082935050268) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002017000365523092) (lf 1071941933398343700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 6789194535126662774806) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 135255903092846) (lf 11208302727)) (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288241712) (lf 7822230229749414133804) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6510338135) (lf 1071964473856475204) (lf 6510338135) (lf 6510338135))) (node (node (lf 25839664226315) (lf 3359023) (lf 9002893910262034235440) (lf 25839664226315)) (node (lf 95119232770189) (lf 7822203192758487072784) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027366537) (lf 8855301945472603127860) (lf 14027366537) (lf 14027366537)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 7896071238244798824472) (lf 62126769446929) (lf 62126769446929)) (node (lf 1513271053890756624) (lf 698140414741495816) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16040911023) (lf 8560081961807954444302) (lf 16040911023) (lf 16040911023))) (node (node (lf 31337759285257) (lf 954852741669879836) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 8855392004271011168284) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 11812167728) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 91270471270436) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1204359) (lf 16577798361) (lf 134151559610406) (lf 1204359)) (node (lf 972878684850667656) (lf 954857684640038947) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 417835) (lf 7895990176750040891422) (lf 417835) (lf 417835)) (node (lf 15101272279) (lf 792723704772952100) (lf 15101272279) (lf 15101272279))) (node (node (lf 684626317392527492) (lf 3162383) (lf 8560118002699601379364) (lf 684626317392527492)) (node (lf 2617548809) (lf 15033983072) (lf 2617548809) (lf 2617548809)) (node (lf 680003) (lf 112161729380396) (lf 680003) (lf 680003)) (node (lf 876645) (lf 78074452492296) (lf 876645) (lf 876645))) (node (node (lf 10671480967) (lf 3440961) (lf 8707908139066776682552) (lf 10671480967)) (node (lf 25841409253391) (lf 112159850332176) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 954875276826345526) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175145191) (lf 127552744914956) (lf 16175145191) (lf 16175145191))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 6641539521041959993372) (lf 12148170899) (lf 12148170899)) (node (lf 132506252353681) (lf 10403020812) (lf 132506252353681) (lf 132506252353681)) (node (lf 70926084153393) (lf 9076536755975767752724) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 4630618117) (lf 1108019664322756792) (lf 114361557975096) (lf 4630618117)) (node (lf 990878240020267148) (lf 11677491246) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575917) (lf 10603642910) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 891803996086911014) (lf 1007709) (lf 1007709))) (node (node (lf 24740957888517) (lf 3424537) (lf 7969786164642314584102) (lf 24740957888517)) (node (lf 7046832137) (lf 6346382602065745772560) (lf 7046832137) (lf 7046832137)) (node (lf 15369543813) (lf 11677384750) (lf 15369543813) (lf 15369543813)) (node (lf 1925283) (lf 114358336749576) (lf 1925283) (lf 1925283))) (node (node (lf 10035389073414974177288) (lf 3342663) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105872015) (lf 6420241640352802766872) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 112163071557696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429734148748914294828) (lf 9445795892225754628108) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 94568469331996) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 792718756098211854) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 134150485868566) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1006706695) (lf 2105585) (lf 135253889826896) (lf 1006706695)) (node (lf 319523) (lf 117660831105078) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 8855446048566051340318) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 1071953478740197424) (lf 6510321749) (lf 6510321749))) (node (node (lf 112711552868493) (lf 3260709) (lf 9445795906519405789222) (lf 112711552868493)) (node (lf 26941055082509) (lf 6420241635954756255760) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 117659421818926) (lf 14430036103) (lf 14430036103)) (node (lf 15638241477) (lf 7969741112153366380552) (lf 15638241477) (lf 15638241477))) (node (node (lf 936845489248256136) (lf 3211609) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 35737416622097) (lf 7084360455804573614104) (lf 35737416622097) (lf 35737416622097)) (node (lf 130855844003982) (lf 123158993305676) (lf 130855844003982) (lf 130855844003982)) (node (lf 13503521126143666995246) (lf 6125057700878335901710) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7895918115861830975622) (lf 864780748853870616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 1008892084880850972) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 828747553654112278) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 8781442895090918227990) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 140753998184566) (lf 13355835527)) (node (lf 810742502000967812) (lf 1080976068271767587) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11806492703664571351088) (lf 98967589650476) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 53332690018385) (lf 1044949473161969744) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961376916589078724614) (lf 3506479) (lf 8560226095687728234544) (lf 9961376916589078724614)) (node (lf 130304007577765) (lf 95667175669776) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638143185) (lf 8265060178308352278580) (lf 15638143185) (lf 15638143185)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663))) (node (node (lf 15944596496389) (lf 3162467) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751783057) (lf 7822338305145354944536) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027432081) (lf 792718755695558664) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 6789077440436839301140) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330428896601853558792) (lf 783715955963707422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825639449) (lf 8855446047466539712540) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 13154607172) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023543) (lf 108862657576996) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335435) (lf 17248985305) (lf 107763951239216) (lf 1335435)) (node (lf 221203) (lf 1080971124496269356) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 810734797969588254) (lf 1548467) (lf 1548467)) (node (lf 14564384921) (lf 972867689868099620) (lf 14564384921) (lf 14564384921))) (node (node (lf 9597722763) (lf 3408145) (lf 8781532974780047196196) (lf 9597722763)) (node (lf 7046832167) (lf 5829855753602429288464) (lf 7046832167) (lf 7046832167)) (node (lf 1728707) (lf 116559775957036) (lf 1728707) (lf 1728707)) (node (lf 876579) (lf 81372987424776) (lf 876579) (lf 876579))) (node (node (lf 1187857) (lf 3547567) (lf 8707908152260916215888) (lf 1187857)) (node (lf 91277957943850287122169894) (lf 123154966773776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 13690830902) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974505) (lf 140746884644876) (lf 1974505) (lf 1974505))) (node (node (lf 99516071190661) (lf 3228021) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 16309199059) (lf 828747552983023628) (lf 16309199059) (lf 16309199059)) (node (lf 111225898279995991998988336) (lf 9445525680646158417940) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 9463472261) (lf 1007723) (lf 130854232637496) (lf 9463472261)) (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 8265006123018195828766) (lf 4094009373) (lf 4094009373)) (node (lf 778267) (lf 1062940781927301158) (lf 778267) (lf 778267))) (node (node (lf 81000834017446539126980612) (lf 3391773) (lf 9076590809066900946982) (lf 81000834017446539126980612)) (node (lf 10920940896786848186376) (lf 7526974222785304559632) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 8412670172895966150788) (lf 8855301942174068244526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315726437) (lf 135249057988616) (lf 7315726437) (lf 7315726437))) (node (node (lf 79724190736521) (lf 3539277) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781442908838841073806) (lf 7527046284777389129752) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 116561118134336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 90169483231246) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 47832447000599) (lf 878285499884830736) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 8264925057125391384604) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319253) (lf 10403086356) (lf 134704470319253) (lf 134704470319253)) (node (lf 141303419117745) (lf 6789140491931134230550) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 1543626759) (lf 17248952513) (lf 140751984918616) (lf 1543626759)) (node (lf 1368227) (lf 1335350) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 7527055302971760164908) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 891813891691561016) (lf 6241820701) (lf 6241820701))) (node (node (lf 112711552966797) (lf 3424553) (lf 7969822198936891752496) (lf 112711552966797)) (node (lf 90671650296583557193433100) (lf 7527046280379342618640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13356277897) (lf 864790088797044788) (lf 13356277897) (lf 13356277897)) (node (lf 15906676901) (lf 6789194527430081380360) (lf 15906676901) (lf 15906676901))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288702993) (lf 98966247473176) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192781) (lf 131955623329876) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 7305649321597894688782) (lf 16175194343) (lf 16175194343))) (node (node (lf 963857191810515078) (lf 10939990040) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104703966975552176150) (lf 8265006121918684200988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 1071941933532561430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675403390463279156) (lf 7305739397988488773654) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8560036937906308562980) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 963886881576763476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728441) (lf 1008900880973873196) (lf 141300197728441) (lf 141300197728441)) (node (lf 12986944728738600517712) (lf 1071975468972752984) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96216999387275) (lf 3408183) (lf 8707836077074692112432) (lf 96216999387275)) (node (lf 130303739076749) (lf 8855247882485865283600) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766020804) (lf 8265096207105371308084) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 15638257831) (lf 6051171644292049518604) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465157) (lf 3211625) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 7896161310237346398232) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079633) (lf 936833943771676680) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202601) (lf 96766955749396) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10330573028832560971784) (lf 1008895937332641822) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622745) (lf 6641602572536254922782) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348821) (lf 13959913552) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023667) (lf 129753378816036) (lf 2023667) (lf 2023667)))))))
set_option maxRecDepth 524288 in
private def p40295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a1607c889b12614a0e3358236a4db248c4d9806924d922be4d888aea50319342f9527f8a16155a93ec9230b6226cc4ab860ca4f71c8c3995279865a46d2298c6af0d62009a295c5310a56194a2f7c5ef0ca549de3788756a4eb1bc4263527380ba131a938c7ff0d7549be02e9262935b24444d649a5936226928fad1f5010d49b649791fca4cb499404351b1840646c24aec95d0c1149ae45288caa3eb47d4491526980624962933c6ff236d49964478911126e47f2931c4930de6175c2645261865e46d292fc46704a10be63e787fc85d70be41758430a4bb4604497525b85fa14cc07245ed8bda194a92cc4910d9a16bc25452578b3a17da92ac7d30dc21aea929c5b10951494637985dd0991493e01f813f21f1226e4d3889aa49b003c00581d49163264c458524b8b021a321e5c80503b10f1e1e5841f078d492626685f2a48f198c346517f80fa45fa922c1cd0bed490e0ce866b0b9549062bf8690a47f1d84422518d88ca463291eccf1247710d421b8c76a47300fc04b801501c907760ee8f8103e240e20eec1ef03ea3e120ecc1dd002e076291bd23724723ff4156903aa4730ac415c8ff2a46f3aec75a82af1d5d48d612e804904ed48ce22a8671239148c61fb83e907e62d82917c50b0aa948b69168f85207207947d7522da45a3e040f68f74a45b07cc0f38fa8a45705840d6521b8c56486a914c5910c56218c34946218cc618843464751803a03248ab474d8ea21a943a652278d1e13e434848e9932e23a2912c5590aa6029c08e48ed923e23b2911c2c3064509fe372827ea443027c070425388461074129521f8222009a148c463052148760b081d6a437219c34952198dba45ca90bc161036543ee04f811ca1f3027c07250f7a1f243ec3bb90f6a2cb088c8b28652a42b0654905521384be1c2414851c588ba4712908c6490aa5483e24c86630cca12fa906c6670d1924064d78900a41719ac23b518f88c6463a11dc2210475482604f80e2a40f167c3ed499d933a24ba902c97f133b26cc4ce520384c20b24013520188ba12128ffc0190d7547f637b84c78926131a46bc49300d213223f2c6cf04da1f9446b89a1932626828fdc04f035d47e612f87050d7547de382806f051947d64d98888928f259c4a3492d925a26c4443494b935e252a8f9c773023a15528f8c6bb0faa194a8f7c255006a1b1413648d984aa236413651ed88a611ba8f5c43908e1129e24884a68987124c26151e9936224b28f3d1e723d240441498ffca3d30aac14f8feea3cf3fc481382992011479632586510a71478e03591e180e21552553caaf154e070c54f51df80fa15528eec4910d86129a8edc50b0a71476616380a5023903ae233884a81cf039c00680eaa3af158409c51c9a3921a028eac669095a14e28e9c21d08b206ec12251d18e3e161c3e551cf88c21ffc8e6c85b1091472e34191c988e6471e4b88973123509461118250a38b0b1c1b88340a38721848e0c461109546fe2f1886f90fa23320dbc5110ece212c213872a836306c400781b6891f097402186e3077209f2246c48f083a1232436c00910de21b28dec7ff109145be1b8916ea37707fc4b688b7935e22da8dcc465109946de12f828ea36b097c37f828ca36719a429e4959809e06ca43ac87512b218228d8c16103b546be12f8288a35b126412e8051004d46ae2ce8652931f19a432948ab936622aa2f8c9b1131d150e2a185f10ca536f66de86529253259c49447bd8f7a0e3246ac9b311a9236e2e9860890f721ec46d40a9844e02a2193c32b064e10c28d4c99312b1466e2a485470681220e4698683110625d2464d19b1191469e14887050e1221328d2c709051d468e12f8290a34305840ea513f8cce44fa8cfc11b068146762258238a33726dc4b45199834e065401351978322068401342398cd608e28cac6690b91464e4278682a32315c4811518f8446046c1295179844245e28c6c7731095462e12f870b05214626222848aa30f19942c28538a30b216442d8d48a307249444ac9a7112922b64c988ac9313269c4c451819366248a8bfc70b051d45f64b4894d936e25324a9c8a512d523964da88e492a325cc4a9487d90fa25428bdc95312e624128bcc66d088a08ea46cc92912ce23628bbc9231366255a8a0c66d228145d649189b312fd45ce3928748a2e30b1c19e499584ce3fca43fc87f132945be2218484a28b0fec8a2516d880e0f728b5c0db047545a613082630861221644288fd07b9454e2289152a2cf21fc4518138917f2454452c9b5117d220644088a4a2cb05a412848f9936a23e28b1c49d093e194a8b0c59b0bc5457e1638447086145760b781faa2b711240cd8476a2b3111c1c68306a2af08ec11b844903654556191841707b9454e1c983dc92ef068c10c491d91062472435c86b12ee1a8247ac99711e923be4db88eea2a30584013514f8446094a8a6c59d0b95452e10e836f08aa11cc12391499226451e4db88c891a325cc4685145888212128a1c4470605450611080df227f112c11d513d88a610e410d834b08e602c448d8231118b2204462513b843602c41189139827244de45f89b5113d08e6110819d047111de110823888eb11dc2028474a26b086c32d8439045d1a1e10e867108aa0912342c6870c661a12899c3ef08a211d2898c72b085e194a897c5110aa5) (ReplayFast.packedGroup 6 0xc3418d8003213a1b0c8ee87130a2a1dd43ca9239071a0bf424190aca13b427484f8f2785fa1e9c1c44b07828e08347938fa3037a06ec5834f27955e206c7d185dd20093c968fe91e912fa24bc8c090a11fea49547934f23841a018412b806d12f649ec792929901ee026c7918f278d861c4c3ca882d1e4d4a6611f81d8a4b7120c1c750ab89e63fea7c8cf3f1fde02742fe84ff21424bfc8558ffc9e4b01b44bd8f25013603dc11f81d7243a056c7c8803310f142ae94c8ff92156011408f927b012e3fdc00a91fd24b647a47ff897d260142ae7fc9299215601142fe82f91fee47f44988933128a46a42b785690f1a14549708fff260a181a17cc5fd1ff23fdc33d92e11f4647f4803893312c20be28b5c8a522690be640a8821200a0be480150ab80da25ec93d8ff7092647f44978931113645aa7c9c5ab097e1b743708f930b6642aa8b5c06104ae3c2c04d80f7047e075c90e815b22d63dea982c6dd0b5612fa94cc20504124a62981c6c10e254a660f080610bfa3fe47fb8f7b25c23e8c8fe8933116246a494c860b07ae19ec8028815200d4c0635f878d0e25379e36e84be813b3fbc79f84e725fe3fec0388ff9260202744bd927b1ffa0184785809b24aa00dc28e8921124a225c44a894501f202fc2b4856b061a0b4c33d8775070e378e24190068bab0eec2e34185a582025a04ec20504123ff4030825703c212447fc85d501563e8c6f38de31ef600ec92985b102ba24844938869115a46a404e81848bab3fe47d18f0b0baa3dea980c4df1fe94bfe9808ffc8bab00ec04d851d25fd061694781850c1a182421e865b046219dc2ea890d11794c061518ff2a4fb49f492952ff892205742d888691242129297ed26d24a94bee8f491fca4ab00dc92a42f987ae0be297cc6cd09514bde84585db212521c643880f8a5eb04ac7f850a18dde1bdc85052f3888a11da978c45f04994bbe05180e2a5db0e5c0b652eb84be009a4dac9b5212e41ec14f9086a5d319b411b4871913621c2973c5c925cb193429c51f7865e47da971c94512494b867fb8ffb0bb23e8a96fc6dd13594b7628780a8a5b7387432952cb8a3a129a8bfd17f094d4b0600781daa4f73cfc0928f0aa14f1e643c490a6a4ab14748ee525190761f4c41c51a7806616c428e84a4a2d700cc43651578c9a15528a9c0c1004d44ee433848c9377216434949b78cce08da4dac9b5211a0a6c83f49b585460ad483c49b3a5921a324d8c559135f0cbc4d4c7052345269e233914e851301e414447e584aa1f924ccc22122ad265e21f913a9327097c8d3497b807e4b2a4bcc06b258125ce3be927a92e3126492a496789264942117c21b045d090610e8240848f087412349658cda45aa136c25504d908c610d82308467086c119422b843608aa116c21b0459128e24884a2894b124425244ab892212aa48fc3e722a5092610e8248848b08741224243843a090a265c4930995241e48f890691a7247c46948c7923e231a45dc91f117524f64b98970922325cc49e48b992e622e243cc91110f1223e488888e90ef259c43b493592ce24d249dc997127523864cb88e09147265c45148fb935e23ea46fc9af11bd242e4da890a90e726d44394939936a24e2486c9b71219057e4db815e91fb26dc47e4963932626ea4b0c993135125164d38944912726cc4494869936221a23e8c9990fa11a864bd86a092bf25e4350464592ca1912487c9630c8924364af864492172584322441b921e106a453c90d083521ce485841a82bf229c0af400990e60022438c871001121a6434800890ef21dc004487990f2002296cc6b30e914a0e1109282a4eb018c93a52478c1e491a148c25f052109fe12e827ea3ef097c8fb51fd80d247f28b7c45d22dd4b5e03c91b6a27f088489f416d844a05b2168c26105a10a2e12f828a846b088411a4237844208da11ec221047909f612e827c84f3097413c427b84ba09ea25fc499097d0e76131839c8b53127c2d4427784ba09da127c223049d0936111824ca5ab01e48d252d380f2499a93cc07524f14b4603e918a8d5f018c0348f56851b009c357828c8513097c0ec810905114b3e2ce85f2a59b071c01352cb828e025a185c0fd004d0c16182842106154b263248556a58f1d943e252c582de084a961d25922ee1832960c143012d4afe3bb8712a4a700ec92952bd821a055295dc6490aa94ae6037828f84be1c1414752b792d619fa95ac06f234926b6285853c91670f5c0e287fd135a22ca959c86d125d4ac632685faa55f097c384828a8ea319b43a851a584be4692956c96b129326d44a4525389221b0c92952ab917e11b2264c49309914aa628887468953124425452a780f2484a952c6ed098d4a8e08980268993176426452a18146194a94fc6db253b1c943a3529b8ee646e294cc15d03ce07122dec5bd0ca5001e00380f8930f26cc4c352978a16194a94ac6cd0b6a1f8a44bc9b1112d26464d38990a4f70b6c364852124f54a4e42e8690921326dc484841aa523118442f848aa51f05740f385b1007606224d5c9ab010d4a3636987250f421d2a8bfc695098d26ae4478911126e131624984c4924712440f9892292b7097c8bf49578c3e084a2e8c041012d17362e686470ba1248e2d8803b0c12255c4ad89b312ce248c4d584a90d321ff2945c44306014a2618d9287898e)) (q (ReplayFast.packedGroup 6 0x50c054537d819e4df29c0c2c706e604343b9846506814dfe1f9836b08dd4df60618026a69b21649a6537b820202a28bdd17b07b9165e4318596a6f3068c2e55377920223329bac28b25a21db42ac53738e0a0a2a9b8c76308ca0cf403a8340a6df15fc346536788964d9a9b6c76506794dae2d0816ca6d30a5c85c45978b2e1a4a9b3c667263d4d7e069823526be0c1a9b2d35d06014d8e230885b08864d862008488a6bf0c040cc935d8dbe09f29adc19b07894cb6221837126594d662ce85f4a6af135435d535585060f6a9a9c37f26a321949a7c40109194d362c08692a6971604348534983460f129a3c16f07894d1603a8026a687199c433862f0d1d4d061fe848ca67f118499ec85b0915229e1c98283114e23d418f532788c64c9a99dc179045d4ce62158302a66f1184430848aa66b18ec2935333835211da998c6170d1d4cbe1bb932d88ba122a995c66725e50b5616a8872a6530e4c4845321a6421492992c62326494c9e084914ea64b198c347532390c2118433384450476052c24553219276230a98fc0d304754c760268276a6371b6413c531984f209dc351800b23454c5e333823aa3af02d4079834d048e475c98ac8a3119d18362d8860d235200ec4938ff4a6271b64988c04304f54546039915082c7058c1ce530f864623d445352f98b6a4be219cc07506714c360168ff4a617012413d53098dc609e2983d17b0bc54b8602692e0a60b01341de8277089648aa97fc04d0dc60efc13e52fd929e177a97dc6e500a212fa394c72905a14bd60b285a8a5c70ee413e454d8a9a194a970c6d925970edc13e52b38da2129a94cc6d125954a16286872aa4f74bec443525b8dfe0a2a91cc2f3236e1a8c13e91dd875e0c9c8d742f385e60ed413b47bd85d210c223cc33108f21ef28d3c05724ea460e4968086a2ef252c48750ab81ae14ea850c1c902d9427e0379266a13b1b6413d4ff78cd226b27fac5b109513e5e03680969f2b080404b4f938dca09f27c8c443090a109c1834f698dca09ea7b3c2f504f53d960f38f638992176443ac87512653d7e0ae809b00663d7a7b0c06d040a025a7afc493256613227aec04304ed3d6e03780969eaf07b41e78b649dff01ac04b49a983361706224866d08ed150647f83dc8a7714ec324854086170584185921c86730ce44d445bd8b8216f2264c06709911ff63e792590ffa2584493400380063cfa5c4c0370a3a2e226f1c681121625aa5c4c56b128625048c091e922fd15be0319275062a4a1207dc64d0aad000e5c480631ff2000c037856f01f64ad47fd900509fa13cc10686f31ffa3fd426386c3125e47a48c0897d24aa1c4c785879912f63fc24d8c6510aa91b0692e927481f715bc5c480631ff2000c0378ff31ff613f42798ffd1fea1bb436184c7056a47a47f8897d135e03ec38946bd80de26c22b7cb890982000c03785fd0ade128493384fe8adf15bc7fa84f51ff915be2fe8b8900c63fe4260800300de1c3c37684ff098e0114498893323d225148d4897d26021af495a856f023e49ec04b8fff200a14cc0f082090bae3e4c304456f9ff21bb46f187130ade1b0433d90031042401a6f1c00300de3fe43cc8de30982156235ec6ed00c6131c8f4897d260224cc8d480450bfa01bc35e811f25ea49ec04b8fff0a660bf407381e10dba12fc0ce85ab0426182496a85d720091af635e82b51fe51af63768063098e47a44be9301126226444a2806f1dfe1e04389856b0ade1a5c35e85150cf649dc7ff8ff1200e0c343db91a31e471ab43a34eff80de40046f1c9af1fe1028639480a105a12e26001895b1fed1abe8ba871281f71e04800409d88be122a001cf3f1fde3fe404e92f501f61abc27e84f51fe23fd47fd806323fa0c44498889b01f2000c497918124b20a6c7f9882520051abe357829f1ff91abe04e8ff08c0f1b2404d803705b602fc8c184a681f703ec303460b88be453a303c09d23cd15a614f90a285f34774971856a813b027479f415b8c1a45dc252409d9fde027435784fd1ff63fe412b806123fa24cc8d48de31e4624bc4499181092613a427e856905f202440a38f0b1dfe026c01b851d017a21b4252822902b616ac0d74569a4f600fc4bd801700da3e8c97085690c16181c0f681e70b5616bc7f98f7b03660eec80145698cf6159480387bb171207b44158ff285f33fe48fe8931128a378c79186f709d213f417c85690a2a147428d8f0b1ffe3cee17e923885f3061417c8fa325c23fcc0f68aae9e4713f47918ffa9e4b0c341c44f23a3fa24cc8d4892f2302078479182011f461764304860b0b5e19ec801881d200d3c8e791860d0c1616bc2d885d71f2a202c7cb4f238cf63dec803803b24b220748014eff9ef6469c7854de389ea3fd20c2c06d03091abe04e80fb89d23fda04ecff9013a3e4407d8f571ec63d847af90a10d5e13cc7ae86311bc6051c97e8efe9bc71b0c93692551dfe378c4be91e9099625ec0368f3b054617747ad881b1ecd378e98087131eca1dd43ca82a305fa3da492d8f5a960f1b0c38940fb9f2202747fc90ab09fe3fbc8508ff723fa47a44be92ff01f6047c93d8ffd1fea4c043618fff0e260bf43ba87951bc60e3a07dd0a1092647f449b8931113647a44be8f231ffa08348fe91e912fa24c444d892f2302018485093011e4a051c58380fb01ee) (q (ReplayFast.packedGroup 6 0x1cce217842904da0cf432586510c9e44c41468011002610b43998a1f094221ec15582a71b0635e4571c6ff0dae469435d88250fb5287e3998d6905b6108c2178307085209b41a08e090efa1c8c18686510c9614fc6bd89730a4226142f8810d15be49dc50f4733885e10a41368341021a0a340218e230c961944022853f084610bc183842904da0cf470482210c9e1ccc43d8da1055639ac95a92d309fa39c46ec8e690bee176c5d88c9301662b8a399c42f085209b414680431c46192c32880450a7e01043be8723067a0c3421183070c9e1ccc6cc89730a42261456f85f102621d5c7fc86f123364b6a399c77d0846192c216864f05560a9c39985211b52364c6cf882509fa36bc2e583c9167f16d41d48c6e8e671b243918733130a17c43ab86e9236d287e21784291ad235f4098919b1afd21ee43d8051008a35ca43dcd7b0086386a3d5ce650a92503a365c225044607840f181d51ba509b63d5826d0d9621ea505c67127d126360278dc090f735cc74282b723461bfc71046cb84da1eac74282a90556468c37f8d8284db365c3258651051a011429f8423085e0c1c3d58e091c4601143be826d1c36148462f8c9506260d4c70a8a0b15bd09b602282ab052609b42908e6b236a38d2136c2930d9601043be87230052088462f8bad0e6632541a9898d15be21ec0478a0b04da2cfc0bc8dc28f5738241138225235a0a3402180290f5635a414e8d9b23461bfc15b8da88f571eac50ac5210d92262e4b9898b1252129a505d1a30dfe160c3e247ab9af60a7471a91a30dfe0adc735428d884610bc18394130f56108c2178307044a10a41138e4d1b0a388c146833d04be2894013428d9c46285411282271416287c6d58e8b062638fc12f828c9b57282c50a8651044a089c28f8dab1b2239ec2a9831309364bac71c4dab8ca208941138db504be009c24d855a9b23089c111857d0239287e5058225044e088c6d58dad0efa0c4c18a8d9b1b22097c08e80270932287c2c1940e9c47388ca068daa9b0b39343d58423085e0c1c32882250852192c113853d0a7e1264013825f067a39546da8a0b1c4636146d54e2385ae0b6c7114db59b6a0c541888e409b6b1944325864f1b6a0c4c6de4e55844e088c7364e4d8f56108c21783070ca20894214864b044e088c72a8d9d1cae385c72682dd0a7a14fc24c802704be0cf47168a0b063636dc736c57702391eae211842f060e1944112864b044e1eac72a8d9d1cda385c726853d282e14fa726ce1705ba08941138a150a3e14847268e49282f1264013825f1c5a13bca0ac2971aed39b6211842f060e504a6c2cd9b1b22366418882d914151eae211842f060e39b4a0c84291b0a0cec6c28651044a192c113941705b6282c1aa94131cf2506c0138a1d0f5614f4a0a541b8ca2126c50f87ab0aa9504e1128227282550667368423085e0c1c6c286510c96152c29e9415282f366c149829f1b3242746d45415844a089c16d8a15281e147c8d68e3905263fe2a09c27b04ba1aa4013541188aa11c250ac225044e284c50a8026a81f503c28f851b1b41503e6d285211ccd502e73c84f51d0b3a1414982a91ae93a1670a829d1ae539e673c82ab053e385273cce21052638f2736c423085e0c1c6c28225044e38fc73c802704ba39b273cc423085e0c1c6c28e3f281639b61498e229b0b1944112864b044e097c01384990d5214fca078dab1b0a09ec7114d85893239b416b8a150a3a39e41558e85055213ec6c2540f8c96194424c853f281e0b64512540f8d521264a0782db142a148413d8e1aa81f09ec6cc4a0b844a089c5058a09004d503616c8d98a8171aa413d48758bae21d49315409877209e2a03c0bb04611cfe39c873f0d75501636e86db0b8d500e22883d908e250064808916a7ff19ac0538652a7fb196c99d53fb8b0e12c428441d383a2074c01353f986be021409e53f78cb64f929fac1cd049d4fce0e68250a7e3196c9f289530d014fbe32d93e512a61a0a9f6c0db04794fae32685f6a7d3091c173c8c90d010b8e173840905c54ac6958855aa7cf15d493f53e5887e02c411845eb8bd6194a2dcc59b0c0216e29f1c19b078d4f4621b834b27a14f862bb91daa7bf1acc3fa53dd89ae156a9edc46506872014424433f8686109c19f53d98392187c2fb53d7833a4a0a9d6c44927594f5642b8805247d4f4e402929aa7a30b0c17253cf90ba4f363b193c6a79706742e453c9839e085a9e3c46510954f16333915aa787035411b53c188c221849db53bf815608d29dec5a502d94eee26b922ea77310049dc539388024e4a9dcc867091144ee1a3913aa76f11041fd8488a76b01d48d753b392b615629d8c51301514ebe22e837709094eb60cd8234a7571b7c13d539188ba4e429d4c1650fab1f542d453238cce4c8c9d241638fae058a9d3c44109114e964308690a747199c9a553a187fa12229cfc079235d4e7636f8278a737234447b539985060c729cbc62f0d254a4e2c5866525254e5642d918c8cfb149c31d867ca7271114244517981aa45e29c8c37722894e3e161834f05c94e3642c868ea483199c920538b8a1614da9c4c58302ad4dee289937aa70f1d0439d86baa483218c92053858c5e218c2bf8692a277100489d534190ca4d02948c37f25214e0e22580d3046a06340cc931f0c920224013920326be) (ReplayFast.packedGroup 6 0x35f46c88651085e0894211864b0c9e089c252830125b601747428dcf04be4b4c8d289371ba617ec714888f0bba021c50c8c930d96009c4c691e4894b37b42358e411afa36442528227044a46b415986951cbd12962358ded1c4639046be8d91094a24c44a2829d056615ac3cd86510aa6155419c8e3110563912252c46b02e237b47118e411afa364415984a5044e089444ad1ad0d2b20bc28044a580ba089c11291ad0056397414e8e311b9222244a18087094a249444a80bf1b720ce47218e62894b07841138225235a397411184a7094a1a542d58dab1b4e174c6e381d703c6375a6e4d18122fd05c66f6846b04da39046be8d9105ae05c444391e91b92373a721c7890ad5373e328864b0c9e4b6c02e8dcf25a646946e989671c5138fe3928ddb8f421d226e7d1fd1c2937261698651044a192c11391ad0a72361e946855282e337b42358e411afa36440b8805d00b6016471b92d31bb505c66f682d7005611ac7118e411afa3644043829d056605c471b8e1d1cbe4b4c9708ddb03c637220b8cded06c20d24159829d05ae11ac7118e411afa36441368225044e124c2b5894123d2131c37486f102e212648d68e151c4a361c70c41719bda0b5c1698e4108d635f46c8826d0ca2192c29c928d1cde05c47128e6325c2373a0b8c02b085e088421481e30a0205c45dd8be90f420cf46efd2d31bbd05c60f08225044602bc0bd8171094a24844348a7314ee18443d081d71bbd372e8c0886d02ea12926c8cd83044a089c1548e3f1c4135f67208e0508d609b46be86d30e4a1e84328864b09ba14e43a34d8784be363a6becd7d234a10a44264d7d9afa35d42358d7f1ad235ac37e826d093637b4328842f044a10a4325864f044e0a6c7428d7904ba46b4970882f0a7235ec6b685c91b0214742d88d8f067a361c1898cc29b1f1b4c216864f0e4a1aec41288190fb535f66b5846b1bda1944112864b0c9e089c711829d05663a146cd8e391c6246b4970882f0a7238d42e48dc31c7614742d88159162935ae7208ded1b060a7471e47b385663982235ce411c0a390c6f6826d085e108c3d98d8f0602372c6b4846b09c235f46c3842f085215bc6b58d91236e0cf2235cd87044e08948d6842f08521bfc37e86fb0a6235d419e804d0626399c417882908d5399e6b68d8d1afa35ec325864f1b0217cc2e485b10bae332a6e5cdcb1c8613847324e09805600c46d04dcb844e0894211842f1b1e0c048d68e431bda37dc0188e09125e46041598df3104a20bc9708dcb1c15382670485491bf61bc493948758b6221d2732c6510ab5396672c8e5b15ba0d3c5884e5b86960d645734e5995ae2bd41b28aec9b974be49348dca9caf0aa41598e189b1f09b43d985710e9911ae6bc84230852363c243878708d632fa726c423085a4c6ca09804d0789390e13687250f4a390c72686d30e913956017802b1b3139367208e049c93026c9434e4384da1c943d28423085e0c0436f85710e8d39066f682b71ae138fe8d685029c4704cc0968da49bb319442a9456f8136048c2b74db580c64a1a6d7c04f245536ae02e84ca9b4f0894110804d035d361639291f898bf0a6470b4b3f8afa0562571c1df12b617ca4edc5fd044a192c32782271c9217546e285c90b62079c4ed89d9004d175611282210c96193c0d785d5035929fe1378300943f017402d8e4b12b638b250ac2b90562391c9658e16930b1ec43a348d98b5e21d23e6ce510936392c24c8e490c96193c41288191cb2171c72d85f30b5e175c53f4531844a089c29847ab8f424a72399c6ad0e9d09b61368dec85b72364253428d8262147456f426d9c0e0a34211842f060e1944325826d0e661eac16d87cd008a14fc048898510f62854733940f02622b7a50ac4fb055639aa4c2c2db0a422b7c1a9836d18be1d9464a40bf8136048c05f47cd851a1ccc211842f060e1eac3e686510c96285425085210a7e261250ac87b1af613b41558d82930b0a341368733084610bc18387ab0f9a0b6c2a58d6b0246053c56f47cd85b6108c21783070ca2192c29e8d7f0a3e04c43e647ab8ca2192c6b480450086010429f8e231b320aac6d487ab09f6503c4118d931b42192c3278da70b9216c464847ab9b2636646d084230c9610b43278daf0792173c59f47339b2e09b414687330f56261415b854b1b75261615b89851cd60144508c2a91c412616096860692e7148425347ab8ca2192c29e8733025a0b6c0408423085e0c1c3d587cd82b22b7a3d5c51f056e39da399c73301023a1416d828d084610bc1838651044a192c3278227235a013436c853f05661eaca0485cf053a38d46e18e430a4216d464847ab853a38c2399c26d0df246da303c5210c0d09b614680110026108c21783070ca210a4325842d0c9e44c4136833d0e660aa415b82b312e61eac7128e870f9a398a4b9c42d0c9e36646d48d9f0f9b1b6437f91a51b091eae3258651051a193c898842f085209b419e873305520adc1598a1f0a7e0d0401480110026108c183812d0f9a25cc29087aa92e70b6c0868ade8f9b1f3450a8e6a8f9b1bc424982db0e461bfc5718e191cba1b6436489730a421aec4c28a110f9a21aa571c6ff085a193c96991a515c61b646c2c6bb28121f6a571c4c10c9e17ec70d8dd31c5214842ee8c92943f0044009842d0c9e01447108ae31c31)))) (q (q (ReplayFast.packedGroup 6 0x381252aca5516b535f627b8d7c9b33366415682a11c29366671882971c3135f66f282b11c092e0e73082b11c31263615c898c96ff2dfc71e82971c412dfe15282b11c292d6e73082a51c612ab66ba82991ae5295615c82a11c79276e15782b91ae526366c182ad1c411a961138223065a0472298c2fd01c10bfe36f82ff04f509b6352826d213e37a2136c26d1be60a6c14a853090eb08941138a5514ae009a352c26d1be6381415782b50a6337941468dec84db09b43528875012614c48db487590ea13a44c64875931a09b440c8205041a08240f084f51ba237a46fd8e011b7e37dc706806510e91a96035806f00e21a944c6cd7d05f20a346f246a58ca224942ad426d84da08941118dd105b701b40ea428d8086368a136c26d00520114021803f00820a3435986a513b60b4c6cb8de51bee1b444c68dff0a3a0b6c6df864b0c9e0e7c1d48e0b0fea209c2e449db84da00fc4ed428d84da00fc14689db8f4a1944022864b007e01044c685390e990a36136800b007e05c40208043008a192c14689db16b60dfc241932d244e468c6f28aad09fa0be25adc00b007e05c40208043008a1e941c6830d1b2e2d6c55684e709fa13e46fd8e051b3237fc03386ed1b6204947244aad9b7e37dc325864f0b92175470084e30b62079c6ff8aad170615945c04b5b9b7e37dc6f287a50ca2108c325842d0c9e461c3a386db0792173c70583a90b6a18ac5ad81e71c01276e136803f0f4a1a8c136803f008201143a391e5131b13e427185d58c9e06e42fa864b0b9237ec5bf8e00851b0244136c1b90ca2192c6d28dab04da25e42ea897b13b61e944c68539051a1d1a62fc1af07910a3611282270519263632784f509e6263426f85f504be0be400149db844a089c35a86b7004d1756038826d12f236944d842f99bd20a64702426d9b4a36e46db8dab1b4a06e4327809704da04fc17c8c5f09d213f42fa85d51b42000c14989db1ca10be63288225044e097c17c4db79b5636946dc898d04be36da6dcc65123c5317e73c8c5e9b6f13d4a058c5f9ca6317c7164dab9b4a194436f8da304f60bfc8f181709b4b36940a4814d011605c26d3c6ad0e912dfe6df8b7f1bed369627781b90c96193c04b84f909f6138c02a806b00de17d42ea85c91b42369436f8da304f60bfc6d38e6b1b9a39cc5bf8e7c9b4f095c377829f1b6e36747288e4b1ebe37126d2c64f0c9617240dc85f51b4a369c6d58b7f1c3e0a6473e4dab9ce60a6470e4da79c360a647354da59b9a0a646e04da385ee4eaa6d0c64f0c9617240dc85f51c7638dc71a8dc316ff17642d881e716fd367e37192e29b3726bc2ab4d998ca2089c111811d0666154a6cac6250a0d364e1968075135e1944968855294eb1c4c8ba92548f4b29d43db87a51b0f10a44254a7594ea1e946c34d91a29211c26c3c17100ee19442bd855294eb15ec53a4d7f81361bc403192889ad723a448c4a7594ea1e966b587a10f4a1e9c0b886511afe35c48ef8d689aff19448f04d7d9bda381414f8de89ad71e9c3d0817100ea01ac6b54d699ad238b415b8e3c9ad30a741528e5294eb19442ab4a19856638c2492c01900361be46c745198a32243244ac9690cfd1b2e40285f28bbb05c46f68d97024604b46d8806b1ae10a3635486ab004d05c60b886cb051a17746f646cb851a37b414f8531236e37a234ac5950b121d1a146ce0504da13ec0b8426d84da0a3c14645dd80860aac6f242f9804e126c2aa428d912a05c4136825f1bda0894113828d1cee376424d802700860aac7fc428d82e209b412f8651044a089c14680430bb90a366f6817104da225417c86510c96097c4c68539085e108c21483011bb2462c1a089250d2a043414646959cd60aac70d45dd804e11ae24d855285f30b4c2ee86cb04be263434a8225044e11ac50c849b004e00a4492813105ae147471090a705f124966cc82ab1b512256328817109d2154a365cda505ae3fe234ac6cb1b4109b60b88ded0d2a09b46ec84e91cf109b6136889512492866328864b0c9e368c16b92da924b15446fd426d9bda10bc2118695060209b432889250d561adc2ab8ddb1cf124960b88925131b08941138499008a009a492cded085e108c34a830104da194432585391cf24a342ab489589821a546f68dd91cf209b43928423085e1a5418086d31bb51eae35b874e8d970b5c70d46959bfe089c11291ad0ca2192c29c81711bda365c113822504ba010c01391ad1bee192c327851d1bd20a7c14d8e051be613f497085c91c0236fc2d88a748bbb010ca09446b898237620b8c46b02e235fc6be8ded0ca2154c2aa829d067238e20b8c26d1bda39042358d7d1b22194421782250846089c0b885150bba388c36585530aaa4a3418091ad06721a5428e829d1c691a566d18d9b0dee1a52365c225044e39548d68e088d2b0174263829d05520acc49b8d9b1b32367c44792e125a6021c6c981e31b2917760b885151bda39042358d7d1b2209b4328842f044a108c1138d690a3a35ec8d683011b0d05c61368ded1c8211ac6be8d910da61944112864b044e05c42ee8d73235a14e43d58dd88bbb35f423586510aa6108c2178265060237b41368e4108d635f46c884a58da638fa0b8cded08d639046be8d91044a089c0b882a90566366444a8d9e82e337b41548171005637b42358e231c82) (q (ReplayFast.packedGroup 6 0x366e0dd86869b3319bc32d86809b271d8c42b80ea9b1f19942b9868a9b1b46fc1224d8b87da11d26c1c247262a04ea6c0c449047135f633981bd048935ee30186849af345b42364d7786ce265a6bac37d091535ce07682469adf042c8a74d6d8bfe45826b4c46710912e0e3f9937896ff1d840754b65867a0d0404f934496c7111c99c83c296b71db4401884495c703cc1ac88bd118622948a388ef11462454120813908da1e141e783248a7b142c2b9853c955b158c09c4a55900a20d250fc139113a227c8a38939266a091a50cc859142b20144224a1180ea484a491c9230aad276e336823a931b1d9c35d49378aea26b2492c0b30461248e87d80770aa523662328763108d21ee401927090eb119c07588490eba49c2294c41708a214a423647fd88a20d2c161846d083614a61e6831c87c314a4297865287bf0f8420783de85230a4412847cd8b660ea40c447b38d7e4afa3d0c03d0da212a2352c6690a1646aa328c06d02c208040ed45dd8ae248ba298c07303bd05c606b8746828b1d0c071402b803647fa014ce07005205146d08d690a620bfc0b8807d028a368429882ff02e235a403a802a8a6314c472982b11c2d14c615b8a1080573684328855b0e4a0514216864f1ad21c1429892d70bba0adc1548e731b763774710805d024e1b7c17f81711b52006c005802b013647e413e83b7077237343ed81e3255e0c3407c889b1116021a2eec1451baa392c7298a1f05621bb470b84c70dbe0bfc49b81710bba3674447800b0056021c50a81e31b8914c629882b9056e391a298c7b31ca5051613686510da6051417f81711ae21a94298807d00ea1f3439287a10e8e15c42aa47cd828a0bfc0b8826d1ae21a94298807500fa3992352c8190d491c861ff81d88d4b1c6421486a510562122352c6d3028a0bfc0b8800b04fa006c1368d7104ba10bc214842d0c9e14c403a828b06821c9435d87eb0fb514c62988a191c5914c614e82a11c8d14b6267850085ff012417f414584da05146bb8d7304da0a9c6bc882b08522064424414584da03a4328864b0c9e051470b8e5725a6374c02c882b105e209440c85f71c3e389c71481eb0bb61c7c29684e109da4b6c46c8e1a8a5b387c715864b1ff21a2c3cd867b1ac1051615682a91c8e20ac214884b0dfe097c6c7882f0f9903a67428e2d282a385a014ce070d4a00a407481451bca0a5c6f4414585ee368c46d80490f6a1d342b891e481d319440a2887b0a5a1c84074452d90f614b401487f71032202c3fe8da305ee002c72640e98a5a21ec73a826d09ca03a473f8651028a192c3278dbd005214c472a887503d6377a43dc6ff065f0cbc145487580ae36b474681212306498a298c6ff1b46002c8db452d8ea605143288721028a14c2074c221044e0bf4296814b0a02012c29980e88a6319443a9855a8a5b088417e853101ce012c29685008ffb389474682ad1032398a390c4e10aad00a601486ff028a19444ad828b065e156a014c26d09ca3604325864f1aea1c846b780291ada079c3fe8d7916fe085414a83cf1b46236c43d85c90b622d8a3fecd6f1ada36040f38d750c9e20642fb8d8d07ae176c1088b64805309b43908d6f1aea13946c084290c9e26345bf88190bee363437a83d70bb600a443a8925109900a613688191b1a13946c08029009e1ff46bd472184da1c844918b7f131b01346d1492389ca206410189228ffb20943fe8d8a9247193c11191a103b201ec2f9472184da13946c084230c9610b43278d6d0e42236c5bf8d73104a0f246c585cb0b660ea468148db80a2368a390c26d1ada13946c08d7b0e4220945bf8da30016202c6bc8d75044a088c6c681df07a21bd42e989228e4309b42728d811ada00ec2488d7504ae1ed43698d8b0d9a496449089271342236c40c8d8d0dea1f3c94a886b07521c846be8d7291b709b4211842d16fe0f143d2c2f726351a9670384e504da089411186a504ca1b7c6d182f7009a002c0148279073e1e944c6887b1b0636046b686c31fea16c449388ad23524a3c6b781d503be078446d498d9c0a0a946f447a59c0e1a946d1800b085246944d7884c8d4b1a946d041459b2601d40a246a584da2ab43d286a5001601d46d5898d023e04842988da8931b13941368aad131a36943d28e7d0d4a01f473985d91c4200bc0f5805913551a96272826d155a26346d287a51c4200bc73e81eb00b2469474486a513b6221c04349dba3d249bc4ad8e72800f001c0e246a584da2ab43d28221023e1a946d58121025236a473b82fd0a5a039a4c6c2250c9e088c03c92d515c505160a286a48f4b0ac46f244e584da108c2168b5b0f4a139436f8da305ee013413c83c51046276c6c9898c93b729546c18d75054635e24c6c65116b613946d1800b1b3513963d28b5b04da19445bf8d93131a35e44ed84e51b0526365ad826d0f4a2dfc6c98651131a13945c1498d96b609b43d28b7f1b2619444c684e589ca15525bfcd991ae635d414a8d788f4b2d6c13687a5105e2dfa3d2c6510c96368c17b804900a214e43d24b7f8ca22ab46c98d9b0ca2477c55645318442089c29847a58f4a1d32556cb7f155a360a5adc57d16b536ae6dd82b11b6536966ee82b11ba536861368d709afb0bdc3a44b5b84da35c43dc8d7d0dbe368c17b804d04f20e3c1fe8423085a0f144118df30572) (ReplayFast.packedGroup 6 0x358c0dc8956a8ab0ffca0b8d67152e2a4ca2a872d0e7a21ec72e87530f3a1c3c3b686310d761fac41b5455a82e111c54b8a93023e456421582cb078a21ec3f58e5d0eda1aea8dfc2cf0e55287e8df85f48cbb158c32e8a1ea8a72274451914711de2464120847508e60f3c204831ca19735ac9e84f5f899a14021edccdb287e3d7c489846d0812101c18e88f31202510c1ed4f739ee64ed48655451a28e03cca27d2270c7a091aa26d2eb1249512e94d916da2da1c2419e4c9b82de068c117822b0cbe02c464d544988ce264a89cc0b32271511e1c6901ca88b42c492d90e0a2e30dd416391709ebf3d7ca21c7f7247d40fe3b0884a97672ecc4898b7f1bea1d8491f903f0fee0c6647e8bf919b6316421c831901e6489a5d9c46d1b5a10e45d9544188722492a1fc28319b550f607693e6a8771c3c15e54398ec2248a8b8c76526e211948b8929aa34b01ac0398210a2e346948b8543788ca46343b9929b1012200c6ec842b22d950d626685588317073c0c3c4d30bf100160c58005030d50a63b29428a867191c326853ea86318c410a542f914a0d8ca15542d84ca0f1aa15c91508e550a608d93e6a84f098c93754258ec603aa938c77324e1508e32a915aa843111c13887f10785489e10e914711de489c48451d7a3ae04ea966c1cb2599507e16182e0a83b487c8a752bfa57e33628fcc0df23f1506e1e7846ca833119c076914ea82f09c4a0ac7f1078d459e8b388cea8270e143e3536b838e4daa90fc117243d503e42b923ea81b213c91f540b838619cc236914904893d7e47e88ef05060fb47af54098c2a16749214319882e0c641ed540788b6091a951c11925454ffe112839722bd4fb630e821687c70c7420b83e29c9718c4725887aa5131c743f888369c971fc47254115822a4a229ecc26f033e0f1a9e5c1a527d94e0e7b593b521613916079845b1c894dd69da9374a6f33d149da900aa6b70a0c8055345a7a24cee47488c2a673234447a89130ff94cce076824e9ebf4d5420b831c9e9b2f5c4928d1a8e7743ec00590f888d7215c91f87ff0af61d8438f87c116b611ac39d8741270e3d7c4ff8a2d01e63d347a293331ea620e430d81d91e720f4c1fc8b66a667200c14582a31e814c7e3359162a62b111c3a0827106114be60c981a5004d4bae45f8472a5c719a473352dfa29211ca96dd149048d39c60de8e70a5af114c22a8c18a57f03cc62b4993932601d48a752b38c36380294ec35706de336294cc7451c354a56141928d87da42c25c3c65522c52cc65c381c316614a2608780269a4b09448b281da98672d9c69281bd18654a1e1cc87daa4ef0f0c1e2804d04f549ce1f6901c917322e448d527188ca3974163811b1b524b541a251b9900a46e2395c5110e5549be1cb8026a4ab111c8af916907321aea713c669095a389c2e35227863a0f5412051ff8e3e1f028fcc66d0479478e055823ca3c3068c73151df8b32178a8ebc881123546fe3268552a2db0cf48b683409e2f3c5c14c8f0ca337414c7fc829920193cfe7a08f3f05323d328c5c04b0a1144c623b91310475461e22a84511865460e1ab836318c545fe024909c9d13114c744517580ee14128b6c075236d44c602380e4a14f08ec23b804721f13fd645f84749ed30a0c1a990089ebf2d6c3ff887b00563d7a7b3cf3f1e9a0ac414c8e971cda3d027afc01f02393a363b0871f10ae1f22745c85716fd3a262288cb29d0f04bc7874e85873210c270ace15079139fe218916905961aea235c49d08d539f603c89929cf709c41824e799b22474a73bd14908d91ef622383af0f7939d602584be9ce700740ed4e718c023eba737ceb3201239b603791ae9cd7213c8c64e69871640c2733c4ad0a6d39961b783631949398e2568e618c4e173272fc0ab13593976233884c9cb706a411e4e57a37239563b786ba9c331fcc70c4db98cd636e2729c7610f81394642b918c9c9b0b2c9424e4b907620d438e887a9c931f7470cc6251c31391e31393ca9c8b19cc1234e438ae24752720c815253538fe22580df060d38f61c690309c7703cc0dd82409c731da49424e378ec60dd43e14e358372084a718c2cb0e5538b60248f669c5712b49c54dcd88923732714c1c30ce60912713c64d0a6d389622381a901be08f2711c1a30b99388631281a91c31387e1ba901c9c3b0aec13283c7078605bc1c881ff07b617f43fb88369c3712bc3734e19895a173270bc3f908e9385621583088ebf0c8c47789128eb71d6c3af86ba9c17066c224823c9c13112423b4e058af61f22700c4cd0bf137fe22d91d69bf736849c147cd80721f326f9c22127fd1d4600687509b4b142c6d24ddf88be35d26b6c66f1ad91ece37587b29bbb0d5c72d4ddb8b4a4f62303c1230c0d3766224935a843f10f499d4035806a4a620afc21f02bd1f4641e87d09baf10fc6df453d8cca14f26eac03d2565374e01d92f89b9f112c98f4dcd8cd64cca6e4c6d904f9259e03389669b8f1df437883150e461d5a4b2c22112c9371622282389b8701447b4427f80a209fa6e0c6590abe1a0a6dfc661280d36f633092ab280d36ee3308471117e501a6dcc4770476027c8cc4db7834e08f26d9c50b0ae6155a2c5c6650b161a2a6d6c43706c611b26d5c65f27c9249633089249b53118c08d824c9b4b4b7c29c4da181a64eb26cec0d527ad))) (q (ReplayFast.packedGroup 6 0x42f43e787530fbe0c7c4cd82c510d507de73584691a56114432e8b8f07f223546b3836f08ea245c45b89191146244c8a38085152e2a4c18c844708ca50fc9ff81f723f2355c2b193bf0279387e234865d11aa359c1b7811f22c239ac70f48b591fa22d270fc4690cba2e3c1fc88d51ace0dbc23a811f22c211a454b8a93063208846958451122e22dc48c88a3122623f48a3865d171e0fe404288d51ace0dbc2238465287e457c9ff839103ee47e4a0b8d570ac604ec076824f03720f743fb8e5d0ef311943bc41f782de06940fb81151c3d45865c783f908d2511a68dc4a10b6d331e66382831a35387e0dc824e91ab19745c788d506d20fe45c7808506ea047c6958e1f1372316475981bb1f4e49347b049b986ea0b1c231919e91ab336c22983570cba2e3c1fc88d528d52376300916091ab213c3ba82d3073e214c4dc88d519b651845c7808522aa51a444e88dd026a0af48f782baa8c303cca30546b8cba2e3c1fc8cdb08a60d5c23a891310ae51a68a38b7f1c75519e0dd83dc9c0b1d847024e5b8cd6396a958c0792561519606f945b8cda26b270ec2831c39515e8ab85f49df34abc96891af00f217e2768ced105323be2a2ac857207d0c661b48318a86f11441f7847087b739b4760431d863a105c1ec43198632213c1ed918d251b213c08f838d08d72d6c145928487b745c418c884f16fe4b5c23583e519b634ac62c80f307b511ae18c8e6b109e50dc32e8b7f08d50c6618c865d231e461c94694539226451ca1fcb8f18b235f49e98d628633047c32e8319287e0f9423a838d1d12244c8a38cdb1a5638eca248f68a87f0c64a1bc65d023e50da71dcb8f19b6316471d8d2aa86f0e34a0dd01d27c70fe45c7528d88ea11cc21c928ca6730fbc695528d96520fbc5eb5285a0124556a1f8d2a8633197442b8e8b1c261d8491f90710fee11ac1f2881908ea244c48a88a5063215ec3e0446b823e11aa7a6c0eb1ad209448a787530fee06e4076915486334b5c3a183191e99467e3b2919e9cbf10941cb941c8e6f15d472f4735a55608aa34bc7370d2e1cd27a6cbd708723d328acc71f0f9538e630f8e389caf10242364e39839a084a6ecc7392509326e38f863110752ece3f981a3078d2316058821b118a0b7c13283c1078e0e443f989091aba22f46d548c58436238c4758909118a0e446d583c50fe635724abc6310431197632e895723192b8e38f850692af2b8c4ab865d07fe047c42b838f286d2b8e32e918d0cba255c5498a9707fe066ca0b87732536202443d943727c60bdc8df49579a56114432e8bf90872255c653836315c62454735847295c7329c0588a9715260ffc45288e5193624946d593e51aae357432a87f30c5217342e583c70dca167c13282e305be1cb41608e3910f6395a4abcbf91a56114432e918d0cba0b1c21c8a9715260ffc42788571ace0dbc2398915114a515c49294171aae4a6c43d873d1c711de63b7876924a919764ab8e891a56336c32e8ca7086e2ecc6b38ae30892066c3bc891511ca4e3c4d487311aad2ece6538cdb086e0d5c42b946512262b8e1f68dac8ef302ac05a823d0cda355a32eccdb06ae2a5c5498d2b033611241ff91f9282e2b8c62c80f32672515432e87470d5a1c94425842507820bdca1f828b251919760cd844923f2355c08f8cdb06ae2a4c54b8ae318b203cc99c94551ace158c6958e8907fe37643f98d5d176602ac09c865d113a228ca298779228e23bc48c832304820c94204941a976711245d991589bb32a5c5498dd927b210ac1cb9159071a50fc06383ed004e42c403a8f6aa8ab34ac74483ed07b54ce666d811f15262a5c5718c5901e6066c22491f91aae0ffca0b83571a563a2442788571ace158ca298139027602ac0408bb322b21d1c3929339103e08540dc8241228e244c6c553399a5637649f1842505ee213495794669767505c54b8a931a5610ac21382cb078221ec174884d26e6519a571c467275a09448a780d91327071c90f49579d120ffc08f8d2b17f2336c21c835728aa329c05882c328b62ecc6b3838b12ae068c64d8d5d11862b8c32f88e918b20b94233914f0f2203b44cb49579d122fe466d9455194e0b0c1ab8439043634ac1ff899318b237bc079895728a24ce4467499399b60d5c69584671326519ea1f928c9767213c66d835707da2ecaa32ccdb194e0b0ca28946196fe3162a2dcca7058602c41ab843907fe11cc89e89150cbe22944728d5d19360b7c3f9942ca8ab336c1ab8bf908722a5c5498d2b1d125154a3080ab28b6359ca33818f033e515c452891508e62b8ca328c58a8cf2fe41ff941728ce316407989571196233c45288a3046204d432f80811aba18a410c5467952e2a4c0758d690ece21eaa2dd45519b60d5c5fc946716fe516aa33c43928bd5196233941ca8c334ac7448cdb06ae2fe421c946128ae518e452891528b95186a2a8cdb06ae2fe421c8a9715260ffc08f941728c2518c62c945f12ad518e0758d6910f60b2c3929158a8c3336c1ab8bf908722a5c549887528b6517e8a3891328bb0fb4236545b98b2336c72293d51ac521d6075875910e9515666d835717f210e4427885708e6244c48a8919228e229443f89251aae515ca2a80ab0462197c6ae94598fe6398aa2bc16f034608bc32f8d5ca8ab336c1ff945518b2255e0798e450482) (q (ReplayFast.packedGroup 6 0x533e2569194a99b1b6c3a454cb84c2097c19e54c9a6ee0f62571c63115c539563b58e54a98f16743088669095a171aa62c11b1b521dc63b894c380f20ceaa35c6691c393cbe0238049078d3abe1af836d19491dc63b883409cdf19a48d547299d763ac414c8eae8df751ac7a140a5814a1ca21dfc3bf023e07dc37d94c3070a39bc74cc085171d39be8aa8e6e877f0ff41df4e939d263a6409081291e5d432e8658f6ea66706e499953cb8cda11249e554c387fe0efaa58d1830ab150762d28652a837458ca0e4f6f886e11ca1dfc1f7023e52c466d8f6f077e0e2c6a4865d2835530646694bf916e07ea1dfc85b077d52c642b83bea6af155c2ac851126ad52be1f79038a87f1fcc335943ea617520c98583c0a9070f0437183c4a7c71d3481443bf877e047c0fb8e3b290619749f183852039520e1df8d48a30701ec0ed4e3ba30638ec65e43bf877e112454854518ce61804a41543f83523872a1dc8d108354ce62c387c09c770d5c1a68c8a91c74cec17243bf877e2fe2462c84f16fd0efe0fb811f118a11a432e9183171e0efc1c5933920390efe1df81f7194e4de4462918319b60b0c471914708d219742298e8b1c753fde2ba8ff6a85b0fbc23648c5918a35228a6c07303a9238e21f88bd11c608aca1682de832f065c1e24e4b88c252c2715c2c305bd23160fb94bf19b623147258e2b10b6117c0fb8441023e0e242434e2b858602c421f8f6f18b234ac6b380f308b651447154e1d8c264532462c8650882336ca1f845f090e0d1c1df81f7194e4de48aa8d2b171e10fc1618457010a38749f2822b0c6e05bc4624e1d87e2115c45e88c3118223f447088b728763872a16c16f285950fe4328441077e07dc08f8489084a34ac1e183c524ee0a0c02686a30e3652bc145943f1dfe3d02a5fd4b91a9152f632085e2a9731184a5ac85b276d52ce38f883a877f2fe41df81f7023e52cca5c838b19b63dbc80e94b51e86329c0588f0f2442011c01f8f7f1d6607bc5c754b99d160efca59811f19b607dca5a8e4b016252e4a5dcb8f26723522a5ccf111e8a52de87d800b244152d607680f3134e3162a59c65d1a9152b628d8dd4877f0efc54b82230882117c8b48469295914de3348536a95b1fc43f5918513190efe1df844119b611842428489068e217c62c8e4b17f2116c07980b11ace38ac8a38e3a9c3f116c4778e1f064538ae21f889d117a238c09c8dab27ca24949c7855d1aba19546ab872d1c553dbe1ad834d19493da699d82de9c9707dc65343bf83ee047c7258389077e117c8a243bf83ee392c66d83bf023e0e249da8f691a553d6615790b8877f047c0fb8e4b07120efc37d8cdb091a207462c80f31ed63d641578f6e9c971104725845f296551b62bd8ae2a6f3329c0588bf8a33f1ee48974ec39daa3b0c1578ed89c970efc72580ed276a336c695828326f23fbc157919e9c9752b466d8d2b296a46bc9578f4528da392aa5ac2831e8137663ac8dd8a95b52bc66d43bf83ee110408f86e304f60efc007800b008652b4242848910ca0e22a1fd43f20764de41528eb4a967219424454b190be40faa57c0f318b152b622f94ab8432083c30f81de8df70d4c1af8c628df31be437d54a9917e11c2a53c59b1b1b19cc6c6549b8cbe526aa52d0fb00164822a51c36906da351aa50c42704c246f44c642bd807e0af29b4c95b0ab542360e5824e9d8b3b1484693691dc93b1676282a5056241e2a4fc9891301527632f8439293705ec11754998532402aa4bc06b00de0cea3b8c771236e0ceaa4ac1211dbd524e1b4835319793bae77590c1052e4252178c447075e0bc2762cec505323b4aa48c45f0911523e059822ca91b031c054548b85660adc14e90c6a913487c12754878aea1f1aa42c5a310021fac943472ba70e1cac35d54838b363632a40c773068951fe07588151cb951f630f85f885e30bc42184145828a0c02a3dc25100e6453aa3cc447034a036411a5477812e3db40208234a05740247a1831b20553db601f80969e03487c1264ee18ae24aa274cce991e0204bc7b64e939d323a4c0928ee0a553155491792a88df71bec42651d9a3b243ec1834edd899a154a768ced11db951d6035811d001a25e2a39c08505063ac2a38c2831a5138963358e24a8df1544828546d87a63d4aa35c06b012e003408e4f97a49a3e5aa34c5a90ca551863a991c0931b2d6c4c6884aa88f511c15682a11fdd511e75882951d5d50fea1f82a305423aeaa1fd01105723ac29dfc3b308614a3647e88bc8c1b1b4430651ef8c3e3be28cfc71f202145860b78214932709444c9914e9ee70abc7f74f7185060fc476a4e4b80ea01e479c4e1f8ea6212a162c06d03b507de0fb8d4907fa0b1442781f71a92111c548c46109111f7e03c89ae858b0b1462c87df03ee35248b78a9096c709c45b14a9199b64554079835310b643049da8f708fbf0b140fb8d4906e211848c28c5919b603cc8aa8d2b1ee60fc43ef8b8e91ab4dcc435d2af108d1f7e54b8a931092212c3b38e4a8e23213c24442c583ee35248c282c4863301bc8db42c588be111c24442bd802a038a0fbc46911aa359c1b78e1f03ee4a3466d845308d219745c783f91ace0dbc23a89131232451c47788e1023e0e3466d8b8f010a359c54a8a91073e455471d82bb057a1c4436294492062205441090bf1cba) (ReplayFast.packedGroup 6 0x1b4c8b94b318cd608ea594c26d088a2a42015d52d00561aea479c8f3086114c600e8530914300748a6433598a62cc2175cb8d1a1234a462b8d6107260fac450416784da2a5c2338251134e35a4110816705d611240cd93ad07fe45a404f92cd1e5e00fca8142efa8e23362175c26d1ad2119c175809d04a206e43fb918d1a56528c594416788ce09b4175809d29462a5c128947b04423a640b381612362112419a8431046a528417787f1079146c6a5d8f6788064072543c66b0b912206161930e85d72204233826d0442047c5439379134e094422582eb22d22a5c90f8f4381b23abe0cc8234950f119c1368a8728f609441758e9988ce0d0c0ed42eb889608840b3816105d608d2594cd0b19b63524229843528012a1e440811f26f129662289400910309b4222949107fa11ae6b484452922119c128947b134e03ac11088f3086202941758235068646c2136c881294609b452c846508d52966440826d148b212452294a303ee206c40c8403204a409c0f08a59150e40241528eb30412010c7bf827d24fa1b9480f4a87a31a4aba52cd02723ce3fc495a82b11d652916a5181f729c64072516cf0f1d6604847a1488184da220423095109403010c04b401d803a005c08e402b8056008408e49ff82f633fa2eac5510a9613fa136c11f04da46341c642bd8dc21fd2136c88108c20dc4a6993f904da0ba4424825d08c20d0c20081d907ca07dc3fb87ff10362064500898d088611840fb811f04e61b9415e85050a12151c8e042bda9c2025c1ce81ad00e210c42ea8dd084db1184424888106e211849fc88d508020f94a698343088607dc3fb87ff101e2064500826d023e0af4a96898c857b26344ff8a2c84db09b474c872884db07dc08f94751ece4afc94c82bd0dce0bb4a70826d14890af60fb84b309de06c48cd82bd0ac62ca467b4a45873a10c2517c26d061128065008a45145e2964543845b1d5d534e2308343023e35a407593f91036206420089a728f609442a5855103b6003c04b8506a7f322042218a90a6f34cec1c5537788b20fa4757c39326ed23ce0b387d69103047c44094d3071e07dc65393791a163c3c1338eae879b0f3498747d78fae0e721d1c393087a086c161845706464c3c47888f30c6e2294472890104660b7c1d183dc9d5f48d47f84e658726228622c93769103047c440848d231a0e22440c401023e22842348e6503ee359c1c79031171e329c9bc88811a1522866a4918d1d5e07dc08f8389206212341f28d0b1ace3abc653937904ce22829b0d1af1cda01e4107535b8c8e49229a4c66d033255028fcc7f326913c1622591f89103099c1b6808507ee22026dbc66b089603646db4cc788be4d825ebc45f04a12e060798d82857b047c73682bd1efa3c1466380b3177e0a0c5eb42bd857a25ea594cbed17022ca25f6c17917d9239e1f4935a91bf36943a448a1971e3a64440c8a105c6239c47588df11020afc3ca93f891431e2c3c882bf11424fe2aa1cf11246a3fca1d6c4350759550606d823698e710d421b8c72aa7f463c62c551baa36342aa9ec8010b4617ca187c30f07b1423690f908d004d47c638391f0aa7723344809466aa730b0c21d8872813b111404e4e3f8e8638faa33c39307d6519aa9bc3eb0759506e006801d036545966ab8ca70e62359a4b2c22122d219b44b2850b22ca506aa9ac3f51fea087aa99c3e71ced50061f39400aa63152c4d3552f8ec239724ffd16913fe03cc6d8552d803e006408e5513900a544aa95c8b1038954a61f583dca653115c9945527887a05e4a74821eaa4b1f642d2839c8fb7213c99645a78b4e1f6aa91cf11206e04c480e552190265482a01c3932805548640f87daa8070f9ca01551f87d60eaa556c35b1559513621c944caa3b13342834bed82fa2fb2a8dc3e71a5554661fa94a9043d545e2a5824caa2b06c40bd8f80aa27184c92b55118886122aa87c7f7123d54360de81faaa1718a4109533b81d60ccc4d3415f82e6057a5c0c17903062e026dfd38f267636fa1d0c3a105bd54268a48e28aa0f213c81f54bfa97e2302a82c4511b590cd61118467134e03ac1a1825128f6076c0b38431014b0cd40525503901a0862a80c625107553fe0b9817f10f153f642f9424a9f71fa490348a191be2282a76c0b129d90c96021827c86430c942088320a9f3533c32691d4a803500448f54878eca521aa7bd3552803500423654f58fde20eaa79c43d0cbe060c11754f1914a2454a77c45108e153b61338f2d246a421a714c4591c5153ae452822e9f2701447c954e9918223ec1d55377838619cc1ee93770489539e1bc845d090d5396a728ce307ee2d9aa72c3f107d22d72a71d4e319c60fcc68954e387d20fb467654e1801e005c04b54998fde1aea3f3c01f0022038a3f0d499207517b62f690248d331f9c34c87e0a92b10dc1704f6b9e5a52547b552c1877e4b0407254df899a156aa6ec00b035d514e1e2804d07850efe00a800b01c907de1df918f03ed1976318850883ef53746a4865d171e316422a81f7194e0d8c21b83bf1a560fbca29846ca9bb0ff41df845d088211a48c28488a617066c98593aca6d31dcc9b48344a9b71d949f354d98236535e285877329ab15c42ab46d58db21b541e35457899a515aa69ce6519160d9c6a34c53837e06ec62953b3a7660cfaa68c6110b3a))))) (q (q (q (ReplayFast.packedGroup 6 0xbb448955a982f652fca4d55a788860dfc24555a588a60d6423984090645568e22a8671239552d623394b4a39b11848e655a18376474c1f594c0931f142c4c7559f852a4302acec2f51b85566e0f585d90c1145fe17a917e9103115c44048d78dee235a4c5c8111032410a290c521006e262aa23d4471fe6402c14b8eb4ab33439c2d790daa5d74bac89a55978bfe3662acac16f0b99564e32686490b8d5646a48848d08860e22ac7c2b3055a423a961c5af2585537600b94dcab1b254c33f52ada55a19fa235c1bb08b20b9a006c00d0016024c235558ba4d60912ac4c21f24d635f2ac3c3651edd561623189a704a2071c08a558386ca11baac0c465108d55de3b68552a99710f4117548f80ea46d29fec27704f2002c35191b6a6d71984a474e478cd6391a710c7f31c411d461108750a37f10e4abb424988b209220c8c19126d5377e2218dde8b4f10f49fe439b8736169a47bc76b237d10be21780290e5a108c18347fd91ee1ff26e5c4911b95229e22b88a696cb532c5b2535f88964d7a185c073061536f621f8dbcaaff42dc15290fcaafb2f9c2ff8be4aaeb10e4aba557b8216055aabcc43f046155de21f8c8e97670ffc5d95575a95208c2850c18f214155ce37084be941703cc50551eb88aa35f2578c45523d52b265788ac8aae303cca034e959d26049c091812b1d293a3e09981311d1d55be84b8682aadb33442ff8cd6aad734fc2ff8d44aad3315474bc5ff18a13a4633888bd114a451c4b5824702561a0a516ca2d1d223a5c0968efc9ceb14cc73a554da5aa17ca373c7f104e21b9a395c6bb05961caa779c43923953b5eaa68ef3053e3b5aab3c43f045d55968c78384aac7109420e83c2aac3066c10c455ba502156aaafc6852abb471c23a555b8a423c52aacc7f30b9d554e12e9552a40318c428350278a06126425786ba9cbf110490041ab8cb62b120cbc447032e0f0c1e382630356397a0cbc447022e044412e826f243e509c0cb4e5b8892396a76cceb3204e0a9480447ed87321fb26ddc43f1b75385606e8e150a753b4e76c8ed2aaaf02acaaac4390461554e13083029e5f3cbc87c555195521814586554f8e5a00a2850c5a52141553614e82b721a1522e32b8d3e9a7310dc6064b6fa2923dba5b6cb6f16da180c69c4b6f8c0a17fc5b75469a8d22e143018d5aa8d318142ff8b8a9ddf196c32c865717c938560288e149d6f10fc1ae8dbc9d0f3adc7434ed9a9163b6414f82b51da93b66a458ed905363bba384c397073251a2148c709254e0a42aa5c0b31725034606880268f571aac3d553118dbe4c42850c39721411cce3518732aa9311542394af195d638a457852078cb619645f547ed8fda481aaa3c659162d1f863f08ff2aa8b0034005811c9cff111c73f55418cb6195c5f8553b883a2132a88cd151c523512a81c8a51bad39d636e8e74a9cb01041e44e91824e048c74854d3887210dc5db529983860b9a851c12502523a4284bc8c904890b9e33882e7048941fe05a80b117393b2e22a92da9d873b2c84b907f05320ac476150979d960ae41518ec2a0ff3b1c152907a9d973b2c83f8295055a3b0a83fd0c7052e3bba765d09720fe0a847654ee5833e063c90f4ec99dca3b2414c82b11dad3b2676482a520f93b968518ef3052e434270ac4470096013c70a4ac7958e4a6275bcee51e2a04b475b4ee5826204cc7484e87a0463a1c7594ed39dca42c485c82b91da53b96a698ee505463b7aa69c2a505424382a51c2951fe12bb632c8c4a95af2b5c57654a18cb234daa4cc449044249be8b4926f08610c5618a831120294a666018c11069a2b3a576d29918ba0d7c5764ad786d22b5aa32c7430aea5192a3ac07300d60852a38d47506d251c2a3acac906a22b3aa38c3531821276e06a89da958f51c45fe8357158d51c61a5836315915006338845527f31a0c46482469417116c505535588a63dbc60646b388ae4d52168c6b305a14fa632c86571a9d4de6338845527d14afe326855a95af0d441ae8ad6a56b10dc57451d7a3ae11d259bc35706c62cda2efc66f0bbd39ce00a8e72a5330d4c1a48adca50b19ac6e7527da9e649ac71451b182164fd28b9c017001606d2176c45b043a0bb2124c67303860922793c7e9293136fe28580d70aee46ca6bacdd7117e3dba60cc10b134d0bbe20e884885d702ec3988dbe84db342c230826d1aea4634136831708c22354177884906860bac2008c1907d234aa60cd18d11aa455480542eb8fee53940ec833518320d541758fa908fa3e9a175c7f70912206419a81d91f4a0bac7d8939d05323e8a74cc45b1af90bbe8c68cd9238209b418b8c5708b6118442487f70ea634a417783e907264d5448188f5196632946bac4431ae932ce1a48cb29a13088c479824c99a70df48c44cb385860c7a619c1b11efd2ca66e1939d148b48d429d446b8c52465c10c409d88d6027218bc45f1add0bb68a388fd1212090418b83d884db2c7c0b1c16304da11945ad828b023e11941c694a3250909b60b1811f231a0e34522416384da111423093a102c5059e91a931d0469058e230826d088a122c230918d04da111442491c1023e0e24594816308021fdc0b3834310320f2c175c33505d63eec7d8878b1f65058e1108f2705da08d40b18430983332ac60c8cb31cca334a19ac3351865314e22c953a971b) (q (ReplayFast.packedGroup 6 0xa547ac49fd8e3e20e24fcc461108d27d638f87c893d311741bc84848a431b2429049e38c56574a4eed07b210e0a7476349d1a1620a6487049cd85063e924e2ce7723d5270684a90a9053e42124dfd5e50b4d225605581548d97147428d8f188d6b216434845fb88aa561a2dac37d0b69176622984728043110c01045b588864cda010c371266d004e009862b0041126e822955b20a90bae21f82ea8933459c12341a9888a4ebc415932e804b11142424021aba6004e0098a96803707bc7bc4013804206a4233801304a2006c01281da890f196c86c41d7a3d64524a0841a98c361b2a010c01303ae278c00981a9004a006c0ea848714e2571401083f91f510086010882d1056126c24c857d09fd075e00981a90b6a009400d81d5090e075a24fc4392b51121e24d849f100a17ea0ebc9e32b8a075cae38a9c83af009400d81d71f7506a6503885b231a004c4f181a908b258120d4c671239a1fdc42d8461068606a4466890110fa4e9c2438603037a178c6b68635149a5624a3389e914a6088498f448794ae519c52141a9a3a635f452b40218026281c33886b5004206a4230885b238247341a1854b0fee121c22d85d9137e27044e291d30376180c6c691470c6a2252243c1a9239a1fdc42d918d08c20d0c35a8a070ce2004c24389d11456289c8a38603037a11644b4867f0c6a36322ecc6b50ce203cc22d8247228e25a400d802503aa126c6d88f471e72458c32a867f0bb227744fe8a5683531ad40d48a708d6b157401041a9835216d454e41a9939a2144503836f0d5206a44fa46a98cb610e4ad141a9940e214433a867104421aa421a8a4d0352578c54246a990a20dbc5c395a2802716d40098a9c8a2f5634a79448788c246344fc40139d02585454786a90bfe004c538885106d61ad2009c5ab0c62145c012801308c2121cad895ee890f10042309615151e17fc337851713ea196c2da95c3139a19fc4b4896b228e2294b0b93f7296a11045128a07090e39141b88a388d5318c4b0a8a8f0cde145c4fa865b1d0216d435480130932127c5428e23149a09f45438a712bae29f433491952ab205bc50394cb117a451c7148a6294fb100453e8e83117a451c88c55d78802126c00d8499012a4d3c2828377236a511a88cc4012c2a2a3c8c68a632b2238a45034e83887a532c492816f2bda2732543c49f10a20dac5434e818a2e18c4b0a849f109e216c4fa8a8f14e219bc1b586b50bfe575c5428a4d150f0fcc23a89151236229449e91351b8205bca678a7c8d6b5854547866f0a2e27d421c865b239211445314517ac0616d454e849d2c2a145c4278a8f14e229f43378dc106d6578228bc49d150e18c4b0a85b50d6a1aa424c8a7110a21d1cb038a8f150a29f433785ff0b363a0474191192252145c6f1561793ea53cc52651f38386529a24ec4612c2d008624d801b093a00848f98552ac3703ac4098e5cac3320a440b8d68ac2f216c9c956158c3e1b2ab09c93b12dd584630188c923d557d623295f4ac1f0d747b7560da38e11c2a81d50312d555661119162835306a4aac560b88ce0d0ab04d1471c51265e32d8996ac0f196453e560588b6289a889c17d2b41436633f89530b4d42be857911305264362464c8c90cfd580e110866d22c5580622d9588abff06fcad4552787e2099c1c995269703116c5c04e238fe618a47114a87833a18a454355fd88a611b2afdc26706ba421a9a0c383268157e61419012abef035472d4f839f063e12afac7630681556624c849f0cd65562798c3ef1e6157ce33680d504792a1e24c849f150d57c641285cca787119c9f950838cda4f0a767d09121060a7476755ef880257b604a8218917f22fc11755eb88be4e82af4c38309154e9e1fe93a6abcf375caf2c9530d09578e54b89cd0cae15941b786832bc325d448e8d8b14c5577e7608297203557762b28682abb70254ab055d983721a1aaebd5d9150a17fcaeb55d989321fcc2e681a313c6180caebc6cb151d04de0dc81e3049a03b409b55d58cca15cc34655d38af226eaae8c54b0d25573e3fa883aa1a30aac14990d0ab9b0fec72f55cb87064d42ae4c6670d1d4a462219290ab8f214453855c594c627f60dd81bf13f955be33884592add570e54e856513995706231914eab7f0dbc23a54e784b2096c43949f9944e27e442d8e29068628aaa56c44129cd1b2e24d849f0d9516d624d849d0af616d2990c0b32641527e460894b0b6d462e220848aa08f147c82345b58ec2154a255c5b50955412601f918a9f5705247b64f4ba04a3ae40938f4a92e71b244b94f879f5e3eb433d8fba9e933d2c7a4867b1ea9175e2eb8fab0bb6413a2ebc5d90bae3ee27c1d0491f0616bc7c350498b6616c4824526da4da52b24b8c03d09511c1e3838970a40b481434c46bf8d7e1c4ca4f8696933b01a43e79263133a1f8a251c4a3230225fc9804f9580da3e525c4c063024a2e22adec063254925ce01b8972800325fc4be918123d20002addc1ed1ec545f68be867eab7349b46e955b7a9c206ca965c04d259547c624d91f0ab6b1ddc34b55b3900e17ca363c1f30c11128e36385af0a36128aad8c1af276e06d2a73c86507fa539aad7cb210e622c5a263c4450469000628d86c9098e000425352e58cd24b942e755ad95ce0d7458855ab8e520ac41528fee85db115421a839308da) (ReplayFast.packedGroup 6 0xf5c1e790b09ccf43a41e78fda9bdb097c12e90952b3e43aa074c46101d1122e2c38e6688ff122c51042d987fa1212074c25f04ba3b6c0748ea114420b64220844508fe37b441291e69bdb097c12e91e71f1a097441784f51dd2277c52485cd13ce27ba23fcea105b211fc9a742d994423b6c1308263086209746f282d91bd93e360088023041206b27bdc25f04ba42ba750ca2101d2121422284411db61234432825d04be26d439680110046007c27a84fb14be3a8429d80e1012a06b44ef825d14923dec4f84ea184ba3b6413383e915320d84843448b95321cc453c40e981d23a842454f8385063f12750c44508823a827bdc1791dd13a86750934f149227c40bc89de9d430044011934f035a288412f825d1492099c7c78f8d053a3a82774cf7f05b23dea245c48b01d3097c130826304ba3ba407484309dd311fc767c25f04ba511a75ececf1d7a42f414b8ee88ad315a483e49c184be09744e04edf9dbe0a5c8584edb84ba097c8f386b70d563e0c7fd8edb20513fee35b86ab04be0a4c76d90129f07097412f91e70d6e1aac7ff8edb8e3e1d224e9c26104c6110caa9954f08611fd635586b90fea274a75ec2a905263b6a4e9cebd1f05273e4e789d29d7b097c12e944704ba097c394882f1d7a400c2d98ffa9d7b097c8079017052e3af2807c25f04ba16cc394882f201e0a5c75c4f8384be09747be8f7b052e3a7a2b9c6650ae5273e0c189ce8fcf18ac6c786b70d56098412e87e70e8e0c220a2c4430022098412e801f06fe0514aa949ef82f227ba2adc62b271a1aac008920f0cc6199c011855b002206b435586b90fea56ac54089e71f0556ae2ad89dea84f097c12e87288ab718bc2ad884f284d156e42c855a8e5356ac3949011052e3ff22adc62f0d26097c12e900720360a6414b906709f63b022a1c5430ab527d62c889f4ac472164b0555ff8c0257fa4f3c17b02fa279ab10c673037a4e9ab0fc36f08d954661f483f3149d528e21e951887870044011826304ba0f0c1e087f3035d3a6e74d94a2ac3b097c12e8f0b1e1a0a54788561782423b02765cecb08e9585635b86ab0e9154a623e9168a947097c12e8f039fe6402c149901c9d37097c12e94a320113a561c995289d270f9c7324e8f87e611b2096ce931d2a3a3c74d812d1e0556bead78ae89b0b0db409e43418682361419d5613802a002c0715607899a17726c8cd910489575e00a800b2bad5816229834b1ae94b7e22a835725be55c2b01c859100a185caadc845271a1a4c323955aabdf15dc4d655e58cb21584ad155e3837a180c17355e18216093aaefc46302120932a28c46328a1575e8cc8103049d47163b991c4aba7180c34045738ae61a42ae3c0fd0025563e2228667262e563c23b4db9a29e51ec6dc55c58cde4be2ae1c5a503a217daad8c6031b311a2e2fc85f70a8e191c345558f97ae011c30555898ce255c2ac2c0b111c64fdaa17c439016250bcabc555f87ea4e9a2fac4cd0be94ec616380c702264ec2a6ac50b29a9556e2a385f2aab3218423088489b5f172c6d785c683ff07fc45c8470a98306e4a4cd1470d0d52262ce92488a47584c2915451a29e004c128542ba31a32d2a13c5790d254e9e22a9387a982091285fc1bd28a10f4e3b687670d750f3e1e983cf217d3f0e7ed83d11f854dfe049808d004d4df63a3874905fa476a583d157249112a63768b06806f00dc2544047813e011c0095357a29e107411d53379b864c4429d497186c63fd49f246d18da216c44b8532f8e4a1c0c35d531fa0ae3d4c0948ebea26f04d489b8230a5f3195c34052cd8962036c29c52a38ae618ac906458d8cca163434850978ce2425c33f515190a20b9a288c5110ece155a197c705065d004e0099150a4df004cac2400d8026003273fc0131cfd1cae009872aa4ab004ca1341978026065a772c0131dc9491e009926ea43f004ca4c520380264be2793c0131e4d4236009908ca333004c96651978026522272ac0131ca945ae00993568eb7004c3ad498d80262632780c0131e01264e0098992a2c7004c95151538026487a08ac01302291de60098778a233004c92a4875802621d26dcc0131b712d960098b6490f7004c43d4d858026361286cc013270d074e00981d2a18f004c8cb473f80261cfa82ac01323314116009937c9bf7004c6fd430b80260c2a815c01324051aee00986ba804f004c013424b80f2092c8d04f79828208ea7acc91d1e8f0f9ca774ed999f631dc3988d0c9d8f20741e14ebb808201b40b081db248e06ca3d8c6d30f621d22370c6e1106d3ac6a9c89149d23115421c865b04622294748942a83af0fd40eb460f8b3a183c2e3422d82f608b2741c36f0aca472a740c42b08420f02171c26705c5034600980c501a1350600980cd22a52dc67d48eb503c63e025b6cb6d1a7635043008b70970f15f42844a9d9db22a7475d829d20212a7615b829f1d612a5e1f9835d08e92a3e1b48474950f081441c4a85886a4dfa53ec3631edd29c62b2836f2abd298e2b2868494af45ac4b54a53886a0fd4238431581da0c52526c36d010a04ea18ac3152055290e22f95a6947316544fa4a2b837655ba513c43f29352896512908f21320acc7664a25944a3bc415490e2944b563c1538ee6940f3b4414b82b121a92746aef9006936b26d44e882a705560a4c86349d193a2))) (q (ReplayFast.packedGroup 6 0x25fe26f904e92fb137482747b3905e41723abc2b91d7d12a68fb906f0dd641041579005051a41ac3bb875709e6139c27c904b209e415c000c00109511d5e1579005051a41ac8fb906f0e4613bcace8dc30f66415c78e82d312fe147c4c395b48e474174387904b0e46413c27f86ed029a1d5c80c91f720de3d6c82082af200a0a3483587b312fe25f48c091e924a613247c48f951f713d6e8fb906f0dda3d6c0208f8924a624848f492752c1b3d4c1968e6c9eb73d6c7b081e104123ee47b185b11f111d5e3768299054640148208043051a123c7b0906b20e63ee42d784c91ec624bc0f391811f1225cc1db8f1d05ea3d72391c4e320ae1c8c80c86ef05320a8c8029041051a123c83584a320e51c8e03886c323ee4b44837830d0f021bac53a87131e3a25fc4be897b230217c492987571f121c8c104906b20820bfc1579004abd701cc03b85d6aba3167c4c754f58e3a53d2ae3c00f0016076aad5c96724ba374aacfc225208a10baaadc5a712a656c2aa7c439239154b62ae9456a98b1fcc64d4fa18872244c48a9147114a1a1c0f3822e9ddb3e840f18eec8e570d2c395535f9b424d7a76ac3471da90bbe177855a891719a424549f590c627d2966c66d2599075e21a81d6845b197c11652c1888257aa255c03b095537fe3388dfe9f2b01047ca43258db20c92726c73d1c993d3622b8f4ca44f115c9134d25a8f634923fec91b0ff90f8e22b83e28a53101c2944dcb8076372a865ce7325811cae22990ca8e131d6c395442d885a1c2252cc43514b1500e21a9402a8cf118ca624b838c522e0a8fcc3ff23f1479622c946690eb215c43a49b18aee1a944d88227044a135c068802709764792a2fc19d1e0942be22a8a7c9f33118442d83429e830944ae389a69c7f0b1c71f4a1d869a40023d1c7f723990f0e5d98dc31c450c56b068680862310746b74145943a42bcaa78443068e554c130825d0602051406980df0d6e1aac3a38a3504be0d1ca2f845f2a5a0c443d183151e810c4680d83111ea905167cc8145146905c6130826308c210c20a2c347088605140b8844326a60ff41e14f99946a3e640a2c14513920d6c54c4f9993e229241a3844304be0044011817126a621944ef81ad02f2297c1418f98aa9f42bca99ca6d06a228d2a2fc72d005245a2857d45f14da42bc50e545fa8be2872a8cc4650861517e1b49381139128761a380e9141e0dac1a88a1d0c1e2822886c25f203609748038313063640c47aa8143052e3b0280ac1c31f753d461998a6c82e31adc355826104ba0c040b895529087097c80d884320293d067a883131e81435633095748feb004401187f49383097c4e090d521820a6488650d585260aac86a536d84be097441591e69dab097c12e89dd05260aa476a49d393a603a296dc4552a6638a2967c7f71d251fd60da87f4824b10e422a86710d5211cc09292daa52710e40c192ea8c1f097c130860ea2730f9c6de4f1784be097478b8f0aa15f11741b889d2a0fb10e49754f2d86ae4002794c8a512d6370251ec43d124928eea8c8a3d07da28ea790c25f04ba3c8479482951e592c1e2668b06a0c7158c89c9440a02f10d4af25001ab1203cc8b342fd883a098412e82fd0612051c30c482784be097480a90010532418a17ec2fd029a186217ec2fd104e1adc42186ab0ab24b240a884df26f9400e21c8661045d317e1278019004605442ac84cd012a076a413c1430c33097c12e87291056511a307c46526d9165e30789f108722a0452494f3114a24542cb847107ce297a307c3331526183c42789f110a22a2c5408a49153218645bf8a028c3349f452f460f909e13644288805247e2a6226cca9306670ccc30b84d90c320ccc4f8855b0786107421184470c1e213c1a1460f9442165c21c860f08e635d448a8a79114a1a94413460f86ba288226ccc5f09b1165e2288a5e89b30f944f8843914be114426c846d06d60da454c8597139113662ad8619066627c448a88a5104e198c3f9860f259e13643464c5f900a0cca413ca81293a277a30cc3330c322164402955a85df21643178c5f05de209a62fc011004609743178623035e400a413c3c30022008c131825d0c46209c62f500f8792209c1e05003903620341e34fdd8c5e5742199c55b151627c4199844713b2280c7ee9003117a451c7148a5ea00729e433084390d6e1aac130825d288208c44e480ab06120c041c087469fbb0ccc22389d91406115454589f10872098412e8fdd01ae0c041a38a5f1ff7517c7144fdd86664a4c54c844713b2280c22a8a8b13e210e44e4836f0b1a277c8f59147122611b41f78a5e8b1b21643178d8e86673f74510858d13e221641998a5f13be11443178d751b1e29e27eeca21151627c44278fdd13be18bc52f8d8f14f2375c45e91471c52280c07595d1134d3f76427833383c228842c68a8b13e2006401181db14be0ccc0df8fa68b1b0d941a58a99279e28d2199ca5f07de1144510843908d20d1c2368dbd122629e48a391eb140603ac127858d06663a2c1c54fdb8cca1a327e7c85d16fd3f0e40294888b17218c2c54f8f9fba0f5c88a4ee98752292276dc67123a53a861a5846c93b3088c4ec4a3f887252a4a4e49ef903635a24f3c60525f127662339168939f279c4e789d893cf279c4f78a3e9ccf114c8e443cf9cce0f3c7e18fce879f) (q (ReplayFast.packedGroup 6 0x4b8417f87b50f4a0bdc7c48f1d073e0ee42d881f120e617346e98927125622b44478005010e02c408f8b4107f60e3a02ec7b300b300bc27640578a9247f4827402fa13e3afc02b9005005e0ab4820402f80ae401403f909f1d7e00bc7c492d300ce20bc4128fb9124e4174839815d115a1f3202bc057213e3afc02c902f024e3d4c03a926680b3015c84f8ebf24f245fc7a981211e39015e02c807f213e3afc016904b005e3e2401d805d24f23d4c02b8087111a46a427b84e120ba413c2d8959b234e3ee43ef906e80bb01fc84f8ebf005a412c0178f89007640bc02e8f5300ae47d404c902e80bb016403f909f1d7e00b4825802f1f1200ec2a4904f00ba021c44491810133427c75f80670566410202cd09f1d7e026402c904108f200bc7c4802d2096427c75f90570132016482082ad200a01fc01d927922fe3d4c78e80570136147404388892302224c25380bd0d36372a04cd0571d7e04cc98f9279205d016684f8ebf25a63ee402c802d209601fc0178f890076021c44491811ba6026203fd09f1d7e00bc7c481e325a63ee201ec4fd20b900be37f802f06323afa017c07f005e13dc2708f5b20b900be017803d049613ec75f424b805a412c9698fb900ce249c8d4882f104a417483981eb0b5e1822033c02d209620bc412905d24d241ca01ec02d209600bc9709005007a4b4c7dc807f1d7e13f482e84e9209e019c262892f2302496404cc82520e501fe01792e1200a415c016904b007a4b4c7dc882b105e41dc412905d0cf641cc0f592c2805f1bfc145909f1d7e410470682ad05664014817804d213a372419583b322bd00b60178ebf005a13d4832402d805e3afc2778289005a01fc80282ab205e026435e9018813301fc4bf402d80fe40140178ebf055640bc016804f00d60a640a19019012e0824254407f805a01fc97f907280ff0a2482786ed005e3afc279905d00fe3ee42648935130613bc82b930326021e6483588db205d01fe372802f1d7e0a2482786ed005a013c706816100da08048d6809900fe406404b827b04fa4c1408f902b076610c41258e6d1ea60c346da407f805a0a8c03f9040851300bc26f8ebe805f00b41449065005e4014970904109d63ee496984ed85424062275c02d05124194278905d005e4014970904103ea02040dc8217054240649338075125a11e6159902e805f0a24832897d005e0a2483284f120ba02041548297205e406493c92d31ea613b47dc931f03d6261c4d54289851200b435f85c309d64174152901912b6413c37686e508f24b2c97d8079208216acadd8fb88b871afc152901912b61c3c040802d0a0e0ac42e192fb20091afe01684af05624014965870488f311e415b902e88f300b40278e0d05720ac4820923920090a26158900480ff1b94965402d805a410423c807f20ca13cc3ab40518dda221c827402d88f20a248178f891c1a1afc80c84f31d7e2624016900500a21b944ad92391c5a413c03a80791e3a3d4c7dc832f0242078c557498988f213cc75f807f056241924bfc29920091afe23c807f20ca0a942798ebe88f301fc83284791d7e1afc827895b054a4062498c2b11d7d221e37786eb203241bc03e89ae8d7f11e475f807f20ca1afc382c2b920811afe03f90650dda3e2482e84791d7e0a248178e0d056240140288d9f20e616cc7b282a51f72406403c923888f3417423c900509be413c03f90650dda1b14144902f055e410435f893513061c4c14c901923ee41bc3c088868d7f01fc83286ed008a0a2481784c91f723d840a195bd1ea511e64bf8289205e0a3483586e51c5a3c7423c804504f60b4c03f906509de415c3c686ed0d7d11e628f8886851301fc8328931200a11e44c8904f0dda0a242e984ef20ae1e644c484c2851311e4279899108f224c480280510e0a3d4c03f84ef20ae41943cc904f20ba1bb41448fb90992262649a8983260641cc2478988851341941448f6113110a261448989856a4102144c205051226224c8c4df08f311e475f493180fe0aac832470580fe419438282ab20091c1603f906508f23afc4cf806f12b646dc827870500c641bc952856f12623c744c882ff1b8e41aa4cfc07f20ca262614f9018910f13bc82b447980fe0adc832407f92fa49d423c8f5300c601fc8178f890256221a34bc6990d2e26244cf4887898213d42788ebf20ba00b414e81f12032021c44391e9098a3d6e96985d680ff13c403f4aafa34e41ba03fc07f09ea3afa03fd05d08f23e2401681f100fe13b47a98081263e25f44d5c057010e221c8f491fd234e4064930906e80ff3e2482e81f1005a11e47a98057010201fc7dc807b00f2413c80c84ed263e499203fcf8920ba07c401684790372020482e898709ba01fa4c3cf5300ae020403e84ed209e175c98f89aa925b020482e8f5322fe3c7409084dd0bf2175c55784ed02a111e67c48f5b001601cc035807700ea3ee475f904f2032078c0168987200a0a74817909d1b9213c482e95eb08f224b446b4f5ba4a63d6c80284dd209e499c80c80511f1213d475f802d03e25894817909d1b9249ec23cd17f1e3a016c70682a1010e410408f812f0f7a11e482b562589ea3afc93395b5853a40627adcf5b203249e481784f505523afaacec33920dd49d627690568f671ecc820525389e241727adc29920ca261e27a82971d7d) (ReplayFast.packedGroup 6 0x92e5368851153108361f683f913a9056e110844b22d104be325916882331d849f3402b8232215c8c68119139228d435b86b10d56006401186b916fe4f54501802b03be2a2c52f80f303863ce208cc11915310486315938c823327241a3811914da04bc232815b041a27c426c84390cb61594ad18120841b0464536812f08ca056c1a386b70d560044130801904ba007c110921f22d22924219844b0e92288452f845107260f9c2378915041a390481e8ff31be237d416a420d9c1e401c70982d520d9056e00882610032007c4288a9309b2487c2ad412f82320e32090d18f140504664e486b70d621aac35c84610242110c1b889d9146a00ac50180f30231048623089c902422a4c2b2834704be09745108389025e280c3388a5f08b2056c0768d83231a0204241944682b7097c1309480825f088c0b889a7088a03b44cb89f082430484093c221088a05c2090c121109e27c44e48011003e049c51080e1071202c422e8d972a525872093c4430fcd04864e488671c2204842218170824327c4008801f144203840588f1e823336c48b441138c5a4e3205ec25f04ba0a0c1f4907a811b097c12e861913a101fe12f825d1ffe404c7a78299063641843d6906880b7098412e844b0611016612f825d13ba3b5476f403d8e3e1674309803d249101467938050807b023402d94db007a0dd43098765100220542bd807f00b21f0204ccf552c2e3c7a046c765007a016c30994db06ea01d4400808d29ea15ec3e087ab22d502363df943480b700f41ba8379231e1d94196811906520cc402d871f04ba023417c8de4811b008c13186a5086215ec03f84cd0b3a184c2f99359242220240ea8b832812113203fc7ab0f81016e266805a809b370c02685cc80b70464089803d0c26463c03e953d26b2016c03f8f270d7612cc2e6407f8eca467c47b405ba18e468201ec765007a043402d403d8b3a184c19f895b007a4d6203ec59d0c261354ad940758c265222033ca9d105640c4760829d2035016e2bd805a80bb198c9b7405b8eca167430984cd24921c7c6ca935924221f247ca88091c3901662ce92c9280a45aa02bc92527ee325a028c66b20aa387201ec95b2a9900ee1b882c728cd00de9b992af108900d63e487250f9500c64319330805f14746ea925d12cd00b60ae805f10d1001602f809b10e100060029065005a0004835802f20de00c475f80370f061e04817905709f21c8a018c031203200148328e0d056e0ae4158902f208200d48024037800241ac0189019000a4194016904b00de00dc80282ab055e40bc820872309ce13e4106904f20ae25ec78e8b892c1900de000906b00624064037802f20de00148328e0d051a0bfc36f8043262240bc78e827d236e0ad43859041209e0bc42b78e6d066e3d4a018c00520ca0a9414c829f1d7e4014146902e805f0014832802f205e00c480c82a505323afc1469004806300bc817800520ca383401d803523ee24c4802402f800a419415b829f1d7e4ae480c4001800a4194016904b006240bc15b829f05560ad43c78ebf2032401482080011e3a181c290959d1ea50006247907300de0014832802d20964ae483786eb0002413c27184e7005e415a000c00520ca1bac016904b0002415c27c8fab20ba078410285af1ec63ee2000c00520ca1bac0168001209500c6016904b000a4194361803120320a9414c82a31d7e401482087230086123c10684e709f225e4839904f20ae3d4c3c6851b2b7a2e244978f1d23020bd491a84ab076e3e22018c02d2096001483286c3007600dc018900505623afc391806f23ee08344bd84f920de3c7482b877714e900de01d802d2096001483286c31c1a00dc4d7906f0dd61ddc91c80491e3a1abc4b9403b800a419482084a90ead00de0029065005a412c706800b00ea01bc03e8f531d7e413c15c904100760bd478e832f006e25ca01dc2f304ee09ec1d786a3064e0a2a01ac6df05ee368c13c800b076a4772018c00500a24192017c4a320b90016017901900624014149902f000a3afc01d8f89007a0824016904b09f613a482b904f23fa24bc936918120d6375401a85151e3a051c79d403d80624014017803d203100ee01790190062401401d803d852a410201dc031200a00b4825882f20ba1b4449389a10b62209483983a90d3100de360906e8063001475f803d000a3afc274904f005e4064016904b00624b8424780591f1100c601885fd000a3afc274904f262609740179019005a412c820803b0ba617e446b892f126646048d480571f124bfc0b08f9520e6411436685af006e3c7202bc5b10d8d00ee0028ebf09f600bc80c84e9209e00b482580571f1200ec02cd5b920e500ee82081f320ae00bc80c803b053640ba01dc02d209616c401d80051d7e45fc14686cb02b619ec40e907680af41040179019000a3afc274904f0dee00b482592ff20e616bcadd86511f7100c60028ebf0bfa13a48278325073e00bc80c802d209601b40468fb90bae17e48fe892f11564a3c7c492e11eae4102002c031000a40ba018c02f2b690016017901900b2410400292e1052e4012002c02f20320174016904b000a41ac3648f89261a24848f4805b052e40148bf8f1d006207c4495888f010e04847a9812f00ae415a002c05d0bfa0164820802f2032016c016904b00620a5c14e9005205e)))) (q (q (ReplayFast.packedGroup 6 0x8d4014c41d04a1008e1ae8144803300ac00c80e90886554c396802902e10066536803900460d740a280650ab60ccc00882610032007c232921e80cb00ac17e4039aa66008e01c8023035e01941ff855b064906be0158e9a804700e4015825f04ba06bc6f689b50e3e008c1794209841a082452741af8072019419280238022008c315868f264a199c0d7432580560bcc91f88191c09092e015825f04ba4224859829521b908261f889d680cb00ac12f825d1dd60194104840280cb0eec1cf83e50056097c12e909521822704775898b1ef61b3c41784f509d2445488390f121ea16bc4ce40398056097c00c802304ba00e4032824b05e60c9c20e834303be076c6b48325040a206476243258056097c12e89b510160f1c51d9087064a3e6a193c019004627649ea81de8497019400c80230ab6092c1ff81db0c2e57247a8424b8ab600ac12f826304ba26d41e083c7083a202c424406584ba097c01591e70056097c032882f102e0c9a032c02b04be09740328f9d211642dc7e88297052a3b8c86f882509ea13a488190ed21e656ac40c910480cb00ac7bf802b04ba092c7de832900ca2094848406583ce057440c825d0056097c83c806525ee424c37a87cf11650ca612e802b210e0ca41e39091074e2922125c24b06520c9612e83c71dd20c92194c02b04be202c193c3cf14bd0c96015825f217a0a54873424b8056097c12e824b064a0c9c4128ebc864f0ea44ef83ff14910c960f381f11d51092e01c84f504961f742d985cd1501092e27a802b104a1c7c7ec90ef0496079c30640398056097c12e8f9f212a27046f68eeb0072209440c882f1ef6445488383a90b661b3c3e787e3134624a427a925921e10c264028e5c85fb183c17942ef8b12056213ec02b04c2097494580e884f320bc394412f8892276a046d1d3229244ca02dc2831f9900be21a92da805700ac35b86ab005e023402d87470e9215dc1be82ee80b702343d3802b0b060e0402d802f109e1adc355874f0a5e14cc28580230d7240fc91f81190aa610a42a685ef04f10236015808d0b060c22046c27d005e00ac179837706fa049c510808d05fa2a62046c02b00b615dc09789ad028e050425680230d72581c2d4808d0a5504be017827d05e61184097847d1d9e00ac2bb805b0286137c917427d80b600bc427802b0d560044907934a80b700ac02d858304fa0c26017884f0ec247fa17cc6cb1e2502f61f98eb680b709f4017802b00b615dc285807f271614dc29d82ef0c96051c0b884410fea2a0202dc27d005e00ac02d82ef06ee0df417c8441088a11f451082fd1462291c52d826701790bf653c8a3505d627c2177c84f05e61a4c9d182ee85f300ac1be847f1c0e05c213ec02b0d6e1aac34a827c85e7092c549427d805609f41c0837d005e1adc35582f30e8e092c3328a9284fb1adc355874f005609f40a0853502320bce35b86ab26f909f601586b70d560bcc0a1827d0e9d0bce35b86ab04be09743a487b50e510b7605d93451bad09f635b86ab23b64b243d3874884f347542d4415b81aa19b40859356811b097c12e8de91bca0a5c6b8407f8aee0354a2d402f80fe00ac35b86ab005e09f40a3808d06fa120423d8749025e57bc23f8e0722d10236015827d028e02341798278811b01fc017827d011a056c13c42d589361b2c8234279805609f40a1807f04f20e1a0adc02b05fa098c35886ab0d7239fc8b482fb0ab600ac0a1815b029a097c008802304ba28ec3f09037103a20a427a8095035a0b72046c02b04fa051c0a1814d005e01fc35886ab04be004435c826304ba120c41582d504f202341c382f322d239fc17d8f8d1042156c416919b05ba137c95d9157245e172c25f42dda15617342cb82dc85e7098412e8423145d0b765358a690abe299216ac48302b709e4046815b070d0236015847b011909f630c802e811b0bf41c3402f8056097c12e805b05aa00ba02dc57d005500be12f825d13a200bc285802b0286016c27a84e9257614e2017c07f0d6e1aac3a3802e80b7097c12e8288805f097c12e802f05ba13d4144402f805e016c12e82610612111c046802b04be09740a1827d05130bfc803427d8022008c04a84e909fa06b495d91571f1617244e7402f80fe00ac35b86ab0032008c16e814d0286051c1798289012a13a427e84f52576476c3a5827d052a262c58381db08fe449c79b911b223a41ac0178fec85130bcc17c828885ff419c14c901a85131adc355874b05110be6917961509be14ea179c25d200d0b7612e825f13a10b560a389d0851309f414c91231e6a0b54896427d84be0bca03fc02b06f628d403f802b04be097480d9007221a0a6483887ad20cd01fe13e82890056160c1c1838106f60d1c12f825d0f5e1edc3dd92c901f6156417c81472bde3c5c413919b1e7e0bfc192832706520cac03f831b0a3e3fbc16e8a12865728246ba8a288653114c22a89f6864f00ac1bd89ed13ca147c03f4325941e27ac05d8a6485ff097c008802304ba08ec11b84df0892139c19289990b8e208417f432584be097410482ff94761f8217cc7bb284d09f60158d6f0512160c12e827d028e317c3a987af0f5a210c803829920cd0bce86b90cf1e560b5616e851f14250a365038ed1210a0a9485442898056050c13ec25f04ba27443dd872884f3097c13084652901) (q (ReplayFast.packedGroup 6 0x37dc083866083232144531412993e604a40c8833309e2124424b89cb14f62a542b0866f0cb2181c0b7819d15064ab42db460789e22a5432c866f0ac2124424a86070cfe25ac49c8525016a288c22582348c0f13c454a86590cde158424884950d710cce0948607066606640c68a0509b6269a1e7c4db049d0cce50283cf019a030419943cf862208d2199c30b2bc1064609484f10cda06446ce80d50476420c9a4841d152a0ccc1e744e3a6ae136e08180fd003d0f3e1e78a04866719bc0b784910926087454184e31bf237f426d8e02832304a43038333140a067411c934903210cce35e866f0c0e281454189cb1352195c8a093491496288c21d8a610c9629bc1b1845107ce4724a82884f1226119c19988ef11fa3d3451b464ba692183622f825e8c0f1af4337856994c2107e24b84930c950936ac4929b146d06469eb841f01920644185801f083a18a48d2824c89c7124424b84950cae1832209c30b24bd04a609489e08817125c24a821d1bc507e624b84950d0207e44b4840d08162432094c129037a06e492f8a048487090c4c741f9892e125418a8413082a378a094c6bd03f2138c4f98129140a213c35844e383f2138c35e89f3025215a2294c52907b915a64278493092e19bc2f08955120e29bc5418a051b9a35a4525950f14c107e635e8493092e19bc2f0887d12da1a142ae86810cb2138c4f9822102522a0c5028a7b03f2272c2b28a9b0ec2142c4c7927f259a090e2d0824a83f31a544d341298926125c33785e110fa25b44aa88bb11a608743038245082a15a432a89f3048a116c2278243025229bc979816f03f60f940128a3706ee272a094ca6f25e611140b781f903f604a41f287110d091b0603292828d7f05bc0d3819503f606e4130469582061a5235ec4f115291aee502831713951ae6055852512724ada358d2c10139138e27186b08d6f0e0c8c446b189e2125c2498a95140a19bc35892f912d225342f081b924bd1ac62788a950cae124424b8493109e35a43fb85df129e25544a489070b6e05f452592c114de214454d9425146e29840df83ef0d5f0a0c1ef44e389e2125c24a821d0ce606f4271895510fa234c1228415121e195c54a44a3892e124c25145bd8cce4bcc11091c30a8a16f2355c1bd1b191a6e28680228ad3125c24985688d2b03f403290828b93142c8d5859d044e08942e481cf0d23135c9ac45c9828a007c25d85c88cc312ec00f464b838638a443785e08c5b4d2430cc46704bd0ea6225913f018e11dc06c83a88947128c97e460f93c22a343038a048c1b45dc2db46078ce6138c43791ea8bdf063419245d7940a172e2338d6f1395171e1b7944c8b87133492488110a0d13c627885b18b26146a2d7c951123513c62bc84f08b3f06fc52c454d8cce112c89f84f3808e11da278c62b09e248344f944f1939618ac34984f30c5613c47ed8a7a89e315342b184f08b2f124424b865f02f6527ca4e456f8e5a1f022b4c4a3129e1782279c57909e5156e33386908a9b124424a94410cc24c8229bc91d0bf514d610e8497092a191446982448a674a0476e452f900a4922290c3572899146e31589ba89e7486c53744f190c62a6a277c0ed229513b604a815089d7025410a44e3892e124c0de85e089c343442b444df86a6330226cc1f7163d1326059957101e60d6c8b344ab86b2214435444a992a628f2253c21f251a3a52251c495092e242a247d4a9045505c625686270cd20674723817125ce16842cf80e901920ed438b850885f31c7c2c3850885ab0b5417c448b831a0cfa240c4372b0511fe1ab91ca88fb007c0d681b3018e2cc223cc44b0475108e2b293ee827f04fc7b640518db61c9c0114011802201421fdc0112b3d0f4e00889b0879f00447a040478022011a1dcc0112bad0ed6008937e8767004499743af80220f4a1d4c01128a10e9e0088db887130044ac7433f80223502068c01101a10cde0088706802700440094333802249ba006c01100190cc60088708865f0044813432d80223b92195c01124050ca60088f26864f00448f8432580224232185c01123310bf6008919685e7004472a427d80221d6a131c011131909860088f0084bf00444c9425d8022458a125c01122a504560088114841b004443a4209802221ea0e9c01121b106be00881d2828b004486340e980221cfa032c01120a901660089044805700446fd402780220c2a011c0110d75007e0088026803311941454011805600649b680110032213c015825f04ba26d400f87a900ca082402c814500460d84535406590b6006200fc0110056097c1308065067a007c02c89d30411019601580e9003e3a6a02cc02b04be09744da8019103a20a4032805921be421c85890e909ea13a4acc90db0496049e3d0806924ba498a074c02b04be09744da8019103a558c22e8a3b1e050196015825f04ba26d44088018803f0064427802b028a54cc16980e8802300ac0328019109e00440118e9a802300ac12f825d00ca26d400c86b70d56004400f812701d209f4aa980d71309049e093801100ca02540158a3b00b1049e00f802b04be097403289b50032098c763401f883a00ac4e98a6c802300440938a6c80230064427806500220b4c0a281ae802300ac008801f01d2283c07089c313d60d7c0588f2082e3122c32694ce80cb0064015936c8073) (ReplayFast.packedGroup 6 0x4c658e8b8b18aa351466b867108aa0d5cac49147122625a40988ca30fea049423647f5887210d45fa8d07228237346a9946927d2158433f41319b5a04961f78d2682473a440928123026250023d9cd63272a1eca3f3c0ed23891f8e3388bf51aca328c2b28e6b27dd1f7e42d932c8f672c7472587b28f9b118442d93a08f672e2c62a8cd71aca19c42b287a88f5b06ec84b47ab8e8647423d4c0f308b602141a98d8289cf139c2ac47a590b61ac23d0d3b5235e01e4978475b88c24ee2089c667022516f699586670442470caac8861274a57242a285bd2752194a3abc0bb27a11d2e222933c8e93216c9a7416da8f2456c9d6819b0c8e031c1858251084a05b4192473f8e5a0b72187c8cb119a21cc480830e8e4f314c8e9470990921ffc13146bd87fe505a322c35908a6472a307c07903b5172e91f87610ffe2d6c0e983310e361f022cbc8592319125e8a38d7302311256430918c809b09dc984804c89270654a674491aa06370220cc37107fa397a02ec62300b9102e7ee80ea863b23f4477845106a20a0c18e4333867e3aba0fcc275282904a6094833314de10e40fc841914c20fb4a7741f983f2278409486bd0816246c49e84192b621b0c546440b83f2102a20fc2711c35102e19989e114de165c54141f9923624f420581f908ce106409486bd1506565c9f98a8c881707e43848629123624f448a88a503f20ccc20c81290d7a196c5378a8d0872555489a866f015605bc341855d29f229ec49285ca83f307e4502433383f22814230914f0832124c42d946f01d507e609486bd0cb610641998671081607e41f68a6088171af4199867114c2107c2054333866617f435e8671083204a432d8a830bfe181454689e1100a102c21c84550e4e3a0c4e58095099a15f47af92810a0e54f42a984158dae0eba199c495082a103424b8a8d0d7a19c420c81290cb61244a89840b03721c9c74186871396451c4b483331b8229ea24bc495081a17f435e8671083204a432d87491196451c4528969046208bc34180ab02de1574a7c8a7b1bae37042b0860e892b1af433881290cb6086c24b84950c8a234c39f87499c52298239fc1290436125424b86bd0cb619c432288d3151a102c34386bb8372544a307ca2313962a6c1c08e8c8bd3189c27545698fe6531a20cc4190816213c20c85e90d7a29bc2b485fd0c0617fc4f08a83080211842efd1cf0c1d15a62ef873f0ad228122efca6f1ad21fdc11f873f0d7a102c3a485df0aca1aea3a4cd690ffe119c35e85fd0c0617fc4f08a830802183a2efc1290d7a196c24b849322fa177a39fc6bd0cde102a2f4ca9b0e7e10644278e8b27aa392c91f8a6713f61fdc35e866f092e124c2f4473f883229447258a5c883310642288a6088331af442887270d7a214420c8a9b15062a342ff866f14c2107c7458a048c1f53d41314419909e1af44288419025210e454d8a8d13c229841f684a314960e4ca0687f71d2628146c98a3706a253da251c3ff29891066393841907de298220cc1e102521af432d821b092e124c54686030cde183c6b487f714c2177c25181bf12aa106448383dc8e4f4f5454d45978d7a04a430285968e4702ac39695ee8e2f15dc93f471188a244e2385c439038619cc6c846158a16390a2e4c6150b911c260e695128e0f12e425d83af04865352290c4530a41172633485c88e0b133428585710aa51bde33685890442142cb0392cd0ca6040408385a5003d175e11085710a16581c32992cd0b4a092a278c45f0bae182a094c4f102522a52375c66b0a16533c25685710b4214e496680db0496133c8ab46d188961b3e069823c8d9b23640b146cb8ae24b8a363c7f323c117a60e18e2910de17a22fcc59d2c0e142ca67804723a9148e7618ed30702370a094c9f30a4617e409440db8192036c00f45f98bfa2a0c32b86050bfe2784546840b100a4f0c9ea8a051536214429784cd1bb6168c2fc8a61037214d4ab7855f14f514d6336850b0ae2581c9668edd00e6007c1d7809f1b49148e11081290a4629ec29a86a5151914d636589e11b8a29bc2918a7b1b3a272ca2f8a2306c63884525862d140a00bc53045238d9627843668dc514de067433586590a462a6c9ea8857151a298429a867b16fe124424a8a051c52232c49c852501564f5a29acdc514de19ac0ce86cd0a462a6c530845127aa2a3442b865909221b1c50281c31c2614d2291c8510a451b363378671151a4f0c50245238abe196424884950a463704398896b144624e422591e30a491b2e2fe86031f862a32291c491092a19642af85231b811b2625685892b2614e2363c857041a12cc82646c3900a01d2188c311047105c62c381708d73420c06a866d2692063427146b7813e08448d2803f003d1a460cd90a1275a0cfc0e780890421069e2ce8195034e1a546f981af0d22007a34ac59d0cd608841279357254206ba257d53d09fe12bc13e45d7808e0942126c46110be1ada094c129049a102e5468f9914dd09362788491092e2a54546880527aa2a6c428840b03220dbc538896912d625d41f29147129224741268a0500ea2a0c32b85b702de38e44f0913314c10936278824d1529102e40284f1152a21442eb867100ea4a6c5418a370cae0d64205840d246519862d281d103264bb2325c16f2be5181e3ae8a1486671a941e98227044a))) (q (ReplayFast.packedGroup 6 0x20e09080830816110c3ad440b810604849c2840b0b2e020a27bc5c720c6115407695c118a9102e66b8b1d0242020c6a28d6508163154079811317ea13dc427862f20c6363c6a944f79a8a2c7409080831aca335c0898bf508a6171c1ed440b934e13dc427840a89ef15341edc58d1aa504e621e82308107020c9488d63163a020c6a2813913723154338845506ea0b1cafa80ed048e232c8a388a5122625a41ed8bf5087251042398d53109e1d0c6ec88d91c6e1c6c10443db98aa19c41ba8b1d1c7e354c32c85612326463209ccd63163a351466b845302723154ac4914712260f6c5fa843912f611b21edcb1d0242358c0418d4519ae04e462a83db2282354a1edd589228e25a448988cb114a19c422986590ac251043418f2d0cfe2fd442780ab07b6341c21a8e8e87b7112c2fe819b07fe1af411e8c9b0c921c7c3f58839100608240e987591c6104e6745808387b6110c04180ad88ba0dc499e40839ac62c74090813907b645045fa865b1aca159454481e119ae118427b8c550ce203ccac4900108b6360c4659147015a020c45289690d0619fc42788bb1a0e532ca7988d712b922ee38488718e3a1d1420fc7f1083d13de090890b07b704e46b18b1d1aca15946a2885109ee21c428a82d307b513de6b18d651a8a214458e81390aca13dc438cc550d5245045fa44f79aca35144288b1d0aca335c229914117ea10e4239891b127a1a142fe846720fa05bc11184f71a0e060c6ad89352ba2098e3f782630fcf0ebc43844f79a8a335c09083ff1a4e51241c692948273358c58e8d650aca04846a9897909ee31544be8cd71176341c4bf8bf5016628f446188a30fce04e24bfcb1d0242354c24e897892fb19c42b284c911b712745fa44f7a31e048458e8d5312f2358c6b2856519ae236c5fa80b324be269c69393b505064024786900d0c320bd4023854b007e1ca427b8e5d103208624bccd631aca3514428897918aa19c46e08975123a11d44bdc3ed1a4d25e63fa88510a4225645fa46a78d4e4b624b9c06d03bd259e9c2812092bf15d42e5495988ce097c4a7c44b1e8524d62e68707aba21c1a498c81f043124be1bc9350925b1114495c40113d124a6285929b0faa194a45dc3712b9921de43b88ba9243402c92d903a87c70a0c19083e30ea61fdc4fc490da4d64fda485c40110b6564246dc45f0242097c263c19901b2131a44fc3691a8921be5138d5a871305944ac412182421ad40874121963a0e246a283690242213c485889f18aa2e2c58e83891a8a04840798455109e349c1f78529837614a412087f7119e451c42288f512261d4c437452988aa0fbc0dd8241119e23348a388f51202244c294489f824239ac5c58b1d071235146a98cd708a6227c5fa84392882229448a83f908d915be2b782dc913f0484427810f0ab6119ca98884a8713043c58e838906a6125624a8cd6871304844278d53021e2c741c48c5508e2335c22e85bd121a2fd2238c4610b7a227c5fa4389a31e2f5c238860a82432c741c48d4506d20e246a288db18aa354c58e810f08aa513409048db963a043c6a983891a8a1fd4290812182422fd2395c7310e55048633381208a9b14845fa89a724be153465180b50e561cc47e78d648713354c1c488da921f0d4c66b48db98aa043c58e846110c216f45fa890d231a043c4308461163a335c1ad88da921b227c485d18d19ad227e05980f3113e2ab446dd03f1ac9227e079888f913a227c70f88a5081224921c4cb8b021e0e244478bf48753076c8658161136d04a633383a8805b04a401640058252001246bc12929fd0026094800890f304a443c4869825221a245dc12912bd1a8609486a090ef04a443b486d825221b2459c45508a6305a455c743290d224e2dd898e8f570dfc3d5449b8c5652ca16ac2d50935223e43392c1264a06c47c5817902f633f22c8c59122b11ad633285850d692236315868e911303cc09c889d113e451c49c93352ae10be6256862505f121d63128e26821f043c6b143dba4e25364649412588ae3a52087c3db024a2c745c58d451d16359408792710ee653646d48ca328fe354c3a68d2721961cc405a8f30821f049458e810f17160f6c6a28e8b1aca119c1b7885110ea112c70b891b127a06441d39468910f144ca46487b81561284292487587b6351466b8b1d024a3a2c6b2885106de1594651838b2322354c39880b50e5521c64048e5c90df395c191475f86ae114c161875f1b59210e9ff81da821f0f6c58e812504462e2c6a28bf50cb63a2c6b2856506de2144a9a8d0708ce497c4d3947b01da265c65184471086335c163810f2b8e491a421c36f0872119c5c5885108a614849758d5302f6356c28588278cd23492358c3930d650f6e3588d6285ff02141ed82fe8d634e54092885b0d62335c69391cd0fee2e2c5fa88271a0e169c1f58393117a23f4359482790b603aca248d2719ae2c745c58e4b1aca159422f83fd010a0a0c1f88f7121860614a8b47f5a31e335a3d9c65b17e911c666b8b8b163a349c0c293b528e504960928d6282630fbc73c41258f662c740988b8b18aa351433881251aca0dbc428808d1a4d049622a8671171639ac24b8ca3058e0dd4afa80ed048e451c48989690fea0494238449788aa19c421b83631ede579448984971aa520866cd8d26901715742e5c8570b95) (q (ReplayFast.packedGroup 6 0x152c3b683af131a1fc492f8e15035d0ce619c847d13a625a48a38805256606e420f49d3819652144c249a18aca15845f44985899a186c40289a708ce4f4c95995c327e612da20fc68717490ce623e954108fa107c19c89d30d0619c4257857127a6261219cc47d083e032c19c85610d061a143388b9f0c0a4f549e98b2313420ffc1c6927317310ce65ce8be50ce21a0c4f38565164a2fa419c83ff20860fb45ea49d38aca12bc5fd441f819611f44e98beb290a142c3828571099a55dc3b383af131a1c6420f49d38ac21a145f88605100a2cac0e692b2939f471c6e0489186ae1762434c8691121272e32d81229387196c5f149c18cb6195c5ed47e390ae582a378c50b0aea154a262c61f150e51f2257c61b095d032e9ea80ca8987158431944af8aea133438f84af0e090ce630f84cd0af61c7ca3684ff01260c141ba87af0fc50c1697d84bf0e824b1c18294a51385018e26291fd0986018c80d86f11eaa0ce483840cb8d86032a4d6c9cb15a92616a3889ac8dc32af4a798afa8197270423e80cb03562614266861f2a7a2b5440292b3250206e44e5855d1dba10543b383af040a1c6437084fe939719c4341956f12d252645814985a7862702065c9c10c3e032a2a3c24b1309150e2f986472a7a21142a389aa8197032c2a1484d844a50722a1c8051c010846022804f0421032e4e081cd0a861334b0385712a7a213445880cb0a5e272632389ab8a16154c6d283ae909b4f4caa246e3871a3a1a15ec831057a14122a1c47d0a8615844cf856519f22fa468e8d4d086a53cc1f394f08a8726ac9e989c1099a54f423e81cd1392073c29788050c8e193c8d7838d13961b8c4268543083a109caa294a526ca4762371c767075e1c6441b86e323cd272e0e791af040a019a4e4d3d3039a073c2669225099a073ca9e852f0ece1db4326871923461054829900d040a0a8c81b49ad871a408a04cd61300e601b404c45478a8e152c4d68985930a032c00f49c3a5de15524e0c4cd100a186c9e992b324924a04a9e8169096e269cb0394df03aa1d9c03c806d0e32141497d8728896f228472e824b0a961d9c1d784b70e3213fa4d8c38d145926b606e876d100a54f42f983af131a12f4a1946d78dae12fa4ccc2c72a3110562668edd1ebe10542834991889609ac81581990479175e33685d688fb112c4c8866b1b6e544c23e819d1162031c11e447daa26184c402859d0be601ec335943f1b6e112c4cc819508f926662258476932320144d6861f1bb62644a3e899309ae26624d7c67127f1264640289ad1bb6187c0e7826b132249224d6c9ab09e72014225861b2492191c2d28479036609ac036807909e6186c266953d100a4a04a6f8767075e1c6413887289357201495949a386ae0dbc5a847e38af613343f149a186de0d5c60d499f8aca158469a499d9566181458d499984d611e24c9c6470bed26463238478931b1d1439e8022930b261400f49898cae2c6a407c50f00c90f061e4880f07810f1640f882d0789261e40488150789260e063898284e709cc18247198e321c740114985a0564b724c1c0d9035d25fe32480a892fb0da46c5497b886a3d1a458c1cf116109ae063826a92f3074c198871b0dcd06ce22586470b4a11e423b80d90365259e0dc92b292bb135ca3e492f884e51ec815492b8cae1964622490f85060f62204c409063d23b62ce86691705236e00f861f031620543fa48d78ec646e2458c1c9003d227e0638300911307240c682129107133428247f58c3a1fd243bd02b08611fd600f83b527911f8e91281cf143d1f0e30f894f27ea0734a3e95c3248a01dc323801f013e11e22f7d3f3084a4fd40e68111064a17bc9de46338ce2220cac44499893218cc4444735802e002c0d9463b83de04f22a6c0412b6d14a61fa81790e6913de229852889df0824ac04497868e1f0a1d0c8e5086a114c16183a12a7109ae06c801e84d309a41358876838b07144588008892716842494495886e159432c80b50e62125c6e0863b0a4e24fc48e88ed0929125e21b896b12ea239448e849585ca1044ac3447182fa07ea172c0b50e620b92090c08507ee07f2041cb1d0242020c238849519460d3466b8367125e359224ac12108e22c74041890f088624ac1b68d6488e3020c44f8b1c881725d421a8f5887b70d1c9a8411588c6253c1d18115229d0e8e0e382508107020c4b3840a81070f6c6a2808319462c7424b8bf50816048424a8861016215341d18c5508e215cc6a943a3a782341caac87f723861d4c5eb81b90746349a1edcb1d092e2fd40418ca3087e3594205812107b6335c3f18c5508aa46343b9884f09ee50bc6a9863309de36ca3f1c1210106328c2058d65092e2fd43fa83db85d60f6a24bc1210226102e2058e4b092d1d6e22f85c790ca4e4a2c6c7311ffd125e6b18b1d1aca15942058083194604842c685c717ea196c6bb87e301da125a2e3c121093a102a2c6c5651946335c2a6899711b5153607680f3092f269c62a440b9ac635142058b1d0106328c2a68465231e3154a8384968a9b020c6518cd708a62c747458c552b12451c489897b1b59102e0418b1d0242328c6b18d451aca102c66b8851086e463c62a86712296579407694d71aa5102e42884532b0e244c48a8919228e2294451958927ee31545fa862d134e354c07680b51559) (ReplayFast.packedGroup 6 0xef49df470784461c1a3d5c8650f5528162ff95c48937218c24d44a390ae128a297c61b0a5d0af621a82bc9407018c041460790ae181a3e6c4410f9904fe035813e85db0f9c17649fb82323b823fec4370ff927e622a8d9093ef080475d49f3887e56124f8c45522a127b6339961093d7196c33f49df87de347a4eec65b08720c52330c3ef0cc101d603a855d00e7133430d953d100a14bc9599281160e169476e841500e61d9c38c8985003e040404b44dd988607562358d1480eb01d40ea84dd10a24f5466e41d580ea075426e845310a227744ef93d51ab234b432c81bb212e17f43028fc31abd277e9ea8c5a8813114c1a88283081211b24eed3d517211376a5081d500ea2dd4621884f0686113c50a88051a2a06ec84b85fd0c0a2d6c3b38d3f0b3a544c4eb83290be6468441884dd0b99107e1b58e1680eb27744ef867100ea107c3418969228e2d4c6cd8cb680eb277c4ee89eb16fa20144f6807527d127b6338868312d2451c6cd8d1e93d727744ef89eb0ce219644f2868293d72da433886590d0625d448e93d517220d646c549e982ba00124efc1d5183a27740ea8b3513be27964ba891d12fd277e34285fd0c0a3f0c62849dd93be27724f0cb6b23a6343a4efd4a10ce21a0c4b4914716ea474c68a48ad915a00224eec1d5188527562be943493a73a2c66e49c982f641f24d8c34b168926b66eb821f18d525fe1a88e168f3f114c1a58f6e8cc310e4a7744db8e621e7a0d7c1af04a1075660c81d4879f19841e780cd0182136c0d7824e879f19844bf83cf035e136c450499d8afa3b724bfc449034a08d23cfc34f0f3d25e64bc8cbf06ce31724bcc35b069a3232464c45108a632da450d14f084e25fc9ab4877a90a1fc401144b786de37741b18c6483ab133430d953d10ee201429792b30b4a12dc4d392bf03aa0b6c3b3807913bd221e8df823090ef018c1c2448f891e194a403c80715391eb630287ac8faf1f5c43b42ff91620bfa403ca0123cd074612881d104951386270908b216e0a6487e404589fe011428347e18aca3562151c7e1100e0a8c7b948079ffa0a548084045808a55ca3f7d25d1ba91e3e0f48e9e83bb077474f8eb503e63ae23c1c6a31e45193e327848e8efb43dc36f911f0f06449236fc77d0f1e448236cc65916f9182696893b526e646bc95792b08beb19c446495888a874944ae744fba20e3bd414e90d289e743ec0398186898b0c1c36f8300836716740d9448faa4a10c223ec01f04d602a220fc65919910c0e164888680c73e6403142ff8c3a17d215ec43d17c50a7e1c981792a6d048e020922a8133259c3434063a7aa018c04c80cb96262144590409980c6213c04c880527b6582cb0384cd0c364acc039801d21f6150a04cc09900c6213c30993db100a0d0c50a8425083a109ca7d83af0fde20c436986d9071a0c0a04cc099290a018c427918d100a0d0c50a8425075e50841ff92b309e6201a04cc09900c6213c50a8767100a133430d92b32a7a14bc38c85a5057a131416d409980c601f6427960a80c7018c06589790245018e03e8b130246123c20f81230b3a01f423e9207133e018c62186710c221a0c2fa89690372451cab79589231a32c2031c07d133e11f420f81230b3a174c8c790590c2213342fa85f320a202649098063203624cc8d4905f0b56182414f84fb131607d4760418b997e562462041238246107c9ed4123824612bc09182ff0c36107c03e80cb11420ffc0c548a1aaa2417a17fc61b0246107c03e80cb03160ffc38f857b099a13fc82c92fb0ac2401c17f8b6a824701f4589807d083e048c4ea85651a95048e20f807d0196201430d905f114255441ff8122883f4f4c42b80cb133a186c20f499d80fa2284589498589fe011428348a180fa267c23e920711424f0c62186710d0625a48a388abab123302450c0cb08fa201e30d852f0b4a201495984cd290a261425b81d52c2601b44d847c786ea22aa38ac71500450c163e487c70e2a074a03ed3d30c3601f20c5c7af290a0c140c547af8fe21c6c41d407d80fa107c06546ef88a2114c575441f900a521420f96070ae24acc29784cd00e643ec4e44305900e0cc20c5c83510721fc438a83308247410c41c818b236a0e3480d829b206101f640280cb00fa0ffc944818b290a048c23e84cd256606e40e681ab075e48942ae89ac80fb032c1cf83050f5e16ac2ce87f320ea22843ba807d255e406c38f90670dde4814981407d8fe6521403e48a1a0be174c26692490bea41449538063203624cc8d489dd0c111ebe0918305133a417a182c8052912274c23e88a10e3e13342bd9281160e13fc2a995450f5e0c12450d2490b4a4acc266928113a6032ca4288a103aa537c03680790ece0e344efc7191539277614f83f913150a7e833829f1c7901f6418871b00f90b2e1658dd893b3133450f49d78b3a17cc03d925680fb01f41984979a90a01f44bc84b30661048e3618122891f15a40654123a7a6048a19cc36f18b5048e19c80cb0246521421c8447100a215c1a188450c0e1094213844f0eb2008c13887f1262a50841e480ab07ca05bc247412393a60ce432d81230872275c4488c1c93af0ce448a88a50cb6555405589d313ae032ca42838d0e0a1db41d7898d1cf5275e32d8915114a51040918c4a93ab15c482c441fa90a20144d38e5d0222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196403a805b023e158409b80830cde180c2504137826e0b9402d807510b6047c3d280e70ac21964041866f0c0619fc4b4896b114a2524745874d0a4a2d04059822d1e66189464f45258ac24fbc52844f981da0c8209bc13700b6047c501866f0c0619642b084a18cfe25b445b8b511a2904de17287a50cb2016c08f8a030c061584337867f12da22dc4b788a312d624e44528969129a0b94233885b239a1c243fb871d026e196430185610cde19fc4b688b716a22f6209bc0b326d628f409b85e30c82149c292872d09421b9c26ecb5119cd0b9602d811f05ca2c9403a8c430c0606f4622918d253607644098fae85cb13742b0811f00ea020c3018e4b0e9a216c1728c5b1446449c89484f9010a3bea172c6590c061584337867f12d623944b491471c8a578c2088405272a33741728c6689bb047c501860308861ef21fdc81b23990a362af8c5a80b7016c629805b00ea3514301828c85132b046eb8ae080b71f3402d83fb0512314c32c88430c06016c1fd828909b9210e02d83fb0512317a3dec46110b64734244881b20bd0a269ca844508c2216c384871d02ce00dc14443fb80b6196403a83fb163a19bc301868112d6229451d8a7087f730641fd44fb8e624cd21fdc05b00ea0fec32c8d450cde180c340896b114a26b45f143fb80b60fea206c1bf08e10fee32c80751c960fec301866f0d0225ac45289bf1532296c9ca8bc287f7196462a8d650ce237044b588a514b62fd2174cc191885009e92f89a72b8e009c11a428d8cb21372045c457121d016e02d87cd1626111c32c80750116351433786030d0225b445b8d15037e497c73995c707f60dcca2483f103fa07ec040816f051a10341748e80881b119c111947b248d0a3623382230f7a10346b4898b05191036416882b1d910fee23383fb058e042442143fba89219646a2866f0c061a044b688b707f634541f881fd01021034769961921be0a74862440d810210346b4881b09f51036040882d10563b5cabf43fb83725782045c0752702022a1d3c37308ca4ffc16384472bea4dc407f83fb00b229fc923408b8116311432c8a2b0abe350a045c1d90cb2022c55d81bf10ae3eea045c659101628aa02dc65900ea016c206844b011619bc301868112da22dc5238b0315f606fc2358471159e2c3423383a6948f291c9c08c44957732c454c8c2e8117103458e808b148f034c225925f250a571c523408b9a22196433a8c3d145611ac2ae855f16da022c6a1440d8cb210346a24a2d8b4e3a5422b8bb88fbf337c2d38bd280b71f7c02d474b88864cfa02dc075145a2afc3a586590f4a180c337868112d2451c23081d915922a6442d8acd11aa06fc02d474b88c20df43a54a2d80ea2afc51686590c0619bc340896b114a25a447e8b010b4e473455c8abb024b1fdc0df8124945b01d455f9291145a0c5c4dfc6590c0619bc340896b114a2fa42af89be945b19643018a9914592afe58e9291157e0c5c62a4c939532310a62fc0751a891036301866f0d0225ac452840c98a730645894c458cb2310c54c8cc0881b33c42d38be2845b086c2cd949b045a05ec2064be99746087c6154b8997ea087c683487b87ea0d8c23a45cf8cd608f443d85ce951f0fe4547408d97d20d2c6939469011a2e2462a4be998fa32648e98b8918112f964bf841f18352e26085824f242a52c2045c66b01a6112c1c0808a882f10d41ae8267292a105c1d5490f87e2243a5a8c1bf150d14660598d84881b16dc2068518968329445db4b318ac22c82592c07501052bf6301950c945730f45158d1095d70d84171489990da2262421d4c310852afe32c8d27037655bc2af8d64955f349c2358c548ee3373469f44e1a5a213820cac1090ee2577a045cdb7047a0654045806520564dea045c1070116054a535c10714d52a766eb8ca29537474c6934a9988b6578a54ac3ef12f12a361fa8a8c9527114422a8c30940f52842358d0e8f2710e432d867108aa1e4c3408315140e0b9a546c3ef19c12a2e22a8a89886e04c24f4c03313d12a1e04283f103f92a0e55f821f15f92a061f7950488e30fac2384a7b86c61252537c73106ca29ba53cc7311a9529d61b28d7494a302d45288f1894e32adc10f8ad894df10dc6ba841111c529b61b08267211d29ae045815694d305fc0b9800494cf0d8c21b95e480eb4f4c03a48eb8eca23aa532cc3707de34e4a7748eb86f604344754a61974a375c6064793887229843c99411117a07b4a4c4a61a26a10e43c981f32821297e5d485fb179d293e0bd8a4e949719c45254a5d92d225ac8a388a523a6087c6734a5b843e375c63b48eb8b064eca33ec7310abe19f4475938e9223115c1418cb28cfb196449e89110cf901d67cc807494af254c4f54a518e622fea527c1bb270d238e6eb80bb11c5292e302911294930fc43574a47a42e08d251dcdd7158928de05a954a946b06e45174a31995a169c5e04a2d8cb228b2517c57d28ad28b65a9846b196d26fe59a8c2d137e2e92514c731168d288e3988c0c944311ac6964a1f9586375c5734a138ce21242507c55f0ac22ac2504c437192d281e0f28a568c2321446ac447da05611f2172c36705c90c761f6831c8bf318442fc497990a229c2385c4590e151b2633486c88667003c19947938cb63e8225bc979023e12da36fc7930dbd0a7e21e829e877b) (q (ReplayFast.packedGroup 6 0x213c32c80751ad21fdc244855f0a32147433786030cfe25a44b5894d12720c5c02b8ac517b22edc05a81bf0e62149a02bc6590cde180c33f896f114625ac452896911fa375c52d8ae91906462c02b936b016606fc1a38405080e18ea28ec08319462fd499382eb19ad14662af884f1ad21fdc32c86751bbe043c33786030cfe25bc4b688a3116e14745a885188c7718ec1ee451997b2021428c451d8cde180c33f896911fa2b145848677037e0fc420c86af15ed1226146808d00ea122428e88d30ac20c5c59048d38c0619bc32c867f12d625b445288b71a5a0c5c5a88a1e8a3b0c5c0414489851a023402d884f1bbe2cc433a8075051a016c4278ddf021e180c3378d690fee023432c867f12d225b447e88b71a5a06fc5a88ac3090e0fc457f86af08322bd2146c28d011a196403a84891a8a310c30181bd145a023414684891a950e4622c83f10506022c01b93871f963f14783839102de1894201851d201e4bec7e3448980b6213c03a848918aa26fc523874d144607644698c36948f180c32c866f0abe19fc4b688b708c2334c56a8a3196a230da4dfc48918b5234e0df8fb28913016c32c80750912157c4698603037a425c22d8459109e463465b48d388c2213c041918919a60ddc3a68ca319ae235469387312bf11226222846100b6213c03a8d650c0606f40ec91cd137e1222146c08d051a310c03a808d051a35143018659037a234c516c55f212e249622c8d1491a702346a5828d945a01d402d88d30c0619bc32c8925051a2982492c8d3109e24943e68a3092231d4c4884925837a180c3378461109e196433f909712d6101422d88a5148e24946eb8a5b15d2319c1bb918a948f46345e14a2d80ea016c46986030cde19643e68a2d148e0a36452896b051a19fa523cc2d0b4e2e92516c6030cde213c32c81bd145a28c6337855f148e233448088cb114a34b48c683f1037a28c48e687f70d5d291e8e98d7d08b650aa516d0970cfe116c22c8bd914ba106465b48d388c231544698a2d0cb22fd465180bb2af128b645e91470f91234e62a8083109e19641be918b0f9249ac5c447c98ce22a6a189c179297d023602d884f16fe01d41898e4b0106016c3e481d9145a023456785610af63eb23e4c0830c06213c0ec8a2d1f5e1f246108c2f07d63ea440bc81b247d1f263018659207e48fc22787f7212e529c2b08625161902361898e4b00ea020c516860303b23ebc02d884f0cb240fc91f844f0fee206c40b9097294e15840468b0c8627016c427918d00ea016c18987c90c0619bc126884f145a40fc91f83a7089e1fdc26085e712aa234c4838d7d185e292460845cf8fe6173a3e4c24d1a22213c3e487df8ec60dec51c47c9849a30f40dd8edb119a240465d923f0fee29221d3d03f083a48fc2c187610ab244bc90882090e363de43e4431380b6213c03a81d90fbe4d041898603145a3ebc81f87610b0648fc212841d0b96206c40688172ac6514c9d587c086272f7461e8d110ce206ec8e988cb114a16546eb8c8907020e9c5358fa719761d8491f92131f6a0c4c7d247df80ea076402d8e4b0fbd28b60df81bd185d1f7e4278d45231a213c32c903f247e113c3fb87df173630842538c2e8fbf180c0de8d7d217e3ebc46588cd114a24043ef8a2d0c4a33aa51dc3491c5528ae1f88f82937f206c7d747bd8c062bf43de81fa9087099ca0f4527a97a149a3f2c2671e15129e0df84a68cef180c337867f090e25b45808ce7026f22dc5a8408d8fe6540202dc65900ea016c09b87e5011a19dc48d893d0dce020c60c891b127a196437388428cef01d402d81370fca023433b8c19083e32a46968a81164119de03a805b026e1f9404686590cee1b9c4b4914723d6299233bcd65194617ec62a408d9d16215c32c903f1ca21d8420e844f137e244c48d9147127a1b9c0418cd70b0628ac21b834b155e3154ad186050cee0232515cc091b3631f24dfc659137e578c60689e58f3e30724dfcca30f3e335a3f2c65900ea1f944df891b127a1b9c60c8082937f01d402d87e51d1608fc60c92710106180c4bf84a115ee26b654a8cb690430d641ab8b208fcb016c32c80750fca208433786030d0225a44ba9147123a47ac5f2929b231a205440994af186d243e8998c36904319643f28821108735946e0867118a9208662a8969228e20823f2c85722e2172c81f8583089e076404195e31f7605dc0df8c0e8f7b06fc61b46e78cde574a307c4370a4b157c1b295a289f7451c4108c54896f12dc72c439598360d945fe40278896034c01342e58abe13ec2484137826e016c32c807529a60b945fa866f0c061a044ba891d286e2f6219dc35917690b9609b805b29a601d417295b112d625d4452891d1bae50dc64142e5a9a60b9448a94371a4d0b964528a9c8213119c16393ff06e60424127860f067504de02d865900ea0b9409b866f0c061a044b48975228e24748f58395083e128662d927119b90e5632c81778cde180c4f28680826f0b4c32c80831aca2fd409b93810216157c21c8cd7049e114c1ac81b9294611cc83e8d071226246448d817b02ee23f4470893d1ab61a143f981f303e25124693857d01160a0c15d90cd072a1f92172c65905ca19bc301868112d225d48a3891d23d63a2c5d28439286e30da172ce8b026d08b62c185ca826f31543c98bf480b7) (ReplayFast.packedGroup 6 0x28a4293456f97222dd42ac8b6908a24d9c59584390ade2d4c1ac84730b02244c8a38e2900e62e2a2b7cb75270215665b4845116fa2acc1b7944d165615642028b348ab32da42cb8b53156603cc228856f1226451c71482410ab22e2a2b7c97d1565101642c80eb2c46199c20245598372216430b88050d1628622a7c22108962662293c85920d911c605383130262015c2a98d1f08e21f3467d44718aa61e9462586710f461c9a053c131109e2dfc053440588ce269c2a78d24814f01d402b81311c96354c301866f0626213c62584b30a4e23348a3887d12d2101467d8dcd27d219fc2ae85cb014d101602b81311c96312c68f80751aa619bc29391471226233448088b70966180c189884f08e24794ad083eb0fee05bc46c84050896482c6a744059a6e332427b8c96862704c402b8313080a154e3088d36880b04c44278b7f062601d40ec813100ae354c30184b30809149e8f589e0880b10147d4851d93be34da202cfaf109e205a1fdc459294d0c4e3e6867500ea0c4c0878603240e015c67d8d1f07d606fc28e43138262213c1fd92c107f6497c0dc920700ae01d46a986030626101228ec1fd17d510166708bd507ee07f21fdc4610262213c02b80751aa60fec1fe918b06ee23540ec84b31a3e28ac66443fb80ea015c6a98603240e0fec0df831397d633ec10fc3eb03fb0c4c10f413180ae01d433a8027021e180c1ef8d1f02622c5c69b83ef12f23a2c6ac41318cea01d4013810f00ae0f7c68f81bf0c0607642028fbb1f5e0fbc4168fa8804f0c6c02b807507be07f422481310892119c013925f28f6269c73995c724aa487c19580a5094f03ac4c38e5c8263354c3378603080a2a4c68f83ef189611ac09896210caa28240b786ce83fb07f490383df00ae1b9c4ba891d07f62fac3308d3687f7015c68f41fd87be015c03a8be7183207f21efc7cd063701d4253805707f60f7c67d80830c0619bc68f81bf07d634dc21a845112f60c54489891b0c6a253449e85e306361fdca9743fb8a3a1e9403a84a70106180c02b81d9096633ec42d8fe91a3e0fac1fd8fe4826f04dc4b6451d80ae129c03a8675021e481c373896b114a2a0c90386e712da22dc301851d16a2338228ed55b17d5129e60c83df80ea076402b8d530c0633ec25983df080a2a4c54684a6896706fc0de8c30894f180c33781d7086a2bb418a4405940e30e21efc85b1f750e461b1955c8637180c37386850fc2551a0fecd310f26311a046c8b5150d016e64b93e5162d015e03a865900b6213c02b846910a202340fe831b1ad21fdc6b2866f0c0634b41f781bf096619fc4b4896b12da23f44a68939116e247c46e85e303f634346af86410b3205bc22485ce8637016c02b808d00ea07f442788511aca180c33784690cb2316c8f589ed037a23348a385611202244c065918d19ba34b40ec83ef09ee32a422580d3072107f603a805b00ae0234428884f06361474253884f0c0619bc6b487f708ce2144234865917f634b421c83ef037e56a46af87f303fa19fc2ae8561080a032a0fec43907de11444b4896d12ea23f445b891d07be07f414e846c894f35a43fb865917f634346968451094d147602d807500ae023428cc8511ac90c6e03a805b00ae02344288d650c062fec62d91eb037a232c452949d1abe0764146c6251f5d023602d884f16fe0232084c3ef09ed0236046805b00ae213c03a81090ac219e433d880b051a14646068ad5063648fc8c683a70fee307461b84c109ee06fc2d785e68a3301d402d884f00ae0234084880b051a19ec33c855d23d606f4466887d014f40fc3b0923f083a1fdc2f384c1074e154c2ac9211014e44c2146cc551946463466b8d2707de366c8a484f682131964084828d0cde180c4f6867f181a25d421b891d063630dc228835d08d913de21b84531d410c6e1f78c36851b020c65187df18aa020c66b834b0ec248fc1d385830796349c96883ef037613dc7e4831b1fcd042632c828d0cde180c4f6867f12d225b44ba917111de253445b891d183a30dc084840996a22b52084cc3707de1ef40b781bf0896034c11e866b18a235b43fb88450ea61022046c05b00ae213c03a8b7f109e023408494d30a322e9422a91eb228e244c38f8e05068e50b45ec45198cb214642ae903f0ec248fc8c68425083a0f2c28e91eb037a232c7c388a5101a206c801934714b514766068c1d0e3e15ba28cc6030cde19644f6867f2a063032084c65902122e9440589ec8213202c21c91710c0619bc32c89ed0cfe30744ba8453123a30dc1f7835108d9023632c8c5517ea1154084808d051a328c6eb88bd228e1a1c0f68eb6851b08b404141098aba1c7c3b0918d0b961f0466b873f1945023684b81bb1a4d015e03a805b011a015c6a2884f051a34540df8109096635a43fb86030cde03ac11186590cfe25a44a688dd0bc634fc2cc866b0ca6153c4d344b38ac23064065410980ae023432c80751a8a19bc3018be30212323c6eb88a512d619fc244c55f1a95042602d884f051a015c04680eb00ea042406589a724be1584ae3920917c602cc2a58f148213016c427828d00ae35a43fb80751a8a180c33786590912157c33f8be31a2a25a424381bf11fa33c40848a491981122602b808d1a95101608587090c4a093c38e84b30a1219442e64057851a1e94146845f00b6))) (q (ReplayFast.packedGroup 6 0x7840a3838705ea100c91b40918032052c0a080910e3606de42b8511041248fa048c857012200641c0923506f6051c0a58e530e660a2c76140918032052c0a3838106f648d404881ad8ec206b2048c7b50e660a2c3944019836e0b7400c854301220bec1b9916520790bee04881b705ba150c17d870f22aa248217dc091036e0b742a18019207a3c4481d82fb0afa40da17dc78d0a3e3552105cf851eea07ac74f4091812206de10587bb00321c6c0db923e8417160c00c876110ae1f020d6c8570f8201be40c8844803301bc00c83810123049c16e401980de1d3439987a706f61edc00c8091024f07842014019803221aa048c021012a1d343da939d0e5101be08f820b06e60e0417d82f705ba1e0c0f0854309ce1b4c3a3872500de2854145833503b23f147f18f091f7e0a5c755814309d216fa037c38105ba0dcc0f08829012246d400b800b00de077439a928503590246414881107020b742a18091288e16ac27a84e9201640cc7f99039206a049c0004091905220441c082dd0a860784a23814309d202442e2823513c1171608f81b1242e373c4c983351f8a3f8c78485bf9e7a35fc7ef44e784160e043c184e68a870fdc1fc8cec89cf0dcc17b84e7234601bc91b44e785ee0a8a105c74d0e661e9c1bd87b704162854a5d828b03b20cd48aa8fc48417082c324874d06f61ccc14584e70db64f7c3a744e78e9a4e743db87b50f721e9c41d8ec30286139a105c74d0f6e1e9c6c387b506f61ccc1058629107649442e285bf00a2194a105d39d0e661c04423820b0db620342a1420b90760a2c1054701a73a1ccc00c820b10761b6c2a1420b84163b0a328c6512bc11826304900880471c04011489991320dac1a88cd8913332f41aa8d4685ab4bec16a40f7801606b2030c061113203da4f0c1e1036227847c089ff1799287e1ac831e943301e410b4a09812a2cfa503c27f148927860d88bed1f01277e1c38154937f438498d9086936312ec29c4723a92a1c8c16f49a381da4c3a4c3c15d030200121d0c8a52af208ac31b83a0838b05d40e24717a736488a356c10d0e2d13be356876f09dd1c5e3b9871692730b0c3cf8d6b292924264c58506913b1d5c047889c91bb02549f6434188560e641a042dd85ba355a0cac373058e0652469c107003d1d5e6b795e1084e071c0e5830b00b24dea398c7310ead2276af0810b038e072c02c814e8b6b10e42da488fa28e001412342dd85ba352220bc14102964b2216ec021082e0b720cac4630329105e20b8d668c9318a4af64417a702223c1b584550c92213c66d84171a5645544308bf90872173c4899147006e38a48058d6307fe0bb468548618896253c0698235031a1ace164801f020e13b2324c45506d6336c20b8d2b22aa192448988fd0d662fe43858d6305da47bc68583ff20151ace6e78da11a160e4c35983d90fee06e40e18d630c3e264a324d1ed150a10e46858da117f10b766b3886105ba4632240d08f02963fe216ec861264e3164653802105ba218220bc3ed1a550b768b2884f08aa0d9420b810d0ee64a6c40a881322ca1d346958d0b05ba0fb48ad956121c60534964441786ca10dc1cf94e30902245447288f915d6105c13380ab017605bc1708bf9046e0b043248465021a4da2430c86119b5223604a86312ac121861ac88610e9a45945ad838722aa0a2c85d486199b600848b2884f10c2342c4468d2a911f306462c488d87fe45943a683ed20790b7611f82dc90c310d41ac8e89194e34ac16183e710c22454472826729292186240846f06b2318a40dc0372529205e2be8a6a8fc30ffc3efc09512ad14b6318852c831f063c0cf801e8f97451ca2744ed8afa13b23dec1b922c11cfe17993c685db10e41f3846d122624548a388a529e63574176951285bb35248b28bf905ba1cfc8c642dd8f7a329416e8cd88f7b329c1758cda8e7f213c8c38ca714ea359a164c2c926f50bb60dc82450c7a0bb237ec61d145d1b3ea8485fa84b7096412d89088063199c018455b90c6156a345c0ed244519e633c89b116e519e61ac834f167919de4328a428cc31d8c8b688d88c830df43a5463b90b609b20dbc1b7041118461b4945c8bd70fb41f98b548bcf1c6c3a087ca8b9f114c1a8945c860b0fb45b4427d84fa0c122dece2916d100865c79229004116d6a7983f3255516be05d8f691bad165e22983e707263ac427b456f869600ba2acc3e70e1515161b2802e8a4f0d941b78aa08933142437e850080e701cc5a489a3154501ce1ac835b155100865c7807317222df424c8ab30a8a2cac059802101ce1d345148f1880432df424c8ab30a8a2cac059886108c200845a9835b0a4e2cd43058bd701da06e4556889d16d223bc47e83e28a8b2184aac91c30442199c2de95c9274a15142f5452781e60d6c059888f155912664309323165616d45a382eb080b46345a94073971e2dd40398b35080a2cac21c8b6908a22e445be8c1915660dbca31944080e72dd42938b8f17222da42288b7d109e01cc5a38a2906ca15645598563016a165c5a980f3093115669d1859716560bac5a9407396ea149c5c78b9116fa213c0398ab306de165c5a980f320c62cac333888c80e72e44039835927022d4a039c58126ce2cac21c807316d211447fd8b8a8a4f2e3c5ba8b910ab2149c60c8b348a4f2e445be856f0e9a) (q (ReplayFast.packedGroup 6 0x15c42fc9512864b33d4b028c70855b113415641cb821635bcaf0841d038e072c19f833311420c92421ccfb00ae2d7a406cb5302f633423f3c85119b91eee3dd86030c0a332a3ddcb4b0bfe2d32030c0af00c101ce60c80728f4f0c4c03a8b7d16562e445c5855f087221443d347b990a22e4219dc34b06751ede21c8473122a2294a3487250cde328c4378b8a8f6b0d2c1ac8ca883f308341ff81f88f4f19bc3224747886e0d2c715432388e22df2030c31f0646095c0304731871612dc81847018cb62f42377c5ff2b1918662b2856116f50f3649e867e865b269c23383ff0c32097c19693d90d7a1fac3f3416d858627ca039c073079a05b43778a03160232bc33784530e6625645e846ef80e60f340b68b01079a1dd423484b700e605b46578469247a21444488915114a31dc24a93f719f618b45e8416d8e62280c0b6866f10a2088c3a38af7158a06ac3778359087241f4392864502de17f42ff855f16361c0458b47478cde1d1c5e18cb70f071144399474784461d1c9039541034618a438047478cde114c3998bd90aca21443418975123a25f2399c8510cb610e4741473190a21dd4234838b096e1ccc3988af718ce2f0c2b2830527dd1cc63ba8469096e114c428838b0e66534c239891b127a245447288a504461d1c5748ac503561cc483e805b02de4f0c0418d99140a17f43808b1a8e8f21443ba8469071612dc3998747060b4f0c182473387fe1cca3a3c56508a6214411194d308e6246c49e81910bfa1914903954103461c063f98934879b274c3c18747164201cc38083cc8e8f01cc1e68747109e186623386190e111d1e1ab8073079a05b450184530e0219bc5fd944d0e4a35642ff87471abd1c0610686198d7a067c30c43cd8e020f343c1ce8b1a190f361ab845300e611a41ff8e8b07161e0c42780eb289234b46548753086e0b0c4d38def1bd6407480480ed07991e0e1ff83570f061cce4d4819b275a40c44d38733249e24c23c1ce8b29a6224448a88a519524fdc5fd47478e0e388a399c9a91e5e4eb236dd4d32a8247222f1c16f1c310c16337808280e71ccc55985e30eea11a4399807316a62d7c2b288510db6280c33787470db20c123a3c5650cde21443a383058d0625d448e830508e91d1e32d8657165638945c246db8aca214433a86db00ea1b64087866f0e6a191236dc4670aca214433a8747021e19bc5a393ef0db62caa3a3c3090ea62d1c22988510f3e244c47787828e6b10dc5a347338bc62144098873316021cd4501860312f20fbc6734735960232bc2b2885108d248f463b8891122a246c452893d27ee35ec39a8bd08e67178c42881310e662bdc1ac84530e8e280c337860316121c941f79133037e2b1448b8f05116e45723a3c8510262114c1ac8675256a2ba42398913123623bc49e8747158a1e9c08786e71c4226223d3c3090ea61e0e911874f81da581a3a3d2b508e6246c49e8915114a2ba4513907d2b622c6c0b780830fe651aa399c5e30e661d1c501860313591d1e2f1873306de15946338747135a180c3028083287e33423a3cbc3134e03b44cb47338e66280c30183f912f11cce229836f0aca214409887330e8e25d448e95872266320a3a3cd7b0e6b175c04147338aca2144a6989a7112203b448c88a31499178e2f18e8b17211c9632d954e8bc7178c380ce8b1641178e7458d0d044619d42388d2d19ba11441ab8701109e01f46b4810f0fee19bc30185e30b32166c4c78d5e8e030d5c89989151236229449e87012b6228145fd8e211abd1c060418a0319524fdc2eb8bfa8bc70fbc0df85e312aa24744838d788db711244b246d388aa2712156c22308ce03ac6b489a7055a497a2a0c39308ae54e42a0469b8b2a197231dc44502cd049e4df90870e1e3d7498c8ed28033049c00c8d488b7f142c33491b32432476a274c393050638a40e194c885db18940d6c4ad0b7e475200ccd0b07e6306421a82ed00320d1c62c845508de245445281ad0ada3574a7984e917f115b606b8614835b00640d6856d0cda035411085770a1601fc8ed86a70ca6486493f81070202420c03286f725e917162bb937b11a605422b6c34700320bb462c8bf90ada1ab466d45bf8a1a14eca6686c88adb10d422a846f122a2294a798d5d194e08741d084f981561852274c66d1b9d0bb6685884f068e13a4176925f01d635a40dc87530fee329c6958373123e336c8aa890311ea13e44d342ed89d200641a38ca718b20dcc66d8d2b08aa00bc6b182ed0dee2fe2274c1ad109e0b4c273d18d070d06b66858d4910ae13a41c08ca704ce0fcc27381ac8a8714ec8d984b90d3506b600c858f0702281c0d6909a89d30fcc1c0923b09ce0dec1a3872d1d1211bc48a88e5194e210c66d44e78702329c13384e70032163c1c0872d140e3fe43ba8515023e214c4de89470ad9139ea71837b07020d1c6a48ca719b648ec13382c305c2239448a84f68707165490042fb801e002c0ef42dd81d6204472e42ad814a23ca0a5c143134d006660c8018824f0e0c31d40198032216c09340918122052c15682af1ded052e77882b1222d049e00c838304d9024684c90a505723b3200cc09105ba150c00c83730e9a4594093903c803300640a5917f01220b740a3925b03c2100ca23414b81220b742a181e10032052c1b9874d22ca100c81e414b85ba) (ReplayFast.packedGroup 6 0x25a44b59147114a0e72216c4b1003d0e5e1488da11786196c0348c1d07fe10b466e84a310ae10c413a8396885b0a446d08bc30872196c0348c1d08aa19c4519811f196e0dac1f6907d2aea3b2c4f489f8878f025420a40bf90d202fa1cec687048e0e7489a43c58dae141a0e8c29107860a441ff8069183a3304668845503a2213c168843104ea0cb61968cd6858b1c7c1c1427587fe181c1978a150eb221da0e8c06903a230741098cc11786334463382c5023e09d422a867105220ffc42b843107830d743924275998211546338a330ce209d466e8913122a0d948a388a520fa1a1c123839d930e5552197c61f14a90746109829100d230746608cd108aa083c66b956d03a2213c168832d865a32da0e8c29100d2307466089a919920744197420f8c3e1a420e8c1d100d2307414883ff10ae10c41078397873a335a197c67104ea273c66e421385220ffc03483c1088e018c19781a30c5247e41cb821312e625da197c3c100c601a419782c5183a0f14660956d101610b21e2cc1d19822bdc5e182d113950cbe1e08a0300c60a44034819b1e0a30746608af703a255b466484550ac20cbc84b43c185220ffc03483c1176618a43f98c1d078a25dc989883b109e0f1a1e2d43f0106128c65b8e29228e0b44489827487830a441ff8069183a19c41e282c507820f1c4278cc115ee319c6688bc308aa36ac21888bd085a451c2b082470ec250f466443c799822bdc4e58bc287830b4416283c118cd0f160348c1d05220ffc224819b078a2bdc6608c6703a210dc1b183c7109e10c4216855d0ac23324336850b287208f2216c42d196d10c62fe956d100a27f2216c455212e070c9ea8cd6878f11540e8867123925794ab684af19910f161688cd118ce195c1e0c67119822bdc66e8455086e3a0a1cec45505ce0cbe0e18cb6865b070c18dd443294d083e22a8671214208840cd831b1b024eb46d081d10182033419f8c671162022421b820f07ca0c5218dc06315ee319c21b83632bca48cc66486a503a10b1632d86571779071621f9579015e08bc01981c4852332bc3e6806905222d4c1688cc1183a32dc0538edb119622941628bc30cb610e4117816f1c322032162cc1d198232dc76d914712260fbc0dd84550ce2029c22491411b9a319c1628dad274e192c57b42d18fce3302162c8570bfa1eec4028607142a1c7c3ac887710610a465a98069052204c460e9141198211543388c67151232da148cc1d19821e4c5e14275998233742fd8c6684e3070cab741d18cae334209bc43706ca195c9194073974e0d945e0406980d232bc3e68072821f254c9fb407380d201cc660406980d20c5c0e84069826e043c034807319e2110c42d8cc6826f01a4580810f00d201cc09b884f04e20a4467841978cb6065a138c10f026e09c4039806919e2117c427840126a2524463b8bd1068e10cc16193f70162196c46187a111d2453c16f80ed04ca44dc040944684e3043c3ad81d0826f043c0398069026e09c4485827485231004ac8427598d62f1c677865b0aca50646bb4271821e01a4039849d19e105b63ec839c826f043c0e8845f00d2171c432813701ce2f4478f80b3016231b209bc10f03a2117c8a78251038e183408886310e3e0ed49fd410f80d22c04087806900e609c45af884f1ad205b467883131406180c3fb866f0f5609d42b28bd119ce04dc4f5427599ca0fc40df8b51116a1aba138c06916be043c034807302da280c138896d116e180c26e4271ab622f420e8c06900e633c20b6c1d102da213c04e8cf083a31e945ab416da2820c6a087c069160201a45af806900e609c413a8467109e0d0c33a831303a2092c0878bd118ee196c301866f0a2a0b0c0b680b1087e4fdc39688c311822294474894b12d60b7c33f855d0f2216dc28592e31a0109c60348b0100d201cc5af82750cea0a44337860304e10a460878f9919e109d63d28cf084e32f449f88c7684970d6c1a68c748487111427841db936a3d7476941d180e601a4678867700e601a4678845f04a21e84421857516521c7c39494e1095e0b12034c4671ade0744196806883a301a4a5a80731d1612dc1c5944920120a0c68a41978aca35da034cc1900d1038e3f883ae80d31f3423380730496497ca3d806900c6111c0ed839702c2038c4278d690e1209c41e040e39d16092c92f806308ce51ec0ed8161088e088c4d381112b8e0e341cb81d10fe6090c0cb83c90262038ca3f8a011552152c74341d18cea2db46a581d106b62c4a0e8d031078a4092034c46728f63a2c1c58069109e35a438482910e3a201a034c6751d160e2c25b806900e640c4218850b08ce51ec92f89a71a4a076cae386470cd20e5c0b0922116da4094b0d9619103e548441687670eda15442a5832f266e0f1a034c9a708ce174c03a8309290a20140e8851528920ebc2a88001097a09d48049021203e3fc437a80690fde132a125c467085a01f4168824b094d0b4616884a788e22dd2216c467085a018c218824ba7963c140c9824b04c2460c2ee442d885a10c60988b74885b21ac168ce210a16088c336865327961124233842d08620b441278261014a064c25342d182d239cc16885a890d7175c03a48558bfe4fc2429c5ff1a7d1dc632b8770908f166c68d44f18cda4bcc278823a8b6f05ec2cd85b71baa21544b189268bf3)))) (q (q (ReplayFast.packedGroup 6 0x2a643c991eb2a82451c5fd89691af606442ae8ac50a16035c8ea46798c0619bc62d845306b21c945d246078b7a270c64945bda28211c22b4cb2f1c522d822aac055072e01a42b485550cf217745ba845329a611cc48985a9a28e16f459a45558ad2174c30185550aae116c0de8d7d1196451c45289130b52214465484f707de34b22d4c557109e11c45f189c3237e08bc1189097293605bc055855d1a7e1fcc97285bf03b2361c4498f868aab155432d815513862edc3da845b16de47aa2aaca990aa915a62d485690bbb1ee45ba45698cf215a422d8b750bba37345c245dd8cde195c2ff8735239116a62b4845b089211c46e685a90bba2144107c20f1a5917760de84710ba607642ee838b096e3e9a2eec1bd0c06116ca4590971afa232c4a4866d2be603540b785b78aba522c69f884723b516a622d8d7d228e25a44898a99140a522c3cf8c9e8ad32cd42ab85551b9a1aba2abcc5b10a2310a2aac4f10dce25d448e935518851376337868105ce25d40e1891d1a5a2d842fd8b3a80ab1f3402a44d58b7e155a02dc8a500b512be562823b17f510b628585750de2248c26a80e9126d105e1a69222842b3e6402ac39700d2015410a842d010635142578c55082e08b4a698ca317ea375c45289150b9e349a20bc4dd1b42328c26e83ff275a456c32c8437069614e4919884f0ec2105c51c45398bfa576a26ec057171512be10a8d53085b085402a818700e910a630f8512842b015410a808305df215c2c78761247e2d6c3ff871f05dd0cbe161834927310bbe07487c084eb035c1c082ee842b12bc02a418790ae09d20aac65b1749038e32d8657173d01561cb806900aa05546b2884f290a038ca42884f100a0d0c50a8429089e1a9462d8d4b1a5a061c5fd82151abe19c45c884dd07de293a0c3c187041f19c45c884dd07de06ec6cd9387228e05bc4898f0509ee32a20aac8511a8a213ca42815501c701d41ff80e314290556a428851109e0d0c50a8c431a2a10a422786a51a7e05545f1820f16ea08561ff80e381c60cba107c671100a521430281bb02f64e1c1f283af0c364a220aac851109e0d0c21488050d4a522c69f844f1a2a310c0aa87ad16ea061e30f818682ab159437b80ca80ab01546b2805501060e5c034820f18aa10b46a2821507fe05545fa442d810635141f08da1275a02ac2db43e182622e2a0aac35908b619c421c907d0e4a11cc0b785fd02aa244a10ac131164e2de42af84aa841f0154041839700d2315422d8d4506b2083c30385fd042a0ffc5fa843920fa11cc0b78913228e38d4343421597ea1e4c5c5420f889257dc33695f301aa064c107857700fe0b246d2832b020e133c4fd420f81aa19b4110850b0aee01fc29c86a70b520f8202ac39700d2083c6a5805518b6177410a8a0306a210b210ac069072e083c02a8d4b0bba316c33894d325be08543da842d8ce201d422986f31226451c123868701da06e437e42159bba1c2a0aac095228e576410a405580d20e5c1078d4b18b601542168a030cfe15a4aa08577085a035c22985550de60d1c0aa80ed09ba4de22aac6711226451c3a78246885b521434890a10c3e23b42aa842d1bb91556aa094d30a1619c422986f32b46244c2ae9147048e1a1c07681b90aae155426b86db01a21b5a36dc67129a64b7c59046918bf21b6c348833a8db719c422984dd0db51bce229847308722fea348c7930cf101560348397041e352c224866d0dee018c6ee805521420ffc30f819b047a581ca3a80da8c97195c6af44dd9abe18145c8405580c650fc02a420f872e01a4325835909ba1bcc107920704761a44385c06307161c16ad793e2841f1bcc03a8359041e50fc03193e904764ad4ad186f58abe2c5a379c6910bba1b0c37945dd80ea187c1ff820f0336018c4028449290a14bc94486470c9a0ebc11e873b29bd137626e86710bb91b5e40283af1326369202ac6f70716015436b44dd89ba23b430f90a1100a061c21686f38d5e018c3298915114a534c5d28231181a02c456a4187a142112433693cb033608f406480db1162061a36bc0631cd113762b484dd14061bdc628835908a62cd44e48ba489bb15a41ac8653122a229426e86f729a62cd45d2949b18a113762b4838b206201548c884dd153e2b44a4e8ab48d5f195c62846538f3e3032325c39700d2310c32586530d2301d4a4283c68ca75284265464b80d2310c329864a8cff428433bc61f085b15dc2164653a90a0f1c2b4948b16ea34fc30281d48c9701a41cb8c430bf2522c265cb13047715943194055900a00042859485089219b423b875104760cac02a84d720421bcc265893312c21fe43e7902d0fe2207c1d784f327b90f1e30f852f0afa19341e3460d82de4e1a303c6710e4a2fd22eec45b2c0e1c140768753048e233c8a388f512265692289c59d099a15f404a8501096a0bfc28981010aa910b626680952c0e140408381010859171e2bb93ba8b6f328c3958d5289e313c41ac834b181513c6620834f180513762b28c411816313c5d18657227912f6627856515a112c621b92de8867070c84b443181ae28221cbc1d1195d0cb6394882b13a10bbe04a82ee83a31f340e842718aca09c2148c3ed0e15084e2ff929883a30a441ff80690426074460e8cc108aa0e5c42782d1094610c413a832d19a10e7632d84550ce2) (q (ReplayFast.packedGroup 6 0xef469e4341823e0d048c78c51077b17fc19e4307a90a201418391b88683463c5d2834127e219bc19e4341a31e303219ed3d301050c1e94482f286032af422a960e85e3196c5db42b98ee64b22144d509215d0a1e51b907f180909c60e189f8840f081c92f417785122c52082cb0902ee4fbc64140ff81fe0e7c084938101bb037405480ff073e04243ed91710bb9037607f80dd073e45c408440dd81fe280c33780a90a8603742db86d90d0616a44b440dd873e042407f8419140619bc05485432282083c06e810516c22aa41388b7284df1594ab741059566272c59540dd96662cbc54f8b2d0f062c8a054c0ff073e042423880a901fe11c42a1806303b203fc06e884f073e04243e380dd109e03fc082854314060e7c084855708ca46f40de8dd110e213bc1798e4d2231041606e884f01fe0e7c996810881bb0e7c08480ff026202a48a080dc815311949ff844706e6035c054842f133103762a1839f021203fc20c8a0300c6180c0ec80dd068e04140de8fbb1f5e204c94d41058c060554373896d12ea22dc48e890f185e2d4456740dd8a8603fc03181d91406180c1cf8109083211949ff8131088e0b1c08280ab01ba2d943b7826f037a37447dd8faf1d0a1de440f882d131a2d8a137c1550dce25ac4528c432aaa2e92082c465088e0b1c2178307098a0c044cc8e85131a0bc41a0833d04de0ef477f828724ce0ae2054c447058e0dcc06b80a90aaa0c1c2628105003d03fe1cf81091ca203fa29bc657170911ae46b8d26859b03a499c40ff8a8603fc36b81d588e21774166866f0db22e4459a8b4716ea2df421b836508aa157c8e540ff873e042473581d50dae37342f1846b0d4e2e1432b8b8b28d203fa235c6a703aa1b5c6e685e328d21ba451086e908d6345429b8d228dd319c432b948b193e2a2c69146d7873e4e5408445e38a86316c2a18b3503aa150c2f18dcd0d5e0e7c0848c43181a31441b284370c0a1a9c36d91c90d33114461b45e38a86316c2a18b3503aa45e42a18ad50aca3e6462a86030d0a25b445b8a3083ab0e7c0848e6b03aa2e440ea87cd0bc62fec3c98d4a8bc7150c62d41d58f9a150c0ea8699166a2dd45958b4708aa0d9483e85e30f6d1a660ea87cd0a860e7c0848b3516ea2cac4e586791565075636b86a70f9a07545f18bf50d322eda0eac7cd0cb61e4c6a2860303a91b5e3e686a70dad1b6e33786ad01051b5e2a18c55174a310cad886cb92ea247420f46a7873e4f4c084453788aa19c432b89e72bc625d429b8c7c8d3347ac26ed1490bf50b362388075171503fe26e845508b22d82054c2cd01fe143c06280a88d2f16248ea4105820a0d02348cbf50cff38a45ec4679821a581a329c50b0d9519362fc8082821f043c4f54619a9d625aa303c82d13dd170615982b72075010e02194e485732dc415c81e50f1d0ae67d882b91d4d16f637c870c8b7310fc32d822e8b6f283c30c8aaa867b10ac1cc82f3067915561b982c7088e29fa2a1c39f231e042225cc32b0469127e1a990008813195c2fa42d38bfe2dda146c43f11c5083e32d8b2a832319a42858107020203444d8801e8037006c75641098f9a04220bbcd2d0aca2c22084c055072e01a40c8810902ee114c107884f166a2da471481c3228e244c1468dcd165610e42e7428d8ba651a418d8b84841f064403480550212083c42b85d303b240545b4420f821207ee0348b3482ef2dd4084c1910eea01542e9839700d2029c28a8177041e04242d587f303f60b4c3a1828d037a07647db86971f650a360848dcd08a6180c2e98ba508720d441fc81d9186e11b40df89171f4e22dc1c0840883f701a41cb8055032205dc10781091b9a213c0fd8055072e114c6be91471226232c45281bd014e534c3f985ab0c06174c03481d90aaa3ebc7db865b226a555434c89ed02de02ac4cd855d25ca269425c85bb0a861ce41048001250e1f3c07486e90b9e1fea0fdc1090c06174c0ec8c37037e0a32084c45303f635f44659147114a244c24f954113da15742e58555293a348c0848c9e8aab2edc0848bd8893f114c0fd80a7109e180c2e0816f2c420fbc69186571afa233445b88cb129215520fdc0a70c06314461b81bf07de07ec24f8ba483f717048a0816f181a07ec45c84f6841f029c621820f1b9a270c2dc85b68a8746cc286864d0fe6082442292870eba150a2dcc7430c06116c0de90970aba1fcc43a45b7814e373422d89c31afa232c4528c8f17c610fc2f1822e841f310c10781768aab42fc3fb8554841f116c69f820f217d155657e85b907ca1f7438f8832841f1fdca064177841e114c0bb8d7d228e244c4bf4177841e15546e6815502ed155610780a70d5e1b9c4b58975114a24742aa914118a252745d245558ca6083e6218a990ee2270a0c8c055072e01a42aa81910bba2dd41078b351722114c33783590b6e17f42de8b2b0cb6272c3f987a71566035c36445bd8ba651a22dbc7251655083e5ba8dcd166a2e442e99469170a195c4f881c316d1064623881910aae116c6be9147122616dc428820f17f610e42e78d2c841f21442ab845b1b9a083a2dbc5571afa232c0de860308e2174c2db89c3212e352c427879b0f221e5445d81d91f5e3e9c7d98fb110460bdc41795628b6f25242ab8dcd01be19b4782948b02de16dc84b41918c0611c430385bd0cf2) (ReplayFast.packedGroup 6 0x81c3038ee70542438a070c43b0dc100e600781990d6e00e204fc1cb007f3064182833b231e106401f8c8718c2216ca248c7b0506406a01fcc190676463c03484190c92119c36780b127e2108c2fe86d50802216c128914f1e3e027c0708047007e086236ace8b1a791b3e19d8bf08c932b845608b0d0876086c42d8b051c260e4c3244419a786463c034843506763064041866f08322b845d78c610cb6114c7418e8b1939106633784190d9e196c211913d1d16333a367c069086a2ef42298e8b17de550474144198cde06ac57784531d1616a458c433ba786119c60c86cf0832020c3378a0512d225ac4a688a529e60cec36a441988ce306436b8251010606e420c8a048daf2f8c367c6cf0cae3064041866f0bfe28144b588a50dae53cc21c93f100d202246c98c6918ea1b862288e828daf30640418a0512ea247436b897b17b11b5e60c8083140a25d448e86cf01122ea453e845117891b3e2338c1901122c74502896912d6253445286cf0dc20cee12881b906751b3e60c8b1d140a25d448e896b114a1b5c03494f30d9d1b5e60c8b1d140a25d448e896b114a022456294f315b22be422895871b262bfa36ac08901062bec42a8c6a8d9f2adc3cf8ab88d5f392c4854649960a269c076885b269e03ac1a3933b0ea622045774543a31e242a29ccbfb0aca2b1220cc969129a0cee3d18d6c80e70cec039428998b6157c625422583461922013c027166907461ff888c82ab08942d0929681130744144839f011201a407f8aed135205520e8c39f011201540e88069051210643e6853901fe0f0c74b45398cde1a044ba891d0f3e310a275cad527e22e9220cc289073e02240348c0c851303fc275942301fe13ac1ff82890a720a2420c854301fe02241e1839f00aa17fc0e8866f10a610dc3cf92df1226451c7148b048a8703fc24e84eb81fe13ac1e1954089d70e7c04480ff00aa106435782890bfe1b3c27585428d9f0e7c0448055051217fc35784190cde074407f86cf0daa128c25746d597b62b04a6992de8d9f03fc2db83c316350a263578419073e02240e880550cde174c3408975123a1e7c14446afa97203fa2a1c3c317e113ae1cf808900aa17f40e8845b01fe0ffc337854306961e7c83e891302de451c12281b909d5150e1cf808900aa03fc2e983c32ad510661cf808903a2015407f8543078610622a1c45b0a851a9ea1195408bc71e7c6b587468b6f243472242f392ea2474b07428985120ae66a281c31a290a263388969228e1a1c4928244820b1154082408981fe0f0c0444105ab0e42bc59040899ca2463c04480ff020a0bcc8ad8289181a0ffc2aa85390d0a157408682b88aab25d448e8c5b0d32561a179ce5105e512f65028c5085e70a248c780890d5e303417980830cde10ac50284bd0d0510ae4ba891d0d3229f4ac38ad28513463c04480ff020a127462140899ca203fc08283ff01120bcc144915b0caa15542db8d650a7210aa2dbc43701fe456c32a83650a7248ca2aacca3190603fc8ad865508aa070c29c82e685130bcc04480830aaa0a2432b864b0d9e348a144c4550ce210ac2ff85a91a5a0a2458c45a9886e3a0c58d442b886e11541739233038610aa2aac08905e6020c1ce841908aa150e17381c319050bce07f810503360bca262c3651641022607f810507fe066c22484c5275a0304066930b24aa02244ab44c581fe0414a11819b093a0bcc041956b0ce21a04238c969228e10be7148d1488570d94696439d8cae327a183c55f2bcd02de4e5865b08aa19c41b2958720fa244c48a9147114a1a1c123957900be057405b80af031203e444b88a8820b463c082830718190d0604a84c4860f041407f834115d24e445db91bf193e550407f83ff073a17f42ff830719450e7633880ff0d0225a44b59147114a08bc641816f1c520bcc6514105a31e04145d28e51020a0d048c780ff18b62b549c88c4314de1ab46254105885e0d04aa0810501fe2b149c88be3086e0b3e1ae9232820b550421786710d0225ac452956702de041407f839d06f60ffc238937901da215cafa88d9085610841679483041111c6338868112d622946eb8470873b550421786710d0204141a0830d1636271ca56839d1625041621795410ce21a044ba891d068203fc0828ac517f64e442fd8be2820b10bcaa086710d0225a48a383410a8619c49e98b1d1c5204122a1c6710d0225ac452956702de375c4ba891d12d2451c07f82f308e217ec6b284ef9c5234b2238c0ff27221ab469b42f387fe521430f880523721dbc3b482f310ee1b5441b442fa31e10bc5d2842f0682463c07f847115aa31442ff838318a913162668ae288e310bc1a0918f01fe316c56a8c51272217fc6218c5514de428433b8c4a885f10bc07f83ff0bfa2fc42ff830717e90e0e38f8095099a0e0a217ce51068219c49e9842f0bfe2c6c6af86ad0922353a217cb1d1aca1ab42488d52877b34c42ff8d2e86830d04aa083bd08e219c4217868088e30d044e584710ce255041de868112d2451c08f93d3010638a49ca8c7888e30d043389541077a1a049f8842f92d2451c08f93d30cfe020a1dec5fd068203fc1ff83bd085e2ebc2ff8307176110be08f89cb27a6020c2ff9395190d10662ff8c9e877b047c1de93d3010617fc5f843bd86824e5433893ef13961194a2a8565023e))) (q (ReplayFast.packedGroup 6 0x244c354907d0ad6451c47781750302250c4a08687048e17c402f80f510da095c34f869d0eaa0c7a138c089038a17fc1cb822f8ec646e468341c588aa19c41e0403f82323bbc01f8baf038a17fc1c18bb0838b022408b8ba8817b0f9c138403f8952046401f84371dde0d2cad18857017a2f54133834b0bc6147c49c40bd843a384c2cb403f9ca22f0a003c061007e001c77781c5060a02f41178c9d29e622f4452914712d61a1c50281b9145e3282117c4390ce2047c1eb8c91142e37042af896912d650042559147114a08bc34343d788aa060c1b5907c817b00fc03080071dde0714182845507ae163c05e8d4c8b1f3bbc0e2830508aa53cc0c188bd114a41f48a3896b06961a1c50281b90b1e1bf466a458f88aa07147778305030641f4a7988a50ce225ac341855d068e1dcc9d943d7860a10e422a8671023e17ec537836512262454354907d228e22942ae818302fe05cc3438247046229cc05583d6860b10e4044830518da31d42af833b2b450c1633880890b721a0468685fb14de244c67991470bfe1a1c51a8cf4838b3bbc0298435038a2eb45da855f06d6568a0e2ceef00a6045c33883050d0615740e28bef0bfe163c5f941c58ce217ec6e089132afa451caec8a2e80a702245e78bc90c1e2ea2003c061007e014c0e28007193e10e4a7988a5122a16a61f99410800f00fc0308053038a16a40f080071abe10e432d85fb06ca245435488a50aba08c405586ad13bd08be1178a6904610f5e002830d07ab02541c38152800f196c28a84550ce2047ca7981830bfe22f4452907d228e24544b5834b06ca1a1c123897b0d06017c2b58941112e22bc00341c58b5202240e28c6f0bfe581c63841c58b52196c33880890b721a0c2ae8d03023e07842ff867d0bfe10e432d84550ce208742fd83650c92244c48a8919123a41f4161914711de229443f85b302ea06042d68687048e017c07a927f0ea6287c12b81c510f20f5c14283d50fa221cc41f86a10e5e24e4362879c8cfb581c68246498872196c22a86710bf60d94489891520fa451c452817503021a1c1238231000a581c52045b988aa02244ba891d06763dba2d4c4390cb6115433889dd05ce1a041f281b912d62294962822e86770d741b58c7480a701845f880530bfe581c5fa430592ea038e48e8a9680a7003419d805280c30034030811104c60c1462885ff01c50c1612f83051b323144071d4f3114a394448a8c1d0f3e4f54604406180c200fc07185a9001a30346258a6f18b516a60068b9f0bfe2e842be858f900a2c1a179cc2b17fe308c5378b9681c7038c030c119023e00342d485b9086a1ab41ca857705e6086c93f87530b1e301c60a879f0586114c489891520fa23bc1d0817f02e60182179cb9f0bfe0bca2dcc089184a17fcb038c268b53003412f86ad02220e541828d990b1e581c626458f830641f4278c45318390e56278839485e7581c5d0404b88a64a4a01fc00d011217f401f8eef05e616a402586710d0225ac452858e809717f4610804b114a25ac30f8d99187916a61798be28b1f106464384b5a9e631aa20ccdd70b7234bc0c18ce8860f2e6c6018c39060e3102170c349058628ec17080ab0a3e05447ae8ff885e700fc77785fd083219c422a868112d625d4452891d096a25ec5ec94f305e6327a25ac5fd1dde19c404484a9096a152e0448c76896b1a044b588a51bae33ea254c08917a1106620c85fd001a097c08883051b32314400694f3114a24547288c1d0f3e12a220cc03f1dde17f420c867108aa4de417381170bfa3bbc3408975123a25ac452811f001a0224029809f0e4a44d4aaa8c6f141a31d41ac8986883300fc2fe80e3801a038c088830505121a1209bc79f182629bc60d40e3811230ac0298bff14de308a05fc095271100fe05f89c10bfa003462186710d0225ac45280e3026e00fa071cbe3017f17f405f80e30677550408b40e3817e003407185fd02220c146cc868108320cec254c61f1811106630e8c4c867753cc45289150f3e187c36d8c16860b25ac4ba88a5123a53cc54b8c06822300345d240bf8bfa098c3388455017e163c08885fd04c602245e58ba929a6195c16740bf88aa19c428a800d0112014c32d872526f21a04173896b00be229489a955502ba00cc04d8305141a02fa182c6710cb61a044ba891d0bf63432131c00d04bf02246164137a9e634fa088c65b02221c9208bc4550ce210d41f9831482231a041a3896b114a2254aaa405381122f3c5e58ba9026e2e5a025cb9b29e630ea01fc08919e10036006918f18321aba006ce8b04c6119c01f800d0aba189c029819d134e4f5c12f924f00964124af8821880a7098c60c80e7007e022423389a7022e04440a2862704be024c029400d807e30648c7838b096e0032029c4b50b9a4c24029400da046119c12f89a70a9651fc0064263807e038611195d108ce098c23380e104bd081e25486828343229451e40e1834212ec730409fab0e375c67c403f807e4f0c31680e1013e020c33793e90f4a3a2c64f8d3f1a46357c22885a881c3463c0348657007e18b49e187a5013e020c33785ff040e3a2c25b80e1060a323c69b8d4b087602d433e4305811248ec73340e18cae32dc6338cc101c23372103c03f2786027c04185ff0f4a497c233918f1cfa18b474584b707161d34ad790ff2176) (q (ReplayFast.packedGroup 6 0xfc32d80070112026c3388001000a002456c802d0d0615743b09435163a156456d4009800a001c000809b08aa19c401f865b01122c0401686830aba0d746ba907d030600cc58a40058002026c338803f000e02240028adf15b22b9c0168dc0800b001c00283652b5900160008007013600fc32d8455087235d4239805b1229000608c800715d2001c26281e1000e00fc04d809f08aa19c421c865b04361aa4919907d08e615740bf81731226245493f9147114a1dcc34382472aaa0e2c398805f015e37bc420825b0002001400485db0b2e54aa04fc0891601026e006800715a900fe00680070136039c01f809f016e02e45d68659098639445d340b98ce210dc1b192df2bca39445dd40b7934202dc21b8363240e568a05bc089176a2ea45d6836f202d027e5ce8b93050e15841b18f1f1e1e3c5424a87bf1745026e044803f0222046404d8bb517520dbc2b2843505e2568a04dd0af1226451c04d865717e21724348409b8ce210dc96f836302321154ad18e830aba2f043b9927e807f001c562402d939625a44b58975228e229448e8687226a53cc57881b902de05dc1f2950a800f001c01f802c810f0e4ca1d8e28807f160c019c761259203ec3148857036e1c6ca0287c0805b00b46a5809b006600b4043803e8137001c2bb927f012a12b43138653094a2e1a043cc8f0ce2124469b4073991a375c69a403f805a2f8a019c00d188600b60398ca9000e00fc04f803300e62fec05c843908aa19c410e811f011233741a596050f3e1aa483e8cf914ee244c48a856b02fe451c1d089410d0e091c057802c80e700cc04f803f000e01cc043809b016d0316a609512816f02542be80b7192d02e62fe857724fe0254256825e813717f404a84ad0b12140430a84cf018a03442d0809a810f001c04f803300e6196c1b285fb0d5224544529555015615741ea407388aa19c40448073010e2ea421a80f508e637044898bad0bf2451c5d88e291755021e2fd8913228e1a1c0dc80872a262fd2043c5fb1226451c33f4033813e1154338803f000e047c044830d006603e40438439022e31d450d8c9519020f9c4bd89f921aa244c0e080b9111d045e2fe811702ba34b421c84550ce20f9c4fc8dbb0372544c6a8415d8112144c68241178112045c2ac8d2c822f115467c833b1ae903e60438033013e00fc00380f90cb611542fe8589035a02ac1f9957481f30224686408797f600ce04f80070b560784356815d0cb6021c01993d32536328c3fb8e93190502de32d86710abe3704354896b068e045a019c671011231b42af8dc1280225a44b58975228e229448e80330d0d021e21c865b061a1154338821d023e078405b83650bf61aa483e8913122a05fc0b99147114a239434382472aaa017c057800501f2096412a94e71136525404a888b0ef6021c3b98d8882bb19c4044815d175a2ea407a8dc082bb19c42fd891b127a37045f5409f800e003404f8c5b001a05740c48c0d14de312a0c4c089001a0bcc21a81c517262e745ca855f0c8a18f431f85971731057600681110aee303432d927f0b7e02acaaa88a5122a279204fc00d18b61ab4088809f00a5045e452955702a5027e537800d1895014e0068c0c807f00fc003920702ba1154338868112d625d4452891d0312014c57883f30112027c63a4053822e014a0c4c15d0ce21a044ba891d12d6229422a82e726f216ac0f0958703110576006808905e604440ae8c0b1892375c452891512f630d20e2c65b0cb22e720aec00d181a0444044800d05e629bc54b891b127a36642148c46807f001c04486690d5a057422a81c5007e196c0398bc1176a2f3c16184371ede245447282670e4500fe003815d038a19c401f8680838b071407a86850aba49fc04a84ad0c4e097e3298b8d0a1107162d581c50cb612a20e2c67103c24de44f8868112d625d4452891d0bf6062608b803282bb00343568395000e003412f8435031225d40ae891d0bb22ff20c4c00d022236641e98c5482bb00344ba891d13c903d622a8975123a2a1204dd4cf099e051201fc117011216e463a403380be022452f8a0d226a5554019815d0312026c4564007800e34fc07a8007007e17fc0bad3d51a8903d60038d3f000e018433889c1038901860068c42807f001c006817500c208bc338803f17b634f464384911a5d00fe006800702ea01841178671011200fc07a88a512d6352c6e08d36845f2e6c6018c4118720bac6084061800e003469f80611382310c69f8671038b1a044b588a501122f8ca798cf082eb001c00686ad02ea071461d8bdb1a7a321c5098d2e838b270404485ff17c603d446188a5127625ac05d81c527a6350a0e2c6711b824f4c1de40bb9806310461c80bb05c905d635680071382003404483070ce21a044b588a502ea2f6c20c8c8682eb001c4e0800d0d5a0c1c338868112d622940448be301eb106425a40618bfe581c6a2403f97c6001e0308007007e03d42a5817510ae4f5491f8c99259e31ea0bac455030641f41a388570e3e381207ac03f01ea05d408c8e51038a3344b028d16838b11541f38dbb1a9d06061f995fa82eb1154a798183114a41f448a896b069625ec502846b196d03d601f808901ea340c0e285ff011205d41cb93d5064905d6044822e81eb00fc0448d030a2a1dd422a8671023e09c43cf834b0586) (ReplayFast.packedGroup 6 0x26c04480f50cb210dc2928239083a515407cccdd1a5a15bc68640f5807e02ec07a8e5101f1027e04f8b0081f3299c32c84370a4a2c8207ac4650176196421b803f0a4a19c4000809b011208e421080b71a5a02f468640bb803a354c01f8001013600740448239083a515405d40e399f633242cb8d1e817733ec6ac85451a3d00fe0068c55001a000404d866f003a08e420e945515da155401f40b998b629ec56a40b790ae0dec330409b816e10dc04480b90cb2149404d80bb1a0e359442b80c99c26087466b85971a4d02ee32c84370a4a39446b2409b8cb2022405d80c90136196421b85251abe215c709821d19a2165c69140c98192394432c84370a4a357a064c659013502ee32c84550ce210dc05d839706964724062c5ff1a0502ee32c84370a4a02ec7288d00817711542ff82e70386339a05cc0b7003a354c00e93e91a9e026e21b809a816f00740068c4b18aa0074006892b011202dc2af8c5b10ae31442ff863120bd02de337868312ea038c6164093886e024a057c37b021a02fa049cd530a4a359203bc4bd18a900fe1448682805b099c616401d805a00043368221001a00fc0578001007e00b400681710cda088400e9296807f000401f866d0442142c94b85a3109a18742668571082a26ac06483b4807f01dc01f802d000219b4041866f140a2c4c049948b2bba34f2057d2970ec2168c728842c80ef25a48a3803f001a02bc03b93d31156310a057c969228e00fc016800d010610bc6214077807e00b4589403f815e000401f802d011248ec05d8077017231dc05b8c8280ef02ec22a867100ee02bc01f802d011225a44ba9147123a1a1c12381b901da544c0418e29023248ec239836f190102ee01f805280ef00fc0168001001a02bc062866d044201dc05d40c5818a301c073ca0500e503164b49147181a19c422a824701da022491d839d1d06046465440bb88aa19c4044923b073a3a0c65440af807e00b4574403f807e10dc0168001015e42bc489891b228e24f405cc67108aa091c076868703724b7c05c9513010638a4a6b8cb6817301cc7148a051a4502be01f8089005a02ba05bd147122625ea057cb01015e020c30f880527aa041405b8913018a262205bc4550ce210dc0828b2112260d948a395a3048e15740768b06815f19c421b809f817a2c2204dc5ff059d00fe285802d000219b4006803f0aea394442b9439247e24dc6d28739041100fe01f80010cda00346288093833a05542b886531cc61854a6680db0ece133c897403f805a00043368221001a16ac01f8077a52e4f5400ece510232215c00e87d5247d00fe0168001001a00fc039c08300bf088433692970b46142c42688050a6a4aca01fc42b140900b60028000800f099c42b9006800b276c2109083031a4d2406a937b076a1712000c00101da0014003802d007e026c3388857207e113c12388cb191e22946eb8d36807f00b4003800500020034285857500be00fc33487610de201dc03994b7023a3fdc6d282270e720c9ca0740738cd205542ba918d04ba12ec8ed938b0c4e412439c87b0807f022442b8e512a8a0074a5b8cf1036a00fa02fc2ef005900fe78f8f8b0306017a016c007000a0004076800d005a00fc086822f0ce2024c22d8247119622940398001001a0014003802d007e0434117867101da024c22d865b135e157c69b4093997231742488cbe805b00146a58007000a0004076802d191e065c589402d801a00040028007005a024a04dc00d000a310a049c0891886323c07681970126043458940938ce233c469f94f3117a33048a3940680c315dc0c8405f961a02c4643402d8aee04040838191028a12b431385a12329002632c84c2800f2f8c002c02d000e0014338800101da1154123914712262bc44e5800901120fcc56c402d800a001c338800101da11541239147122610e41ae8472800b0034606800d0012001c0028ad48013001c000802d0011016e13f8508805b19c40768455048e451c4898af1087204341f98455228e244c2398351072d0026029800d000e0024000810d183a5814625400985de001c000800d011204341ca800917fe2ff4229907d030615dc603866902aa0642004c263021a196c00689e5122a2294aaa94f3015618546284007800203b40448007022219c422a8247228e244c0048ab7175210d41b48472801342bc18040078002044433880ed08aa091c8a38913021a2edc3cf8bc28003003404480070002002432d802d00b6300c56e8c8518d619c42b0820680b700340038001001200b40738089188619c458980b127de3bf42b090a319d2024c13b87e4807f022401f8c0315ba32146358c8d0ce23ca451e403f807e19c402d899f27dd016e5858491162100fe32d80bb159e24fc46393e4805b0464004865b000200340038089005a300c56e8c6b191a19c421e85650d0625ac452823129e602ac30a8c86805b00240008007005a19c458984231a9500b6000806080132f8c000c007007e0004004802d1396003414380e710ae3c7a016c001001a001c01f865b139600241439555114a2454073808905e625ec600865b2aaa229448a88c311d23c7c4e5843906c650bc4b8813708220b7c1d28f1b10124a6a004c03f0002001c08c800d000a00243379607010500264e58c0b0e66114460040059396196c34c942e8003))))) (q (q (q (ReplayFast.packedGroup 6 0x2540db8102836b00042b68111800e016c0da80950c62040c0888d4f0bfe00fc6a94111800e04440d180950c62040c2af81b79abe00fc2ff8d648207115421c86710cb60c541f28102836b016c0d18455000e10e421481b51ab206dc1cb835920fa11cc0b78913228e1a1c0dc85e907fe33ea0dbcd530ab2347a0dac00700b604440d184290abe35941488d2c8223001c338865b0d0625d448e8af107ca04420cbcd5f03063432088c96912d6451c4528687226a06e40b780952861016e0888c43022200040cb837307020d1c003805b036e174c0da41b7800e10e460e845308e6246c49e807680b70004003856d08520a24278865b00b63bca088c1110001014604a8589095a1b2434b853b09321fa40284197832a065c2188000836b015460e8c5b18a230b422981ad86b24a4a0cbc001113a310c0038001113a06b40da8c1d0512316c6288453032e0d64337907d00aa060c61641b58002227404a809b0c621c7c16292fb099a55a427041ad800e000444e81a3183a0a240cb866f00aa31546169513186e06e41419402834708b400041978872196c0718c5a8207196c04987bd05cd003e007810c800f0004116800680b30e0410689a724be040c07e8741038e0c2c02c8272829f053c0c680c311a5001e000800703130df43a4410d8b4a0bfa003c0070002034c2258235031a253c3598000800f2f8c5fd8007086a065c22a81a32a82481c0c48bc306b211cc48985f9021906260008007032e068c0c49206834719c421a819503462f0c071855f17d5068e0ca84550ce210d400080d717860d6423992331226451c1228247037203b42fe8615145e02ea0cec0e31785065e0008ba50223042c3ab80cf09d9001e5fd8007032e19642af8bd1032a0514088419797a2001c0ca814500aa000422381970caa55049038b8302aa068c8fc8dbf0aee1f6403086bd25520ecc93f419788aa2fac5ec80d70c2a070c05d82e6822319c408886828313035c2bb8188832b4e0400040078002001c5d241919412205c02c418986e64af20bfc34b127105de0cf81f882e71154236417190ae0e9a0b6c43f0b5d05ae2b184c882cf17745c7416188ae0cba0aec5812af505563348154828b174c10a4137820e171a098c1e107bd029e0f080a6823b1b640104119872e32aa054c1e1015104261cf810880ab0e7c02a411782d605b2082c1e10261015e28a80568187030c16440fb83c20c4a07ac457061d038e428864480a721447414007832a01a2000c0010802001c313846110b6177a016c27f263a4c24730401d8a1619a42bb815503221352006c4610802216c31485de800f007464f802d00a60074000854b000e3e6404185ff01c62eda003c001001a02247cc800681c710f4071405380a6007607a8001011203ec222801d10ca059c80382671a05007600e80f5000203ec22280891a06357c2b2816704ce3fe42b8874d0b1a353a00ec0f5003a2c6a07dc0f5003a00040068b1b18a2392c3388bf127ee108c45e91472b124e5466740f58002127407a801d000203ec082843b1f32020c2ff8a0501c604464b4810da28e1a42082c67101122f449f885ff02033e6404140fb81ea00740008089160210ec7cc80830bfe038c56240f5803a00040068f99010619bc2ff84ea81c7195c0c1809281934c747ae8218818b19c4ac594f281772fc42ff8bf481730314683401d80023e6400e40938ce21864340405b8cde315200ec01d005b1274000401d80020034044800788021f7c318809522e6085c0b081de800300b4647800101261964016800d0112310c58986710ac21a0c4b5896f11ca228c05a8cf104ce0d7c09e82e30c62020453c871f0af6016c7fc400180020e0c00e4001803a00040168089017233c469f819d250648d400340b9805a00346218d4508e2281205bc09501371c7c34d40998cde19c461e401d807e00b40498a79003a1d3400080890136067494192351ffe02641338cee813700743a6802d012629e4ab5863120b502662af8cf104ce0d842404093805a007469b402d8132024c338802d003a022491d8c970cb2152c05b80830c3e02e432c84550ce20f9c4bd89f91226246c0dc9147127a091c04d8682817302e4341856115b502e6044923b012600b4064854a8133024c338802d0172026405d80950112038c2ca871f15c6197426984d104fe46dc39440e39952320c2058dc0819325d448e85a8817702240168c76817300b465180b7811248ec0498671005a152c05e8c82813300b400e8c96812700340168c0c807f187c266953d078d00b6049809908aa19c432c803f0c3e00b4489891b228e24f434382470d0606e404dc0ed2a5900b654b8099005a024c0448a67160102660168093007e00349ea80b8805b024c01f8089005a026421b8671013619c41ae83f31d9603b437e409b83720fcc4fc40998cb210dc2928d0d01320d74ad140998aba0d02016c03f001a0224616802d0c3e0fcc04a857d099a2424959402d8112003401f8001185a06e40e481cf067e187c61b83e70726114421b802d06ba11bc489891511fa23e41ee83ab0fee05bc9ad823681270074044800d007e312c402821d0126215c46b8e1301c5024e6ac85fb1226451c04c403f8002026c00e8089007e02ec32c80f5010608e4049841d0842215c68380b7019103d601f80bb0002) (q (ReplayFast.packedGroup 6 0xb0c1468ed90586099c0b640c582ea0074427821927b6031402a80d19a1a214467840c582ea007410c807d0aae19c44278343083a077c40280c510a2087c09b85dd23a6292c46580d11abd04de10f884f02ea007410c93db018a214466e8435068610740ef85c913b6357c0e394f3114a24542e740c582ea007410c807d0aae19c44278343083a077c402821f018a17748e98a4b119634fc068c8a52a26184c4eb85a7234257cc0e340c5843e05d4427801d04320d0c227841d00fa155c50a88050c3e172469f89db038e03140dc89930bee168c2d283af0aee04dc0688da4843f05d400e8219007e03e210cc5191a890856a7494ca82eb213c8c693d502ea00745c58057043d05d60ba801d00aa4f546834175a7aa05d410a88c5003a335c5fa88b30432087e1778d528433007410c822d194508661a58dbd07ce349a10ac8c5003a05d400293d500aa354c4598c5519ae08b46938ca305860d2c21a83e709ee244c48a87cb11ca03b4133858305c105d600e817484231164219420d88ca388c5d991bd0dca1cfa04dcb35009a30da019cd3f2ad6145a016d17b1ad90076735802d021200cc67380330ba600b403481d9021200745af81bf072e118442788d5139900ce016809b0066071665b8bc3009a2d4a07ac1c5022201341038b34809b196c07a4033809a0074230802d0136213c46a8033038b2da45ec81c5186d00ce2e981d90506081c7d281bf166900b6427801d08c24edc9a7837d005a0e5c0348c2d19ce31dc71488cf238223d4488402d803a213c9a7837d08c2100446a93b70066026c026820d178632dc60e8c6724fa0fa4133802d19a10836427846108024d3c1be93b7013604441068c8305d6347c38485770e3a2ca4151420d8802239a088cba5040e2f62016c02d1fe5013618b801c80670074427934f06fa1004019831708c24edc04d8111041a32d41cb809d18ca0fa4314804d132908364278461276e00cc62d8d0d040e34b2088cbc1179e34b41038ba281eb180c07a409d983632d41cb927d199d0076019809b038e196c00e81090bba180c02888511a1a03d469640518c06196c67880f51a290076019809b038e30642ab81df1c52451c489809d003a19ec01981df198215f442780370506403200ec0331832155c0ef8e29228e244c466887d119622940e18459003a026c0e3865b212e014404ec85108720852028c0330136071c427811101ae18c40288d3f29e635b467887f707fe4a24422809d1069081e1f481c0813b1fac1d7401d806607e404d884f013a155c0e3865b0ba6077c71488cb114a221c6eb80ab0aa6081c2ff820d10a20074ab54207813600cc427809d0aae071c32d81df1c52451c48981c308b2081c8df90970422214410ac5cf19b908460fc8d4b19820d3c3c887850f2a18c487f9101171a43f2106c0511abd081e019838683f3323c4288ca883bf34b44288d14838f2f8c4288bfa838b196cb0041c188b613a2019ce4b05de00cc0e2884f0136071c07f80fb0381071e17780fb16e90716177809b0066213c07d8b7f166903d60df821e80670bbc019409d813a01a2019c84f231a08b407a84a30c52213c2c1923f00662844026871f012a1ca207ac0f5047e174c42785950e3e025431885090ec21f0436e84bf05f608420b8cbf123e62f6207ac84f231a08b4427809b01ea026c0b883971886114c5d28c4b181a30dc1a583ed1b7905c66218ba51896303461b8c1d06961c4207ac06900b202761cf82ac8137026c04e80d501ea15b400e40f581ea026c04e91790bba180c73581090cde174c0b88557037a07144288d3f19e2292c68a41c59abe34340be8d4b2abe34320b8d25f2106571c90b409d813603d407c8e6b0212213c230809d19a618ec3a688430646174c02b8b91166a2d1c514826703b22da40e18fc081f3154c02b85dc81eb001424e81d10136154c73580f5233a0c44314874d0aae0e1c026817110a203e4654417199e2323c53c826714da423c1a48cbe81eb026c735863102e2214466e8d5f1a1a17fc21a81cb1a5a155c0e183e7072608743438e0301ea00ba0b8c09b0c6234fc2ff88610aa61d346478a7920b5026e177809a814f2da45a98b5f0ade2d1a04dce6b109e026c0848c19014e2cd40b881c190861d8451c8b69068e00ba0b8c09b049a029c5ba409b909e1d8481f8171083a08e42c18095099e1c7c04d83331bce1f020dbc975123a294c2298bc2836b2f443c98c2c82070bbc013c05b020a01d45c5810500b62df4081802700b604143388b911b8225a4b048b688207392c02d810516ea016c07f810516be009c338843500b6040c05e810516d106b602d8b748347157c0714195886a038c5c840279832016c013410380ea0f8202dc0010312001e0ca8006801f34f42ff8d42800f001c02d8103035a00040d180c3001e196c660956b08b60ae417341ad8002068c06b80518c5201420d1c10300b619c4003865b0002068c116803f035a1a041de8dc1036906b602d8103007e06b20dacd3d140a350a0d1c10300b619c4003865b0852068c0d681110d0506b64b491472a2104462448d368207065400080c300b604440da81b7001e001c3188095020611540e085ff00aa55b40d68d06801f003c33b41c188aa001c21c8cd106b211cc01f89131ab6451c7148d22836f000413a80070c62) (ReplayFast.packedGroup 6 0x2d6c38f87ff05990276006884f01de00b404e8175001a02e47968c77016a33ea05cc07d001a33a46ff8c6a813b174c016800d013a45c41cb80f51a0602e420440f5805a003404e9171072e1d0c33480f50e6e3cb207ac07d001a33c204ec00d109e02749e68396813b00b4006809d0bea17fc681802d01e6003407a835718ee265c0268bd081eb00b403e800d18d616dc0268bc6813b00b4ac488d101e6087403e800d0c6e33c463b87fd19cd00b604e800d003a213c06e84a3030e020c07a802d0bfe03e41cb88d90fee0fec0b640f9803a027406e81870106128c01685ff01ea213c22d831a81eb070c0b640f1869a03d203ec7cd00f902ee4b4914709dd01f603e800d109e30b4056c0eb0ee601a203ec0bb088602b4006809d072e0d4c079884f003a3e640419589119e23d4466890100fa003467340bb801a213c0778e4b001a02ec04e884f0496518407a40efa31a0e5a05dc00d18ed0276006801d160101f60e183e280a3295ca79404d8e3e161c17c84ad0c4a124c27f807101b6475440794f880734fd42f781cd007100b600e8b1a801b213c8c6801d001a19d40e0804d00fa020c4278d690fee00b40b380cb05a2014442883570b3e34b2028c00d03820b4433a802d02ce0074026807d0106180c337884f1ad21fdc11180f9073e01440e3866d1a2a4a5c0df84570b324c1c74a402d909e46340e0800d073e00b4026884f1ad2119c07781c70cb603ac00e8a030cde018c0659449013a21442b28d15072602ec019c65b006503be111844b28f6253c1d187d6817718a4401884f0ece1c24194871d29ea0f941c6821523cd02760e0800d038e0af40268d2d003a032c6a58cdd06ae11441f3846d122a2294a798a3d1abe03842a9404d909e4634026408daad617d2026c00d0382155c00e802d140601344288cc1040e077a026c00d0382155c00e802d1406032c6a58cdd06ae00bc696402d909e4634006804d10a2213c0168d15072600740e080cb03f20d9c075875308760e2c66084570586269c6f7808c809b213c8c681c1109e00b40068d2d01d61d4c6b487f703f2007406584b7009902366f589a2809b352c66e83e714b24ccc3af402d838200340fc843b109e00b40ef8393231a155c0ef8459003a032c0fc83670aca214410e838b198256246ff82c311a2154c20d85711c9d00b600681c10aae213c0ef918d038200340fc801d0196213c25b802d010628543a980f519b900b600681c1005e352a006c84f001a03ac3a98d690f4a118400e808d005a110c501804d013a4cb42b2809b0c0603c45ec82391785026e3fb839f16d22d4c1ad84570506089c48188f501360c7a04ec1c1001a1e94046801d005a02ec501409b85820c840768d08805b213c8c6808d109e003407587531ad21fdc3d282231f32070400e80830cde013405d8565013603ec30180f117b22f0c1c98457037e0fac74a802d120a2fc44a891df131d026e5b48b53165603bc5a3404d803a2b14559804d1611023600681c1003a150a006c15f013615947cc801d001a020c337849d272a47343fb808d013a0fdc9bb8b68811b307461b8b350726180c04640f5ab1203cc22d8716813b39945b487a9196d026e7cc801d001a020c24e81c11a5a19bc8e687f718b61c9c5c8400d81360074221933f06e2280c00680f50389003604d801d08864cfc1b88a03021e213c230837111aa100400e8a0302be3e6404e85650222307461b83e90506430c00691cd2ad21fdc2b881368223159432d8257001a348c1038cd0813b070462d8371068e0074501815f0382213c8e0800d0ea60274ac480f31196233c45288f529e60c841418d208137213c8c6809a81772fec5c8804d1a59026e00e80bb1f32020c0af825b0aca026c087c1111785026e04d80f116a616dc5a340bb909e46340af825f0aca00747cc80830cde02ec5d28c0d021e0034ab440bb8aca3e640069541239a1fdc1318bc30176116c0b8426384ae33442db8c9e84bf213c8c6825b803a3e64041815f038232a462d8bfb0b6e337202bd141162e015c559415f909e46340af849d003a09667cc8b1d15aa2bdc559845b037a35f44668901239a2c243fb8e9482bf213c8c6815e84af19bc37794f282bf00740d58f99163a2b545628af72c022acc0068b0924fa2c6a043c21d010d03c6301866f090d03be22b8393087a086c9fb80b105860d3445e88c3265223bc4748643107a20fc20b831f05be03b407780f104ae0a1412782690372057a12ac5650ac23122126d58901e6116c46788f528c2105a10ac43d073e09947c99595042908e61c9808d837e02320e0ce4b038108462ff8210846f0bec13b408d811a022a118c3570b3d08be5ba87271a2908b621a83f306d211b2113c3e90d61087e21a83f32bf90706427918d003a213c38f857b1c0a172c1c241758af6172a0b6c01d161104de33781c10d622bb41e68904818b48d498e8236803b05b40628f99003a03fc683813702ea328a09bc01d018a3e6409b917917ea05b45c580ff1a0e169c45e9147109e377c10cc7c918a905d600e80c51f3204dc8bc8bf502da2e2c3d995271a4d05b606284611f320074427934f08024edc1bb8cd711aa349c4738d06826f03147cc801d026e354c02b8b8a826f03142308f99003a213cae5849d269e4edc1a3837d06ee2fd466b8d531946))) (q (ReplayFast.packedGroup 6 0x2e62bb856d05de0bb204cc01d00c2003402d867516da522c04c868112d2451c07c406180c201d602f807480c300740308e8b1a96018405c801d010601945898565003a129c233800d16ea180c342896d116e34541f580df8d7e189437540bb8e0e536411095d102aa142c335846701be36dc29f94490a8e09843a2873d131a01ec10483af0b7902e600e806100ca19d45b68083003a19bca45800d0d0225b445b8d3f16ea103468a4065801a25640004061844202ec030880500ea1674737861313ae143c03286c10a564652030c01d013202ec08780fb01724a6c72887f716e6018462040b9803a045c8a080b91a95045e006810529422dac5978aa909862d2207dc39f003a0034000862928be02740ba80fb022300345888c41197e267c319410f803a026408784a72282044494d87f7045e310a088c775096e0e2c58985652321043e05d839f003a00340008629013a2c4c07a80fba53646342a78809022e490a05dc0fb00be03ec336801d29160884006867501060264589811116da45043408969228e043c0908e510176316a090c01d031602e62ba88570171043e00e948b0132003433a8b6d0d0225a48a39297021e24a494d918d02ca05a440a8813245a15a2088c66d0442007400680011e0a51940c689291a96043ea4580f5801a03d2080c00116e903ee00e948b00ea026407d8075010600345028683161a158469740fb80ea25a48a3801d01f3544462140f5988608ec66040f181e22c641b18c9c81e30dbc1b28ae081df149c5588363168903a655a8979174503769f08389252d01d6006807500c60002068c4550d31032e22a84f0815b17e46a2409da942522ca2f89c2813700345ba8ab313962cd2046cb7515662d1c89e8b52810f1ab4013401da72a007203ec00d000202245af40618e4e34b200ec01d03c2042403e806100d20e5c006813122f21c047cc800d185a2a64683406180c2003400e813100fa45e40438f9917e9021e2d388bd228e3e6418b821880c3003400e955b026201f48bc8bc3062e180c337800d174a116c54c81bd1afa18d4aa088cd0aee055443e80610bc21304917407d8202003400e813100fa090c0348e4b0c06556c5e18539239a1a145ec87f712d20e4c1f58457037e221203ec01d03c20424725807d072e3e640418603160230b40069589228e25a45318d0c80fb007400681311c9601f400680630106556c3018087011a316c5d285651e0a0fdc042868502de46ea046c603037a023446688b70241021e00680630106556c301866f15aa2bdc56281bd08b63c141fb860c80fb00747cc80830c06216c230800d00fa021c2b2868512d2451c47e808d183a21240928c36811b562476d8cb6810f00740f0825880fb392c6548cdd18b60934590401d810e0c5c00e807d010e01a42218461011a027442d91cd01d61d4c04d409d80fa2aca046c07d1c962e42043c07d02122d4c59a8b5f1f322e2c1038b6880fb4d8c00e4045801a2e942579001240e13e4aa0401d803a1e940068001003a01a47258b91168e2d4c5958045062e2aca022c21b058610ec006842327ee18f445e932916d1007642d8f99008a00340008089003a2d7a022c00d00022d4a00ec00d00022cd4006800103b2116c5a38b8b16d20b0c21d81c31bc2021a006c1c1003a01f4006884f015a155a016c5750171007600e8045005a01f400680d101ba027433d855d047e213c8c68631072e01540a281df01e6070c7a485311f5d0116074809d008a0234016807d109e154c32c80cb038e4634428802d001a0e5c02a85f51e5a17fc0558e5b1abd032e016808d00fa154c074809d001a032a074c01d013a011406e808d005a01f442794a101d203bc9ed820d0106077c1088d3e81df01f4006839700aa17d42ff8d3f1cb602ac24f40e9805a023403e8553013a003442781c701de19c40b58d4a8197213c05980e8813b00b403e801d01950236016807d001a0074427804501960374046809d089219b40cd823d015603a204ec08d008a007406e83ff00fa00b4006884f038e196c04e81f9140603bc428801d01ba01f401680cb0ce20d5c2fa8b810bfa17fc04089771abd03a679680ee811b007402280dd00fa00b4065800d109e03a422491410cda066c0fc823d01560232074c01d008a037403e802d019600340e389c3013a07e450180e90bea39ac1cb40e980fa17fc3638d3e813b007403e802d0196003442780b1011b28740774045805a01f400680d0805b213c8c6802d01d2158433d855d011a00341cb9589119a21f400e809d01ba061c04183ff0946213c6a7871f0c62326c91f859b008a347c3fb84c103861792074c175003a027401680dd030e020c0068397094602349f485f50bfe353c6ff8c9e811b02342ae85cb011a157400e807d109e02e63b0923f16b6504c3ff80e8811b00341cb809d003a00b406e83ff0946213c0469141059655042fa85fd0f5e082441a88390fd61c52046c00d072e007403e809d005a03740c3808307fe128c338884f011a0d5c7968b810156020405c85f50bfa17fc64f871f0b0e326c283850901e220e419b87530e72504a05cc6551c165502046c02d003a01f404e80dd030e128c353808c813b00b4006801d109e02740418a0311ae28541cb875301e231da04ec02d013a158405c800d19f502e64278761247e) (q (ReplayFast.packedGroup 6 0x34019810500961ab4008803300a2015c006810500ca17e45fa4065aa8200345d281b717e219c4302868080af00340eb8ba480a73064025c00d006604140f08011073e007402583f500a6119c92f89a70372015c32d955b02f2169ca51953503fa020c50188c1081e17f43028309089a029447d83ad01e2193c3ee86691b5d015e029918f002200740198053134e119c02583f5073e015c0418a03100a0c2425b838b089a02942a8901d0c9e181c2f94057801a00cc082805308ce00440f0850b0096174c3378827086a55040394053809600cc00680530cb61e4caad9535140603bc56a40538066015c025801100a60cf202bc04b003a00cc00680570cb61e4caad953514062b1a02bc03300960fd4008801d001a014c50184b70e620e2c80e882d204a012c01983f503c200440068053010610d4082839f0bf206c45d28f7f03ce19c44fc405387ea00340eb860301d1012e025918f0096088c008801d006607840068105073e142c028955b02f2020c5018e6f096e0e2c6194051802200745f1404b80660034029804b2ab60cf2025c011003a003401989c317362f8455e86710aca1a0c4b491471db62f4a019c0571d1600cc8c780568067015c60c80510cb60074019804b001a2acc5c88b53011a159404c819480a300cc0088b2a809700cc00e8b748067015c745805700660194006800124e210d400e8007140619bc11f8011073e01cc0258b2109422084290845320fa3564070819680970044006801d000e0004501866f086a49c4032807300c6012c07080f908a62bdc6648f292881012e00680510aca2bdc58d88210095014621a80e319a255b4028407397f614e40ce40658022550407092068067015c008801d001a00044e18007140619bc0318be31a962c4c2b280330d0603844b581a11a6d015e0068057020601ca02bc07300ae10d4008801d001a00b490380750002019203ac857247e1ffc5ad8761001a172c0e9833100ea157438d84972b4501ce008800d00e6016c013820f0d5a015c21a8b2b16a6032c5c8835908e641f448a8183114a2e1409c80ab017102663378a0280e7015c008801d001a01940008a03086a00441cf800d0cde03ec0688061017a272c5ec406581362caa030cba515aa1ccc62d4057801a015c0818057003a0184016c95f00590186728801d001a045c0ba800080af015c00e800d035a00740068a030201015e00e800d035a174c008801d001a270c5898c431a96345415c826e80a7004400e89c3162603d46a54011801a004401382ef001a004401380d50172004460c805300ae003400880270cda035402d806104420e7c35680dd01963c1452980991226201427d405780c2014c00685d303ae316c365807680a70034008802701aa02e402b800d0022009c02d839f00a62e2c402809880af0034008802700b601841cf8c1900a61ab40538b3480a7003400880270cda035402d8221073e0374368401180a63a2c02b805308ce0184006801100ca04141fa80730c9a0034082860312f232a41b18475122e22dc06f407380e6020c006805f020901ce006860312f2192c65483910dcd0196008805700a60194030800d168e2e4453d8b7d00e61934008805300ca015c0308b91001a2d1c53d8b7d0cde02ec008805300ca015c0308b91168e159421a80e30c6e18e42cb8b6880e7014c032800d00c2015c5a38a7b16fa027c03940bba9b22d4a04fc05300ca2e1403085ff013d004602b805300ca119c0308221001a2c845598ae906ca04141fa8475122e22dc05d80e70106201473786130612275c286850f25021c0c00840e7801a041430180de81770184029805715d22c841b2800d00ca2acc1fa8475123624f408280e71635015e0298e8b021e014c006812100ae043c501866f00a6019403080bb17220dbc2b2800d023a1a0c4ba891d07e611d2090c0bb0209043e0298e8b00a6018c02b806500c24504a34800d020a2e4404fc3f312f1015e029806500ad00b642b8e51005901d6501866f22e2215c00e800d207e172c227855d28e2472a029c05310ae01d4030800d013e00040878b35009a0412087c00d000210d4338812115664b7c202409f80a6018421a800d228245c450180cb0cde027c5768ad5189630742b0847e813f19bc0068435073e02f404f92df196d03be1b1836f1815014e00e806100ea014c077800d000208840878c5b166a2b541fa89790bfa180c04188051cde53444eb880e824310d41fa81d713f21aec041410f8ce2018421a8221001a1a9404181d7017a2da2077c00d00020752029c063010619bc8a08061086a03bc62d8aed15aa034402940ef8cde018421a839f001a02f40778d2d06de579468f40ef8cde003404f407580ea03bc030843510ae0074041866f001a394481f923f089e043c00083cb1f7600b400680010cde04149f48aa7166e472c8e4856105a5043e42b923f0ffe40fc2278b5b0ec20034a3285cb03a60cc49f4855d0e36125c8e540ef81060184006810f000251a40778b3515aa0fd44bc8c5a81df0034000866f086a075c22a80ef0a6e4722087c08322824fa43378061086a0e7c00680d101f6014c62d80bd1a5903ee04f8ad481f3014c58b81a315ed026633680d5044201fc06e93e12be64864a9d40618132003403086f7004d02660308c19001a018401380d50132) (ReplayFast.packedGroup 6 0x351a06fc00119ed03760008b5c81ab000467f40d1800233b2065c00116cd031e0008b8e817b000464540bb8002329205cc00117bd02b60008bcc815300042b340a780022efa052c0011979027e0008bf6813b0004694409b80d645d204cc5030d121412028c09b0002352431582e9000235140288b75037a08fc6a48593013218843338d3f17c618040bd8f851f5e537490e4051800201446a4409b8002580c6a440998002492c6a4409388721b4a046c3f907e22c0a044c00119b5021e0008d6680eb18a48b940658cce382202cc011005f000402880591832342c6b18c591a560dac0174059800201446b18d6700b23164000845510ae342c0348d2b1cca0e4c0e18e290fee233446c890122aa0f6202cc85700b20ab2028c62f269900e60008007163d009e007808327ea01449f94007800e00560898001001e020c30f801500ea00e49ea93d300ca4b5c03e8c590002058c42784731226336c01380f3058618f49138d2a80ff000462c407d8002329a03bc0011916099c676406580ca000471d4075800231ca032c001161e2b941a58af2802b018c9a1800100c64d4c136806300ee11ec007808300c6187c2008889098e236c00a806500ea492203bc063001e020c30f84011112131c46d8077018e4d747c84077898e112c44480250fea109c44f40758896088444487f5002a1f5a031c00f01062014007808300c6253c9d88ddb1162257400f4063801e020c402800f01064f5400780830f86018c30f84f308f2191c2f989930a92112c11a8201227e1b8c0224063801e020c4a7861f08960c0c458947d27d6264c23b84d700c501ce000929c80d30004a8d40658896191c2d289910c9d018e0cc818d08f9003e00793c500b5003e08980011a161274000800f00222c7ca9f8061800210d43398d2b1d2602f43fb884f0d99003e089800f00ae016e00084d880af00046854055800207da029c24f04a2014620e90a6801f044c0008cdb02260004028800f00a618b46ab8e8b000234ac1f3925f03720d5c229843502c6359c427856308de244c48c88fd10fe247c3fb8e5d0ea6136c4ac8ca680a7000424e8d4880a3044c022c001163d0076000801c801f01149208001001e336a025c35708a639dc722400f801e4904022400f8002003c2298b1f18b239148a389130459011600080450226336a022c00f086a044c0008b1f18b219cc013c00102c6213c96f401d84ce31fa008c0011a91003e24e8006801b000413640078002001a004c00102c62c3a003c1131a9100060008011000e364c034400780023944006800f003a03fc003804500220e5c013800d001e022400e80ff000e018c000804b06ae00242518c3700ee25d448e8d8a801300340049589228e244c029404b80220e5c0138453001a003c044801d01fe001c50180010946551c56a8b0904262c6a013c01d001a003c07f8007004e01160168000804f00441cb800d003a003c07f800718862c4c0048d36801f004400780691b260002007c00d0002040c0078e510001003e0008011003a0e5c013802d001d009e0088b00801f30b4006800919f5000600080ff004e003a019c77308ca512a013c00d011211949ff82c7231a4a6c3b983ff1006202440993d904ba0d1496a8319042d00060088d0d001e003404380110066009c00780450002536400681b500f901160198027001e280c3378045002249c45cb8acb0f06307a022c0110066009c0068b0113962f42019c00f001a021c1108027001e004401980010cda0114a6c8c2c808b00440138001001e115403e93d325364a5c04187f70b32180c3554033801e00440199141185a04544214033940645043378011001a33ec6e08969228e38a46734001801a04140008b39154a29ec5ac402780220074678400f80220034034803300b60424616800d0066016c08480111a1a00340078011072e00cc02d8109008a1e4c338802708a600741ac804b247a11cc4899147048e03b45e8866d01aa15dc28888df00fd012e006879300222f44006802700b619b4782822101ae15dc28591d501b90116006805b16bd00ce0088069006602a4616801d002200cc0548397001e0034338804b247a4b7c580403380220e5c007845300d2003401981fb0002280c337804522820182022c01100d2003c019800d03f600045018ad50cde2bb412a868312ea24744be8c36806700441cb800f00d20034019805113960d5cac48009228e244c02991410a720112029c00d12fa347a028cb2100220e5c0078033009601448a0810914060d640d5867108a60034257872520fa17fc0b79459163501465018b212a8e1bd4338800d0d0625a48a38e291611012e0078011072e003458089cb00122f448a08cfa806719c4006808900022ce42588aa4801f004400e800d001e016c0848cf0801f004400e800f015233c2007c01100d2007403e8033001e310a019c09d16e9003e02580330ba600441cb801d001a014411d8a0b16e633bc363800e80a30074589404b802201a41cb801d001a528426581108067004400e800d00aa280c0008b5680230034019810500220bbc008800d0066041400e802c80230034019804b020a1ab40088033001a196c02894a3009630640654051809630640198011001a556c082801d015a00cc00e8179087a196c0068c431a7e1814049401180a6)))) (q (q (ReplayFast.packedGroup 6 0x114c07d817d0c0207fa059c08506d2015402b81e1023e1d0ca32811102f202cc0448463058e0dd47598f7f292e1742059c36900aa015c229819d0b6a02ac7fb80fa8163506409d40a181122a3c4279424809f015402b404186de475a01dc7e300761e9406b83090ece4f4c008807302be213c40284670082047c07384cd0c36175c959852f2a7a4a0473e86470e320224027844b0e9a05141c59109217601f414c817e809f119c111848f047a260c050404188ce02c4020804f0c361334441953d0e3a0ebc16e40b1a786039c058941b035d02c601d8613034d00ee08880b30226030c05880d701ce4f0c01d80df06fe061c0af84830bf21e840d880cb01ba042406a83f102d5032e07f88e7019503fe0bc81251ef9037e06f80e72786031c02b81790bf230ca06fc0b1018600ec06b83530111030e8c780c3002203fc06b40c3a786463c07380c30156015c063801111920672061d3c301ae463c05880b301ce030c0af81130e86031c0088ff700d223240a040c3a786463c05980e7109e030c06f80dd0232042406885f908a60fbc51f80d4818702cc089843d109e035c8c793c30bf2031c07d8011011205e406140b181ae042c058807c821701f4059811301ae042c1b393c30bf2031c07d8dab1186228cb0380ed010a04d2085d3c3018e10fc06b80e70216043c0af8d0d109e05e411588a5122a21ec0cc410f81ae039ca14805701120d34a14843f02f208ac46188e901120b0c13382de8217044c059c0d70fc64f0c08585150042040c0888087087a28f405988c3114a228c48a818f0022182c076811b155a0222085c0e700ad03fe1ab808881cf015406bcc190089029e08c80a729e603fa061c65f117e224204fc5e704f90276028810e8013048400440938bd648c45ab408fa5f60f2436e808e800702741b980d7012615f49ba80e7021613f404f809d1832030c06b83730afa4dd404980e70216050c30d81590005042e13c944681cf189417a82f705a9035e35a810b06e615dc9ba80d7013a039c08a83732282035c60c809d06fa0d1c08881471b7e19a427293e10b764a5a0a3c1a300220fc40a0c43908da2454452949d01f504561b9857726ea035c04e810301cf15cc29e882d05ee20a415140938226027430b837d013e008428e8c1906e60d1c0ec80e702264d9c2c09375022a34645ea80931861045604f8c1903b2039c04e837306fa4d9c010814103b214742fe8fa5022a0a0c6098bbb198a05ecb104141896606ec62341159f4a0a0c3118cc281cf027c0108c1906e60df40738cb91a1e30e42c081bb05064dd47d240c38c56027604e80c3029a26ea061c09d02960274085809f06e60df473680c3014a03bc08281bb05063e9416d81d902d214ba061c37d06e6068c04e809f0272050c0a681470032030c1a38111087211b4489914700fe05b458381a08187111c0618dcf046a0cac03892ba8217027c063409d8afa027428d8018813b16c404e4107865a511a04ec4470afa030c04f838106e60df404e82f5028230649ba94470e522064583872102c63e9475382971f4502762be81510216041c25c809d035a04e48d0811507760edc196884f0e521c7440c88450aa20ebc28087ed073647ea08aceb520723ea40b181eb2a3a4acc0b3898a813b02740ee80c6813b06b40d581151056067c283951d0aa202740b18fb51f5a1e047d841ab82ce067c10581ab03c607c47d741ab9d72079c753419f83b245342d2852e822b3e2c760905f203607c408a82830195027e04a81ab0056027c0d5837d00564d9c04a819f271a191c2c985c30d25027e1ff95d5013d06b6968948f0a0d06ae317802a834704c4052845b01dd068607a810307da055a0cfc02f00a1067621c8528833711443084199810e219c6a540bd86d60d8405e419780220d64044419588820b620c8c3b90cce122c0cc84e2831f11441f7961e83170c6450c91b6830f02240c383790313216c0af4187830e0222006c3fd0019061e1bb804483071a8c6d3417596e23a9c0f78f74803705d400d81f503e63a720baceab1fc207c47bb40bb86b60d3405d4171828a4f8a0b7c39302f2547a0acc1d902c63ec414c8fa482af044421c8451281601fa07cc02f080503a642780e382be0112047c04f097d00ae0c4808f01c600ac02c8095019e05bc04fc0c3013d038e04a80cf02de030c00c809f844a15f43ef8631031e067c26783c50a590276074809f01f2027414880e2811f033c46e91b1019e030c0e788b10392023c0ab8019033e52aa0abc1c90321053e1ff8058819f007c06783ff08020164015c94f0056034c225814f0469043636f877d0f121e64895401f803e033e1ff8018803f15f404a815702b2033c0618107021a007a0b7c431012a035c00c857701860544083818f0fc105b640281031c5203d20b5c1e104525452000c00125ad059600088988033000400c4021800200820b1c0010669057e000816282ab0004a7141458002459209cc001297504de0009492826300048c3412580024552090c001230904760008b42822f0004631411580022d3a089c0011aad04460008bf8821f000458741098002338a082c0011a25040e0008d2a8203000469d40ff8002333207dc0011ab903e60008d6081eb00046b140f1800230a2077c001187d03a60008c5681cf000469940e38002) (q (ReplayFast.packedGroup 6 0xb141bd92d10a4500de0018631012a1d340a2803701224bec5c3403780060e1c38e8003006d02d60068086816316242c28044813b04343be80b50efa1e043c6910e80df0da41b68353197d006e00d806f02e9006e00d8eed03ce07ac751406f83ca07b40f48ea480c319440ae40378d5a4a6c3a688f70411007e3ba8165270202f2006c775109e057c022800d00a201bc3ba884f02be0114006801f0206285407a81c3006e03b41f28c1900fa0d9421b81570da6059c1ff801901860274102806105f609dc76240378eea213c0af80450006003400f8a1501da00dc0b383ff00b24d7c213884a806f1dd4427815f008a000c00f8a15183207840ec8163006e027604e8797019502767eb877f1fa501be3ba884f02be02c201bc84f003e01bc076401f81da1dd4427815f008a003404e8037003e03aa01bc84f0eea057c022800d013a040c9ed8165006e1d4c0768c19070e014403f8041024a022403e821d02ce38bc161843707fe229c02b409d81fe03f4077800d0eea03b4427815f008a30640818403013a03e407a836b00fe070c06780c3808a015c98d807d0186099c84182031f7903fe006877501fe03b2077c0ed01de1dd400680ff87fe03aa07ec00d0eea213c0af80450006139a077c0fd01da00342018775109e057c022801901de03d49ed880523de187c092883121721e543c590b52176162494f40fd81da00342018775109e057c0228019020603bc60c85d3013a03e403f81c301fa1e2c7e9802b0406420c0a240fd82061dd4427815f008a3064077809d00fe070c02b80ed001a100c2e980f9003200ac03e826701fa420c101931d1f7903f602b874d018608dc7ea409d801a1dd4427815f013903be427918d001a065a076c775109e057c02280ed00561dd4427815f008a0034028807d06ca39ac0af8045020602240288387103503b63ba800d01d701040b340e98f9a0062006c775109e0034427848d0eea213c0af804500320ff42208a9081bf1d944fa40d180aa015c13383f7018e02fe01e807c81731dd400a40af88063ad2056c38d02520e3a050c5730041025e7c790c081170fc466f406987f20fdc0684063a6ce018a030c079051e4b54ac0939e8097025c03884fe80670b1c019403d90b600f40158044807b4d4c0af402f805e034421c80ac805f10d421e80b8803b0074084402d81de034405c927d02010056081804b018e00bc043805500ae0fa40168015125a2194200845d06f20444ad3807d06be53b200ac1031b2601fc22c805500ae0fa408f8011002a0da40ab811101ea16d401e402d810e00bc02580c7024a00b4200810300aa015c1f4806100fe1e84805406181120494016840106a6040c22b805500ae0fa41c9821d040e03cc07a938323de0dfc719807d2a7223c40b0402d8206015402b811f0022005421a8111033624544529441005a044a017c08b008a012c0638087005e23ac0e880890022040c03083ff024a0fb41a8815701ea47bc8054061934e03f40bb8412805f022c022804b010e00bc06380f511d6004400c8089005601f41a5812523de4022017c10300ae0e4c045801100d2011400c84510096031c04385d3005e072c03f81c3015e018412480ed017d022e022804b018e572c043404b8116012c081801100fe0284022805b00ae037c04388571ad250943fb82310111028602580a08117021c42f804b010e01fc045810281bf00ec07a408b948601f4045805707d61e94088843d02f2086ca7e80eb1ad2269c92f80890ea61fdc07681b908ae150474a863711fe240c45288f911ea08cc0b782d72445022e220805b08be57a2025c0871c96012a01ec03d01f501864668901024a0f62025c0df010e012c028810308a24f5407a8d7d119a451c480891300c20d441ae808922e201f2030c1bb07de11449e6846d0112101c045404b810e040c008804500b60fbc0088057086a4f5407a804b00c2022206fc857010d035602a8a3d01a1032e3c38fea818701f4043874d028a29b205ad1090ef6442a059c0b3016a423c15a90a4816b0abc15391088167438c88b82ab213102c602280a1983201fa020c011016603d4043836b07f2028403f86d3086a015c21b807d00824e0402d40a18082306493880a0808302cc008808706d60fe40f08089016a01fc60c804501d202841c6808500aa11d405889190226228c020856301da04f412780ab030a100c7b540b58022114c05980f5010e0dac1fc86d31afa06f420388cd1202022c08140b3a7a602cc0428045016a000c1c340b581660214022857d27a60044043836b26ea02d2059d3d30112004401d807f010e0dac0f080b3008a0e3407986fb1d6502d60929008816702cc0018011010e4f4c1b581250c1102ce9e98011010e0dac059838702e102ce008807d086e021c1b583f90142306403f8173122623bc36980f508aa142c4ce86792c0e1d4c3458088814301f4008808706d60fe40f0804501d20e3c042847500aa246402b88e104ce0afc15d870f0502100c0ed4041810a0da408f80410142244c48c88a3026a00ec04180b3016a01f2059c9b90112040c0df831c81430da402a8057043e0282020c05500ae0fd408f808701d2158c02040b1810a0da402a805707ea10d408f80b3010e03a420f8919114602c44d3855d01da04d4938803b0a1602ac044808323aa) (ReplayFast.packedGroup 6 0x56c00a8571002a009c01480190f4a100a00cc0150cda450406287a5004e011401180290a2a00c41c78775007201a438f804d246e53842a692e901b601c400c4039802a45043d28027008a008c0484031a03a3fc403480eb00ed00667f99037206a40ec36286ed00321c4a014c7a50d7200e2013d2a3002b1e9400a803100c6199c013803f136e11dc06680c1061600a2018c0150f4a03540e58044802b0104073804100ca01240208065034a064c22493170042012c018805304d60bf403587a5008e01e40308015011a402c14e8eb480c301ac80e8eb3010207d43158f4a80a700c4025806b008201940d28449262e199c01087a5044201d402980e52196407475980a303ea17b2018c0410f4a012c0358065034a112498b802100c201d402990cb00620214052406180ca0edc1d883bb034a064c6e68449262e199c135892f2286023c315868f1056026404d807b049d012e914806c8093000c1e78060808300843d28041023e008c024804b080648a4036901d03ea18ac812406d8f4a02b2025c11f00d61e94036404980421e9403480410046100c80e80b90095010602080210f4a01240458003013a01a47b3408b809201043d280450116036492080a48117011403586670092010401087a5080602041df805321f20ea41298695242e11da040c0450f4a04a404680cb05ea4072024c04101160204024804480eb2b5c87c95c08093199c05587a505520acc15b809301b20124aa180751ff9024e15982a9080617046e48ff28103022c04083470082034c0ae918f0125022e020808b01a6463c04e80938186024a04ec0d3246a463c3d28667013a100c065408b80421e94022806b00db02bc1fc808a80831e9460c8041227e01b404f8041227e30643d280a5014215742ad40a5871e1c12050c0a10afe408a050d13f0f4a559204fc041227e306403580210f4a008c9148085871e021475940418f4a3a2c020409d827e0524129824f13ee11da036d18f15ad014e333805280d701ac0368f951eda26da035c24f04a201ac20e947681231e9402280d5004219b408e80c501ba099c04840938f4a0142048d5651fe101d641780f080e70a6c153908080df1f1404e808680bb02f404340038b62000a025d18f0121010e04480c71d3203d201acc1900fe06ec0814033818e015c07d810302220fac21e95ff01dd00b606388590141008e8c7836909bd005601185790029008e0168347004604e401a903701ee024a011c023005a047c1a3862b01be02a4163946700661dac02184cd2a7a1c64a8e89851f2e3bfca2b4043805a047c04181d9008500ce08f802d068e008c06f80a9058e519c31593b300963bfc02e808303b200cc9c6405d8c5613340798532809700b408f924d13b2020c021c68d006703b4331866500ea39c40104023805a047c1a3813700de2b5c31588630e3e008c02e858b0b22027c20187eb088e0e6404785090086012a016c11f068e01cc01680bf014a02dc019806f15ae5514431871f13ea179c9b7920f0ba900ce05f8347006602ea079c801099a547438c876b225d02de2bc80be814b02fc2bc80a5005a02dc42089b2814b02fc94d80a500dd00d608f80bf01e5008e38f89f510c6126c41c85e7006a008a07bd523025604fc7a240f380b6100a049d03702663ad2045c0932462022a076c33901d903c6415868e81db0db462040bf81da00540438367017d03b61ed801580220dbc00a40e981e238a4084402d8c5e00b41a3935106da021a007c00f0105035602a8006805b18bc08f861f0c52020c08f805b000e01cc1b4802d020902ee08f80a9279e2b5a052c85d247d01ce052938500e50296052918f00dd029689d8073a31e029405d803d00e502961a39351014a0d5c00840a5a31e0222039c073010e0d6c05240bb810e02ec1b3811681530da41b6835f191901d61b4836d1a7900de0968153008900660548980801b39b48d7807926c201d410b4003817203a4020800301aa16ac00c83ff006d000e00c87cd003203b460c807f13520444001807d087e00341a380510206552448991471c5203ba076c019018e03cc0978051018e0354006834702220fe407640f3800601f406a818722f2044460c865f02f601fcab388bd228e3a64077c00101e903b67fa949c81ab006400180b901d203ec1e18040801b003400a40cba88e496c91b40238fa6008a05bc579272d02a64a280a8814f13d42e6405fa882035201fc18d0321001e08f8006807701445894017802e03da000d6030d8600ec05b80cb008a00fc7cc880527a64f540398001016a017c0178473122a229405380b5005e11cc489914700fe03cc4b3824080bf00fc06580451f32001c9ea80b727a601cc02f80ed036614ba076c1450e9a0e2c81440eb81ba060408e40cba7a63e6406580cf817200ac02040cb8112032c9ea80b4819700fc05b923b0186032c03e805705863e6460c81a3007e055423789130c3e3be400c807f024a040c10e8e2f2651032e01f8f990806055400c93d5010e05940938265003a01dc044929505064dcc1458e6d288a43940c18777144900fe9ea803e81870d741a88116807f00fc1ff96031f32010205bcf990021010602080c6807f580c02d803f2c06186c02d8c19100a4a24a4283af100a27540cf92b281230e1c001838c806f025401b871f016e))) (q (ReplayFast.packedGroup 5 0x1148bc8021080211140038045275e02e48bc803d028a002a006c001018e001c02280030e9200540038045001a10040a7400d800e0114015800f0172001c0228003001605140068059078600744ad8e6d276a4dcc0588018801b003c003804500064d3c00d828b1cda4e7c00686a3042e11048a2881f0021002e00780b9000e0114001801d051646bc3518183001609ec059401d801e001c0228003003702547694017801201fa007c01d001e001c022800324b611740d48195001e1bfc8db8079213e007c05c80b5000e011400b80c7003600d47dd401b905220ac00d401f801e1bfc00e801f080220a40c5401f800e011400e8003269d0076007925b00020052007c00f003a001c3208044803b003c009c007019e0112007c00f10b6004c9898007008a000c0128ff1017202d4011898b003e003c875934f104a20bc1fe8033003a029c0918096804b02e4043836100f9008e01182a700264c4c14d8fee8047004c9898007008a000c7f883e5001e02e405a82952182207485e83a500ae1104ab18484803f003c00993130172001c022800322f205143a6801f07ca1234012881d1022558c83580731fe242ec1e8801c803f001c05c800f008a45e43a6814500264c4c05a801f004620ac86b82932159008e84c82932191007e05c80b5000e011400191111056438a007c013000e011400780950271003e05c800700ba0114001800f10564072007c0b9016a003a00ac0b9016a021c0048007008a01fc028810301ea19cc0e19381004e01f2009c0b9016a041c00380450006019c009808706aa001c0228003002a007c72f8088803f4c6c8b78088802b02e40438007003e0112009d009203a0a847594011884a49da007c007008a000c818400981ae001e05c8011018e001c027839f0c62100401e80bf019200a47f88007007a00a405f80d12039001e003811f0011001e02a8057020611a4000811f002200b4007811108720f9c05a94ef122a2294a79808706de1144a2680070226038407d4011802208fc01740118312004408f8055031201a405a80872b7e008c027891511f2004c081801503c204440198e49053d005600a80068047044c02a818900d201fc0c480b5010e56fc48a88a500be008a017c189023e001a009c11f0312001c92f800103c2571c7398013134d001e017804500aa001c06380010106004403f80b503ae015a017c0e3008a021c017836f024100be0228055005e04440718001010602d4090813108e6244c8a380e900fe02d42ac81028053000c0c38e4b1e49009e22a84dd0489008e00a8110803300dc2818e7500dd005600a8027003204bc02d4019802a) (q (ReplayFast.packedGroup 2 0x2d400380450006216c81840018016000403e800503c202e405a8087001201fc26e8042801700140f080b9016a021c004807d27a6058c00b80270ce603d2002c0c7001a001c0228005000e0114015800b001a003c05c8007008a000c0a2874d00ba442404a81d11dce0ac41528ff127fa42ea005c00d000e) (ReplayFast.packedGroup 1 0x278c0008007008a000c3a58013000300040038045001e02e400187730d5a1d342be806e80030004003803b011202e4043807d069e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40295 : (runProg 6 (evenMask 217) (s40295,get4 s40295 0) p40295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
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
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h91 h100 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s40295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3028 124),(R (R Z7407 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z593,Z4236,Z593,Z593⟩,⟨(R u124 Z1458 124),(R Z5210 u91 91),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2246,(R (R Z6322 u16 16) u80 80),Z2246,Z2246⟩⟩,⟨⟨Z141,Z3337,Z7496,Z141⟩,⟨Z936,(R (R Z4666 u62 62) u126 126),Z936,Z936⟩,⟨Z1647,(R Z5450 u91 91),Z1647,Z1647⟩,⟨(R Z2458 u16 16),Z6649,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u103 Z330 103),Z3575,Z7669,(R u103 Z330 103)⟩,⟨Z1142,(R (R Z4836 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u100 Z1866 100),Z5634,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2612 113),Z6889,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z477,Z3795,Z477,Z477⟩,⟨Z1243,Z5037,Z1243,Z1243⟩,⟨(R u103 Z2065 103),Z6002,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2846,(R (R Z7191 u16 16) u80 80),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3091 124),(R (R Z7425 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4362 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),Z5236,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u100 Z2279 100),Z6378,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3394,Z7533,(R u65 Z226 65)⟩,⟨(R u20 Z997 20),Z4736,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z6750,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z354,Z3632,Z7804,Z354⟩,⟨Z1171,(R (R Z4899 u62 62) u126 126),Z1171,Z1171⟩,⟨Z1943,(R Z5689 u91 91),Z1943,Z1943⟩,⟨Z2681,Z6947,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3847,Z500,Z500⟩,⟨Z1315,Z5067,Z1315,Z1315⟩,⟨(R u109 Z2116 109),Z6062,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2867,Z7241,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3242 127),(R (R Z7442 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z745 u16 16),Z4445,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1527 93),Z5264,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2306 45),Z6434,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z275,Z3454,Z7577,Z275⟩,⟨Z1042,Z4761,Z1042,Z1042⟩,⟨Z1765,(R (R Z5540 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u49 Z2524 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z3689,Z382,Z382⟩,⟨Z1198,Z4959,Z1198,Z1198⟩,⟨Z1976,Z5738,Z1976,Z1976⟩,⟨Z2773,(R (R Z7069 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z524,(R Z4004 u91 91),Z524,Z524⟩,⟨Z1354,Z5111,Z1354,Z1354⟩,⟨Z2175,Z6178,Z2175,Z2175⟩,⟨Z2887,Z7315,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z3300 127),(R (R Z7474 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4507 u62 62) u91 91) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5424,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2338 45),Z6510,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z294,Z3512,Z7637,Z294⟩,⟨Z1117,Z4806,Z1117,Z1117⟩,⟨(R u100 Z1850 100),(R Z5589 u91 91),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2556 113),Z6821,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1214 20),(R Z4991 u91 91),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2045,Z5853,Z2045,Z2045⟩,⟨(R u127 (R u103 Z2821 103) 127),Z7088,(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩,⟨⟨Z565,(R (R Z4115 u62 62) u126 126),Z565,Z565⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨Z2211,Z6291,Z2211,Z2211⟩,⟨(R (R Z2969 u60 60) u62 62),Z7346,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3079 124),(R (R Z7411 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z605,Z4314,Z605,Z605⟩,⟨(R u29 Z1470 29),Z5216,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6334 u16 16) u80 80),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩⟩,⟨⟨Z172,Z3352,Z7503,Z172⟩,⟨(R (R Z983 u84 84) u91 91),(R (R Z4685 u62 62) u126 126),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨(R Z1655 u80 80),Z5458,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2478,Z6666,Z2478,Z2478⟩⟩,⟨⟨Z334,Z3589,Z7673,Z334⟩,⟨Z1146,(R (R (R Z4847 u62 62) u91 91) u126 126),Z1146,Z1146⟩,⟨(R u100 Z1870 100),Z5643,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2616 113),Z6921,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z483,Z3813,Z483,Z483⟩,⟨(R Z1250 u84 84),Z5043,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u100 Z2069 100),Z6015,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2850,(R (R Z7200 u16 16) u80 80),Z2850,Z2850⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3095 124),(R (R Z7429 u16 16) u80 80),Z35⟩,⟨Z671,Z4386,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5242,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u124 Z2284 124),Z6394,(R u124 Z2284 124),(R u124 Z2284 124)⟩⟩,⟨⟨Z244,Z3412,Z7556,Z244⟩,⟨(R u20 Z1001 20),Z4740,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1736 u36 36),(R (R Z5504 u62 62) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2509 113),Z6767,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3639,Z7826,Z360⟩,⟨Z1177,Z4916,Z1177,Z1177⟩,⟨Z1956,(R Z5698 u91 91),Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z6959,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z504,Z3855,Z504,Z504⟩,⟨Z1327,Z5089,Z1327,Z1327⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨Z2871,(R (R Z7296 u16 16) u80 80),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R (R Z7450 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z750,(R (R Z4462 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1532 93),Z5281,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2315 109),Z6454,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z282,Z3460,Z7583,Z282⟩,⟨(R u93 Z1076 93),Z4770,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1789 u36 36),(R (R Z5557 u62 62) u126 126),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2528 49),Z6799,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z392,Z3708,Z392,Z392⟩,⟨(R u20 Z1202 20),Z4968,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2010 103),(R (R Z5745 u62 62) u126 126),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2782 u126 126),(R (R Z7074 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z542,(R (R Z4042 u62 62) u126 126),Z542,Z542⟩,⟨Z1358,Z5118,Z1358,Z1358⟩,⟨Z2184,Z6198,Z2184,Z2184⟩,⟨Z2891,Z7324,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3317,(R (R Z7479 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z900,Z4534,Z900,Z900⟩,⟨Z1606,(R Z5431 u91 91),Z1606,Z1606⟩,⟨(R u109 Z2360 109),Z6542,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z298,Z3531,Z7641,Z298⟩,⟨Z1122,(R (R Z4811 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u100 Z1854 100),Z5599,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2575,Z6826,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1218 20),(R (R (R Z5000 u62 62) u91 91) u126 126),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R (R Z2052 u36 36) u39 39),Z5954,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u127 Z2828 127),Z7094,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z573,(R Z4144 u91 91),Z573,Z573⟩,⟨(R u20 Z1415 20),Z5161,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2215,(R (R Z6298 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u124 Z2975 124),Z7382,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3083 124),(R (R Z7417 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z613 u80 80),Z4333,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1474 29),Z5224,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u100 Z2270 100),(R (R Z6346 u16 16) u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3372,Z7509,(R u100 Z180 100)⟩,⟨(R Z988 u91 91),(R (R Z4701 u62 62) u126 126),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5474,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6716 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z341 103),Z3613,Z7681,(R u103 Z341 103)⟩,⟨Z1154,Z4855,Z1154,Z1154⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5657 u91 91),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u20 Z2635 20),(R (R Z6935 u16 16) u80 80),(R u20 Z2635 20),(R u20 Z2635 20)⟩⟩,⟨⟨Z489,Z3821,Z489,Z489⟩,⟨Z1254,(R (R Z5052 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u100 Z2073 100),Z6030,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2854,Z7209,Z2854,Z2854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3099 124),(R (R Z7433 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z695 u16 16),Z4406,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5249 u91 91),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6406,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩⟩,⟨⟨Z261,Z3427,Z7567,Z261⟩,⟨(R u20 Z1005 20),Z4747,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1751 100),(R Z5521 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2514 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z369,Z3645,Z369,Z369⟩,⟨Z1182,Z4932,Z1182,Z1182⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨Z2750,Z6987,Z2750,Z2750⟩⟩,⟨⟨Z508,Z3866,Z508,Z508⟩,⟨Z1336,Z5096,Z1336,Z1336⟩,⟨Z2151,(R (R Z6110 u16 16) u80 80),Z2151,Z2151⟩,⟨Z2877,(R (R Z7301 u16 16) u80 80),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3284,(R (R Z7460 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R (R Z773 u80 80) u111 111),(R Z4471 u91 91),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1554 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2326 109),Z6466,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3465,Z7612,Z286⟩,⟨Z1091,Z4777,Z1091,Z1091⟩,⟨(R u100 Z1799 100),(R (R Z5570 u62 62) u126 126),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2532 49),Z6805,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3719,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1206 20),Z4975,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2022 103),Z5803,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2786 u126 126),(R (R Z7078 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,⟨Z1369,(R (R Z5125 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2188,(R (R Z6234 u16 16) u80 80),Z2188,Z2188⟩,⟨Z2916,Z7336,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R (R Z7485 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z927,(R (R Z4548 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1629 u16 16),Z5437,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u45 Z2386 45),Z6562,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z306,Z3538,Z7651,Z306⟩,⟨Z1128,Z4820,Z1128,Z1128⟩,⟨(R u100 Z1858 100),(R (R Z5606 u62 62) u126 126),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2587 49),Z6834,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z460,Z3762,Z460,Z460⟩,⟨Z1229,Z5007,Z1229,Z1229⟩,⟨(R u103 (R u100 Z2057 100) 103),(R (R Z5970 u16 16) u80 80),(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨(R u103 Z2832 103),Z7117,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z580,(R (R Z4182 u62 62) u126 126),Z580,Z580⟩,⟨(R u20 Z1421 20),(R (R Z5176 u62 62) u126 126),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2230,(R (R Z6305 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u124 Z2987 124),(R (R Z7399 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3087 124),(R (R Z7421 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z617 u80 80),Z4348,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1479 29),Z5230,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2275,Z6358,Z2275,Z2275⟩⟩,⟨⟨Z194,Z3384,Z7517,Z194⟩,⟨(R u20 Z993 20),(R (R Z4714 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5488,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),Z6736,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3617,Z7753,(R u103 Z345 103)⟩,⟨Z1161,Z4885,Z1161,Z1161⟩,⟨Z1931,(R Z5674 u91 91),Z1931,Z1931⟩,⟨(R u124 (R u100 Z2662 100) 124),(R (R Z6941 u16 16) u80 80),(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z496,Z3841,Z496,Z496⟩,⟨(R u93 Z1287 93),(R Z5061 u91 91),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z6046,Z2083,Z2083⟩,⟨Z2859,Z7226,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3103 124),(R (R Z7437 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),(R (R Z4416 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1503 29),Z5259,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2301 45),Z6418,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z265,Z3437,Z7572,Z265⟩,⟨(R u20 Z1009 20),Z4754,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1755,Z5533,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3672,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1193,Z4953,Z1193,Z1193⟩,⟨Z1972,Z5732,Z1972,Z1972⟩,⟨Z2763,(R (R Z7053 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z512,Z3888,Z512,Z512⟩,⟨Z1348,Z5104,Z1348,Z1348⟩,⟨Z2159,Z6126,Z2159,Z2159⟩,⟨Z2882,(R (R Z7305 u16 16) u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 (R u124 Z3296 124) 127),(R (R Z7467 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4496 u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),(R (R Z5305 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2331 45),Z6482,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z290,Z3495,Z7631,Z290⟩,⟨Z1108,Z4800,Z1108,Z1108⟩,⟨(R u100 Z1845 100),Z5577,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3729,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1210,Z4982,Z1210,Z1210⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z5812 u62 62) u126 126),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨(R u127 Z2815 127),Z7083,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z561 u91 91),Z4094,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1381,(R (R (R Z5136 u62 62) u91 91) u126 126),Z1381,Z1381⟩,⟨Z2198,Z6254,Z2198,Z2198⟩,⟨(R u113 Z2939 113),Z7340,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,Z7489,(R u65 Z128 65)⟩,⟨(R Z931 u84 84),(R (R Z4614 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1637,(R Z5443 u91 91),Z1637,Z1637⟩,⟨Z2443,Z6610,Z2443,Z2443⟩⟩,⟨⟨(R Z323 u39 39),Z3564,Z7662,(R Z323 u39 39)⟩,⟨Z1135,(R Z4826 u91 91),Z1135,Z1135⟩,⟨(R u100 Z1862 100),Z5621,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2602 113),Z6873,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z471,Z3773,Z471,Z471⟩,⟨Z1236,Z5023,Z1236,Z1236⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5986,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2842,Z7181,Z2842,Z2842⟩⟩,⟨⟨(R Z587 u16 16),Z4200,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u20 Z1430 20),(R (R Z5185 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2240 u111 111),(R (R Z6311 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3020 u60 60) u63 63),(R (R Z7403 u16 16) u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u124 Z3030 124) 127),(R (R Z7408 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z594,(R (R Z4246 u62 62) u126 126),Z594,Z594⟩,⟨(R (R Z1460 u84 84) u91 91),Z5211,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨Z2249,(R (R Z6323 u16 16) u80 80),Z2249,Z2249⟩⟩,⟨⟨(R u20 Z147 20),Z3339,Z7498,(R u20 Z147 20)⟩,⟨(R u20 Z941 20),(R (R Z4667 u62 62) u126 126),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1650,(R (R (R Z5452 u62 62) u91 91) u126 126),Z1650,Z1650⟩,⟨(R Z2459 u16 16),Z6651,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨Z331,Z3577,Z7670,Z331⟩,⟨Z1143,(R Z4838 u91 91),Z1143,Z1143⟩,⟨(R u100 Z1867 100),(R (R Z5636 u62 62) u126 126),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2613 113),Z6893,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z478,Z3799,Z478,Z478⟩,⟨Z1247,Z5038,Z1247,Z1247⟩,⟨(R u103 Z2066 103),Z6006,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2847,(R (R Z7192 u16 16) u80 80),Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3092 124),(R (R Z7426 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4363 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),Z5238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2280 124),Z6382,(R u124 Z2280 124),(R u124 Z2280 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3395,Z7546,(R u65 Z227 65)⟩,⟨(R u20 Z998 20),Z4737,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1733 u36 36),(R (R Z5497 u62 62) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2506 113),Z6753,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3633,Z7807,Z356⟩,⟨Z1172,Z4904,Z1172,Z1172⟩,⟨Z1945,(R (R (R Z5691 u62 62) u91 91) u126 126),Z1945,Z1945⟩,⟨(R u49 Z2682 49),Z6949,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z501,Z3848,Z501,Z501⟩,⟨Z1321,Z5069,Z1321,Z1321⟩,⟨(R u109 Z2121 109),Z6066,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2868,(R (R Z7293 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3246 127),(R (R Z7443 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z746 u16 16),Z4448,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2307 45),Z6438,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z276,Z3455,Z7580,Z276⟩,⟨(R u29 Z1044 29),Z4764,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5552,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2525 49),Z6793,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z385,Z3690,Z385,Z385⟩,⟨Z1199,Z4961,Z1199,Z1199⟩,⟨(R u103 Z2004 103),Z5739,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2776,(R (R Z7070 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,⟨Z1355,(R (R Z5113 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2177,Z6182,Z2177,Z2177⟩,⟨Z2888,Z7320,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u124 Z3307 124),(R (R Z7475 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4508 u62 62) u91 91) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1593 93),Z5426,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z295,Z3527,Z7638,Z295⟩,⟨Z1118,Z4807,Z1118,Z1118⟩,⟨(R u100 Z1851 100),(R Z5593 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2557 113),Z6822,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3737,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1215,(R Z4995 u91 91),Z1215,Z1215⟩,⟨Z2046,(R (R Z5855 u62 62) u126 126),Z2046,Z2046⟩,⟨(R u127 Z2822 127),Z7089,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z567,(R (R Z4116 u62 62) u126 126),Z567,Z567⟩,⟨Z1386,(R (R Z5146 u62 62) u126 126),Z1386,Z1386⟩,⟨Z2212,(R (R Z6293 u16 16) u80 80),Z2212,Z2212⟩,⟨(R Z2970 u60 60),Z7349,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3080 124),(R (R Z7412 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z606,Z4316,Z606,Z606⟩,⟨(R u29 Z1471 29),Z5218,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2267 u36 36) u60 60),(R (R Z6338 u16 16) u80 80),(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z174 100),Z3353,Z7505,(R u100 Z174 100)⟩,⟨(R (R Z984 u84 84) u91 91),(R (R Z4686 u62 62) u126 126),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨(R Z1656 u80 80),Z5459,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2482 u111 111),Z6674,(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨(R u103 Z335 103),Z3591,Z7674,(R u103 Z335 103)⟩,⟨Z1147,Z4850,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5645 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2617 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z485,Z3816,Z485,Z485⟩,⟨Z1251,(R (R Z5045 u62 62) u126 126),Z1251,Z1251⟩,⟨Z2070,Z6018,Z2070,Z2070⟩,⟨Z2851,(R (R Z7201 u16 16) u80 80),Z2851,Z2851⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3096 124),(R (R Z7430 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z692 u16 16),Z4400,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),Z5243,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6398,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩⟩,⟨⟨Z247,Z3413,Z7558,Z247⟩,⟨(R u20 Z1002 20),Z4742,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1737,Z5516,Z1737,Z1737⟩,⟨(R u113 Z2510 113),Z6768,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z363,Z3641,Z7833,Z363⟩,⟨Z1179,(R (R Z4919 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1957,(R (R (R Z5700 u62 62) u91 91) u126 126),Z1957,Z1957⟩,⟨(R Z2731 u125 125),Z6970,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z505,Z3856,Z505,Z505⟩,⟨Z1328,(R Z5090 u91 91),Z1328,Z1328⟩,⟨Z2136,Z6082,Z2136,Z2136⟩,⟨Z2872,(R (R Z7298 u16 16) u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R (R Z7451 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z767,(R (R Z4463 u62 62) u126 126),Z767,Z767⟩,⟨(R u93 Z1534 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),Z6458,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z283,Z3462,Z7587,Z283⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),Z5566,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2529 49),Z6800,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z395,Z3710,Z395,Z395⟩,⟨Z1203,Z4972,Z1203,Z1203⟩,⟨(R u103 Z2013 103),(R (R Z5748 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2783,(R (R Z7075 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨Z543,(R (R Z4043 u62 62) u126 126),Z543,Z543⟩,⟨Z1359,Z5120,Z1359,Z1359⟩,⟨Z2185,Z6206,Z2185,Z2185⟩,⟨Z2892,Z7325,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3318,(R (R Z7481 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z901,Z4538,Z901,Z901⟩,⟨Z1624,Z5432,Z1624,Z1624⟩,⟨(R u109 Z2362 109),Z6546,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z299,Z3533,Z7642,Z299⟩,⟨Z1124,(R Z4814 u91 91),Z1124,Z1124⟩,⟨(R u100 Z1855 100),Z5601,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2576 49),Z6828,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1219 20),Z5003,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R (R Z2053 u36 36) u39 39),Z5958,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R u103 Z2829 103),Z7107,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z574,Z4146,Z574,Z574⟩,⟨Z1416,(R (R Z5163 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2218,(R (R Z6301 u16 16) u80 80),Z2218,Z2218⟩,⟨(R u124 Z2976 124),Z7384,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3084 124),(R (R Z7418 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R Z614 u80 80),Z4334,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1475 29),Z5226,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2271 124),(R (R Z6347 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩⟩,⟨⟨(R u100 Z182 100),Z3373,Z7510,(R u100 Z182 100)⟩,⟨(R u20 Z990 20),(R (R Z4702 u62 62) u126 126),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5475,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2486 u80 80) u111 111),Z6719,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z342 103),Z3614,Z7686,(R u103 Z342 103)⟩,⟨Z1155,(R (R Z4857 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5658 u91 91),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2649 u36 36) u60 60),(R (R Z6936 u16 16) u80 80),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z491,Z3823,Z491,Z491⟩,⟨(R u29 Z1255 29),Z5058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2074 100),Z6034,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2856,Z7210,Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 Z3100 124),(R (R Z7434 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z696,(R (R Z4413 u62 62) u126 126),Z696,Z696⟩,⟨Z1500,(R Z5253 u91 91),Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z6407,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z262,Z3430,Z7569,Z262⟩,⟨(R u20 Z1006 20),(R (R Z4749 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1752 100),(R Z5527 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2515 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z372,Z3647,Z372,Z372⟩,⟨Z1184,Z4933,Z1184,Z1184⟩,⟨Z1969,Z5720,Z1969,Z1969⟩,⟨Z2757,Z7021,Z2757,Z2757⟩⟩,⟨⟨Z509,Z3868,Z509,Z509⟩,⟨Z1341,Z5097,Z1341,Z1341⟩,⟨Z2152,Z6114,Z2152,Z2152⟩,⟨Z2878,(R (R Z7302 u16 16) u80 80),Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3285 u60 60) u62 62) u63 63),(R (R Z7462 u16 16) u80 80),Z87⟩,⟨(R (R Z774 u80 80) u111 111),(R Z4488 u91 91),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1555 29),Z5298,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z6470,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z287,Z3467,Z7617,Z287⟩,⟨Z1095,Z4780,Z1095,Z1095⟩,⟨(R u100 Z1800 100),Z5572,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2549 113),Z6806,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z402,Z3722,Z402,Z402⟩,⟨(R u20 Z1207 20),(R (R Z4977 u62 62) u126 126),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z5805 u62 62) u126 126),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2787,(R (R Z7080 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,⟨Z1370,(R Z5127 u91 91),Z1370,Z1370⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7337,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R (R Z7486 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z928,Z4593,Z928,Z928⟩,⟨(R Z1630 u16 16),Z5438,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u45 Z2395 45),Z6578,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3539,Z7653,Z308⟩,⟨Z1132,Z4821,Z1132,Z1132⟩,⟨(R u100 Z1859 100),Z5618,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2589 49),Z6863,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z465,Z3763,Z465,Z465⟩,⟨Z1230,Z5008,Z1230,Z1230⟩,⟨(R u103 Z2058 103),Z5974,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7127,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z581,(R (R Z4183 u62 62) u126 126),Z581,Z581⟩,⟨(R u20 Z1424 20),Z5179,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R Z2236 u111 111),(R (R Z6306 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u124 Z2988 124),(R (R Z7400 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u124 Z3088 124),(R (R Z7422 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4353,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1483 29),Z5231,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6362,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3385,Z7521,(R u1 Z195 1)⟩,⟨(R u20 Z994 20),(R (R Z4715 u62 62) u126 126),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5489,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2494 49),Z6740,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3618,Z7762,(R u103 Z346 103)⟩,⟨Z1167,(R (R Z4887 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1936,(R Z5675 u91 91),Z1936,Z1936⟩,⟨(R u124 Z2665 124),(R (R Z6943 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z497,Z3842,Z497,Z497⟩,⟨(R u93 Z1299 93),Z5062,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2084 45),Z6050,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2860,Z7227,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3104 124),(R (R Z7438 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),(R Z4422 u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z5261,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),Z6422,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z267,Z3439,Z7573,Z267⟩,⟨(R u20 Z1010 20),(R Z4756 u91 91),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1756,Z5536,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3675,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1195,(R Z4954 u91 91),Z1195,Z1195⟩,⟨Z1973,Z5733,Z1973,Z1973⟩,⟨Z2764,Z7054,Z2764,Z2764⟩⟩,⟨⟨Z518,Z3890,Z518,Z518⟩,⟨Z1349,Z5106,Z1349,Z1349⟩,⟨Z2164,Z6146,Z2164,Z2164⟩,⟨Z2884,(R (R Z7306 u16 16) u80 80),Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 (R u124 Z3297 124) 127),(R (R Z7469 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4498 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1567 29),(R (R Z5308 u62 62) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2333 45),Z6486,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z291,Z3496,Z7633,Z291⟩,⟨Z1111,(R Z4801 u91 91),Z1111,Z1111⟩,⟨(R u100 Z1846 100),(R (R Z5579 u62 62) u126 126),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3730,Z406,Z406⟩,⟨Z1211,Z4984,Z1211,Z1211⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z5841 u62 62) u126 126),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u103 Z2816 103),Z7084,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z562 u91 91),Z4096,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1382,Z5141,Z1382,Z1382⟩,⟨Z2199,Z6258,Z2199,Z2199⟩,⟨(R Z2942 u125 125),Z7341,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3328,Z7490,(R u65 Z129 65)⟩,⟨(R Z932 u84 84),(R (R Z4615 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1641,(R Z5447 u91 91),Z1641,Z1641⟩,⟨Z2452,Z6614,Z2452,Z2452⟩⟩,⟨⟨(R Z325 u39 39),Z3566,Z7663,(R Z325 u39 39)⟩,⟨Z1136,Z4827,Z1136,Z1136⟩,⟨(R u100 Z1863 100),(R (R Z5623 u62 62) u126 126),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2603 113),Z6877,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨Z1237,Z5025,Z1237,Z1237⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5990,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2843,(R (R Z7188 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z588 u16 16),Z4211,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1451,(R (R Z5188 u62 62) u126 126),Z1451,Z1451⟩,⟨(R Z2241 u111 111),(R (R Z6314 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3021 u60 60) u63 63),(R (R Z7404 u16 16) u80 80),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R u124 Z3031 124) 127),(R (R Z7409 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z599,(R (R Z4247 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1468 29),Z5213,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2255,(R (R Z6326 u16 16) u80 80),Z2255,Z2255⟩⟩,⟨⟨(R u20 Z158 20),Z3341,Z7500,(R u20 Z158 20)⟩,⟨Z954,(R (R Z4668 u62 62) u126 126),Z954,Z954⟩,⟨(R Z1653 u80 80),Z5455,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2460 u16 16),Z6654,(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z332,Z3578,Z7671,Z332⟩,⟨Z1144,(R Z4842 u91 91),Z1144,Z1144⟩,⟨(R u100 Z1868 100),Z5639,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2614 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z481,Z3810,Z481,Z481⟩,⟨(R Z1248 u84 84),(R (R Z5040 u62 62) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u100 Z2067 100),Z6010,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2848,(R (R Z7195 u16 16) u80 80),Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3093 124),(R (R Z7427 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4364 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5240,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6386,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3397,Z7552,(R u65 Z232 65)⟩,⟨(R u20 Z999 20),Z4738,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1734 u36 36),Z5499,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2507 113),Z6757,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3635,Z7808,Z357⟩,⟨Z1173,Z4912,Z1173,Z1173⟩,⟨Z1946,(R Z5693 u91 91),Z1946,Z1946⟩,⟨(R u113 Z2708 113),Z6953,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z502,Z3850,Z502,Z502⟩,⟨Z1322,(R (R Z5071 u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 Z2122 109),Z6070,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R (R Z7294 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R (R Z7445 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z747 u16 16),Z4452,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1529 93),Z5278,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2312 45),Z6446,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z277,Z3456,Z7581,Z277⟩,⟨(R u29 Z1057 29),(R (R Z4766 u62 62) u126 126),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5553,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2526 49),Z6794,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z389,Z3691,Z389,Z389⟩,⟨Z1200,Z4962,Z1200,Z1200⟩,⟨(R u103 Z2006 103),(R (R Z5741 u62 62) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2779,(R (R Z7071 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨Z536,Z4028,Z536,Z536⟩,⟨Z1356,(R Z5115 u91 91),Z1356,Z1356⟩,⟨Z2181,Z6186,Z2181,Z2181⟩,⟨Z2889,Z7321,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u124 Z3308 124),(R (R Z7477 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z883,Z4518,Z883,Z883⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5427,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2357 109),Z6534,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z296,Z3528,Z7639,Z296⟩,⟨Z1119,Z4808,Z1119,Z1119⟩,⟨(R u100 Z1852 100),(R Z5594 u91 91),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2558 113),Z6823,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3741,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1216,(R Z4996 u91 91),Z1216,Z1216⟩,⟨Z2050,(R (R Z5858 u62 62) u126 126),Z2050,Z2050⟩,⟨(R u103 Z2823 103),Z7090,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z568,Z4134,Z568,Z568⟩,⟨Z1413,Z5158,Z1413,Z1413⟩,⟨Z2213,(R (R Z6294 u16 16) u80 80),Z2213,Z2213⟩,⟨(R Z2971 u62 62),Z7352,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3081 124),(R (R Z7415 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z611,Z4317,Z611,Z611⟩,⟨(R u29 Z1472 29),(R (R Z5220 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2268 u36 36) u60 60),(R (R Z6342 u16 16) u80 80),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩⟩,⟨⟨(R u100 Z176 100),Z3355,Z7506,(R u100 Z176 100)⟩,⟨(R Z985 u84 84),(R (R Z4687 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1657 u80 80),Z5460,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2483 u80 80) u111 111),Z6694,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R u103 Z336 103),Z3594,Z7677,(R u103 Z336 103)⟩,⟨Z1148,Z4852,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5648 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2626,(R (R Z6933 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z486,Z3817,Z486,Z486⟩,⟨(R Z1252 u84 84),Z5047,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2071,Z6022,Z2071,Z2071⟩,⟨Z2852,Z7202,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u124 Z3097 124),(R (R Z7431 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z693 u16 16),Z4402,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u100 Z2286 100),Z6402,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z249,Z3417,Z7560,Z249⟩,⟨(R u20 Z1003 20),Z4744,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1749 100),Z5517,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2511 113),Z6772,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z365,Z3642,Z7836,Z365⟩,⟨Z1180,(R Z4925 u91 91),Z1180,Z1180⟩,⟨Z1966,(R (R (R Z5703 u62 62) u91 91) u126 126),Z1966,Z1966⟩,⟨Z2734,Z6971,Z2734,Z2734⟩⟩,⟨⟨Z506,Z3857,Z506,Z506⟩,⟨Z1330,Z5093,Z1330,Z1330⟩,⟨Z2140,Z6086,Z2140,Z2140⟩,⟨Z2873,(R (R Z7299 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R Z7452 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R Z771 u80 80),(R (R Z4464 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),Z5292,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2322 109),Z6462,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z284,Z3463,Z7609,Z284⟩,⟨(R u93 Z1082 93),(R Z4772 u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5567,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z398,Z3716,Z398,Z398⟩,⟨Z1204,Z4973,Z1204,Z1204⟩,⟨(R u103 Z2016 103),Z5798,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u126 126),(R (R Z7076 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z545,(R (R Z4044 u62 62) u126 126),Z545,Z545⟩,⟨Z1362,Z5122,Z1362,Z1362⟩,⟨Z2186,Z6210,Z2186,Z2186⟩,⟨Z2893,Z7331,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R (R Z7482 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z908,(R (R Z4546 u62 62) u126 126),Z908,Z908⟩,⟨(R Z1627 u16 16),Z5434,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2364 109),Z6550,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z300,Z3534,Z7645,Z300⟩,⟨Z1125,Z4815,Z1125,Z1125⟩,⟨(R u100 Z1856 100),Z5603,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2578 49),Z6832,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨(R u20 Z1220 20),Z5005,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R Z2054 u39 39),Z5962,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7110,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨Z575,Z4154,Z575,Z575⟩,⟨(R u20 Z1418 20),Z5173,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2219,(R (R Z6302 u16 16) u80 80),Z2219,Z2219⟩,⟨Z2982,Z7391,Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3085 124),(R (R Z7419 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z615,Z4336,Z615,Z615⟩,⟨(R u29 Z1476 29),Z5228,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2272,Z6350,Z2272,Z2272⟩⟩,⟨⟨(R u100 Z185 100),Z3375,Z7511,(R u100 Z185 100)⟩,⟨(R u20 Z991 20),(R (R Z4703 u62 62) u126 126),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5477,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2490 49),Z6723,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z343,Z3615,Z7687,Z343⟩,⟨Z1158,Z4869,Z1158,Z1158⟩,⟨Z1924,(R (R (R Z5661 u62 62) u91 91) u126 126),Z1924,Z1924⟩,⟨(R u124 Z2659 124),(R (R Z6938 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z492,Z3829,Z492,Z492⟩,⟨(R u29 Z1267 29),Z5059,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u100 Z2075 100),Z6038,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2857,Z7212,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3101 124),(R (R Z7435 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),(R (R Z4414 u62 62) u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5254 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2298 45),Z6410,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z263,Z3432,Z7570,Z263⟩,⟨(R u20 Z1007 20),Z4751,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1753 100),(R Z5528 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2516 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3649,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1190,(R (R Z4935 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R Z2758 u62 62),Z7026,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,⟨Z1344,Z5098,Z1344,Z1344⟩,⟨Z2156,Z6118,Z2156,Z2156⟩,⟨Z2879,(R (R Z7303 u16 16) u80 80),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3286 u60 60) u62 62) u63 63),(R (R Z7463 u16 16) u80 80),Z88⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4490 u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5301 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z6474,Z2329,Z2329⟩⟩,⟨⟨Z288,Z3489,Z7622,Z288⟩,⟨Z1102,(R (R Z4782 u62 62) u126 126),Z1102,Z1102⟩,⟨(R u103 Z1808 103),Z5573,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2550 113),Z6807,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3724,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u20 Z1208 20),(R Z4979 u91 91),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5807,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R (R Z2808 u39 39) u63 63),(R (R Z7081 u16 16) u80 80),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4074 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1374,(R Z5129 u91 91),Z1374,Z1374⟩,⟨Z2193,Z6246,Z2193,Z2193⟩,⟨(R u113 Z2933 113),Z7338,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R Z7487 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z929,Z4596,Z929,Z929⟩,⟨(R Z1631 u16 16),Z5439,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2435,Z6586,Z2435,Z2435⟩⟩,⟨⟨Z314,Z3540,Z7659,Z314⟩,⟨Z1133,Z4822,Z1133,Z1133⟩,⟨(R u100 Z1860 100),Z5619,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2590 49),Z6868,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z466,Z3764,Z466,Z466⟩,⟨Z1231,(R (R Z5010 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u103 Z2059 103),Z5978,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2840,(R (R Z7173 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z585,(R (R Z4184 u62 62) u126 126),Z585,Z585⟩,⟨Z1425,(R (R Z5181 u62 62) u126 126),Z1425,Z1425⟩,⟨(R Z2237 u111 111),(R (R Z6307 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z2997 u126 126),(R (R Z7401 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3089 124),(R (R Z7423 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4354,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5233 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u100 Z2277 100),Z6366,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u1 Z207 1),Z3392,Z7526,(R u1 Z207 1)⟩,⟨(R u20 Z995 20),(R (R Z4716 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5490,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),Z6748,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z347,Z3619,Z7790,Z347⟩,⟨Z1169,(R (R Z4892 u62 62) u126 126),Z1169,Z1169⟩,⟨Z1937,(R Z5676 u91 91),Z1937,Z1937⟩,⟨(R u124 (R u100 Z2668 100) 124),(R (R Z6944 u16 16) u80 80),(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z498,Z3843,Z498,Z498⟩,⟨(R Z1304 u91 91),Z5064,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2110 109),Z6054,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2862,Z7231,Z2862,Z2862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3124 29) 45),(R (R Z7439 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z722,Z4426,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5262,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2304 45),Z6426,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z269,Z3451,Z7575,Z269⟩,⟨(R u20 Z1014 20),Z4757,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1757,Z5537,Z1757,Z1757⟩,⟨Z2522,(R (R Z6790 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R Z379 u16 16),Z3677,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1196,Z4955,Z1196,Z1196⟩,⟨Z1974,Z5734,Z1974,Z1974⟩,⟨Z2770,Z7057,Z2770,Z2770⟩⟩,⟨⟨Z519,Z3891,Z519,Z519⟩,⟨Z1350,Z5108,Z1350,Z1350⟩,⟨Z2166,Z6154,Z2166,Z2166⟩,⟨Z2885,Z7308,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3298 127),(R (R Z7472 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4499 u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2334 45),Z6494,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z292,Z3508,Z7634,Z292⟩,⟨Z1114,Z4802,Z1114,Z1114⟩,⟨(R u100 Z1847 100),(R (R Z5582 u62 62) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2554 113),Z6817,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3732,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1212 20),Z4986,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2030,(R (R Z5845 u62 62) u126 126),Z2030,Z2030⟩,⟨(R u127 Z2818 127),Z7085,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R Z563 u91 91),Z4100,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1383,Z5142,Z1383,Z1383⟩,⟨Z2209,Z6270,Z2209,Z2209⟩,⟨Z2946,Z7342,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3333,Z7494,(R u65 Z130 65)⟩,⟨(R Z933 u84 84),(R (R Z4616 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1643,(R Z5448 u91 91),Z1643,Z1643⟩,⟨Z2456,Z6630,Z2456,Z2456⟩⟩,⟨⟨Z328,Z3572,Z7667,Z328⟩,⟨Z1137,Z4829,Z1137,Z1137⟩,⟨(R u100 Z1864 100),Z5632,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2604 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨Z1241,(R (R Z5027 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u103 (R u100 Z2063 100) 103),Z5994,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨Z2844,(R (R Z7189 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z590 u16 16),Z4232,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1452 124),Z5208,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2242,(R (R Z6315 u16 16) u80 80),Z2242,Z2242⟩,⟨(R Z3023 u60 60),(R (R Z7405 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3033 124),(R (R Z7410 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z600,(R (R Z4248 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1469 29),Z5215,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6330 u16 16) u80 80),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩⟩,⟨⟨(R Z163 u36 36),Z3351,Z7501,(R Z163 u36 36)⟩,⟨Z981,Z4676,Z981,Z981⟩,⟨Z1654,Z5457,Z1654,Z1654⟩,⟨(R Z2461 u16 16),Z6658,(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨(R u103 Z333 103),Z3579,Z7672,(R u103 Z333 103)⟩,⟨Z1145,(R Z4843 u91 91),Z1145,Z1145⟩,⟨(R u100 Z1869 100),(R (R Z5641 u62 62) u126 126),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2615 113),Z6919,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z482,Z3811,Z482,Z482⟩,⟨(R Z1249 u84 84),Z5042,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u100 Z2068 100),Z6014,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2849,(R (R Z7199 u16 16) u80 80),Z2849,Z2849⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 Z3094 124),(R (R Z7428 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4376 u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5241,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u100 Z2283 100),Z6390,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3401,Z7553,(R u65 Z233 65)⟩,⟨(R u20 Z1000 20),(R Z4739 u91 91),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1735 u36 36),(R (R Z5501 u62 62) u126 126),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2508 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3637,Z7811,Z359⟩,⟨Z1175,Z4915,Z1175,Z1175⟩,⟨Z1948,(R (R (R Z5696 u62 62) u91 91) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2713 113),Z6958,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z503,Z3854,Z503,Z503⟩,⟨Z1323,Z5088,Z1323,Z1323⟩,⟨(R u109 Z2128 109),Z6074,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,(R (R Z7295 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7448 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R Z748 u16 16),Z4454,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),Z5279,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2314 109),Z6450,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z281,Z3458,Z7582,Z281⟩,⟨(R u93 Z1070 93),Z4769,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5554,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2527 49),Z6795,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z391,Z3694,Z391,Z391⟩,⟨Z1201,(R (R Z4964 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 Z2009 103),Z5743,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2781 u126 126),(R (R Z7073 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z539,(R (R Z4041 u62 62) u126 126),Z539,Z539⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨Z2183,Z6190,Z2183,Z2183⟩,⟨Z2890,Z7322,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z3309 124),(R (R Z7478 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z894 20),Z4531,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5429 u62 62) u126 126),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2359 109),Z6538,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z297,Z3530,Z7640,Z297⟩,⟨Z1121,Z4809,Z1121,Z1121⟩,⟨(R u100 Z1853 100),(R (R (R Z5596 u62 62) u91 91) u126 126),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2574,Z6824,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1217,(R Z4997 u91 91),Z1217,Z1217⟩,⟨(R (R Z2051 u36 36) u39 39),(R (R Z5864 u62 62) u126 126),(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z7093,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨Z569,Z4138,Z569,Z569⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨Z2214,(R (R Z6295 u16 16) u80 80),Z2214,Z2214⟩,⟨(R (R Z2972 u60 60) u62 62),Z7373,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3082 124),(R (R Z7416 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4326,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1473 29),(R Z5223 u91 91),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2269,(R (R Z6345 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨Z178,Z3359,Z7507,Z178⟩,⟨(R (R Z986 u84 84) u91 91),(R (R Z4688 u62 62) u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨(R Z1658 u80 80),(R (R Z5462 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R Z2484 u80 80) u111 111),Z6713,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z340,Z3595,Z7678,Z340⟩,⟨Z1149,Z4854,Z1149,Z1149⟩,⟨(R u109 Z1906 109),(R Z5654 u91 91),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,(R (R Z6934 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z488,Z3818,Z488,Z488⟩,⟨(R Z1253 u84 84),(R (R Z5049 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2072,Z6026,Z2072,Z2072⟩,⟨Z2853,Z7203,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3098 124),(R (R Z7432 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z694 u16 16),Z4404,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5247 u91 91),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2287 124),Z6403,(R u124 Z2287 124),(R u124 Z2287 124)⟩⟩,⟨⟨Z255,Z3422,Z7565,Z255⟩,⟨(R u20 Z1004 20),Z4745,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1750 100),(R (R Z5519 u62 62) u126 126),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2513 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z366,Z3644,Z366,Z366⟩,⟨Z1181,Z4926,Z1181,Z1181⟩,⟨Z1967,Z5718,Z1967,Z1967⟩,⟨Z2747,Z6974,Z2747,Z2747⟩⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,⟨Z1335,Z5095,Z1335,Z1335⟩,⟨Z2150,Z6090,Z2150,Z2150⟩,⟨Z2875,(R (R Z7300 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3264,(R (R Z7459 u16 16) u80 80),(R u65 Z70 65)⟩,⟨(R (R Z772 u80 80) u111 111),(R Z4470 u91 91),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6463,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3464,Z7611,Z285⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5568,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u49 Z2531 49),Z6803,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3718,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1205,Z4974,Z1205,Z1205⟩,⟨(R u103 Z2019 103),(R (R Z5800 u62 62) u126 126),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2785 u126 126),(R (R Z7077 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z547,Z4050,Z547,Z547⟩,⟨Z1368,Z5123,Z1368,Z1368⟩,⟨Z2187,Z6218,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z7332,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3320,(R (R Z7484 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z926,(R (R Z4547 u62 62) u126 126),Z926,Z926⟩,⟨Z1628,Z5436,Z1628,Z1628⟩,⟨(R u45 Z2383 45),Z6554,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z303,Z3536,Z7649,Z303⟩,⟨Z1127,Z4819,Z1127,Z1127⟩,⟨(R u100 Z1857 100),Z5604,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z459,Z3761,Z459,Z459⟩,⟨Z1221,Z5006,Z1221,Z1221⟩,⟨(R (R Z2055 u36 36) u39 39),Z5966,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u127 Z2831 127),Z7112,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z579,Z4162,Z579,Z579⟩,⟨Z1419,Z5174,Z1419,Z1419⟩,⟨Z2229,(R (R Z6303 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z2986 124),(R (R Z7398 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3086 124),(R (R Z7420 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z616 u80 80),Z4341,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1477 29),Z5229,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2274 124),Z6354,(R u124 Z2274 124),(R u124 Z2274 124)⟩⟩,⟨⟨(R Z188 u84 84),Z3382,Z7516,(R Z188 u84 84)⟩,⟨(R u20 Z992 20),(R (R Z4704 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5479 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2491 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3616,Z7718,(R u103 Z344 103)⟩,⟨Z1160,(R (R Z4874 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1930,(R Z5673 u91 91),Z1930,Z1930⟩,⟨(R u100 Z2660 100),(R (R Z6940 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z495,Z3830,Z495,Z495⟩,⟨(R u93 Z1286 93),Z5060,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2076,(R (R Z6042 u16 16) u80 80),Z2076,Z2076⟩,⟨Z2858,Z7213,Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3102 124),(R (R Z7436 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),(R (R Z4415 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1502 29),(R (R (R Z5256 u62 62) u91 91) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z6414,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z264,Z3434,Z7571,Z264⟩,⟨(R u20 Z1008 20),Z4753,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1754 100),(R (R (R Z5530 u62 62) u91 91) u126 126),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2517 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3651,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1191,Z4952,Z1191,Z1191⟩,⟨Z1971,(R (R Z5723 u62 62) u126 126),Z1971,Z1971⟩,⟨(R Z2760 u62 62),Z7030,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z511,Z3881,Z511,Z511⟩,⟨Z1347,(R (R Z5100 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2158,Z6122,Z2158,Z2158⟩,⟨Z2881,(R (R Z7304 u16 16) u80 80),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 (R u124 Z3295 124) 127),(R (R Z7466 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4492 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z5303,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2330 45),Z6478,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z289,Z3493,Z7626,Z289⟩,⟨Z1107,Z4799,Z1107,Z1107⟩,⟨(R u103 Z1809 103),(R (R Z5575 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3726,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1209,Z4980,Z1209,Z1209⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z5809 u62 62) u126 126),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2810 u39 39),Z7082,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z560,Z4078,Z560,Z560⟩,⟨Z1380,(R Z5133 u91 91),Z1380,Z1380⟩,⟨Z2197,Z6250,Z2197,Z2197⟩,⟨(R u113 Z2934 113),Z7339,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R (R Z7488 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z930 u84 84),Z4605,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1632 u16 16),(R (R Z5441 u62 62) u126 126),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2440,Z6606,Z2440,Z2440⟩⟩,⟨⟨(R Z322 u39 39),Z3542,Z7661,(R Z322 u39 39)⟩,⟨Z1134,(R (R Z4824 u62 62) u126 126),Z1134,Z1134⟩,⟨(R u100 Z1861 100),Z5620,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2591 49),Z6869,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z470,Z3765,Z470,Z470⟩,⟨Z1235,Z5022,Z1235,Z1235⟩,⟨(R u103 Z2060 103),Z5982,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2841,Z7177,Z2841,Z2841⟩⟩,⟨⟨(R Z586 u16 16),Z4198,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u20 Z1427 20),Z5183,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2238 u111 111),(R (R Z6310 u16 16) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2999,(R (R Z7402 u16 16) u80 80),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u124 Z3090 124),(R (R Z7424 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4356,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5235 u91 91),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u124 Z2278 124),Z6374,(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3393,Z7527,(R u65 Z221 65)⟩,⟨(R u20 Z996 20),Z4734,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5492 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2501 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z353,Z3620,Z7803,Z353⟩,⟨Z1170,(R (R Z4896 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1940,(R (R (R Z5678 u62 62) u91 91) u126 126),Z1940,Z1940⟩,⟨(R u124 (R u100 Z2671 100) 124),(R (R Z6945 u16 16) u80 80),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z499,Z3845,Z499,Z499⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u109 Z2115 109),Z6058,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2864,Z7237,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3125 29) 45),(R (R Z7440 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z724,Z4442,Z724,Z724⟩,⟨(R u29 Z1508 29),Z5263,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2305 45),Z6430,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z270,Z3452,Z7576,Z270⟩,⟨(R u20 Z1015 20),Z4759,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1763,Z5538,Z1763,Z1763⟩,⟨(R u49 Z2523 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z380,Z3679,Z380,Z380⟩,⟨Z1197,Z4957,Z1197,Z1197⟩,⟨Z1975,(R (R Z5736 u62 62) u126 126),Z1975,Z1975⟩,⟨Z2772,(R (R Z7068 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨Z522,Z3976,Z522,Z522⟩,⟨Z1353,Z5110,Z1353,Z1353⟩,⟨Z2172,(R (R Z6174 u16 16) u80 80),Z2172,Z2172⟩,⟨Z2886,Z7309,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u127 Z3299 127),(R (R Z7473 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4506 u62 62) u91 91) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2336 45),Z6498,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z293,Z3510,Z7636,Z293⟩,⟨Z1116,Z4804,Z1116,Z1116⟩,⟨(R u100 Z1848 100),(R Z5587 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2555 113),Z6818,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z429,Z3733,Z429,Z429⟩,⟨(R u20 Z1213 20),(R (R Z4989 u62 62) u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2044,(R (R Z5848 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z7086,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4114 u62 62) u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨Z1384,Z5143,Z1384,Z1384⟩,⟨Z2210,Z6278,Z2210,Z2210⟩,⟨(R (R Z2968 u60 60) u62 62),Z7344,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z139,Z3335,Z7495,Z139⟩,⟨Z934,Z4652,Z934,Z934⟩,⟨Z1645,(R Z5449 u91 91),Z1645,Z1645⟩,⟨(R Z2457 u16 16),Z6638,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z329,Z3574,Z7668,Z329⟩,⟨Z1140,Z4834,Z1140,Z1140⟩,⟨(R u100 Z1865 100),Z5633,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2605 113),Z6887,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z476,Z3794,Z476,Z476⟩,⟨Z1242,Z5036,Z1242,Z1242⟩,⟨(R u103 Z2064 103),Z5998,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2845,(R (R Z7190 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨(R Z591 u16 16),Z4234,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1455 124),Z5209,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2243,(R (R Z6318 u16 16) u80 80),Z2243,Z2243⟩,⟨(R u127 (R u124 Z3026 124) 127),(R (R Z7406 u16 16) u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40295 ok40295)
