import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s31123 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8781713156148537688168) (lf 286725)) (node (lf 1035923583015338118) (lf 819734301850910736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8657575999) (lf 112162400469046) (lf 8657575999) (lf 8657575999)) (node (lf 15906726091) (lf 1130538758212337712) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 918813493921603600) (lf 11476770955) (lf 11476770955)) (node (lf 61026049777679) (lf 7527091322972686172188) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 17046683732) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114783987) (lf 1071984265065775208) (lf 17114783987) (lf 17114783987))) (node (node (lf 1140957193) (lf 95668450951214) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 1134993975838162974) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426780905495) (lf 1130531059214909452) (lf 65426780905495) (lf 65426780905495)) (node (lf 70927023841345) (lf 8707800028486463782924) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 237595) (lf 1335392) (lf 237595) (lf 237595)) (node (lf 352283) (lf 7527136368864564609070) (lf 352283) (lf 352283)) (node (lf 827427) (lf 1130534358420930582) (lf 827427) (lf 827427)) (node (lf 3375413) (lf 8560226089090658467876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 918813494458548240) (lf 3825508361) (lf 3825508361)) (node (lf 1153027620096901296) (lf 1135012667535720512) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 139104127590573) (lf 1107986673805738040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720907) (lf 878307490923020316) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781442908838841073806) (lf 10469670940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 698139315229851656) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105589) (lf 1153059509691744372) (lf 2105589) (lf 2105589))) (node (node (lf 114910844559497) (lf 98962489499700) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772698647) (lf 7084360466799689891884) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 828747553117241358) (lf 1810643) (lf 1810643)) (node (lf 3514795) (lf 6789149494732342476814) (lf 3514795) (lf 3514795))) (node (node (lf 990895282651873420) (lf 6420169578360718196752) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056363) (lf 11677646894) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1130533259848810532) (lf 1925283) (lf 1925283)) (node (lf 3506491) (lf 8707691956389057855526) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3309943) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964941) (lf 6346391615862070296604) (lf 59926403964941) (lf 59926403964941)) (node (lf 125907840311429) (lf 1135012667535917120) (lf 125907840311429) (lf 125907840311429)) (node (lf 139654017663206) (lf 1130534361507938372) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 7527046280383705464964) (lf 918841536971112478) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 7527055295275178770462) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449665551) (lf 936833943771676680) (lf 7449665551) (lf 7449665551)) (node (lf 2056427) (lf 9445480638052814864392) (lf 2056427) (lf 2056427))) (node (node (lf 10182981046450943836164) (lf 107215269314624) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 864785692898099244) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1153059502846640142) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 8781442895090918227990) (lf 3375389) (lf 3375389))) (node (node (lf 6510092319) (lf 711647912404434960) (lf 6510092319) (lf 6510092319)) (node (lf 12953559197) (lf 9371810779537410097204) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901)) (node (lf 3260743) (lf 8707746005082144538672) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 97318390243469) (lf 7084333436405832597532) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874311) (lf 13690896460) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727329169461) (lf 1130538759688732742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96217938911371) (lf 810742495423397932) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 1130481581190922252) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70927023792239) (lf 8707908112678497615880) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10671546503) (lf 13691805772) (lf 10671546503) (lf 10671546503)) (node (lf 12416639157) (lf 11543429164) (lf 12416639157) (lf 12416639157)) (node (lf 6510338079) (lf 1130538756333289492) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 7305739405685070168100) (lf 3211559) (lf 3211559))) (node (node (lf 99517413499013) (lf 783705504831881232) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341879) (lf 12080382004) (lf 8523341879) (lf 8523341879)) (node (lf 16577798375) (lf 1130504673351368752) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 9445795916415010439224) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 1138821) (lf 1138821)) (node (lf 3825524773) (lf 100065222246416) (lf 3825524773) (lf 3825524773)) (node (lf 8657575985) (lf 12214501430) (lf 8657575985) (lf 8657575985)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 79171280199696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 7527136358968959959068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 17046683734) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781943) (lf 1108013062084804712) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 95668451147822) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 1144001175227203614) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1130534357749841932) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304359002305) (lf 6051198666989325418510) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286299) (lf 139648916504672) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 105564793733166) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 792723697592205339) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506485) (lf 9445669804630327558180) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3309933) (lf 4630585349) (lf 4630585349)) (node (lf 7046897713) (lf 9371864802941729341456) (lf 7046897713) (lf 7046897713)) (node (lf 680003) (lf 112163071557696) (lf 680003) (lf 680003)) (node (lf 1067481769849749676) (lf 891820483057057819) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479093899) (lf 89620667432988) (lf 112710479093899) (lf 112710479093899)) (node (lf 1450033) (lf 1144000075715493916) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 738675560167014408) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007225) (lf 6125057697579801018376) (lf 2007225) (lf 2007225))) (node (node (lf 936845489248256136) (lf 918834384642531382) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424633159703) (lf 98967589650476) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827027) (lf 1130511268139532302) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 9445795893325266255886) (lf 3326217) (lf 3326217))) (node (node (lf 4228112407) (lf 7526974222785304559632) (lf 4228112407) (lf 4228112407)) (node (lf 4362575925) (lf 138550143057966) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1153011674963247140) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 8707908129171172032550) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 86871887822876) (lf 59926403915789) (lf 59926403915789)) (node (lf 125357547602052) (lf 9372081002112122585152) (lf 125357547602052) (lf 125357547602052)) (node (lf 139654017630382) (lf 1153029267149291588) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 86867861594142) (lf 1171471) (lf 1171471)) (node (lf 105564995961004) (lf 7084360459103108497438) (lf 105564995961004) (lf 105564995961004)) (node (lf 12322920488879407022094) (lf 1062934733338279944) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329366077) (lf 7305739390291907379208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537312389) (lf 12886237248) (lf 10537312389) (lf 10537312389)) (node (lf 7010591510958326464662) (lf 918828887084433452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241820701) (lf 792718756500865044) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 6510092305) (lf 6641602564839673528336) (lf 6510092305) (lf 6510092305)) (node (lf 16980091061) (lf 98962489540660) (lf 16980091061) (lf 16980091061)) (node (lf 1892455) (lf 1130531060959739942) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 9445777897618454413360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208417415) (lf 734173610343907344) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1144026463994560588) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980549875) (lf 1130531063778312272) (lf 16980549875) (lf 16980549875))) (node (node (lf 783705509597364358) (lf 918828892922937388) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579221) (lf 9298023791147809767454) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712272) (lf 747682759690207244) (lf 1712272) (lf 1712272)) (node (lf 115457138711704186634747966) (lf 6051171644292049518604) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 100615985488007) (lf 13087014996) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515703) (lf 1144008871808598060) (lf 1515703) (lf 1515703)) (node (lf 1040479) (lf 738675561106538518) (lf 1040479) (lf 1040479)) (node (lf 3391789) (lf 8781478931584518651940) (lf 3391789) (lf 3391789))) (node (node (lf 1026915284114751620) (lf 95667175669776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953575607) (lf 9372080995515052818484) (lf 12953575607) (lf 12953575607)) (node (lf 16040911047) (lf 1130512369932877872) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 8560226106682844512324) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (node (lf 3288653833) (lf 864770298930003984) (lf 3288653833) (lf 3288653833)) (node (lf 141300197728441) (lf 1135007169977696310) (lf 141300197728441) (lf 141300197728441)) (node (lf 59930564993069) (lf 1130517868027969592) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 42333143965709) (lf 1134986279256612880) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403519221931) (lf 9298023790048298139676) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947084) (lf 1144052852273938528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896681) (lf 1130534364192292972) (lf 16577896681) (lf 16577896681))) (node (node (lf 97316511015053) (lf 13087653934) (lf 97316511015053) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 6715398563727063498796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778323) (lf 1130485979371716622) (lf 778323) (lf 778323)) (node (lf 3162371) (lf 6789140487533087719438) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 918829987132964910) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 828752499644497956) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 9003074047650059616292) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 3154485291) (lf 1143993478645710864) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 105559559405632) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 936856485035114564) (lf 1957999) (lf 1957999))) (node (node (lf 95118293082253) (lf 13087506460) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362477615) (lf 9372080982320913285148) (lf 4362477615) (lf 4362477615)) (node (lf 5436432455) (lf 792718755695558664) (lf 5436432455) (lf 5436432455)) (node (lf 1908921) (lf 8560027915313891016712) (lf 1908921) (lf 1908921))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 819749695819005996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 1130517865209397262) (lf 2056403) (lf 2056403)) (node (lf 3260685) (lf 8560027921910960783380) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 9371648630159615164432) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074925) (lf 819754094670823476) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1130500274633703462) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 9076870032243798425638) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238059478307651596) (lf 7084324429206577840156) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15436669122) (lf 704584) (lf 15436669122) (lf 15436669122)) (node (lf 16577896691) (lf 1044943975603830854) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080497675) (lf 10603749406) (lf 2080497675) (lf 2080497675)) (node (lf 105564995944592) (lf 98966650126366) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 1098953083653939208) (lf 6510223437) (lf 6510223437)) (node (lf 114852565098911132447113276) (lf 9445561702846107680776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 810733704834072708) (lf 1144019866924638272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 918828888426643500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353229) (lf 1130512368053829652) (lf 16980353229) (lf 16980353229)) (node (lf 3440927) (lf 9445480653445977653284) (lf 3440927) (lf 3440927))) (node (node (lf 352291) (lf 774698306382430224) (lf 352291) (lf 352291)) (node (lf 9298023808193998979228) (lf 918833285802065972) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047274535) (lf 1130534359494672422) (lf 7047274535) (lf 7047274535)) (node (lf 3539277) (lf 8560172056890246201400) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1122313) (lf 783715955024183312) (lf 1122313) (lf 1122313)) (node (lf 8707709974640019669132) (lf 810733699665920028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 876619) (lf 138552156323916) (lf 876619) (lf 876619)) (node (lf 16443547829) (lf 1098992666072973339) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187857) (lf 94564442988588) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 918821191174160414) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 1130504670935449612) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304358953199) (lf 8559955859918876213260) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416376969) (lf 138551552344148) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 98967723868206) (lf 1581241) (lf 1581241)) (node (lf 17047478430) (lf 828747553654112278) (lf 17047478430) (lf 17047478430)) (node (lf 3522861) (lf 8560172045895129923620) (lf 3522861) (lf 3522861))) (node (node (lf 3691372583) (lf 7084360451406527102992) (lf 3691372583) (lf 3691372583)) (node (lf 12819292335) (lf 864791190456238134) (lf 12819292335) (lf 12819292335)) (node (lf 15503777959) (lf 1130531061630828592) (lf 15503777959) (lf 15503777959)) (node (lf 3473751) (lf 8560226107782356140102) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204363) (lf 3342691) (lf 1204363) (lf 1204363)) (node (lf 7046750217) (lf 9371810759746200797200) (lf 7046750217) (lf 7046750217)) (node (lf 9445602264933595545776) (lf 138550679928886) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13429720636300764741676) (lf 1130533261190987832) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 80999653353768227677749252) (lf 878288799225069596) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 918820091662532636) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 698134917183275016) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023657) (lf 1153059509154873452) (lf 2023657) (lf 2023657))) (node (node (lf 114910844559503) (lf 918833285130903604) (lf 114910844559503) (lf 114910844559503)) (node (lf 9002857885867424645268) (lf 783720898934194220) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 679963) (lf 747682759824424974) (lf 679963) (lf 679963)) (node (lf 3293443) (lf 8560027918612425900046) (lf 3293443) (lf 3293443))) (node (node (lf 121506572181645) (lf 17047249022) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 95663283666990) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1130512369127571492) (lf 1892547) (lf 1892547)) (node (lf 3359035) (lf 8560081975002093977638) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3309941) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 1143993478645809168) (lf 11745452171) (lf 11745452171)) (node (lf 46734412128261) (lf 12885606464) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523735087) (lf 1130531062973005892) (lf 8523735087) (lf 8523735087))) (node (node (lf 112710479093893) (lf 864780749256523806) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288702993) (lf 774706003098042398) (lf 3288702993) (lf 3288702993)) (node (lf 7449747471) (lf 882790748243132424) (lf 7449747471) (lf 7449747471)) (node (lf 1040507) (lf 6789149491433807593480) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 918841539252813888) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 9371765739143089799212) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956932425629850) (lf 1130533258372415502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162391) (lf 7674584207470803320854) (lf 3162391) (lf 3162391))) (node (node (lf 4362330141) (lf 6715326490739862650896) (lf 4362330141) (lf 4362330141)) (node (lf 8389107757) (lf 864790090139303988) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 882796790993436699) (lf 15638241477) (lf 15638241477)) (node (lf 3293509) (lf 8707691961886615994416) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 126457193447558) (lf 17046683720) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577880243) (lf 1071965573368102982) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387275) (lf 1144021518340046878) (lf 96216999387275) (lf 96216999387275)) (node (lf 7717969971) (lf 819742000042917918) (lf 7717969971) (lf 7717969971)) (node (lf 6510223377) (lf 1130538755527983112) (lf 6510223377) (lf 6510223377)) (node (lf 9445872513900345000124) (lf 9445624753240890982408) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10256777031044682629126) (lf 112155823800387) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3825655861) (lf 94563772039212) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1130531059751780372) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8560081973902582349860) (lf 3211553) (lf 3211553))) (node (node (lf 1400995) (lf 9371720687753653223440) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 12080283700) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 1130538757541249062) (lf 7986798663) (lf 7986798663)) (node (lf 3490127) (lf 8707800052675719594040) (lf 3490127) (lf 3490127)))) (node (node (node (lf 79174032212100) (lf 864780748316999696) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 138546787303508) (lf 1679437) (lf 1679437)) (node (lf 69826975162455) (lf 1153035862406725659) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 44531361898509) (lf 1135001672419401772) (lf 44531361898509) (lf 44531361898509)) (node (lf 93089501971846011145191444) (lf 86867190644766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 1130512367516958732) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445881521099197104318) (lf 8560027917512914272268) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1220745) (lf 1597526) (lf 1220745) (lf 1220745)) (node (lf 516139) (lf 819750796135940142) (lf 516139) (lf 516139)) (node (lf 12987084341976450695248) (lf 1044920335768289302) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3457327) (lf 8560181053094384680996) (lf 3457327) (lf 3457327))) (node (node (lf 100617059360903) (lf 98965710602256) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 100061330079798) (lf 17114325167) (lf 17114325167)) (node (lf 15638249700) (lf 1130534360165761072) (lf 15638249700) (lf 15638249700)) (node (lf 3391835) (lf 8707908152260916215888) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 9445804952201567518828) (lf 90119)) (node (lf 1035927981061849222) (lf 7527091316375616405520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 9298077847537477845046) (lf 4362543153) (lf 4362543153)) (node (lf 15906726059) (lf 1153059505128341552) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 918841536031588368) (lf 13624254603) (lf 13624254603)) (node (lf 91276186993368266130636814) (lf 819740899860201500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551710733) (lf 1144052852273938516) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880247) (lf 1130534363923857512) (lf 16577880247) (lf 16577880247))) (node (node (lf 26939175837705) (lf 918829986596020270) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973740197) (lf 1144001175227121694) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 1062934733606715404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 70927023611969) (lf 8781587004781436207116) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 253979) (lf 786499) (lf 253979) (lf 253979)) (node (lf 1007659) (lf 864786791604420654) (lf 1007659) (lf 1007659)) (node (lf 876647) (lf 1153059503383511062) (lf 876647) (lf 876647)) (node (lf 3391797) (lf 8781587017975575740452) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 7046897701) (lf 918813495263854608) (lf 7046897701) (lf 7046897701)) (node (lf 565315) (lf 918839882737614912) (lf 565315) (lf 565315)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743115) (lf 918841536836894748) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781505959783715651726) (lf 1134992876326518812) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1130484879457419272) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248985273) (lf 5460866824533992112136) (lf 17248985273) (lf 17248985273))) (node (node (lf 792713258540826760) (lf 12080930868) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424767508519) (lf 810742496564248620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 1130504671069667342) (lf 1810635) (lf 1810635)) (node (lf 3547567) (lf 8781442890692871716878) (lf 3547567) (lf 3547567))) (node (node (lf 8117414155484147122316) (lf 6641530507245635469328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056347) (lf 11677728814) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 1071946881670430756) (lf 1990851) (lf 1990851)) (node (lf 3522875) (lf 8781478932684030279718) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3342711) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 6420178592157042720796) (lf 26941055082509) (lf 26941055082509)) (node (lf 125358017388738) (lf 1144019866924875840) (lf 125358017388738) (lf 125358017388738)) (node (lf 1144045712696983726) (lf 1098986069003108379) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980976582794) (lf 86867056287774) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524526737) (lf 783713203023888414) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920488879407054918) (lf 1130517864806744072) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2072701) (lf 6789194527430081380360) (lf 2072701) (lf 2072701))) (node (node (lf 10182981059645083369476) (lf 105564055797824) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669463) (lf 105564659515436) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 738675560972320788) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 6494001601647080685604) (lf 3391773) (lf 3391773))) (node (node (lf 4362313745) (lf 86871082516496) (lf 4362313745) (lf 4362313745)) (node (lf 16980123837) (lf 918833285130944564) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 936839992360697894) (lf 16443547845) (lf 16443547845)) (node (lf 3293511) (lf 8707800048277673082928) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 7527055294175667142684) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1135019264605585484) (lf 57729259986953) (lf 57729259986953)) (node (lf 64328208916533) (lf 1153030364848939078) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 96217938911367) (lf 819749694678155308) (lf 96217938911367) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 864777995511398430) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712332) (lf 698139315498287116) (lf 1712332) (lf 1712332)) (node (lf 69826975227999) (lf 9445777875628221857800) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12282224791) (lf 1135019264605519939) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 1144008871808516140) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 1153006726691160084) (lf 778327) (lf 778327)) (node (lf 3260711) (lf 7674674287159932289060) (lf 3260711) (lf 3260711))) (node (node (lf 125906229502117) (lf 7527055287578597376016) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 1144013269855109172) (lf 4228243487) (lf 4228243487)) (node (lf 15638257863) (lf 882802294390292528) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 9445804923614265196600) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 1204357) (lf 1204357)) (node (lf 2617548809) (lf 9297978747454954586128) (lf 2617548809) (lf 2617548809)) (node (lf 96718788228421268288241712) (lf 1135007169977679926) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 10939924496) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 864776895999770652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 59929625468997) (lf 1144052852273938518) (lf 59929625468997) (lf 59929625468997)) (node (lf 140204310421687) (lf 1130538761970434152) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 44533509398541) (lf 95663954616366) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025301) (lf 138549069316126) (lf 134702591025301) (lf 134702591025301)) (node (lf 778333) (lf 1098955282677194764) (lf 778333) (lf 778333)) (node (lf 17249067201) (lf 6051207674188580175886) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302683) (lf 139646433230915) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 9298023799943902789678) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 792723704772952100) (lf 1892581) (lf 1892581)) (node (lf 3522869) (lf 8707908128071660404772) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3342701) (lf 1409392645) (lf 1409392645)) (node (lf 7046832137) (lf 79171280338960) (lf 7046832137) (lf 7046832137)) (node (lf 1614019) (lf 9298077853035035983936) (lf 1614019) (lf 1614019)) (node (lf 1135037413930401964) (lf 891820488761327684) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 86321394720901) (lf 107212853477404) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288719405) (lf 10469769244) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 1130493675550572552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105577) (lf 6493992579054663139336) (lf 2105577) (lf 2105577))) (node (node (lf 936845489248239752) (lf 100061195821110) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93694038668630720082395158) (lf 9371756731943835041836) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827019) (lf 891797947900542990) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572064459407374) (lf 702640712344371216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 139649654702126) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1153059504323035172) (lf 7315726437) (lf 7315726437)) (node (lf 3506497) (lf 8781695105466144456742) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 9371657643955939688476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1630279) (lf 112155958018120) (lf 1630279) (lf 1630279)) (node (lf 1144045712696983726) (lf 1153059506470518852) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 107212987695134) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318457409680) (lf 810734799177547806) (lf 97318457409680) (lf 97318457409680)) (node (lf 12322920488879004368910) (lf 1130533257969762312) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 114852675792889672658419772) (lf 7674674271766769500168) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12147990677) (lf 12885450816) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651925158) (lf 11543314476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369933) (lf 828747553519894548) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 7674593222366639472676) (lf 3522845) (lf 3522845))) (node (node (lf 1297071879068286992) (lf 6715389541134645952528) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 12684992669) (lf 12080185396) (lf 12684992669) (lf 12684992669)) (node (lf 7449944167) (lf 1062940781927301158) (lf 7449944167) (lf 7449944167)) (node (lf 3440973) (lf 9445795912016963928112) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355901063) (lf 711647910458277904) (lf 13355901063) (lf 13355901063)) (node (lf 6936768500368374268044) (lf 9371729701549977747484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 13690994764) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443662517) (lf 1062963871671484496) (lf 16443662517) (lf 16443662517))) (node (node (lf 783713206245908618) (lf 918828887084392492) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 64325255864371) (lf 9371810767442782191646) (lf 64325255864371) (lf 64325255864371)) (node (lf 14027423888) (lf 1130494775330652172) (lf 14027423888) (lf 14027423888)) (node (lf 115457138711704186634616894) (lf 7674485122781442850828) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 819742003734659206) (lf 1335380) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526453) (lf 138550008840236) (lf 12953526453) (lf 12953526453)) (node (lf 778271) (lf 747682760361295894) (lf 778271) (lf 778271)) (node (lf 3440941) (lf 9445561718239270469668) (lf 3440941) (lf 3440941))) (node (node (lf 1026919682161262724) (lf 9297942718657935556624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953575599) (lf 864791188845625398) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 936845489918836784) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 8707800059272789360708) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1204359) (lf 1204359)) (node (lf 7046832167) (lf 864770299735310352) (lf 7046832167) (lf 7046832167)) (node (lf 141300197728433) (lf 1144014369366655030) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792429613) (lf 1044936279022436408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 42334217707533) (lf 1144003925214478352) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524477583) (lf 9371810766343270563868) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939107644646129676) (lf 139654889193596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023669) (lf 1099008061853302892) (lf 2023669) (lf 2023669))) (node (node (lf 114908697059469) (lf 1135002771931029550) (lf 114908697059469) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 7084333445201925619756) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 778315) (lf 738668406630473742) (lf 778315) (lf 778315)) (node (lf 3187075) (lf 7231862345302922264590) (lf 3187075) (lf 3187075))) (node (node (lf 1946329101) (lf 16913031292) (lf 1946329101) (lf 1946329101)) (node (lf 1564843) (lf 918829987938271278) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 882795697320525860) (lf 1876131) (lf 1876131)) (node (lf 3473719) (lf 9445795905419894161444) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 9664380944) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 12885590080) (lf 1613893) (lf 1613893)) (node (lf 8523735147) (lf 1130517868833275972) (lf 8523735147) (lf 8523735147))) (node (node (lf 112710479126669) (lf 774706001822973982) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719377) (lf 6420241643651337650206) (lf 3288719377) (lf 3288719377)) (node (lf 5436432399) (lf 1130500272620437512) (lf 5436432399) (lf 5436432399)) (node (lf 1153056760913526968) (lf 8707601867903835865096) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14161191059) (lf 13087719478) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 819749696624312364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728667) (lf 1044920335231418382) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 6493992586751244533782) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459918) (lf 6346391609265000529936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074909) (lf 100067638165556) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 828753601303609382) (lf 7852564549) (lf 7852564549)) (node (lf 3195205) (lf 9445804913718660546598) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238057828838834188) (lf 7527046286976412385308) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13356253318) (lf 786504) (lf 13356253318) (lf 13356253318)) (node (lf 16443662547) (lf 1130531063107223622) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154370575) (lf 13087522846) (lf 3154370575) (lf 3154370575)) (node (lf 1466419) (lf 7084369466302363254814) (lf 1466419) (lf 1466419)) (node (lf 5436448785) (lf 1098963530357309448) (lf 5436448785) (lf 5436448785)) (node (lf 139104664527069) (lf 7674728314962298044424) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237015) (lf 112163272884296) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 112161729380396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832738461) (lf 936833944576983060) (lf 14832738461) (lf 14832738461)) (node (lf 3473695) (lf 6789194542823244169252) (lf 3473695) (lf 3473695))) (node (node (lf 417827) (lf 774698307187736592) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 918833286473154612) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 1098969578946330662) (lf 7986864231) (lf 7986864231)) (node (lf 3359055) (lf 8707746009480191049784) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205138888510980100) (lf 878297594512916496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 139651667968076) (lf 15772262603) (lf 15772262603)) (node (lf 1135041812513980596) (lf 1098992668690514000) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 918821191845249054) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 882790748511567884) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445881521099734106334) (lf 6051207673089068548108) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1237129) (lf 139646433132611) (lf 1237129) (lf 1237129)) (node (lf 499755) (lf 7084369475098456277038) (lf 499755) (lf 499755)) (node (lf 8657838175) (lf 1130504671606538262) (lf 8657838175) (lf 8657838175)) (node (lf 3359023) (lf 9002893903664964468772) (lf 3359023) (lf 3359023))) (node (node (lf 30239724199943) (lf 7527082309176361648144) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 105565330604086) (lf 12819292319) (lf 12819292319)) (node (lf 9076870068535266164902) (lf 1062946279485440048) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490135) (lf 8707800060372300988486) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 3825606693) (lf 79171280240656) (lf 3825606693) (lf 3825606693)) (node (lf 1153027620231151800) (lf 139650191573046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639757) (lf 1071957876786708536) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81000833945388945089052676) (lf 878296495806578716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 112160655638556) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 1130480481410842632) (lf 130306155323589) (lf 130306155323589)) (node (lf 16577798329) (lf 1153059509289091182) (lf 16577798329) (lf 16577798329))) (node (node (lf 97316510998665) (lf 98961684193332) (lf 97316510998665) (lf 97316510998665)) (node (lf 1499191) (lf 783720899605282860) (lf 1499191) (lf 1499191)) (node (lf 614427) (lf 1130494775464869902) (lf 614427) (lf 614427)) (node (lf 3318163) (lf 8781388847497343172622) (lf 3318163) (lf 3318163))) (node (node (lf 846763051944411276) (lf 1144052852273938499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 95663954755630) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1044925283906158628) (lf 1892515) (lf 1892515)) (node (lf 3391803) (lf 9445525690541763067942) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3162487) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 138548129792016) (lf 15772016811) (lf 15772016811)) (node (lf 97926681115943860034904130) (lf 1135012667535835200) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13503584176538450182190) (lf 1062957274601717828) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112711552966797) (lf 864777994370547742) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 94568603549726) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449698375) (lf 1130511267736879112) (lf 7449698375) (lf 7449698375)) (node (lf 2072827) (lf 7674593206973476683784) (lf 2072827) (lf 2072827))) (node (node (lf 1220629) (lf 105558753960000) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 7527136367765052981292) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 1071941932995690510) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8560027923010472411158) (lf 3211543) (lf 3211543))) (node (node (lf 6509813789) (lf 7084261372214724771856) (lf 6509813789) (lf 6509813789)) (node (lf 8389107741) (lf 864790090273521716) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 882796796832153638) (lf 15638241445) (lf 15638241445)) (node (lf 3342661) (lf 8781478938181588418608) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 9297933718055750565916) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453701) (lf 1144052852273938504) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 87420906365063) (lf 783720904101576748) (lf 87420906365063) (lf 87420906365063)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 1153006725885853704) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445872513899808129212) (lf 8560226073697495678984) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256777044238822162438) (lf 112163272949836) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543159) (lf 94564443127852) (lf 4362543159) (lf 4362543159)) (node (lf 6510338135) (lf 1062934734143586324) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 8707655926492527198244) (lf 3244321) (lf 3244321))) (node (node (lf 1466531) (lf 6641611572038928285712) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 1135006070466052148) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 1153012774474874918) (lf 7986798631) (lf 7986798631)) (node (lf 3539279) (lf 9445669815625443835960) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1006739467) (lf 864770297789153296) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 9297969746852769595420) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 786516) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826975031351) (lf 1153059507275825232) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1140973577) (lf 1144008871808360492) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 10603888670) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 936833944040112140) (lf 47834326425623) (lf 47834326425623)) (node (lf 9408965512754617893054) (lf 7674593209172499939340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1515669) (lf 138546787303491) (lf 1515669) (lf 1515669)) (node (lf 516123) (lf 100067235512366) (lf 516123) (lf 516123)) (node (lf 843877) (lf 1130531059885998102) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 8707755005684329529380) (lf 3506479) (lf 3506479))) (node (node (lf 127005875364007) (lf 9297969740255699828752) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 12214403126) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 1098975076504469552) (lf 1925227) (lf 1925227)) (node (lf 3440987) (lf 8781695128555888640080) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 819734302656217104) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862534705) (lf 9371864823832450269238) (lf 70922862534705) (lf 70922862534705)) (node (lf 16040943819) (lf 882806686598234139) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 79170474893328) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169894) (lf 100066027552796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162629) (lf 786518) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114783975) (lf 1099005862830047336) (lf 17114783975) (lf 17114783975))) (node (node (lf 44531361882121) (lf 95663149309998) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573461) (lf 10603986974) (lf 134702322573461) (lf 134702322573461)) (node (lf 12617996332616565440534) (lf 1130533258238197772) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926889394241) (lf 9445669791436188024844) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 221203) (lf 1597536) (lf 221203) (lf 221203)) (node (lf 94905178124558540946620442) (lf 864786791738638382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942183) (lf 747687708499165220) (lf 942183) (lf 942183)) (node (lf 3424565) (lf 9002947946860493013028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 7046733833) (lf 112159850332176) (lf 7046733833) (lf 7046733833)) (node (lf 581699) (lf 918839882871832640) (lf 581699) (lf 581699)) (node (lf 1135037413930598604) (lf 1153022668266995739) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787531) (lf 107212853379100) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 10469687324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 698140414741495816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007273) (lf 8707493781512778776584) (lf 2007273) (lf 2007273))) (node (node (lf 936828446616682632) (lf 13087703092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424767508503) (lf 810742496698466348) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 882790748645785614) (lf 2056413) (lf 2056413)) (node (lf 3178761) (lf 7674737325460087685134) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 6715317483540607893520) (lf 1302559) (lf 1302559)) (node (lf 9224227824150015983770) (lf 1135002771931267118) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 1130534359360454692) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9445561719338782097446) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 7084261378811794538524) (lf 59926672416805) (lf 59926672416805)) (node (lf 112163408068740) (lf 138551351017536) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407344877742) (lf 1130537660042870852) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 107212987596830) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783057) (lf 95668115193886) (lf 106114751783057) (lf 106114751783057)) (node (lf 12322848423588385046542) (lf 1044920334828765192) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 70926889558125) (lf 8560081958509419560968) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537312403) (lf 105559559266368) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418967) (lf 9298023798844391161900) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241820749) (lf 747682760227078164) (lf 6241820749) (lf 6241820749)) (node (lf 3440925) (lf 6789149506826970382372) (lf 3440925) (lf 3440925))) (node (node (lf 6509797393) (lf 9297870661063897497616) (lf 6509797393) (lf 6509797393)) (node (lf 12685058221) (lf 98961684234292) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1130517866820010022) (lf 16443547813) (lf 16443547813)) (node (lf 3342663) (lf 8781587024572645507120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 103915728511117) (lf 783712102706954268) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874309) (lf 1144026463994544204) (lf 57729796874309) (lf 57729796874309)) (node (lf 13724936101522781798484) (lf 1153059506604736582) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6420178585566483398790) (lf 864785690951942188) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1482805) (lf 864777996316704798) (lf 1482805) (lf 1482805)) (node (lf 14027423888) (lf 675616911731638284) (lf 14027423888) (lf 14027423888)) (node (lf 69826975227967) (lf 8781713103371979554824) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 12282159239) (lf 1144026463994478659) (lf 12282159239) (lf 12282159239)) (node (lf 12953526455) (lf 11543511084) (lf 12953526455) (lf 12953526455)) (node (lf 8523604055) (lf 1153002877058244628) (lf 8523604055) (lf 8523604055)) (node (lf 3326247) (lf 8560118002699601379364) (lf 3326247) (lf 3326247))) (node (node (lf 810742502000967812) (lf 783705505637187600) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8523341871) (lf 138550545711156) (lf 8523341871) (lf 8523341871)) (node (lf 15638257831) (lf 1130511270421233712) (lf 15638257831) (lf 15638257831)) (node (lf 3473749) (lf 7674737355146901635140) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 1335429) (lf 1335429)) (node (lf 7046750245) (lf 9371765723749927010320) (lf 7046750245) (lf 7046750245)) (node (lf 141300197744817) (lf 1144014369366638646) (lf 141300197744817) (lf 141300197744817)) (node (lf 68726792478797) (lf 1130512370469748792) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 24740957888523) (lf 9664225296) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943849737030778894) (lf 864776896133988380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 16912449632) (lf 59928551661581) (lf 59928551661581)) (node (lf 1144050111280365750) (lf 1153059508886437992) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 3288473609) (lf 11678277678) (lf 3288473609) (lf 3288473609)) (node (lf 134702322458773) (lf 139648580960286) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 1098963530625744908) (lf 1007709) (lf 1007709)) (node (lf 17249050817) (lf 6125057700878335901710) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269907) (lf 16912449571) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 9371810776238875213870) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130500274499485732) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 9445777891021384646692) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 2483134469) (lf 2483134469)) (node (lf 7046897673) (lf 9664364560) (lf 7046897673) (lf 7046897673)) (node (lf 1630403) (lf 9371864829330008408128) (lf 1630403) (lf 1630403)) (node (lf 9298226494919463764140) (lf 891820486613844036) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743109) (lf 10940022812) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737416622125) (lf 138548935098396) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 747682759421771784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248886969) (lf 6789140484234552836104) (lf 17248886969) (lf 17248886969))) (node (node (lf 1543675923) (lf 100066497658934) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 7084369473998944649260) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 1130512367651176462) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))) (node (node (lf 855771350710796430) (lf 85771570872336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575901) (lf 7084369478396991160372) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 792724797103849499) (lf 7852597349) (lf 7852597349)) (node (lf 3522881) (lf 9445777892120896274470) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 90673421238059478307651620) (lf 6641602571436743295004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839069255) (lf 13690830920) (lf 5839069255) (lf 5839069255)) (node (lf 1990771) (lf 936857584546742342) (lf 1990771) (lf 1990771))) (node (node (lf 2080514063) (lf 10603487262) (lf 2080514063) (lf 2080514063)) (node (lf 864788446912544912) (lf 810734800117071902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 1071941932593037320) (lf 1712209) (lf 1712209)) (node (lf 114852675792889672658288700) (lf 8560117987306438590472) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147925125) (lf 13087801408) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 918828887621337132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241755165) (lf 882790749048438804) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007))) (node (node (lf 1297089471254331408) (lf 7084324422609508073488) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 16980091053) (lf 1144013269854912564) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 1130533259983028262) (lf 7986815079) (lf 7986815079)) (node (lf 3457357) (lf 9445804919216218685488) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13356032135) (lf 878288798419763216) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 6715425576528734748700) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1135019264605683788) (lf 1663051) (lf 1663051)) (node (lf 16980549861) (lf 1130533262801600592) (lf 16980549861) (lf 16980549861))) (node (node (lf 783713206245908614) (lf 918841537910636588) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 64324987412517) (lf 10603790366) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 792718755963994124) (lf 5839167571) (lf 5839167571)) (node (lf 115457138711704186097745982) (lf 9445372553860781031436) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416376981) (lf 688195) (lf 12416376981) (lf 12416376981)) (node (lf 12953526453) (lf 139649520484396) (lf 12953526453) (lf 12953526453)) (node (lf 8523603999) (lf 1130494776001740822) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 7305793448880598712356) (lf 3457325) (lf 3457325))) (node (node (lf 8412526040113556504708) (lf 9371729694952907980816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 7527136373262611120182) (lf 12953575583) (lf 12953575583)) (node (lf 16577781959) (lf 1130517867491098672) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 8781587035567761784900) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 1335431) (lf 1335431)) (node (lf 3825524745) (lf 105562780467216) (lf 3825524745) (lf 3825524745)) (node (lf 141300197695665) (lf 12214599734) (lf 141300197695665) (lf 141300197695665)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 1143993478645571600) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221927) (lf 10469572636) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323595) (lf 138002668584987) (lf 130306155323595) (lf 130306155323595)) (node (lf 17249001705) (lf 1130537662727225452) (lf 17249001705) (lf 17249001705))) (node (node (lf 97316511015049) (lf 819754092724666420) (lf 97316511015049) (lf 97316511015049)) (node (lf 9002839869819446395028) (lf 7527055302971760164908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778267) (lf 738675560569667598) (lf 778267) (lf 778267)) (node (lf 3195139) (lf 7305649321597894688782) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 17046986878) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 112161863598126) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1130511269615927332) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 9445804912619148918820) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 9463472261) (lf 9463472261)) (node (lf 11611234443) (lf 9664462864) (lf 11611234443) (lf 11611234443)) (node (lf 46734412161093) (lf 1135012667535818816) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324271) (lf 1044942872669356059) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552868493) (lf 878296495940796446) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622097) (lf 7084324430306089467934) (lf 35737416622097) (lf 35737416622097)) (node (lf 7449747527) (lf 828747552714588168) (lf 7449747527) (lf 7449747527)) (node (lf 2056315) (lf 9445471630853560107016) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 1135007169977540662) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 100067101294636) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056395) (lf 1130531059349127182) (lf 2056395) (lf 2056395)) (node (lf 3195157) (lf 7231862349700968775702) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140077751713934) (lf 6420178585559972954128) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107765) (lf 864790089333997620) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 828753599156125734) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 7674674293757002055728) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 4764852231) (lf 4764852231)) (node (lf 90673421238059478307602444) (lf 774704903452196892) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 126457193447558) (lf 138546787385416) (lf 126457193447558) (lf 126457193447558)) (node (lf 16443662515) (lf 1062958374113345606) (lf 16443662515) (lf 16443662515))) (node (node (lf 81604190059559036492267526) (lf 1134993975838007326) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691421747) (lf 7527091324072197799966) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 1130537656016338952) (lf 6510223433) (lf 6510223433)) (node (lf 9445872513900345131228) (lf 9445615746041636225032) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47832447049751) (lf 589859) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 9298077842039919706156) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1130517865612050452) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 7305703376888051138596) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 94567664025616) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 112162266251316) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 1130537658029604902) (lf 7449927751) (lf 7449927751)) (node (lf 3408207) (lf 8560181064089500958776) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9731907719) (lf 810727102260609040) (lf 9731907719) (lf 9731907719)) (node (lf 26941189316623) (lf 810733700471226396) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9372081008709192351820) (lf 13758980235) (lf 13758980235)) (node (lf 2023543) (lf 1130537660848177232) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 11543273516) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 112160789856286) (lf 64325255864341) (lf 64325255864341)) (node (lf 12544308438262509879364) (lf 1130511268005314572) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445881521099734106302) (lf 6789140486433576091660) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1515671) (lf 1335382) (lf 1515671) (lf 1515671)) (node (lf 499739) (lf 7527091332868290822190) (lf 499739) (lf 499739)) (node (lf 8657838173) (lf 1130511268676403222) (lf 8657838173) (lf 8657838173)) (node (lf 3408175) (lf 9076680879959936892964) (lf 3408175) (lf 3408175))) (node (node (lf 56628540203047) (lf 810727103401459728) (lf 56628540203047) (lf 56628540203047)) (node (lf 17114325175) (lf 9298023804341949300790) (lf 17114325175) (lf 17114325175)) (node (lf 1908841) (lf 1130533260654116912) (lf 1908841) (lf 1908841)) (node (lf 3539287) (lf 8781587036667273412678) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 3288637449) (lf 9664266256) (lf 3288637449) (lf 3288637449)) (node (lf 1153027620231151792) (lf 9372080996614564446262) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 139104127639725) (lf 1130534360702631992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 9298077833243826683932) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724033677) (lf 698136016694919176) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023609) (lf 1130538762775740532) (lf 2023609) (lf 2023609))) (node (node (lf 114908697043081) (lf 107214463991860) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608356753915930) (lf 792718756098211854) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3449251) (lf 9002749776382260445198) (lf 3449251) (lf 3449251))) (node (node (lf 990878240020267148) (lf 5829873768000938803216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 11677630510) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1130531060825522212) (lf 1990891) (lf 1990891)) (node (lf 3440955) (lf 7674674288259443916838) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 139647641436176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 97926681079912863791333380) (lf 1144019866924793920) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203773485231) (lf 1130533261996294212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6346382602072256233604) (lf 878307491057238046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477585) (lf 7084333437505344225310) (lf 4362477585) (lf 4362477585)) (node (lf 5033746447) (lf 891797947497889800) (lf 5033746447) (lf 5033746447)) (node (lf 2089211) (lf 8560036922513145774088) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 107215269298240) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505339063) (lf 864785692092792876) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321749) (lf 1130534357884059662) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 6789149499130388987926) (lf 3277079) (lf 3277079))) (node (node (lf 4362330129) (lf 711647910793822224) (lf 4362330129) (lf 4362330129)) (node (lf 12953559221) (lf 864790090944610356) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 1130511269750145062) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 9002839867066505691184) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 9371720694350722990108) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259987013) (lf 112155958083660) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007157) (lf 1098987168514752539) (lf 2007157) (lf 2007157))) (node (node (lf 96216999387271) (lf 783720897659125804) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148170899) (lf 9297978755151535980574) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395921) (lf 1153059502443986952) (lf 53331750395921) (lf 53331750395921)) (node (lf 9335178535360133824700) (lf 8707800026287440527368) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10671546515) (lf 112156629106755) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 11543412780) (lf 4362543157) (lf 4362543157)) (node (lf 794719) (lf 1130533258775068692) (lf 794719) (lf 794719)) (node (lf 3277089) (lf 9445525689442251440164) (lf 3277089) (lf 3277089))) (node (node (lf 1351717) (lf 6715398548333900709904) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 12080300084) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 1153059504457252902) (lf 6912794663) (lf 6912794663)) (node (lf 3244369) (lf 8707908139066776682552) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2885787659) (lf 89619861930000) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810471) (lf 9371756723147742019612) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388921869) (lf 138546787385428) (lf 44535388921869) (lf 44535388921869)) (node (lf 13798732086116386390070) (lf 1062977065811017832) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3288473615) (lf 864786796906020910) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337364) (lf 1134993975838146590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 1130517865075179532) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105473) (lf 6789194529629104635916) (lf 2105473) (lf 2105473))) (node (node (lf 1515657) (lf 139651063988310) (lf 1515657) (lf 1515657)) (node (lf 417835) (lf 9297978763947629002798) (lf 417835) (lf 417835)) (node (lf 942181) (lf 1062934734277804054) (lf 942181) (lf 942181)) (node (lf 3522863) (lf 8781541981979301953572) (lf 3522863) (lf 3522863))) (node (node (lf 819750800901554310) (lf 9371756716550672252944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1581121) (lf 918834385179476022) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 1130537658700693552) (lf 7449976939) (lf 7449976939)) (node (lf 3473755) (lf 8781713142954398154832) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 3288653861) (lf 819734303461523472) (lf 3288653861) (lf 3288653861)) (node (lf 8657575993) (lf 100061330178102) (lf 8657575993) (lf 8657575993)) (node (lf 16040943787) (lf 882806692436803640) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 89619862126608) (lf 13624270987) (lf 13624270987)) (node (lf 91277957880799342247591950) (lf 9297978754052024352796) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535388872717) (lf 16912449622) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783927) (lf 1130537662458789992) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 107214061338670) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1134993975838244894) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1071941932861472780) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067261) (lf 9445804899425009385484) (lf 17249067261) (lf 17249067261))) (node (node (lf 221195) (lf 138546787385411) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 864786792409727022) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 1130494776941264932) (lf 843811) (lf 843811)) (node (lf 3473717) (lf 9076734923155465437220) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 3825606665) (lf 9298077826646756917264) (lf 3825606665) (lf 3825606665)) (node (lf 614467) (lf 918839883542921280) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 1153059505665212472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 95118293049483) (lf 107212853395484) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 1134992876326535196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130485978969063432) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443580601) (lf 6051171642093026263048) (lf 16443580601) (lf 16443580601))) (node (node (lf 936845489248256140) (lf 864791188510081078) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424633258023) (lf 810742497369554988) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810587) (lf 882783600545136654) (lf 1810587) (lf 1810587)) (node (lf 3211529) (lf 8707800029585975410702) (lf 3211529) (lf 3211529))) (node (node (lf 2080563215) (lf 7084252365015470014480) (lf 2080563215) (lf 2080563215)) (node (lf 1548349) (lf 1144009971320225838) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1107975678689460260) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375425) (lf 8707800042780114944038) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 711654509474201628) (lf 59926672416781) (lf 59926672416781)) (node (lf 1026932878448541828) (lf 139650862661696) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139654017663150) (lf 1130538759554515012) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 7527046286980976582788) (lf 89620801650718) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106114751766673) (lf 9297942726354516951070) (lf 106114751766673) (lf 106114751766673)) (node (lf 12322920488879407054862) (lf 1130531058946473992) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329366109) (lf 7231952413996934955016) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147925139) (lf 107215269396544) (lf 12147925139) (lf 12147925139)) (node (lf 135801968320663) (lf 9371810775139363586092) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369941) (lf 1130494775867523092) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 7231871364596804927524) (lf 3473693) (lf 3473693))) (node (node (lf 6510092317) (lf 6420241635954756255760) (lf 6510092317) (lf 6510092317)) (node (lf 12685058205) (lf 98961818452020) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 1044926383417786406) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 8707908134668730171440) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 783712102841171996) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 13690912844) (lf 44535120437257) (lf 44535120437257)) (node (lf 13724904574675183108148) (lf 1044949473161969744) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 711647915559436422) (lf 918828887084204067) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339638579237) (lf 105563719991326) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027423888) (lf 738675560435449868) (lf 14027423888) (lf 14027423888)) (node (lf 115457138711704186634747998) (lf 9445804897225986129928) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 100615985488019) (lf 6443139139) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526455) (lf 1135001672419639340) (lf 12953526455) (lf 12953526455)) (node (lf 6376054815) (lf 1153059503249293332) (lf 6376054815) (lf 6376054815)) (node (lf 3375405) (lf 8707691955289546227748) (lf 3375405) (lf 3375405))) (node (node (lf 1026919682631049378) (lf 783705506442493968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8523341855) (lf 139650057355316) (lf 8523341855) (lf 8523341855)) (node (lf 16577847527) (lf 891809493645049904) (lf 16577847527) (lf 16577847527)) (node (lf 3490133) (lf 9445624786226239815748) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 1597573) (lf 1597573)) (node (lf 3825606695) (lf 7527136352371890192400) (lf 3825606695) (lf 3825606695)) (node (lf 106115557171377) (lf 12214517814) (lf 106115557171377) (lf 106115557171377)) (node (lf 68726792478765) (lf 936849887965347896) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 24740957921293) (lf 13087408144) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318524510375) (lf 105563585773596) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 17046683744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17249001717) (lf 1071986464089030764) (lf 17249001717) (lf 17249001717))) (node (node (lf 79724190736521) (lf 11677491246) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 9372080983420424912926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761883) (lf 1153059502712422412) (lf 761883) (lf 761883)) (node (lf 141304291885248) (lf 6493992582353198022670) (lf 141304291885248) (lf 141304291885248))) (node (node (lf 1269899) (lf 16912769148) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 11677532206) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 828752501791981604) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 8781713118765142343716) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1134986279256752144) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 105558888316992) (lf 1663171) (lf 1663171)) (node (lf 1135037413527748780) (lf 1130512371275055172) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112709673787525) (lf 10469531676) (lf 112709673787525) (lf 112709673787525)) (node (lf 26941189365777) (lf 139648446742556) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 1130494775062216712) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105529) (lf 7674584199774221926408) (lf 2105529) (lf 2105529))) (node (node (lf 10134659219) (lf 100062001127478) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 936833944174329870) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301))) (node (node (lf 999886538786652302) (lf 9297861653864642740240) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8389140541) (lf 7527091336166825705524) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 792724804284579878) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8781713119864653971494) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 6715389547731715719196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 688200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986913395) (lf 1130517868967493702) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154255887) (lf 10940039198) (lf 3154255887) (lf 3154255887)) (node (lf 105564995960976) (lf 810734800788160542) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436448841) (lf 1130534357481406472) (lf 5436448841) (lf 5436448841)) (node (lf 114852675792889672121417788) (lf 8707691939896383438856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516339626117) (lf 1135012667535679552) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 918828887755554860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369885) (lf 891797948303196180) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 8707610890496253411364) (lf 3408159) (lf 3408159))) (node (node (lf 319523) (lf 7527046280379342618640) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 918833285667848244) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 1071947981182058534) (lf 7047274567) (lf 7047274567)) (node (lf 3490125) (lf 7305793459875714990136) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7305658333200028598407) (lf 774698305241579536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709976289488486540) (lf 7084360458003596869660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 630859) (lf 1144026463994642508) (lf 630859) (lf 630859)) (node (lf 16980549813) (lf 1130534362313244752) (lf 16980549813) (lf 16980549813))) (node (node (lf 783713206178758790) (lf 94563637682220) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412501) (lf 918821191039942686) (lf 64324987412501) (lf 64324987412501)) (node (lf 133055068520594) (lf 828747552983023628) (lf 133055068520594) (lf 133055068520594)) (node (lf 115457101795695841518534718) (lf 6789068428839538032652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1237141) (lf 138546787287107) (lf 1237141) (lf 1237141)) (node (lf 1515701) (lf 9372080991117006307372) (lf 1515701) (lf 1515701)) (node (lf 17114587295) (lf 792718756635082774) (lf 17114587295) (lf 17114587295)) (node (lf 3506477) (lf 7674728330355460833316) (lf 3506477) (lf 3506477))) (node (node (lf 1368103) (lf 6715425569931664982032) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 864791189650931766) (lf 17114341567) (lf 17114341567)) (node (lf 16577781927) (lf 1044931880975925296) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 9445777908613570691140) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 7046897703) (lf 9298023783451228373008) (lf 7046897703) (lf 7046897703)) (node (lf 869299194305118384) (lf 1135007169977778230) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13429788191944845590572) (lf 1062950677531951160) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 42334217805837) (lf 734173611149213724) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 918820091528314908) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871749) (lf 138004279394331) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105591) (lf 1108015261108060268) (lf 2105591) (lf 2105591))) (node (node (lf 114908697059465) (lf 864790088998453300) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 783720898799976492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 738668412469018638) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 7674584203072756809742) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 17046683715) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056383) (lf 9298077843139431333934) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 891802896575283236) (lf 1990887) (lf 1990887)) (node (lf 3522871) (lf 6789194543922755797030) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 15772000427) (lf 1134986279256850448) (lf 15772000427) (lf 15772000427)) (node (lf 55531042086981) (lf 1144019866924777536) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735143) (lf 1044942876092203076) (lf 8523735143) (lf 8523735143))) (node (node (lf 95118293049477) (lf 810734798842003486) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477613) (lf 7527046288075924013086) (lf 4362477613) (lf 4362477613)) (node (lf 5436399631) (lf 1130504670667014152) (lf 5436399631) (lf 5436399631)) (node (lf 1024123) (lf 6494001586253917896712) (lf 1024123) (lf 1024123))) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9297978762848117375020) (lf 101717107957927) (lf 101717107957927)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 3277077) (lf 7305649325995941199894) (lf 3277077) (lf 3277077))) (node (node (lf 2080612369) (lf 6641539514444890226704) (lf 2080612369) (lf 2080612369)) (node (lf 4094009373) (lf 7527136372163099492404) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1130504672680280102) (lf 15906709733) (lf 15906709733)) (node (lf 3260741) (lf 8560118009296671146032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (node (lf 97318390292645) (lf 774704903586414620) (lf 97318390292645) (lf 97318390292645)) (node (lf 126457193447558) (lf 16912449608) (lf 126457193447558) (lf 126457193447558)) (node (lf 16577880275) (lf 1130533262130511942) (lf 16577880275) (lf 16577880275))) (node (node (lf 87420906365067) (lf 1144001175226966046) (lf 87420906365067) (lf 87420906365067)) (node (lf 3691405331) (lf 819741999371829278) (lf 3691405331) (lf 3691405331)) (node (lf 5436416017) (lf 1107970729612066824) (lf 5436416017) (lf 5436416017)) (node (lf 9445872513900345131196) (lf 7674737322161552801800) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10256632915856606773254) (lf 1597512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 9371864818334892130348) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297830044) (lf 1044920335634071572) (lf 138553297830044) (lf 138553297830044)) (node (lf 3522847) (lf 7674638258362913259556) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 9297933711458680799248) (lf 1368227) (lf 1368227)) (node (lf 4362592303) (lf 9371864822732938641460) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 1107976778201088038) (lf 7449927719) (lf 7449927719)) (node (lf 3457359) (lf 9445624779629170049080) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9731907717) (lf 819734301515366416) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060967) (lf 810733700605444124) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053954476615417994) (lf 704596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 69826975260759) (lf 1130538760359821392) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 26939175854093) (lf 13087637548) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544200348022960848916) (lf 891797947766325260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445881521099733975230) (lf 7305649320498383061004) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12416360585) (lf 704579) (lf 12416360585) (lf 12416360585)) (node (lf 516147) (lf 819750795464851502) (lf 516147) (lf 516147)) (node (lf 8657838161) (lf 1130517865746268182) (lf 8657838161) (lf 8657838161)) (node (lf 3440943) (lf 7674737337554715590692) (lf 3440943) (lf 3440943))) (node (node (lf 88859811120685952352403462) (lf 810727104206766096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 9371810780636921724982) (lf 12819226783) (lf 12819226783)) (node (lf 1621353597059760200) (lf 1071953478740197424) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3359067) (lf 9445777909713082318918) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 1143993478645612560) (lf 7046832165) (lf 7046832165)) (node (lf 1153027620231119024) (lf 12885491776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127590605) (lf 1130537659237564472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81000834017453136398098436) (lf 864780749122306076) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 9371864809538799108124) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 1130481580922486792) (lf 130306155323533) (lf 130306155323533)) (node (lf 17248985321) (lf 1153055655428358260) (lf 17248985321) (lf 17248985321))) (node (node (lf 114910844559501) (lf 98966986031156) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424767508531) (lf 9371729710346070769708) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827037) (lf 1130500273023090702) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9445471634152094990350) (lf 3482023) (lf 3482023))) (node (node (lf 990895282651873428) (lf 6346382602065745772560) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1400987) (lf 1135002771931168814) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1062939682415673380) (lf 1925315) (lf 1925315)) (node (lf 3473723) (lf 8560118003799113007142) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3277175) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 9372080975723843518480) (lf 1417261) (lf 1417261)) (node (lf 97926681115941660810297348) (lf 12885688384) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140203773452463) (lf 1071964473856475204) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7526974222789667537028) (lf 918821190502998046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 783713201413275678) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449698319) (lf 1130512367248523272) (lf 7449698319) (lf 7449698319)) (node (lf 2056435) (lf 8707610875103090622472) (lf 2056435) (lf 2056435))) (node (node (lf 10182836931262867980292) (lf 105558888177728) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101717107859607) (lf 864785692227010604) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 1130538755930636302) (lf 6510321741) (lf 6510321741)) (node (lf 3326231) (lf 6789194535126662774806) (lf 3326231) (lf 3326231))) (node (node (lf 6509813777) (lf 7526983229984559317008) (lf 6509813777) (lf 6509813777)) (node (lf 12953559213) (lf 105565196386356) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 891803996086911014) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 9445561724836340236336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511141) (lf 6715398554930970476572) (lf 103915728511141) (lf 103915728511141)) (node (lf 40136939708425) (lf 112156629172300) (lf 40136939708425) (lf 40136939708425)) (node (lf 64329148440629) (lf 1130537660177088582) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938927759) (lf 878297596391964716) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 864777994706092062) (lf 12282388627) (lf 12282388627)) (node (lf 53331750363153) (lf 698136016963354636) (lf 53331750363153) (lf 53331750363153)) (node (lf 2089087) (lf 8781587002582412951560) (lf 2089087) (lf 2089087))) (node (node (lf 12282159251) (lf 13691543628) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719541) (lf 1144008871808499756) (lf 106115288719541) (lf 106115288719541)) (node (lf 8523620447) (lf 1071941933398343700) (lf 8523620447) (lf 8523620447)) (node (lf 3162407) (lf 7231952429390097743908) (lf 3162407) (lf 3162407))) (node (node (lf 3557138469) (lf 7084333429808762830864) (lf 3557138469) (lf 3557138469)) (node (lf 4228309023) (lf 1135006070466068532) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 828759098861748272) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 9445777902016500924472) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9597722763) (lf 107212047974416) (lf 9597722763) (lf 9597722763)) (node (lf 61026049810447) (lf 7084369465202851627036) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928551710789) (lf 16912449620) (lf 59928551710789) (lf 59928551710789)) (node (lf 13798700558169410289718) (lf 1130533264412213352) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5435957263) (lf 864786790463569966) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 10603905054) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1044920335097200652) (lf 52232641372183) (lf 52232641372183)) (node (lf 70927023841377) (lf 9445561705045130936332) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 101165137297544) (lf 786467) (lf 101165137297544) (lf 101165137297544)) (node (lf 417819) (lf 9371765740242601426990) (lf 417819) (lf 417819)) (node (lf 827459) (lf 1130533258909286422) (lf 827459) (lf 827459)) (node (lf 3326257) (lf 9002902910864219226148) (lf 3326257) (lf 3326257))) (node (node (lf 1035927981531652258) (lf 7084369458605781860368) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4362592313) (lf 918834385984782390) (lf 4362592313) (lf 4362592313)) (node (lf 16040960235) (lf 1107982275759226928) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 9445795929609149972560) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p31123 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43867c086a51f0a161c34c8f870c9e176441988471076113433f4bc79ec6161c7c0845f1ede16e410a8f4b0bca17e47c04733908e1cca3e2c2470b62123488347998b72439239cc85b0f320e122c3cf8121c2161c358806d1e96018438aceaf042a3d8a2c3cf8121c21ac42c340d1804e04b406880728b0f3ddc2c3805d178e3ce22c3cf771d5e3d8c8868f63084a012c79c86990d4a3e1c7c285d90a020c94866864f0f8505662db90f481a31c9442387390e521e943e2872710921c54212844f02b2161c0688004a21b01a410a8f4aa217167432250cf8a020c9486750e19f0241ac870510983ae4162870d0e11d5e3e0435881731e723ddc5e3cf630d321a940bc8f871f0a0c54797850105ea2f1a420c42b089115fe2c686448afb0fa41a48389082d128e2158041094515ee2bf857d0af6140486683250f871f0c420867e9f131aac34c86a51f123e1c7c286e10c9e19f2883c5fd0c3144161499070a20716642cd80208947128c22351018bfe190487fc6810b4d43868708f80a1fb17942fc48438f4a210a409c84910261622420c803108143ee0eb82028e371c6c3dc50f9908e20ea870d06b21c118ee370863aa1c33ddc87085e51e96085487650e18d623d8c10a82271e963d5c0eb90e1040143de03f811101d143d62ff8628a1e70d0410150f1884600a421f50ef8bfe1912876c6b11ec543ae8709070a1cb10ac87250e984760e92870d0e10526439e7c184c11e2d43960228448a1c7179483a50e1852a41c207dc0fb1d5e017c7a5821702fa3d8a86fc3fb0c9315bc0d84265800e005c32440fb81f63c5c03282191e9509661328259074943763d987bea1b71f0c410c8210bed436629584a49043200c41050d789823e0a0cbc265032e0cf2849c42d212543560369060a19f4334867815aa1a7170c84a50d188561922867c3190f8143362ec8501089d115e2f6835180c2115a1a7c34f07220d42865c035021e42d2228c42d08a10c66417873c862b0c641c48314a0b301b482c50c98a4a147c1fa86f6a0e71a1c83950c78b9a16b432785f71036211c41d867c8c5f075401f81e48c5718bc2c6862aa18b1adc2a58093210e185412890c390a61db6418876c8ee31ebc3b850c184620a2285fc5c703d90cf603f80bc86730cf419c83a4840b0fcc1fb8204a17b0fc41a4501585121ae480a50bb8bfe1c3431350b989a631aa85bc07f01d142d603f80c08367062c28f81b2a16703a411a807f04e142c643287a3870a1ebc3d150af865e42b642f8791908a1e420d9c0e9036506860c481a0817f01fc05f50ab831e062405f4835909220d2854c07f01cd1bc63788640a14f076411a8020a14b0fac20b50a38bd61912850c42500b2113a84fc82f106d427616d83a4a137075c2f585a68f7b1ef44238724a13313d484bc8510fc721143f150958856424e01d84488caf169c35f86570a7106de5558a35036e2c12848c3d7081510f6211843ca11f211c3de46cb8d6e0ed436546538d7e194a846c4230b5e119421e46538ca614e2845c46f0a7e123a063c56f07f61be2061c0c30012031a3afc3f30ebd42261f786bd0d021c2c37b50878772185436741b1831606c2842c53d0af1420e1f786f8a10330fc647870119191b6e2a886da8ca31aec36c86db0ca216f42d3442183aa00e42e2830903d5107e2108387083d41fe022844488b301ac22c507d8d7a1a0437b85290cb541ee42c8804a0f30b0481c4459885a17b422c50778b7617e283ac1d7067e080a839c3f50de941c60eb85e504011bee35e86fa907310ac0ea804700411cd64248734905b211c416471b8e3620e269dcd3d1a7614e2837c5c7008e111a836c8030f7141ae2f190628113063c0444453885a114a834c5f1053d404e262871f0ea51f5e80987d6a0cf17fc32050658d7a08142f585ef0df5418e2168458a0c310b42f88458a09b0624826505f8782107282ec3bf0835412e3da872f907a1cba413c18920951f4e42d87d28e6f20bc39b478b907a209a391c7230f15416e35d86da8f6721243d950598be2080a82bc827107a1ed282ac8050fd7216c3f550538e86201a38fc71f0fad1da64278768a0a31fac42d884a8fe720343f9471d8e3a1fba827c7f3101a1e52823c189208d41362a9904b87820682803c553200d411e2aa90468deb1af437a50498316063c0735047879e0682822c5ff0c4d410e3c2884510a14106119829ea07f165c2ce8640a07b162c2c686408e431c8442a503b90b2212a81cc3bf082d40261b59008a06f0e64153503581720682819c1d903b60e92818c23304dd40be35d83cd0c461b7280bc6b7202d40661ea90188e87213c3a1502da042102a815c0e303651e0e4278782a05310bc218853890fb21fc43e8020a04f13b427c502589da141a811c233078a0e92810c84d0f51407e1e3901d8296067a80dc28906fa0cba80cc2d5065d405e2a786cc8ebf062c0b181b08c93170c2244647908e1d7a076c6470b2a1922075c0eb002203b2408c86508161eb639187ac8efb1c8c3be47138e2620442c45015a01e1bb2809c83110c14046144900f90c21de641887788ee7216c3b9412f825e0082806c18b03652136427884c8e9b216c3a6500b90c61d56406875490b3216c42c5009877a105a803c18901760f2c0d047218e421d220cfc189033d4016304839f0a71) (ReplayFast.packedGroup 6 0x3664230884e9b3312dc7bc431988ea022202acd971b3214e2015cf3b08c23cda002c17d206a05e483a842508c2015479d8ef91e9a3cc4190812d034e01ec01581cf02ae0c6400250759ef240d410b8f48a0df16dc2fc4f559e923d841078f54a0cb3c5422d8f12a0b308a47875017a02e3d827b8cf711ef211947b650359eca11847b0502f9e32118478a502b9e3211947895019890e42327b8c46108b63dc27bdc479090e12247b68f7b0b7e111a80bcf5504523de2421c355062a3cb477b88431efd4016050802090b73e1c42d4f8981fe04247744f87896e12d478d485b9e2a213e25c8f7c909321247ac820f1e99212610b82291e85211e14a88458bd60802421c19305ea29c209bd029026d20f602d9062840b062c102457b80ae15ea418c3b9218920be0eb906490331b0480248178856210a0cbc111032d203621290cc90171adc843480389a2422a400c55320691b4635b86d0832b06040ca443b884610ea3ffc357203106ae0c181aa83ef073c0fb444f884a113a3d7c3f720551ba635c86e88ddf1ae437746eb8d721baa373c6b90dcd1b3635b86cc8d9f1adc36746ed8d721bb23cbc7af0f2d1d5e3d787568e971ebc3a547a1901a1e823f3c80d10151f6640687e68f9f20343ec47a5901a1f3a3bfc7a50efd1ca63d287288e33200c38c47cd90621f323c2c8450f091e7e427879e8e2f213c38b47c9909e1f223fbc85b0fed1e3642d878c8ebb20bc3ae47dd907a1f723adc83d0eb51cb6424872c8e23211c3884589903216223fec8170b111476400851c8ff71fec28e47f98ffa14723fbc7f70a391e863ff851c8f3f1fe428e43858f420e123cec79d07091e6e3cf83848e2f1e6c1c240058e2e0012388c71100091c6638c80049f0b16743134f8383aa42fa36dc6bb0db53dde215907e9edf0fac83c4f638d7a420a7abc06b08a53d2e03490749e73179483b4139831a04e232dc6bf0cb508f60ec823c8de71af437946f78d7a1bda37cc6bd0df108060eb820083ff075c0ff4477885e11da0cdc189033506760c4819c834706240d141ed83aa07b20f5c1d503d5079e0ea81e683d307540f441fd83ae07f2222c42b0889182636086088db31aec36c46d78d761b5a36ac6bb0da90b8e0ed82e289df10c427741e583aa07920d7c18b035d06d60c581b4835b062c0d646dd8d761b72797c3bb202d111e2158446888710ac2214f1780d2438a757c0652209031e35e80c697f310ac8374bc78aa240ba421c49d088d1ee60108599040103463dc80d090770574010420380be075c149820081a3080c068883b00be3ce402b90611eed080e068883b00be4184101483b908620ea41bc51d070a20dc3ff484382fa034241dc83b1e9520fe2f4906288af10b422b44a38b7e128a41dc83b1ec51d263a48385106f20343d048338bd61902412c05f0de11d963d287648407080c0bc80d0866f0cdc1d248218326026a0adc64f0a020ca40ad4815822a039a3dcc17301a110fe212803109e610fc39fc8210f71080e068817d1ec63cbc1018f770b9e0344412845d1ede434c7c281731e7204b439f8f87106e034401d8f7703ae017c2f780790402205408a88328e7f193c192850102b7056c33f88430e7d20de10b8f4a904b034441281731e7120967b18f2f1eee034409688371f0e20ec7a5805f104a205241dc217040520967bb85ef104920de21290ce904b075c41d48159ec6080c1148f568f831a5c20f420583ae08140d6473d864a14045fc40d184063abc1168f6301a2014440a8f7681a3080c75782191e9643541018eaf1eee08647a581d7045a3d8c4128f57178e034207dc1d7068217bc0ff40d19e723abc101822d1ec603440bd8f2e81a33ddc39e80d10f823e1a068c2031d5e08647a580651e2e118c28080fb01a11f061018eaf04323d2c0eb822d1ec620947ab83410bde20dc0ff473d9d5e04b41018f7708c6109410c8f4b03ae08b47b188251eae1bc47c390cd0a021f04417873d02b60c6c41f46f183ae1bc23f0c8070ca7213c3f041378ca614e409b84ee9f03108c21f4bc7867e01a441fc83703f920ee1008837852620ce14a90e681f703ec101476383ae1d8a412ceaf0456080a40ac04f102a075c7a547ef8a3a1fbc42287fa902b013c0268f4b1e721d8e19f90588e2b019c83146f18bde43ca2fdc5ff0de1080e10186b11f010d463b285890f4a2062101c2031f02178c21683510bf61c547a545fb9f02080c2c3c5e308ab10b4036845484073e0410190ec8893177c2fc42039eee080c2248eaf00b63c5c7c085fb04061124757805f1e96017479c83211eee17740e7805b1e2e012c7c086990d4a3e1c7c285010c9e19fc41f882f0ec607dc26082731f0615fc2fc44498406001c00b8f770b0e3e0422f8f6f0b72112233ec8491049080e7c086b1040517ee2ef90d684073d8c7bb8f810d321a947c38f850bb2193c5e38eaf04063d5c0bc8f2f05ea43947b786671066211c41d85fb0bca177c7a58f8306463e222fdc6a51f0a0bd47bb86991f0e176421290e11e96016419181cf0d323e1c3528f850c9e16cc3338837106620bc42388150ec620ec2c481f71f1219f42fd82731f061b7c32150e1a1d63dda101cf81041e3d2c2f28f810d323e1c3528f850c9e075c101817906363cbc17a90e10cce3dbc872c5b92129199e2d984f30ccd)) (q (ReplayFast.packedGroup 6 0x4412894c5c103d5449e1f7870b224b0efc891c3710835447e823855504ce416a88bc14b062543161df82c121891b2e88c911722320efc37e912306e2287462b8c53058e06ec20b8a9507260fa4058826f04d62fec627819b0c16077409d814b17960b541da8661223e1b2a891ca1d18a606ec54a91218162411a88fc8510f0a0bfa88ec1f10659446e058819aa23306fc629511786e2107c1638a1ca22b11bc26351138656069c145511180ca0082887c371083d44363bc8792a21721543f38578a20b034c0d5460387d2180a87bd0c3049943ce16a81f10f361de414250b18d7219ec16a90b0a1db0f0c86647db8bda114227ec0d30ad61ae431c84c70faa1f6c38f879f0eae21840d584fd0ddd43962b4846f21c943ae31c86eca02715ac0aa844d202606aa873d04305f9439637687d7098d438e30a8aaca1c31e9443150dd8cde1b6286bc7a110c5433e3f184f4a16342c437750cd858a43161f5841ca17f0fac15150958cf61baa846c3b10a8a025c845c13d0329421e06f82a28efb1df43ed50838fe6218a83fc7a510a941e62e281e6a0eb214c3e68490a0cb02c40d0505980860792825c675069940d655d8097149140be2dd81e6a057079c0f2858b000e080280cc3e906ca106a80bc5bb1f1300e40f44f7f8b7217e20ccc03d02a206240cc8538825f018c097483789da20da7bec13105c53de614487790f353dd6033883e813713cc04d484580ca21127b9c7390ece09427b8c59722153db601f81e89e63171c7984f1380863c4a32ac65505c53d7e02185c5061a07aa7aac7ed0a053d2602084449e8f0fa48044f358c0e08f2099c13309dd3cc602388409e5b0a4c87b48178b72010440b4f2b89221f343fc4f138b763c3e18381ea8b6b16d421e46098bc61c52239c4730c113c2e16d834c9e13178c2fc4ef98bc641da774c5f104011ef612b83a48ebb1ef4039473389f21cc63f187fa81ab17140f540998b16418a029c5bb03d100b60d3807b048600b4029819301321cac39887330eba035415881ca9b33171c0f54d17877e105c1c9826e9a2742c43744bc98b8e07a25e2c05f20c12ed613081e8959f00e40f24acb807601e2538c14b078e154c0cf44af8f1e0cba254c4a90a4612ba422c29b1089210e33485a68c070d9420b425d84ba180c4214a0188f218924dec76d0f35216e16d830e909308ec2d34843810208f23adc47b0fed1cee1f6841c8e6f16c403d802f048e0274825843c8e6b154c0ad4711890a42322c0c03101fe01ec243882089ff0fd41d244fb882a0b42278c5ab21b5113e1c581a087ff16ac2fb4205903a17da0d4c3fb028715bc806412d805e406204dc5b31f0100ae1fb81ac800b05cc002802b02f205f40968f091e22026c03a811b1e1e100c0a1820503523c642f286a5040243ec18a8f1d07e20bd45658bb5082e2f241e081bb14e106a682c8f1082873c44787820f1e19026e0968f3b0056001401a81cd1e1a034478a81791e1205f478882171e323e1c22486a50b720c5478e809b1e2504b60be81791e7600ac002803502e603440a1812d023612dc79b8f2d1ec2069c7aa81a90d4a0c547bf82f5159504b60be80d1039a12dc79b8f611e9203fc0d38321137a04b4500414382fa034425b8142840b06b41f983f703f9056e1e0819e82873cdc7bc8f6101fe069c10b8f4900be050c08d901682af0fb40d64143937a08142f5885a825b0fcc0d6402b800a05cc068802b02f205f479d8f7120ca3cd402981a7089e056c02f85e521f61a9418d84b71eda3cb47bf812d00620bd4279815702861cd439d415b82fa05e479d8f7107fe046c3528f710d323cd4832805302b5113e7b0845b1ebd0ffe83280ff1ee205f40bc86a5062a12dc7b68f2d1ec23dfc17a84f313e9056e7aa845b1e563dd47a38f73025a17640ad402b800a00d4068802b07fe3be481743ff80c241ac8308f191e1a05f410b8f10839b017c03c402b82f200aa0d4c05f0bca0812015c005006a3be4869817301a23cec0be8315206a00ac0d381a9035e06b41fb856f212a162c2c6864b1ef906a66cc84611e5a3dfc17a84d5159d050626d8af4827f0b7c09c407d90923d947a282131ea500160b980d1000a05e40be8f89039a3cec2c08d171a263ba47898f0b1e123c4478a807d1e321a9478e831501370bd42798bc480fb015c0c9812d090e00bc227901909f613fc3da87b70e5e1d6c39b809b013e050409f84b100fa0ec427882e90a3a1e8c1ff81a9039516060688f3b0b0212dc77b458181a205cc0028179039a3e2479d8f310846210c029807b005e121c25b8f2d20ea04b404d872b0e5e1c443da858108793cc625b8f6c839b3e240e6902b1e6241920e6cf3b1e6a12dc7b68ef720ea00bc243807b034e026c398875d09aa073279acf3708b63cd2227c02f0b9e406486e844e9ef7017c4234843896e3cda002c03b000a210c774817902fa434c7848f111e3a0c540c982f514e206742a9844497870da41a74843800a00ec0688f3b02f205f486984b7062a3bdc7b08f2d1efe3dec42182f5033a154c5e150759dee064c7964f7d897212dc7be4f3b80c2114a798c06120d5001687280049df316e4420484f8ade06d2002c17301a2213c030805f000a40ba427c03b01a201e4093884f1e3240bc0be90611e22085c786484f82e603442298005108e) (ReplayFast.packedGroup 6 0x23b246fc8b5071a0e7c1378537031a0624293818f1072010c25688df1c7e341c6af848d048e473e0c98a5291db373c8388e8091bf149c29b818f031a20e425688b500720e341cf826f11be32641088ce9040217941158cfe91bf063c0c5824711be123458a88e901de479a474cb150a5e0e5410085ef0df618e45ab48df997208446dd82010bca08ac71b48b5871a0e7c13791dd239e0e341cf826f031a0e540c788e923be473445a829f03ae23b245ad1cd031a063c46f88b51d1e09dc6e587b983ae1ee245ac8df031e062c077818d031e479c0eb8021085622d28e6d1e9239a340a8efc8e9239e0e341cf826f0a6e06341ca8527031e12b4215802103ae0a7c8f291e711be47a48ef8d02a3d3090c1238d9ea3cf479c13c82751b9d479e29b852f0a4e14cc68c82771a7547960c7818b01dd23a68e7838d073e09bc29b818d072a149c0c7818b1be633b46fb8d8b11d20924256842b0042075c14f8daf11be0a048f0c0ef1a39473e1c6839f04de14dc0c68527031e473c6f98ced23c2362c47484ad085600840eb8daf0b36164c10685f91bdd23a66c58249031a063c474848d1bc610ac0108593088d478e1058cb0a3c30e341cf826f23b9477e6748cdf19ce09d412288dea3bb06340c791dea39f473c1c6839f04de06340c791dd048a091c67391df83d207542c88020a3bb0e341cf826f031a063c47988ed91ee0082474c18d031e23a44768020a3b7476c244848519e5476e67d848d1c6122d60c588ed116a034c692848d19bd47668ec8207043a32b28eccd85042232a28ebd1d7043e084c6c251d79b36081c6e351d5822e41228e7c18d031e340c8e7802103aa367c121838d073e09bc47951cf871a0e7c13791cf1b9647541038d9ea3ab16440f451d3822e03928e7c18d031e075c0108591239e474c0f48d9ea3a716442f5821f0bf239f28e7d1cf23a3091447b51cf8b22473c12388f6a39f07a467348df831a063c46f88db004147361228ce6a36f07248db51cb8612079a8e4c6c10c0a14e28e3d047007a40428e2c55f0d7206042a1879e861b0c3489551c38a7e456a8ddc231019e46ea61ec55b0abe30f28e0c3f302c606b28dfc4c5237b1c7c3f851bb855e0dce1f28639202909561f981690359093e12a8373049d46e64d381bb137546de0e281bf14893fa644f81c510f13b6e7f48edb08be3fc28dac3cf0db144e62a5907522c90bfe17f913915d9458e2aa9162a02315548085139a272307a8d9c14b062946ae1d582ad235546c67598f8b04323d3a8d7d043060144ae2e281ec854b155489542a1854a0e4c1505187878e461a405c53f2216202a8d6c2ab235708c412851a989da1fda37cc3f90df1469e42f86eaa257052c80851198166411a808c3cf033d313e0698bfb8c720a225e5c0b303392d2e3e687528d9745b48b2431f8c72404437742ff8d962bb48d383c106e2060c17f841f082e180c37e870b0e1a0f4c1f58bfb1696314c6278c5718b244ac5c781bf0ac214f41dc8231055628743c48c4d0c56202c30a884b1f72216439c831f0dd50bfe5a582a905fe022c823819b209a052c62981bf23522f2c11883b103be313c62b8c4d0c2a198412690c322c90bfe17f9119033e15540c191a907c646ac1dc8c56a35746a4118819f0aa615540cd82a906e246ac5e58a1d18ae313405586b70c2a3dcc1699117061e19c40f451aba35208c415481df04961db44298c4f18ae3134330916485ff04ec0a58c53037e2f2c8d483b104620bfa8d4ca1d058a2e3a17fc2a903be092c3b5876d0f0a214c627853d05fe0b545fd83e92032467437e914518ad0bfe17c82ff06b219845fd919918ad36466c8879aa34f314c0dd8a94a34b17bc0ff51a38116066a418c231055e20c28d0c66105f9467e1f582caa33b0dc48cdc70d083546663869018a32f0fac8b4c37122d146561e1905aa3270f0437e9122a2f715b41f3867b22f546461de9176a31f01940fe5155a2aa21428c6c78505f5462e1f78709083546261f582c5082d461e0a5819aa30b17040f4477d85121df4263516787d6459a8c1c3b7211a19843a5885722c9460686186cea2ff19647be517da15a1bba8bdc1550dde402c0d551798e721d9c126517786da106a8afc3b105aa0d640ef82f922be09528bac5c103cd45ce34386f6a2e307c43cd512b8d721adc62d479b87be060c3ce879b0f221de4895516f83e20a0a8b6d04305f545ae24885130af145a61e0841a8fb317142e086dc8f1302cc826451985fa1e043c487390fb2146427c5167858a40228b2c6150a961b428b1c3cf20b545862a5880aa2bf1e143b551598ed21e0c8ac515d8cc2439a8adc46f09214566128837d05f9455e2de90f4a2ab1f8c27c515383f242f28a8c7190ff9453e1ed86eaa29b0d74848514b90c645263f3914789a215e28a2c3b50cc21b32365c6cb15d9450e1df911f221d4506271812aa27f0f2c058819b028a0524832852300ea00848539129227b045404440ad88de1fda051c0ad0146008289dc52b095511ee3fb87e308f613d23d0c7a110a91b2e36591398382314a89bc72700e544d620590210d9d413e827832e8d971b2c60f5133a15a1baa873c3b521ce1b323a8c7910ea144c62f581fea25f082c7cc512d86e2105a894c0b1225144ae19581a7050544a60cd826f04d6052489451058ad6))) (q (q (ReplayFast.packedGroup 6 0xc1c6839f04d633142ef85c10bf137ee0c7818d107220fc6af84491989357e6af845f089239426afc4491c6d1386001839f031a0e340c78ce91bfe37ec6af883904d613826afc83f197211a42318d5e997332f422e8cb89bf733a4006818d031e11ac41c8dfb1a9911ae78b846908d638c278bccc108ca32e26ffc00d045637fc6a6800c9bff33a4006839f031a0e540c788391bf632e422e8cbd1bc60a8c1098ee9195937ee115800c9bc70e7c1ca818f031603bc83487149abf20fc71544e18b7e13826a6c21f1951138624d90f482eb17fc84d400d801a37bc67684e11a9a379c0ba8cb10072362c111817d1bbd05d6011822d08c608640288ddf1b5e1bc46ff81751ade04043aec75d101935360068def1a9a357c6584d4d89c200346f780391b1608346a64d5f843235368308dae92a7165431444e189c200346f780031a1a378c0c7818d12a600842168de708ba33a24a9c00d12a637ba686c5bf19c7126c22344e1801a37bc0c6818f09c200844a9c1d503ae1f766c5820d1b5d13866f5800d1bde33b429b81890a4e062c2158de3094e121c45188c1025a1ed43ee848708ca04240dd84e0916b121c22d8952907b41bc00147bb8d4a1eea415c4a70c51208646381b9128520660c6818f22050036001800d20dd1eee35586d8801b0e7c1ca818f0316177c2f285e31bee0a7c6f384c123c1000e45a800d0006378c023803b1b1632c411282211bde1ca63588dde800700346768df3116a0e341cf826f0a6e149c21985b1091a12b440c82491b16010c6a480391962008c0c48821105610f43da87bb0e5e1ca40f385c51bf613cc54b808f000520ae234845f107a37ba410c0391962010c1c6839b104211a46f786b10d4a0c4a410c0431a9200e46588023087a1ed43dd872f0e520404001c0730006208240cc5270a6e10cc256800d19da37cc24688b5071a0e7c137882b0072010c658881919c6377c11686a51bdd338e40c8b518b8a472a40ccd49103237ea415c5270a6e10cc256800d19da37cc24688b5071a0e7c137882b009205ec6588d8b0442377a41ed06b1bcd20ae0c48a53006e064c6a4400d916a0e341cf826f0a6e149c0068d03105612b471d8b51199200e48e6883d1caa338c69b91d51cd6121c22d8b4899c700dc6ad818901ee338a674c18b05fd20f641f800d116a2d4466480391b3e0e7c1ca8207043e372c73e85e5040220f41514b51801a0e341cf826f16a208ac73e4b51843a367c2dd8211044e079c6e58e170bca2ade1b190fa9057011c01d8d9f0eff0874664464d80f603dc04e400d8c9a0e341cf826f116a20ac12385370a4e0034219848d095a062c55b818914a606ec5a8400d871a0e7c13788b5001a19343bf882b048e06244748cb9008a32840838193133e077409191e5053647623bfc82b048e062401d80370efe35340838ce3832601dc4cf477f8a4e14dc01d84ad048e1dfa46fc189239d20ae64c803b007200dc8e68ce7043e33fc3528ce319ce33cc1c6839b1a1a0c5c8e9464d8c9a00341158cff0bbe33fc1c6839f04de084410e822719d2339c67790fb0b760d8c0f3464d801a22d4326882b11be08ac69991e5053635161088dc691bf08ac46f8e37008e239e10e8d9a91bf040c22f8736905720fc1158e5090531234234843c8eff12345a9464d843a193403891d9048e22d41c6839f04de14dc0c68527031e20e402185bb095a089c3bf91cb042236ec6a28dd3091a20662798b4c8eff08446d9464d844e3ce43264737891a1cda326c6b11b1d0afe1cd85330de247aa006c8b5001a003c1c6839f04de14dc29783950a4e0e6c299881911be0a7c6af821d0456089c3bf82bf1b463a043268e1a8eff0e6c2998ce719fe33bc326c5bb0bca1bc48f642bf8a4e14dc45a852f0a6620641cf839511be0a7c6af821d0456089c8ed84ad0546008c006800f071a09bc12381030c9a20a415f848d0c1238aa15fc247139e0afc3588e06857f091c0c58ab70312294c3e2882b0efe0afa414c1891b3638dc021848d239e355a326c64d1c6e16c43e2848d08be208e414906d087919362ea8425048e17f42f28f171b1e381c2dd85b10f8a12342d3882311ce19343894f178bca0e6c2998f170de2477c2dd91ed8b4e47ae8e5865aa3bf364c6b48da7091a14045a751db801a003c1cd8533008e366c8ef8d8e9abf0e7c1ca88df053e149c29785370a66206445a800d001e0e6c8ed8d5f086623a410f821b198a32d48efc5e50b721bc42d386a70cb5357e8ed8c99048e0e341cf826f116a0e5446f82a31abe14dc0c48527031e062c2568cb90f8a12344158a53156e1dfc07382bf84e603c40dc82bea3b70e341cf826f116a0e5446f82a30a6e149c01d8039095a47348ef811723b62d4a8efc18f03160e7c1ca88df01ce0a8a8e9c4f305ee2c8a6afc5370312149c6838ccd048e00ec01b84ad1c7e357c24691ce91d323a4023803b195123a665c80391b25237e46f88e923a6477a8f4cd9308be365a8efcca923b208ac10085e51b35474e47488df23b2087410f82010bca3312474c8df11d2339c10f820719fe41c467448ed831e062c8e948e98a4e14dc45a803b095a0e341cf826f11be23b48e6803b23be364c2468b1504ee23a46c251df8076087c10391df091a38dc8388dbaa3bf2c541598077139d23b66d1821f040e) (ReplayFast.packedGroup 6 0xb4085800d19d2475c8308580905700b4006818f031a00842c8842d0216084c114881903160bfc2c081eb105611746dd8ab71c0d20ae6df8ab71c15160610f8d2508ba365a016c0510b022404016458182160034121c1d503ae475a016c10b19fe040c028800d073e06341c68189031e16048ea8d33105620f41358d9b005a090c6ab889b006e008241ec18d0312063c01c88b1004100b607b91d71b3617ac10d802d1c263d2c6bc482b832605e46ab45818216014400680030b0220f41cf8395054620aa41ec10323aa0142415c10b1d02040c02888ed1dd234cc2608e508b033a0471b839f031a0e540c78dc7053e09dc8eb820f0b8200e40f58e13004210841838e851aae13cc483410b820601440068003073e0e341ca85b70bf216542ef85e510320a7c01c88ed04d6479c313839f072a0a7c58e838d072a0adc5c4870d0839040e02880030a6e149c08181d71202129c41585eb0216160473388a321f516060288103021620ac2f5800d000643ec2c085c1007207ac11483631c1d160608588c10019049e23084651c55042e2c08103105618c402881d7120207bc0858e2b096e38fa085c18f031a040c0eb88df004200344158845107a042c29b852700a224042538487024e220a46fc581001a237c08180511056211401c821f1a2a12dc6cb4581801a237c00181030a6e149c02881d71202129c41585eb21f6228c422883d031a063c2168021007200dc49c812d0f6a1cbc10f8d150b02350a49cc0391a49237e00181030a6e149c02881d71202129c41585eb21f6228c422800d107a0e7c0c6838d031e38dc2438939085a008401c803704d6366c6ab824311bd24e669984b71ca1228e2f585ff0a5e0e54451483d820620ac2f580030bfe14dc293805103ae2404253852f072a43ec41e8cff114716dc6ff8624907b0034081882b108a337c02881d7031a063c41e8039004210b425b8cf6907b087c673482b907a014408181d7001a06340c7882b1cce228c21680210072230610f80d0914720f44158e6700a2040c0eb89011c62062c726845d05fd20ae028810303ae2404001818d031e20ac2e0803903d6206401090fb085a3d1c45188c1090e440a460c42d19e5228e29b8527094e06240c588a3118206e449c482b801a0144081883d1056075c480839f071a09ac83085370a4e129c5a44d259c6e087c6c94b49a20633cc2438b4908b611947284cf39d1238aa415c23f19f620ac6794cfb80724772415ccfb20c220aa67dc44b2206090c25a8da299e733ec12180d0928f179483748b58376251a41ec1030bca20f2415c5370a5e149c2998cf704860152081c00d020622d48eb85370a5e149c299906b105524060c6818f085600ec010482b9b7e081c02a47bb8e0e1b62081cd530f7633cc1ca839f0f760a7429b882b071a22d41358d5300a200342938d4f1202129c692848702063e1a480c395073e0a746a7818d031e00ec40c80210b42240432291e69f0f12dc68a4d4f831a063c22d8d250076206401085a10c8a479c46d82431f0d1eee45a800d1a9e1eec8eb4e7388b638da3ddc003071a0e7c45a826b0f75353e1cf839523c920ae1c6839f116a09ac00185370a4e10ac2c8859f1055349625b8d2499e712dc66f48b59aa6063c0c688390a6e149c25381d500a200e40108d4f001a062c45a8cf308b60bfa45ac18f031a075401c8021107222d46dd8e7304261ac471b4e73841e381a6a7c42d00a20e340c48395031633dc7158487114623040c981b91a9e24e40bb84169b87075401c80209aa7370c67d8051001a06340c4818f0426081c1078e6701a2383c0ea883900723c4c21080211c62354c73984f303262292881d10319ed473e2db84488f7716dc2ff87bb0c4d440e25a8d069c7f38fc69288451b753a2625a8e3e9bc719a436c46a78cd2196a270c6b119690afe2db839b0a6617fc2d386a70d36196a081c2431691014600684e122063314028839f057e0e546f182a304223ba46e3405189c2440c662800d19fe0afc1cf818d072a063c72891d3053e014441c88e680a339446628103004a38dc22f8051031a062c11391cf1c263a240398725211e20346bc833f02d5474e2709103057e3a040c7818b098203bc6995103857e003400185b723a617e4666839f072a1794656829f04ee1ac43559102a3a70e341cf91d304d6000c2db82bf001a477c79c85f90bc608446e78dbf098234628f2c29f23c947862db838d0a4e17e42ca86a50d561b6431251df871a0e7c8e9826b057e063c1cf8395031603bc79c829ea3b708741138d8ea3a7000c2db87bb0c4e16542fc5103996a0e341ca8cdb083210145c45069871a0e6c81791dd00860c4a6fdc38d0736179481791dd21f619bc021875d86c60c4a15fc0030bfe1d746fd82be8f770e3429387ba9bff190438391729bf716dc31385df071a14bc1ca85270c821c1c36c86910ded0afe001875d09c2003415f8cc49a8b117c41f8e50861b010c18642bf8bfe084410e82271b8e366c70981d70bd617048ee82bf001e169a3aec00309c200341cf838d04d617046fd8dff20d233fc3ae85eb1a891d7641f8e5100a2040c01291031d1208441138dc71c263d2c3ae8d78a39f08441138dc70de2384a881c69d21eb089c70950698d32000c2ff852f072a3c5c35586f69e2f177c3204dff89c2)) (q (ReplayFast.packedGroup 6 0x9bc13a8bc9034e4734559410582a603146e5803b1c76013c7358189072a0e6c0c585871a06069c4ce81931ab605dc70b8349064226e2079c03b1c76013c73580f10b0e03d4681406f818a054c00180c900e201bc01d8e3b11da178c7bf40c599d200ec71d800300da017c72a8cc908c639f42dc90fc8077062c17f8003000e005c01d8cc908d2117c73e8e5508ce372c77c869a807710cc0018007009e39ac29b839f071a149c02f80611b96395422e8e7d0076014c06284ad04de048427240c599ae05f46f9820f1c2d00ee6e58d9f02fa082470b4003871a06241cd81051cfa03146818003007638ec07990491a6e33a42348cc9006e00e40be8d5b1b3e385c187819301ea0bc44d140f38006412401d8e3b0006031468181051cfa0e7c0c6838d031e33a422e84691caa3324216883f00422d241388d3703ae372c1cf8189072a3a3c153828110e2227404788da807703cc6648003007601e2079c00301e6412469b40f3831e0634215803b0042075c6e58003018a340c0828e7d073e0e5406480f310fa118c72a883f1d1e0a9c14088708077063c0c688391b3e041473e803b044a3322001c0c50006041473e804f1cd606340c7818b0242332417f84691c7620e41128d9e818b041473e804f1cd60e7c0c6838d0312063c0c58725023a047c66482ff08d238ec41c8041093a0312392c1051cfa013c735818b0b0e38ec3928035199211a417f4725820a39f43928e55085a06340c784670042241c6e54725820a39f40c5872505fd161e02085868e4b013c735846308ba332471d80350b0f12748554105809e39ac0828cc920d639540c7818b0e4a000c2c38e3b0b7217e42ef8e8f098234dc08c80e68b0f062c2c34725809e39ac0828cc920d6205c71d818b0b0e395234dc20b1b3d161e22f82fe820b14dc29380e50006048456584ad09c9039608e809f806a01e2027c09f1a6e3294082804f1a06010407280611271039666480e5013e1c92233c18d031e075c0368020820b027c69b8ca5020a13342938537094a013c68184670b0e03946644587873e0e340c4818f006a046c062c26d0189039608280e51b3d119e26685270a6e12940828d9f009e340c85580351992039610582251b96161c73e409f820a367c0278d03099a14dc293818f0316119c6f98111013e019c34d80e5094a0a4c8558dcb006a082c664409f88ce37cc0278d030222062c04f80eb852e03aa04fc09f1ca91a6e0278d030082119c6f98111020a367c0c7818b00ce039440c82931b963dfc1068e7c88cf04146cf804f1a0613341cf838d055209b4233810f0efd119e29b81890a4e063c06180bd00821292082c04f1a06133429b818d0312149c0c7803f020a372c2338839094a42ac06282611be61a6c087821119911a6e0278d03031e00fc0c6846703aa0084216872488cf1a6c72a8ab708cd335e01f8189031e098408d80bc956f013c681803f0312063c55b8df30222098405e4ab780b6332408282111b951a6e0308cc9020a372c0278d03099a1a6c13082111be520561c6839b0d620c4c0f54105820a01940368725994a34da34dc03f0a6e0624293818f018a2f242524105809e340c01f81d5031a063c010842d1caa0414233c4b71a6d04160278d03031e00fc0c681d5004210b472a8845013f12d4747404f81162adc69b809f009e338c6e5409f99ae205466484cd0a6e149c04584ab08ce2fe471d404f902a332402781ef004a041455b8d37042a23b470b809f00ce018c72a8d7d00e61c94847880d0d363a5a04fccd71e26356c2dd881519920094082818d031e20e471d8487032601cc39387b30e5a026c04f8e93047e472a66bc8151992367c66b82251cf9338e032800311bf0a4c46f4cd79b3e20546648ab71a6e08746f98eaf0416372a40acab71a6e022c0c7818b00b620540014b49831a063c6e14ab7956e332425c84b71d1e39542f4806120c5241e0ea8906956f022c5a48ab7001a01b46524ab79692335c55b433f80d20cfc0fe4cd7852a226c652c4b71ca92d266e5821511da1ac470b4ab789723a3a49cc81920c5241e1068d9e91db372c10c8e7c88d7062c662846b05fd237e0c7818b00ca03ba460c54f07761b3a451cdef08c6379a441cdc705023a02415c8831055226e0368ee8910712e425b8e58907b368c1128e80905714dc29785270a6634bc69d84b51a550afe15f8daf0456371a15fc211043237ba083c2271b65014600680071962014464e8065020e0e341cf82bf04de014c8ec42bf820e00340288c9d00ce01940318cad19620e7c1ca820f196a0afc666829f04ee1a6c41542bf802a005c2ef82be820f00340288c9d1962041c662482b994a32b465e83950736335c1a9850106522dda083c065042632b2028c00d00a232f40358ca5196201b46568275072a03241cf829d020d160636c862a80a300340288069194a032464c8cb1005a0e340c483950316048c0d3899d032632840bd8417196a100c4dd4107819200b40c58123034e26d2081c7391009014622580c9196200341cf8395195a0a740378275193200b40c481231342064c0b78ca0805b00340168ced020203d4658805b1a3900b6086810701fa326402d8cde801b000c0288103005a0032121c5910b260082085cda309823452016c5bf0076338a006c10b001a090c028882b0072) (ReplayFast.packedGroup 6 0x379c68e8d4919da01ec26080271bee01cc2ff85eb21361c9c32d85fb0e5a1b64500809c80df01bc6f782251b1501be11588e680a304140378051196233140858d4c820f041c116822b1bbd041e87a8dee820b41bc082810b00de01442f286b1024e041c6d74127842208546ef410b807e09a2082c06f020a32c4654806f04361382082c1051b161ac48ed41058442087439440ffa3b236bc8f18d8a8077010c01d40f3808e00ea02ac00300de0e341cd805501fe170401d82630086079c18986a5020a237c079410588ce33146568217196903ce29b82430a4e03fc01d8047007e129c003805500de211c08280f3024e042c707822d1ccd049e70d822d1d01042e25c8d33045a3482082c2631bf618aa07fc05500de031407f8cb5024e251c66240ff80de015406280ff128e1f7207fc06f00aa03144a380fe818b042c6548cad041232d202ac24300de015408286b10189041629b838d0a4e170401d8263007e472c02384a709f61602062c5b911be031442380f3107a1dfc25c839e818b16e403680c5198232f425b8c9c818b1dfc34d84b7073d015606280070076090c03786b10b7201b4032872500aa04121cfc0d1044a399a082c82b19810316121818d071a149c0c780c5073e00ec1318839239611ac082862a873f1ac4121806f0b72237c092806f09460e7a079ccc1193a12e466640c5848601bc2c5858d0b7e16dc2e080f308d603142dcc7990b723312235c5370a4e02bc253439f90e211aa062c20105860312121c819048613a408c811f102e170401d826300860e7c35886a520d1161e38d8666873f079c0c7818d1072062c17f839f043208b423484631b76381c715836122110e7e0c582ff031e063441c839f03120e5471b8cff1aae34cc6a2845f032639442c38e13239643547428883054e13cc53248179032090c2748119102e1e64423883d10e634cc86a84c10d3521ce0c582ff044a118c8308d9690e3062c17f8871044a11a46c9487183160bfc3cc8e3721aa117c34d4817902e090a40cc243000e00ec6868819102f1ac440b481983161e6403682ff0d36117c2318e368eff34cc1128d148e4b17ac14a90ee8d3739441128d96848701bc1218cc509d2047c64c838d03120e540c582ff0efe1a6c39281dd0076098c02188e91942064c40c85c103ce0c243508cb519b6106c2038a8e903332840c48cd309e62a82392cca9041a1c923bfccb90936099e2df8442848701bc1c68527031616dc35885f90d4a32d417f82430d56165436c826704c6189a233c4670efd205e4a3810b8216088410a8d84821736cc1058d8e80ab0154112810a8fbb384c1128d8e81ff08b407f47998f32371c1058d9a8f3308641128d848eff384c10c8db28e4b4184656469b80de001c036803b0b7332b41068ca88b0f08b410a90d51b8d119e11682151b8d099e037812701fe251c8f0849b04ce08241108cac84cf47a46544127844608b465440ff998a08846cd406f80de0994133805f03160bfc4a381d7120203fc5e28127024213a2093c4670446049c068446788ce399a133c0ff00de09940be852f072a1c943bf85b7089241bc2f086fb04ce373c6eb8d85071a0e541cd86ab0d4a106c6ed83111ba6101c37082f31781099e1ca852f00de099407f817d0e4a1dfc2db844920de178437d839b06960e341048da31b4e0c8c355841b1b52101c3708bf6821734cc72884c11d01015629b852f0a4e14cc085805481ff05f40c580ff128e0bfc02f81d7120241842c340ff82fa063c0c580ff1a42016c2dc80e681ff05f403782650e4a384c6d9839f031a06241ca818f019203fc02e869b0f32099c67780f5239e0a9c70d828110e626844388193004200dc6a547998b6e0e7c1c6839505960b4415390bb08351a6e0908e0f239e1a6a07fc17d00de09943928e130b6e03fc09084491c1e1a6e25c8e1a81ff05f46b881a707360e541a480c900de06240c780ff01ea33bc01a8267017903fe037817d04ca1c9470985b71b660e7c1ca818b137221a443681f1065226d471082a70bc24402037c17d073e0e540c5817300de016c02f829d00ea03fc6b88ddf1a4236cc07e81a704ea26d207fc06f00ea05f41cd839502e6017c1a4805b000e0e3420b87990fba062c0d38817005a03fc07e869b1bd5205e4dd835b13711f7668c820f1a39161e7098e0b08ba381a134c5c104d207a2037c00d006a03cc40c8587031a063c3ee802103ae17e403747dd872a05f41c68417031610b417f87dd089a062443e8816914322840dc81c11155228645a88a090fb229c0dc89408fbb05f43ee8e0a902f06240c58815917a22640e388ca8fbb14dc29785270a66379c006821b0b0e01523cccd6b041e08246b782651ad11dfe6cd82091b8d1c963928223042e3612392cd8f041a36ca34dc49f215516e608781150019161e1348cfa88cf39cc7284265807200ea062c6af0189090e2db8f08820b1abc36c40f3831a063c12140c5871a149c31586290b7a1b62037d1d70fba37ba027c5e70c8900ee13191848007000c003803b1c7633a40628dcb009e34dc033805b00dd013e0628dcb19d200ec71d8003000e013c6be805d00d601be6648e5508c639f4132869b0f3216e440a404f819203146e5803b1c76000c003804f1cd60e7c1c68395031601bc66480f3020a04740908df3053a)))) (q (q (q (ReplayFast.packedGroup 6 0x39ce1e4836d233539ae1d5824c910718f44414e678756094272cc3c91b661b7272ac31300860c42728c011000e0302726c01d001e02f20e6c035039938ee1e38e3a9c7f382c01c830e9c77052c6e991869c6f085c7604e3199aa1b146654e2b8c2a31aa710c23901520c62453c8a7187d386e840870f1f7d385e0ec81d7053d384e7dc8f5304923bf2707c7510655382e1878dcb03d1381e2e086269bff19ec37741fb85b619c433581fa82d31b04874416782d2059c0104dfb9bde01a414e4df7807a00fc18a4df385722d926f7c2a3053a17ac87d47bb879219bc3dd4deb87f62f126f3c00701d10c2e1858622810b021479a4ce38aaa06248b18ce30bfe031a6efc66f0e0e188a6edc5510db6186c6714dd783de0d226e9cdcb1eda0c3a6d7d161218636ba6e7c3f522e5372e18785c50625371e1f280cf0c7215a4269846f0ef9370e1dc825121861b426dfc66f0c4536ee09d9010870b1d541c241f583ea1d9a6d9c3110b82251a18fc569063d36be0498615049d36a639683912321369e1188d9297f707bc1a5432787ca1dcc19341f58ee62fea0f9c1f503e645426d1c2310495367e2b187d30fd6141e26385170a0d366e385919097f70f940678bfa9b2f0fb48064d9387721c6c86188389b1f0fb48044d8b84463e626c2c201069935f675c8ea904463af26bcc16b02fd0c2e18590109ae30af461f4d6b9ad63d648978ec49ad735ac10c82251e85207e3c5881e9adf05948a94ce38d76125c063856f0bce338a6b5ceab041a3ada6b4c5990b3e19026afc3ed0835356e2f586429aaf14ac05380889aa7089c11582111f3d353e22e8ed680c706c4031900c829f0f140a780b7033535364258d4b90b214ca6a4d0b7035935166a18cb70452331a6a1ccb31bc208b46f84cff9bc236c410a8cb284f70c7413d44e199fe3b02181c3c50606098418384e09a77389c746822d19b908062f780650401344e277853884f70f74191827b1a2534de87790b29a5f0f946974d339f4a3b041108f509a5f18e42b48cfb201e1bba695c2db0d0e0d2a692c4ef239134863c881069a3b0fbc20d4d1980d2211a68ad131234a1bd2686c687092d33ee31c8cfa9a07152c24486ce99ff3ad41068ee299f7033c1454cf785060df4195482f8ade0fec4174cd799ae305a679c56f018e125c0d8900d0c6219d40a980c9203533be1d786cc99db0f2437e90dc99d30e445e24399878a0e641874ce78c160942671d0290ca1336e2f786fa98ab113462a4cd783e22e92669c6310cea1bea666c56921d533261fd856f19390c161e283f7230e407405380b70a3e1494182818d004133160a9834c9983147c89d4cbd87220c3a65cc6c1046e0e920f1c3c503c619c41884327864e0a1241dc161107532d60ee865d062932c602d807882870fec0648142995b078c338831489af135c22684c485bb2134367418d831a0b748114a0181c62802654c1e1029a0c5243ed16120fe21f2652c6fd22c132860ee830e993b2f148c34c9983c202fa5e4c64f0b0d2f16806807f0f792ed60348200969315bc3af4acba0ae186243ec54b0c2a21f2561d0fb054d20be417806502852ade15a8ba28aff162c2bf4a6583e20d6c7cb4a0181c200824ddc147004126e62a386d08b0f161c04d494786220c4c02181e8928326144c085a692731a5c37d490785ba00823b7c2af04620ee42a58615012620e43b787a510e5240614f88e7054521268198849074923b601f805291d300fc19e48e780ca43ea46fc1a1033e00f485a48db80d220ba465c0cf019a2b0a3dec1b1201a018c0744303878a0c0c3de48b5893e139a455d007155502ee63580bb1555229e15d8b649147125c02780c68df715bc1fd86fa910718fc2d3487d812621ce269915a9073185441c48718eda46aa427c3f7054d20f601f8bb483f7169c34481fb06950e661cc82708d131a0c34485a69073024c128482b8f4a1dba40cc76d04a1205e1e3819e901b0f7c809480189f644fa24dc3ed09351f762ad90248f5f172c1ff4799878646723bfc4d123851cde2b491ba81ef03dc39b472d878e445a394c3cd223d14ce1f08532873f0f241cf45b580ca3cb2019c0330b691c9e2a391448e4b0f0c8c5409b8062026a38dc3b922c91ba61e59064832f00f40cb405780ae203234dc18910010c160c587ae80e70c14039406f8b8601ba333c0471791188e2aa91b48bf7011c7c145818342471c06045338aca425227dc0b1230d138629281a289431a1c1a6432790b21bb43748515064e1ce224dc2c70839125e2b783fb0ded11ae23785450a39119e0b183f306910e7e33786d686670f0c1f6919c8663403417f42bf853e0a8c03f911084d3154c0d042438c461b6a10ec68521fd04c61fd884e824f125c2508538820f0ccc1bb8330820b158c27691bf0a0901ce098865480df011422340558bd21902028c0b50c4900b6202894c804f16bc21e400d800601540828051057e01bc085800d00da0414028806f0b82042c006800703d208fc08381eb06120c1c15f80650096005c01680730456355c67f8d33004e01ec72885c1071a149c1cd8533098212dc7408e670bfe17ac84d865b0bf61b643128479093602746af872d226d01ce0828051057e01bc085800d00ca170400381e9047e041c0f58309060e012c00b802d071a149c1cd85331146) (ReplayFast.packedGroup 6 0xaa0fac5b70b7a1aca05dc0bb080100ae01581f510e70f0468e4401860a30fa1a1c135074902ee01586bd03ea15bc4c283fb036206a424b818901760f1c8c3836f206601fc41d86931bed02ee0158d0d03ea02ec39d8d71092e0d0c5d8869d1f7d0d0e0fa802b0d7a125c06383fb035215bc318834501761cec6b889850362057409a834307960e9c6868845080218f46d68811130221ca6d6c0f10c5631ac85c84e7191a2d9430a8fc2880330546b88c3f191a2f845b28ba308021adc11881f11b5a43ca1a1c18920660e943038343010934de1188f78868b0fec0c486bd079e40cc67140bb805603c405d8ee8868721cc181c0b70292066a09ac345026902ee0158497018e179c1fd856f03ea062407883c11abe06a40318f5904b202ec1818d3684b3125c1e08d5f07f615bc0d883430352031c0c486bd026a0e94042825902da066a0fac1f50cb1070e45481c3128507d60fa802b07de44927bfc1f1020f0a1c88681069bcf00246f34f7382e206c2774cf59059d386e17183a49bb7188433686d690e72804027477783161af48198dda826b04d428641f583ea19667b98c3e8a1b196417142f19eb2443a144c2d50766060411883dd05123de43ba87770a1a1d0c3b48791032a092c178832e83eb03c40db802b01e202ec8874197869a054c0d540bb9eb20b2a015cc8f032e3ba40e181bd1efe458c30581f50486411c053808b202205148e38981130a2c1405d8c7b1076151443987c70fa6229c5d190b30055229e2b480cf202507d60cb8f7f22c6182c3118ee9037a386c4539047011640440a291c7079e062435d8981130a2c145b281f517463a4c1fb90b300e606b41d28239107507d611881f523553dfe7748f7383862aaa6ffc3e10cf637fc856911c9d1f0ecc7474ee99c3630fa749d011028a42cc8e04e8f8a92422a523c1810306291a70dc19707861ae40789019182a0f841b883c32032305420f841b05520fb41f581b7160a2e8c8b18729208e0a940c1860b16ca022c5f0823107620b547b94197832e3232182c1bd1609065e18281972102386a73cc0c92381386e1aa8c3f07b60ebc70d88650f5a35c42054e1b9efe0da460a4ab78b7a19ca465c19b0cc204ec87348118aa6052485d469b902214ca182c197210203c461f8981130a070c0de83db15562c1434d8c151196401c55b83052172139c7748fda956f31ec1e58c8d187e42040788ab7174637cc5f0814b230e407c053851f1cf20c3c130835b1c3539e61c887bc9be70ebc1ab8727197b408484848cb982a323461f83af2102229c5b28f7f10fa219463587ad14e23ba4205469b832e30fc0de8b0503862aac64690810d7203c43af8c850a3e156480f8be10d36401c63590b909ce31ec2a5846f1cf21c9c27687a08d371d7c28f901f17c247046468985130230fc84088a716ca1cdc43e8ba318d61a6c86e835d1c351a6e1c482df0d3628023a8d00f050d1d1e861824e85f7055476b419781e2065c1df90c52032447c0db88cb05f62f841b5814b230e464420f826119790bee5828ba3182a321416a83590ada0f9433d8155223a1d440d54197991a2d940cb83c1203230543a38b0505f62f841b5814b230e46441c88dd285f7060c1f08c7b07721ae40ef866106b20b5417d87810e7208c48cb8ba28e8f0fb48b4419796ca37cc64680f1036e2aac1f6808f232232145f081df22460e241c5910f0596103c86e8c1507c20d6416a867b1d1e3a4c42e878f1bfe0cb4197863103de054c15381971dea079482c803902fd065e0cb833d006b00d40bf42e983021d1c174819497a7401c5e9511f87da448a88bc7290e7544461f08dfea2071e0c17c5101a33e106a87fc1df16c943d683c91750dad43ae04590469d270ec43b487831d26093a874c4e701a14376233829323810bf61d482fca17702e40ce50b3a38e2802774cee917c142be1d786ce8caf17b432b50ab8fd614126e3c231055e371a84dc23107621c5a39dc3c10e75404e31c9012a12b0ed43684bfb8ae214e2176c7690e2e0bb412647538e9e1d4c38b877905a62fec141506f991a38ae7158b6484870f341214de3879a378a835c3cd074941a613585ff20cb17043124dd786fa0b4c6eb82828027006400980e88a2b0a243be87750a2a1c5a830c2e10695417616a82faa0af0f848be8334a0930fdc2cd85a10c82385a812c6a1178d408e2cd85a10c8121ce4398c6a9bff15946ff47218e421c9a80ec3ed20b9406e1f6912ca02711bc26984c69f0f323c31c8ba2863b0c741424f8385be0d327bfcc8f0a6632127b6d18d0f39187e2a8861e9eb3031c14b81a89e87182c8ca461f8c3e19b436a48438aa21b6c36c861b0c3e210a2f1c5e30b4d3cd61c4834c9e5b1c1c68642e985e20ba44de824a8e8f0ec43a34f0987ea1a1c77fc70b0ded3bf60f780c905393be614b82cc9dd30d5c60a4299874a021614c80848e8f1d043a387390eda0df4173824a8afb058c2be4ed787c219ec85785329d830b5460a4d85a382058c6c284669d5700fc754c5bb03d50a2e3189072850f0a2c1bc82869d2f04f48d04e938d8a0bea747ceff0c5e3daa6ccc2251fbd011e0238d988e8b1d143c282f89d13022c2544e8580b603a25d8ce8517620d745f84e8586b20d6c5de40d5807e0352740c3c921b939f601f803d061d0c2e1e4830b0835)) (q (ReplayFast.packedGroup 6 0x162601c8535074201e4035858902fa05e4360838f0a4a1aec1ce8089094e04541a88e3f1b961894137458981ca045c044406b80720e7429881d500d600821a8c3a1071e07940f585c104dd01ae0b9817902710136026835100d61624319817d21aa382410b8dbc8c670d44035838f073a011e02390d30e2916262ed8e390b8e424a1a8c04d0bb60d447988e38874747946e440f38a6a1494079918b09550d4602682191e6243546de43299c7a473c6f2406b809a3cc465d404d885a1b041d085350d7e0e8c29683970a4a1af41ce81d5084601342d784690b1244fc32b85a70b9217a4229804b00d6019c0308ca706a60a9c64f8caf19b2333c1948281039e2ddc5bf81f70c6619dc1a8471582f205f41894589809a11a41a4c5c50b82162c2d78423072e0e7438a8099009601ac0368061194e32bc6658cd5193e174402a8ccf0bfa0a042c48cd90d3a0d248e64589839e193c19485890eca07da2f1ce3119b901362ed804d198e018404c85db009a331c03080391d8a10b436083a10a6a1afc1d1852d072e14941ce853103aa44fc32b85a703d23a2c2f4817302f205f46bd834d027238541928021014644f48df4037874214d41ce8531022e04740448021006e05cc09c45db83aa16ec2f1404d88464784354869d1d0e3a2c2d9864f1eae35ec02691e32212372419485db00aa1d840338452a3cb08446f847619a6a37240e783a1072e1af474182a7050207dc5bf87610c66204a8f1c69d072e0e7486a8352a3c3385486a91df842a37228e6c6bf0d7a47328eece871c723a2c6ac864f05e91c460148710a27f1b0435f842d227d20ce35e86408c1b183400088128bdf1b0435e8832868f1afc35e85ef068e1a326ecc69d1bb1476e22e809aa1e316bc23490f08c971b0435e864aa3b31a7474551d78d3233622f1c6c10d7e10b42f151d5807e098408890b4905309dc5c74025804a16ac41451d3891a10f28e7c6c10d76473a02ac6c10d7a01528e7c2631c0d47362f6868ca397118c2348e2ea393392c22f8cdca3873364730845f1c8d11966578dc108be36f2230d1c308c2119471751c39c9e117471951bf9be237241d08397053e3a0c13b8df11c2a0e3c1cb841708062dca8ddcc5309a23132325c5e90c9546e62e785d11b8146de7298e3908be331a2d6c5af0b5a3912758c05f1d6146d6381914ea34b28ec30a8a24a33b0f040cd42f585ea161a8cdc3070c5d465e0d882fe9b370fec6cd4eff87de3bfa8cac03f04c207a42c58bb481ab0c2406a4d339a6608541048eb4a31b08247cd518b84c2199a850c26111d91fbe3f7850890470f7469b45dd8bba42823e2c48d005e208c3e24c5b9fb2101c7ff4bcd98b60e7c5e651858e062f9a87fd0ff17c13aee1048ebaa2fb2d7430a8c609e9f3d3c7598ecf04123afa7a7d17d044208547a7517d9ece082c7d0463b87861b5a2e9c5d30c7545ce1fb856f035206c40ae8a00a2cb1c348ca51398cde44e28adc357081545661fc86f488e7186c23951558e4e19848aa43e787ce06aa8abc1e503ce001c2c590fa8afb0d942be4ce3879e338a695c3631a5536a61b58da89bb70f346ed50ad87be42b20e6c11b039943ce1e08d5e999b0f94666449b877e126a70bc3dd21e50afe70b82bea2a70ec48ac50b187c242c227ec3e709f944a61e59128a2a30f845b9514587b60f5c1ea8b7e95d70ee4366489f95a614cc5754897912e227a16ec3af05b92c0e2af85610ab62c0a008c011000e02f289fc5f10b4d3b1e763845d1d913f467e8845f1fa944ee3d4840aa2730f2436e513787220e1c18851338032002c0604c9983aa44ca136c3c504da326413750a58aaa1b726a2c2191b61350e6a28d429d6f0ef48524d459a8a089c1158e149aa7354c75b513383b209b2897c53f0a7a308a892c5c10c5937de6fb90b49eef182c00649c58a7e14f451049b3938a26ca221cbf908863ddc2e183148b031554823807f0b01448e2a0853d186944768998334a0c314cc5f74ebd93b227b41568a189d73150c29f853d152d256e29f853d12b5354e6a98ebd042608a475c4ebd9aa63af41078ecc9b8718541188dc2815f02bc0104f998a82150c29f8a9c9ecb150429f8a26913f22e40dd889e912f07040e388969e9b15042a1853d154526ee01e89ba806f00dc4dd468b87ea1a2c8304049829a01227a2c3ad07560ebc52d4ec580c23ac601c807889ff1af416d84fe9d5b27fc0e28a7e9afb3ac47628ead041a08946be4ec59d6208b410b8d7c9d5b3ab410c8f449d633ac47628209044235f2762cf9f04163b32758cf651e9a08547584eb79d863e5c7cc822d1d6d3b0e88e8ec5042e3b0a88ec219042a3eda4ced1b72372071c0e0899ca18b278c15689cea167136c40542bd857a42ca483d033120e0e92859d0b316260ae44ef42bd857a4312134c0b304d10cb61ea832c938b45844e2511387ba4472873c5410a7e14f463150c585620adc4e350c387560ebc4eb50bb8ab6140a85cc615077244e2859c2b305562732856c56702aa06aa3bbc3fb0eed3f6e1558fdaa117062c1a181b4a027188c8ab9162a01f16f43144fdb84620a127a1c7730f1a444a774c66722ea36b631784a89ae3149c7a1800c84b3096439d4d1d8f220cb22dbc2d5213502ee31886f2805700ac05d41f982ca07e41a744018c5e41640cd402b86e2) (ReplayFast.packedGroup 6 0x8b470e405980b232bc1168db680b3085c012c219196d008e018804d0046009471c8e8300b239fc00c838f072e1aec35e8c5918ae1c043628c1f1d0e1aa420d405980321b0435d810b0b82473c3128e071a0237c423c823f005e03e421e87b500b21cbc6e4864d108a34d207cc0190b663a1c3548e150af635ec0b98d4280b3473c6f880190f62423c02b82111af605cc6634025804600c42ec80190d821aec02c8e410b5e0094748810b0b82189407c8d08804b16bc2ec80190bee207440d87b3211e015c6c08173199e00a4012822b087a34246fc8479023e139a08ec6c10d7a016e14a8d5a80b3176400c86c10d7a03b481e864104e617ac02c881b00b636f42d785f680b7176400c821300b617da081cccb239e32ca02dc5af0b560ca202cc04d0032423c02b80590b5e16ac2d68dbd1aea38f4354821302e6473c76140598032423c02b86470bb2016c02c8213042e08640fb85dd0cf6040c0b9817d1ae5040e29a85250d761af465d8cb3196e473c41e86a9199612b464d8e31091a31d202dc0191b7a35b40b98caf045636c48e7883d1b9a33ac39f8024804700c402686c10d7a3a3474d8e4b0046380c32085eb00b5008e0818e990d7a40f400c8023107a343c24680270f62423c02b8d83023a34646ee411d842e0864713817119b9008e011802f03d2098468741038b5e006436086bb021617048e786251c0e343c7018479047e00bc21e87b50e5e19346a0884500b7084c6ee4031809a040c2c5811d00b6176433a80190d7a00c42d686b30bee20743d9810d04ca3a8472591db1acd04360218f0e8063112c02681030b16047402d86750c6217cc2ec80190d821aec7af86a9021a392c6b385af006217dc40e881b0f66423c21e805708f2360c31280691d32123468780e51a75016e37e811d0cea18c4026844b020617cc2ec84cd003214d429683970a4a1aec35e86a10e1e1abc2d6805b080a17dc40d908f00ae13046298c5918ae15043718579100a1d341f38aed1b2e06c408c829309d6465425644619c3208b46654405871e0e5c20b411d8cea0134081858b0032047435086af1c2a477402181e90d5e1af435d870f071e0e5c20b86bd0d761c3c16384e880b70e3c1cb805a84cb1b8462c411d9d1a043637080190239040e08181d50d7e1b042d3801912ad040e02685c50b8216a42ec8019020639fc71e8e950bee207440d87b3211e476c02b8d5d02de35fa081c5fd0b8a16a42ec8675009a133421280190d6a1aec0868c971d0e193c08e86e30dca1b8474686af1c2a477413287bf102607440e9898d12fe1b1c36481030af1099602b816f1af5047635e8c58821b17f42ec84250d7a17dc40d89550e26314433b8c5881f311e4017873f087901c64c989990dfe2502026c04d023a043407c85bb089200641d083970d323ce414f8b8f0d7a31640388a1d056633fc70086ad0dc237741088e02821b01342dd8449023a00640ea810d1bf203e607c84e4821b1b0435f810d10fe08442d385e51ba104762dd8449009a047408c90770bca09946fc82111ba1099608e80190d7a099417ac63918b1099617f80df171d0476296839700320cc2026c0190a5a0e5c02684e901e7045c198404d809a473c65985bb00320e841cb84491e72333c657807b853e20a2026c07b009a332a03dd01709d2011e1d0838f008d013665d85b10d4a475c66a8cbb0b760064327804d1946010c75482e50d561af466e8e31179a11243708cce809b335404d84f305ea1edc65b909f0d5a178c3324019809a006403d85bb01e62fe434c91c3023a112435591c9080a333c22d8ccb04ca1a9466a445b8d821aec31242658dc20992202c01901e62fe408e807b009a1aac8e485bb08921a648e186c10d76117c72086e1080a391431282651c791016352807a84cb1aec35e86c51925047603d85bb21fa00640798bf9009a01ec65f84650d62085470640f39e6201ec2dd8019009a0e3c1cb8699238603e422480f31cb637a408e86ab0839047635e811d0d56399208ec6e10812311a079c07b01f200640268f390d621194079845f1bca089c70440f98a6a14948e790a1095903ce659820f196d027629a8525094e042c252407b80f600640268f31236d01ee00c804d1e6201ae8e58cbf08ba32ea02dd1cf082d011e08e812104dd006600c805b009a01ac202807b013a011c2dd844901e6116c69884c11cdd03ce69484c11c8102760798bf8808f1184023407b80d6013403d85bb0b8e1184729407b809a10141328e570032017c6e0805b1a5a01ac72780390a6a14940f4823f04c212ac67c8bf9091203e403d84611c5e394c017869908921aac04e8e611cb6399439582810bfa20b42e94405809a006403583970742016c02f829d0d7a03b42028e4f1a5a12e472d4405872e0e8414e86bd01da101469884b51a79101635e80ed098212dc737406b803201d427440198072013403c80190b2207a40f584fb072e01e4215806b0242402408b80e5071e0e740b9817902fa1c5435086a5080a162422e8e0d045237a22c4c52d072e40342158d291bca38246ba81a7080622f2202c52d072e40347468d591c2a35ec6808d351be210140d38193148901ae1c7839d08c21c543528e53008f38e422d8e6880330e3c1ce8047007201e40358019071e0e740ea817902fa16240518dd303c9))) (q (q (ReplayFast.packedGroup 6 0x38bc3e28cf9042608ac6e08cbf00be0392012c023003200c47178e570b82473c6f480371ca603ac65f803903d60b941148e0d08420c1c72f80251aa103ae01b8e53239e01ee1158de8806f473c2e08de900320e841cb90fd0892370403d8e5a8063075421685db006239fc2e091cf227e37c46e48211198e00e40308ec5006e07aa018c031239e03ac665801908c208646e685f11e961012075c1211d8900c686a80190a5a0e5c0188db1043200b40814031803214b41cb8213045632bc016c0f31d89000636086bb013a10ec0168e330046393c2ed8e690b5e00640008e11006239bc3d7881d0f660ca467e8261045237b2018c0231c9e176c734800101f23842000c0231c9e176c73480311cea00b411f8e33192a006435a80eb1b8a4424036831b068239dc000883f1cdd00062e6864f0b5e108c2fe87af218e207440d86e50dc619f43d9881321f2441c30b81d10002074c33f847f09161b2441b8f8081d7008c727802d1c66176c73485af003203ac40e87b3065233f413082131bd903ae2e885f68063008c72785db1cd207542e2913f0d52371410b8e10805b008c72785db1cd2027400c802d19fa03ac7368e330b5e0ca43d9881d006238443d78e6f01f308a411682171bda330c7bd8dc481d71b0435d9124806338cc2d783290f66207434e8e770b9a17da016c0231c9e176c7348e33003200fc31781e905ca171473a802d060e00946aa402d8046393c2ed8e69013a089a012c5af0136161c3d985850409008e00c8023013a03ac012802d1cd2173c2d780311cea05dc07c820f19fa18bc1138307087e3552113c03f03d218bc1c7839d1c22372c1168229198637b408d8346841f008c04e80eb004a00b473480311cea05dc73685cf003216bc39f832882ef006408585c109ca37b411582290426330c7088dc50072209408683511cee09b46aa40f9847e03ac0118025005a39a42d780191cda03e473785fd041e00940118e6d005a39a407c8e6f013a03ac0188e75003209846f6822b0452330c70887af103a1ecc04d81771aa903e6012802301d600b473485af0b9e00641138cfd04c237b411582290426330c7088dc5104a17ac73b8f4b01f235da113c025004600b473486c107420e3c35e808b04de016c6e28219042e330c0be8e10806316bc00c86c10d7a17141138ded09ca20f47368cfd091a0ca43da878b083208fc8838e6f00b6371410c8217006110662e281e916a200e4708822d1985089e11582290063330c2108e10805b008c04e85bb08b616ec01280eb0046027400c86c10d7e075473680311cde17542fe802d0b4e17842f28e771b8a089c67e88ed1d5609846f68211198615ec2608d30844f073c2d8842506521ec4389864f0d4a39d2016c025004639b40188e6f0bfa03ac2d885bb0032003c029823f005a20f4107ccfd091a2b2c194402d801e014c0128023006202741d0838f04de00b473d820f0d5a3842107cded0b76003c0f5801707420e5c113820f198637142bd82a320e100b601280231cda37b4007805307420e3c13783970dfa12ec7088419005912ee01280eb00461aec78980d51aaa39d427986c512e100c636085df1065009636086bd09763c5c07585b3090a121c0128e7f02163402012c031097603ac2d984870b5213c4085802489e312ec278803181d616cc2428487004602742728d0523aa00c22d9c02308cb027423245ad8d820e841cb86bd0c8203b42f5829c89e316a425b85cf003234e42c48d1f0bd608ac1148c9f1a4620947a58d3f1a2213c402b45a9908a16a46d8822b045232bc0be8db68b5308641098217196605f46f045899a6a347c1098d1a8af700e4292810f203e02fa29ac485189912ee07584b5004602740268e91090a119600c8c4c8897098408d81e5203e030a136c2e5179103ae011809d0d821aec0758e390b7612ec0118e330896119430580eb1c7216ec0118e33013a1b0435f81d50bbe169c1368cf509122582136c0eb1c7216ec0ea86bf0d82177c2d3800f03d607a44228dbd004602741d08525107a37941088cbb021e407c13644658046119471944e58d821aec2e082630c5903ae0118e330a5a0e5c25a84b71c8234a44228dbd042e08641098e091976379408a8f7301d512ee3128e3c88cb12dc694444b896a390221dd0651cd90d1e0a580c2865300bc8e9404d8d821aec8324031896e34e2012c4b719c1008e21d83290046009434b8e23045a07dc66c4025806210ec32e83290046013401286b3003214b41cb822d042e465c1a38173195d00961cb80190a5a388c8cb834702e6009221dc3290046013470a8e8b03ee331c21d834723bd10ee00c84058a5a0e5c8cb4031804601340188e870d263a2a018c329080a00c470f44058652008c20286931c45101611681f70d263362018c22d042e08a466a8dd5006237f2194c0230d520ca434e8e9c86531aa4011804d00321a747458e470b9e16b42fb881d0f66476c0bd8d6084cb00642fb41718b5e193c2fb881d0f6620d48788f81087619943068cca81f3436c02b405989761fda018c1211d61008e01186af02e2008c018838f072e1aec35e81f701f21c3c20b811d00b100960128db683ef0064296839702e6465a0b8c023006219d40268019072e0e7474186af1c2a05c40b98d7b069a1cf20b8ccc71c2a17bc8ef40f9999e) (ReplayFast.packedGroup 6 0x14e216842b073a0e5c1c780011cca03dc029817902de47248cb4053800236ac2158e4b00a6359a07bc31702f60c42079c42f08623a7c750853881d7226443988d881d30fd469540d5894a00a205fc675013b157c8da409b81be191203dd07b0af101c623784d309f901b64b0861511ed017e1b58eb680bb147c0cf405b929a1c0c4cc40558b3e16642c885a300e1014e27982f7123901361fb900c808f17f4565403788d2353a018c1d103a61c5a016c2c51e8d00a62688960804f1d2c235402586760cda011c58b12a50066450881480033cc401190d5004a008c2ed8001074608641158db08003009c01185db004a000400c81d5005a38e46e480290b6212140e7843d0f62085470a86a91d0e011c74180370bae00c2023c42d0d821afc35e85e9207a169a01bcd3509723a0a018ce390b62108c0188e830bfa1c4c32791d880630a5c325402d804a00b410c8dbc805b0004013802500321c443d9881d043208b46db83ff0b9a3762013c027004600b486a8dcc805b009c01185db1cfe08640124023804a0004266809d004600b472980311cae139403d4031804638bc0168e530002009400c86c10d7a1c443d9822b043220746f48dc100b61ebc72d402d804a008c71780290002133404e801903aa16ec0138e570b62121421e87b50f1600b411f8030805b008c7178001004e395c2428025005200642d8843d0f6216ec21186c10d7e07548178053001e169c2f280d51b82397c10a83091c19009600084cd013a008c1d0838f03aa00942dd85db1c5e32fc01c90171d5200dc0138e5704de12140168e5b0af60152016c6c10d7e00b201bc0250046176c65f9017047e38bc2dd8001099a027400c81d509ca20f472b8cf90b62121419487b50f1600c636086bf220e396c016c5df12c2169a012c0230032009465f8e53007200c401b8cf9008e008c0138e5700be46e401640478a5a0e5c03c8115066100de01880390002133404e8525089500b600080231c5e006401640318046394c6f48037004600640008e2f1ca6009c72b8de9008e33e4266809d00be013472d803100ab12e4696404d908a16b2023c5af0f8a03dc01b8e5b108a34b201bc2131b81009600084cd013a00940fb804d1995009e00084cd013a0132012c019004a009c02380371d05011e1cb839d008e442422b817302fa0d32023c0471ba2085c0be8e1c808f006401bc52d072e3dd41984027804a10b400080190d821afc0ea8cc7199e32ec2f485a70b8a33540138c9b006e0ffc40e87b30136328c0238caf042632cc130862f060e085c65b40478bd2115201bccc70ba217346578cd900da211c3788d42804f12142d5812d0f6a1ecc3c5881d0bee160c2e88619195e091c0368847196500960008019004a331c65d85cb004e32cc01b8c9b005b00b409640378002133404e91d50972327a013c001004a32ec2428423198e172c2d586310c1610b4266809d00320e841cb86bb073a14c415480370f8a2e5464d8c7100aa0a7c01f8d4300ce1d8c37882bf0d5204e466c8cd5060e05c43308bd4804b0004266809d0032075401c8025004e14d40234055855218c41d083970546226c5ca82790b11011e15480610c6210b41d0838f072e149402380550546226c1098dbc80ab043c03f80bf004205140cf40478552182c1d0838f04de33d4244824716a500c601c83a10a5a0e5c2bd81eb0b16043c03f90a901d21d7c4804027804e00c2016c7b3005900c60128039000218c4266809d072e1af40ea913f03d200c41308de5208212146398639172900c601c81e9047e16ac0008019006233d424487af103e441a018c03903d208fc2e585ab0002006424291070cfa00b640e83fe804b000471c84850049009e0308098804b000426684648003008c00080250c16009c01880471ca600b466340478b76176c65f90170892011c02e8e5a8063009c00080250046006436086bf0d7607540188e2f1ca6108c2d885bb00aa3c4c3548d511cbe026c27987b101aa169c4b886c50d5a399206ac5c90bbe17842f28e5b1cc237042fe864f039e1c4a02ac02320ee38342f282151b8100c600c852d072e3d5c8cb4027804e0004018802300aa07dc65f4055805a01546674031804e008c0188e5b045608646f4811d1b8100c6013805521aa08646e84027800217d401880eb01e6350c000803101e6035407585cb004a03e408187b3045a00942d580190a5a0e5c70480290652009c678847923aa0cc2081c5cb0b56006410240f9804a16ac00c8205197600942d580190f660ca464d8349107903ce06a80eb0b9600942d5801901e620743d980f90d5243540868cbb19aa0ca404d8c9b0206328a086c6a90f6600942d58019043236f46ea8329013633ac6a3810384c2466a07cccb321aa3512079c0250b56099206ac0eb0b9600942d58023003238bc6f48cbf01e61cfc00c832919f2098406a862f1cbe0c1c04d8d5081e708b470640eb804600b46f4812100bb00e43188019074214b41cb8eb1196201e46e08d2d054e017414089e1036a033455f402d803214b41cb802c80630004012860b006203ac01c80611d8a011c04c81e881d703ac1158cba81d7000401885cb004a16ac00c87c501d608ac64d80d519aa1cfc00c809b19460d2408640eb855217d46a1403784e609dc44d8cae8063008c01280190b56)) (q (ReplayFast.packedGroup 6 0x3c0974397801e45ca1c6c00f120d0d7e00789ba82cf003c0b34351801e20ea1a4c00f10850d1e0078e9283f7003c0fd4341801e220a19dc00f14010cde0078848843b003c10e4307801e1a22051c00f01450bde007880085eb003c85342a7801e1942151c00f0b4d0086007802084f313b413bc54722a9091603c884a84572f94594861517a9084e000821f0426361a0f5c21f040e37220f4cba10c7232220d9c2f5171d02be00780a5015d067e00780ab200905d600785c102e9026e26a8c4c80b7003c345888280534094121401787e6058c1b08f0a801f26140078279002d003e007809b00b625e404d8999005206cc2998ccd1266470406f8910805306cc0cf81eb10c61f9c2ae895b005215e20d9c0170392223a0cfc017130a071c458417981be4702079c7e30f9501662b286b909da14f42bc880510b21fac37586e70a060dec02c407990b2333202ac23305860a8a00cc3f7210d005e4a6800f80aa261413b800f002e006202ac019077e003c019c2c720350076386910e802f0b1c2cf859101621e24890862506e2345a007c88f001e26140e288b0801f261404d800f00f22612007c019054e003c0b98017003a0fb419981b30032261402a803307da0a9c0078173002e407c4138d4902a6058c4bc899912220f94499892503e219ec16a911c803f0fa4079400f80320a9c2cc800f07d60b0411983291201003e00f8017001e00743dc417387d60b048204117816209aa089c7091ec5043e37f916081ef1c341cf40f386be3c2a072c4e1041608947d640d5845a088c75a407d80fa035410d821f040e3e7a06ac3370412362a03cc1bf11a501b61b591b280d7440420f40338abe156c4be4019803213a40194019803201ac20a8017003e003c00e82c50f7200cc090859103d216642fc8d7c80d7261404d8019006604644c2806b07d247048b4827680d700cc00c8121023e01ac1b885910b32168c03c806d0d1a17e4359407986e2007c00b9047066603dc6bc406d8b22168c339406b930a0ef48c3805304ed006600c910e806f0fbc37a40198b2216642fc898500d61e2413b800f0b2207a401980190b3e007c00b85a3003a062c1f68037201208f43dc857d05c60e942088d7d022e05cc0ab406b89c600ca01bc3ed054e166406f82a302ae0a841c58f4b082d00ce4ab85990b2200cc2fc806b006d00ce019806d060e05e439a406d806601e4087878902e601b203cc42f0856129c17b84a880db26140ab827680d713544c240478782180a019c591001e00cc02381e901a1011e03580470b3e16443149163130a0ccc13b406b8e1a011e023859f0b2218a4019806d00d63fe435782231fb101ae2cf85910c5201ac4c240478d56167c2c8862900662614023806b80da3ffc02ac09b00a9011e2cf85910c521a9431d40338052261200cc52d0a4a1aec35e80330d560154352801880671aec2cf85910c4e01ac1a0833b01aa14942168017001e10bc21584ad022603cc03c8479000210ac0198de523a23652019c2a701ca16c40008e831b3a37c40198245008d03960008017033e363411280e51965067e000821f0456039465540f3800237d46d0821f1cfd01ae1a0833b01aa149435d842f0856046407984ad1c9a0e3c29683970a4a10b4215819f02f201ac0b791968683167c35d85910c5a000435e805500da368474c86ab0d5e39fc1118e1886771aec2cf8591085a0cec316806d1cae0a9c74884c11a710cee21780d50a4a10ac19d84ad068e0d0203cc07900d50d1e1c78397023e44b21a0c4e901a90cee35d80f38b3e164431340d58d76167c2c88525085610bc06a8627094903564c2859f0d761644316852501aa01b47364019803203ca19bcf97041a3eda198c11500090ca61b28f6e86373d747c682131ea10c2676a83091db1013606f804c862f1c84747430988ba3b8a17bc59f0b220bdc314406d80da264a153c2a71ad101ae03591b6860f167c2c8842f0856393425384a905ef154431342bf8782105a153c09b13090a7e06f81a881ab10bc21584cd01a90a6611e8e1a84f3070446940cd87de1e6204dc0cd013609e407388d303822532073c3ef01cd09e6066809b04ef234c0dd88b083d702cc82381ea8137167c2cc81a90136089e49c80c6806f10b42158036819b0334075897907f615bc27481b102e6089a01bc0371db611742318ed2844f223c4ab84d9089a00da075c6ab0d32125a073c70b22d103364bc801d002e039c27480cd044e1b7c45e886d0e160dc40e280ea819b223c21680cd09b23c942268956806f10b42158fe5006e3fc2136c7cd101109963828cee844f07240e0886c842319bc3868622841f0fcc0b18f0a83a709a489081d2840b06a404d80c682e305c47e88ecc83ef0b8c14c41eb8b3e1644217842b0aa602cc25686e90c4d074e314916283470f3c0d14103877a040a0e8c553179506d61e4831282ef0b6c1fa84a082e33b1c23184691f9d05461de836b2322107c1c882c71c1504b637e802a823b0fec3de410d876a40b4393410385b60d7c18940f98aba1344405405387da45da00cc05320520e340c48395031603e4081817b08360062081c42b1c920e340c4839b03160c4c6b1836b09e6229449e81b9118903e60299029085639240c4818b01f2358c27988a5118a06ec4b440f9831203de00f800f02a1) (q (ReplayFast.packedGroup 6 0x42f2028c2a911e605f4028411790a21e1429a4051822e23cc154847f038601440d181731219068e0ed84f1034641220e1c2a908fe0efc0ed829d055211fc0e1888710f2071c433429d88fe0a7424241db913a23f40e38908822f23cc0ec81d50552145c0ed8117091225220bec3cd094a05f20edc51709fa25220bec1d903b605f42454517877e0aa464c860b001a1404102805108fe263c45688c1109621641598ccd112514060ec81db0d7a0fbc1d244fd856a222a245c6bb20d505ce0eb817309161af481141178796045a028c5a10b2607640ea8050891326040e388ac863708144a4417d82fa166c2c981d30bf2081e0eb831b040e3e6c1068fc8840f081c10f8fac82fb0e1c23285a10b2612340be8555224209a431486a30db905f624686ad0912075c0ea817d1ad512261028465090a0a744a482b11219081638683c30d7607640ed82051ae20e92102c46521da16842cd83ef0c860fa44868995126207c40e981d70c723eca0e9c6fd040a09ac4a483c30912074c46781bb1159084e0ef8922840b16842cd85930b4a25041fe86fd0426119410284f38382233a102c5a10b3608120e9c4650b42164c0e9446591161404298846509fa145c1fd84f28a2f03c428084f089fb145c29884650a0203c427881c907ee0fcc1fd82a5123e2424496898907520ad41ab90910f4e216427e453586ae0b5417e45318a02070a296c66f178d145e28089488387070c07881c91fd11406244826b037e233a245c3eb0582122a27ecccd121113ce37e802b0427084c4a4448983161aec24444f189e222e443481c9118d13c627881c1037e21e2278c943037a221a272c5a10b264484803862489831bfc29944bb8e0a263a258c69d0d260c52252cf77193109962a082648347062c0d1429d83ae07641fb829c8947157c37642138e0626520d1c6bd07f640ca07fc555034501f6109836d083e03fc1c3821303b607541b6831103ae1a7c03e441d83ae07547ae918d1f7d0e3e31c80d322f5084e00e898f221e03fc1f688cf11e6248c07f83ef132a03fc1f48931030603fc37e83eb121a0b5435b83d32136217466641eb8e92423207fc0ff071e107410980ff0d5a07aa109c0ff071e105a0f5c1d703aa07ac6f88d8d041a36c20f5c1d703aa084c0f58d9c8943104447940ff891a05f407f448d83aa075c03e859b0b2617e2208c98f0c2a257a07fd10f03ae07640ed81d5082203fc1d244118822075c0ea86ab00f90a7606f829c8637075c0ea831a891707640ed83bf19323ddc1d2448987da0f0c8194485912e2084454426b8b42166c2c985a51281014664c805104d511fe2d08593200e0f2c3128c9888e701e4848446b830615ac2378f2a88cb062435d83cf2065118626a8a1c88b746944ea445789a226fa22ac2db0eb910ee35b85470f3d10c6247851709ed108622684c884772fcc56d807f03722a120a7c23b08e501fe03f8bf3182a053c0e48a08829f108460a855d086201fc5f98931230e411c5d98c1918121504393884b10aa21643f381c115b610ec5bd8ccd183615bc1fd81a90362035c1a88811029d10ee03f8bf3182a070456d843b084210c48c38bb31812411c60c872710aa1f9c42587eb10b215042ae843f053e054c60d8c0f0dda0e7425a857888770f6c1eb8c1b053e2dea210c431182a01fc5f98705084110c660a807f17e624c42188adb0392282405580a101660d4460084d121be306c2188adb00fe2fcc60a81c91412028449880ab06a210fc5bd80b3180214fc21d444b8c723f1221dcc150abe10ec224c07b199910fe1fb80df035910ee60a807f17e624c437e87030e0a306c6718c18823b15bc08e4431982a01fc0e08bf2861b1a1431f915886030ab484842618a8a10d424940ad89da02b203fc07f14120f041b8918916f609843868c19061a306c60483010862461c1878bb2886301fc50483c106e246245bd82610e1a30641868c1b0f12300418080b1166a10be1229160861b1c2c130407f80fe3052130c3710782106c20f83ef07d6306c5bd830d0e5230641308bb306023024187c2450e4d09861e0841b083e0c341c8918704c2052c187430d861a461c18683c108360e440a58dd2861b0f040358789166a106c1f5841f06022ecc20081df1ed60c348b190470046046c0ff8d32861b300459a8c190c5618547c94301982a1bf421786230cba458c305855507824044823813b011601fc50490cd22422dec59a830d1d022ecc1d881df235a1dac3c2830106aa107c08f857701a101fe03f81bf15b50a9e15386f680e3060c038442f9832305437f80e7183501fe03f8c14885b035c007414f885e15e203fc14f1812303c03f853d0ab6201c2bc842d14121e24217c4d1180110b66048c0f0a7a156c0a7807f100e13642bc414f87da464a03fc84d078230241f6893106e2106c3868c190e4e2ecc80f8a71230e147c600900d0362458403f8b35029e0d42215c6b9096212d43cf885d0dcd0bb617690948843411c60c417584660a74818817504d501e603c87a6883315548b186230742403a202c6d90a3e149c37b9033043900f603f803d001d0ffe80683a3870e06821d0c3cd1bc6376c82d861d05450a9e2f3905b0bfe0a9a1cec4ed0ab614121cdc15f02ca02ba02bc0570a021f0a097c0410946111c2e186dc810718040418476801f) (ReplayFast.packedGroup 6 0x72403089170b4a22da030c55b084610942c9842d0cc215dc2d58e711cba390c24e80611a16040466845ab884610948688e290b5643546dc45ab88461aa43528e35042e38122d3c8d512de22442d385a98392253a2d3c8110a7a154c2118429084a109c2d2c15b104e04ec05484f7043a13643ef81570fa6032426245a38b3626440c1855b14e206fc442842d10e9168649d842d122d166e4c38889025a29c4490859312cd16661fb82070359164e2a384e4885b1adc2118429084e151c330842c8b1316242c9855b0b321ae42cd833311a1167e19988c28b37404409d818312da12ae2118429084e14f42554599a02204ec2c9855b084610a4212896d0a7a13dc3ef87eb0a0a0ccc46881bf02aa225443b83650e49164e44485918e1a00aa2c4c983129607244464587843a437a2c1c0db04a90dee2ad8429084a42ec25c871d06f6469a2c0c7050e06266a2bec52f118515ee1f6807c8a9325bc37f89728a6f224437f8894888f1bf428e412f8c2a124a089c56f02250266387802a80df14ac1d04045879e155409780ff008a01bc22385bf09ad01860308099212506d61b181b48a5f0fb403e815a8a4f14f42118429208e467446a813b0dfe13dc3f085788a3b014c12c4143818e18c424b86750852109421385630a061fc438f8143099500f686f9047202200f40d444f3884610a421384f28a13054c06481048a0310a421284270ac6130c8de8502897310a421284b889e71514079c48f01e613da246c429084a123216ec2dd10b9128635c8429084e1282272c42308521c9c25dc661213112e62088f5489571cc427b44a1999a15a486b448d88221fb42824489a2c2185442987cd0925118e30584d688bf10a4212867b0a11113e35b8429084e152c3fb884b22c223d2216d0cf0ff5096e12d80c0883b3f7c77182151f59106620c8fef08be3fda20cc46908c63f9a0dac2db0369104621384290f3d103656989ff037e2fc21d0c19f089e02221cdc145033d0e5e1e7858086bf182c37e916282270fbc1e1855102250d4608d823901110d261e581a0868f0b548ae4341872240da19dd1212232008c8b142a181be0a8218dc70b006d0c1e2de860100a1005600a851c82270054089417d802a05f201ec01500790bde00a839a854700541d04281802a10620cfc015033d02be00a80ae80b7005402d400f802a003a135c015072d092600a835e82cf00540b3421d802a0d42109c0150691083600a834683f700540fd4209802a0d02103c0150675081600a821c83b3005418340a3802a028a0ebc01505ed014600a82a28043008400ac0510d5e005424641d3833606741c3807d8a3e06c2028c1d900fa075c15b805080fb074c03e41d9863601f6102801503b201f41df8c990c160034280826a840b00540ec807d047e01440eb41d99292076415b84bb00a1076625d81d7802a081c358841c83ab0f9480a40efa36203160628fa904163b82062c225041a3afa00dc3c704d100560778015018a075a00ac0ef085a006c162890d0b42166c32280150afa160c31c8037132903be216801b058e164c2d080ef0c4e23cc162890d0b36191400a81d50242045408d81d9040a084c10484b9200609247ca4213885a046c090801b058e164c2d080ef0c4e104c20681d70a4e14dc00684ab0941082679482491e3d075e216801b058a24342d0859b0c8a075c20a8413081a140481989950c720822102c42d0236045400d8015040a3bb46708cdf0826103481942058b42166c216801b058a191448682c711e6164c07786270242045408d81d9002a034c25c88cf1e0e342468383ed082640ca0ecc1d703aa03440ec82491dd63c0c1408efa83b33ff47d382811e4d03be102801b8b42166c2c985a51282006c4a4842d0382122446780ef03b1006e4a484891302408c4a4842d01de0b2400d84f283b310b414f82c881df13942a4401b83ae076406f884e802b00540e9826a802b074c37e842d0b42166c00a81d5003612ec16282c70c8a3d8c06388f30a5e03bc28083bd081e10440908213000910462c985a10c4e075c0ea841084d715ec13544bb8b42166c2c985a5097625022a4c1d903aa02c42a440c583ae075406286ad0b7110462088f4e8b0b34cc7d28f6b04163b422c1c1d503ae039634c80e4882323cc4c08411119e07040dd89490f1222b22bec1d703aa3ecc7ca820b1dcd13861dc91610c2a43da072c0e509c23d4410c8f8c897712ec4a4457b931e1bfc4ca45278a4a149c81944658a82442c393442d911610b44a481c9130110b6232898f111626040e281bf115a233c0c483c1085a0fb44ca897512d640cc37f84ed0a4a056c80f813b04ee248a216c18907821402104c42d1c3a08246e84549879609c2298c703147d147638683c30691017602e81b08a2f167431444fd8a9204f427c44f18a9611bc28e44d7879e42921d1c1af035a147c1d144a5827a09e224cc13b032907ee1b181fa890b13ec894409b89a2026a029c3bd00a505de1b1817687cf15b41f3447f80fe2a12041c499010510b60008da487770f7467942e987c63d0a13dc3b705d107ce140827a839f073c0f9437786ee375a193c6b9064d07ee1f881fa863f159485842a787763a5a14ec56309ad076e1dc883883870f9467d41a387ca0c7a089c709054e044a0bec649085a06a20b9c2df02be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1094213888512b2137424787c70fd61fdc282818302a615f2096c1d302fa1adc2118429084e04ec0a5814306f604b404582590ab60c944ac84dd091e1f1c3e487f7100e060c2bc88c3088e1522192c2590ab60f040be86b7084610a421284f709561f7c329837506fe1fac40390bb073a0c94272857909ba2462192c42302fa10a427b87e90e461bf42bb901909e624a448c8325234109664b3895d09a613ca0a1c14b04b2259c49089450b261bf4380898b02860ffc46442598296096409d817d0ab612742278885039224ea227c55b084610a421284f70fbe194c3f58807217619d421684e50af2137443a442d8dfa1c1437f88bb092e254212cc95d126e25642d38918825b052c09d81d30d6e0dec096895d12b224642ad859309561bf437f818312ca096445f437b8296222444288750b26039c29b412d82960dec4b38921025a164a1bdc8270a3e13741bd81bf0ab6230c293848c86f70fb40b781b083a7108c21484251122258c4c384dd0ab614fc0e9813b12de13dc27987df0116024c3f588f90a0a0f2c0a981c9037e06844a7857b11a9074e4c381d3233a16a20e9c9870a7e156c26e842308521094213808b091e1f1c3f5850502a607240df894f0a5e23520bec5410a962572097c15f02ca067a00fc061003e04bc8239011238e02840a2815102fa074c461803d0b46169410e897302ae24ac35c893b0cf61c0c1bd41d3a022411c09d808b084610a421284f70fbe1f943f587cd2176074c40188be83a740440a290470116471c211803d0b4a074c33d88031251074e211880312c905f680881450276471c2118429084a259c46484f7007a16943ef898b125e1fac2b2867b0a0505462c489670a8a2572097c12f0a76142c28790e7203e05f44c3412f884610a421281d3027605240a2812f11aa261c4b785a30b4a13dc0d489350fbe266c3f5867b217504be0e98145029204ec2118429084e1adc21684f70fbe1f943f487eb0f9a1c8c249808b0162054445f812f1165054605880a10116168c10e8157089e0544244895c8927052c0a281490276124c46489210b4a0e8c2c98661125e05b437e853521e62512249c14b028a052409d8425073a054c1d185a10e0a1bfc45d848d81ce235a1d1c5a3074510b64b388c30b4616940d4892b0a9225cc33d837a83a710a4212842d12ce25bc46189590ab612348ce819b03a624ec1e581530e0a23bc282905122c1123605580a1008a113a216c42d130e2574464848d015602842448045128912362118429230e066c49083cb0cc223c427a90970e3512262118427011602ac05080b1043a23c421f86151216124c41591aa885b108c216848911aa258c4a785ab011602ac050821d087e437c489899b0b0212322d5c425084e06740cd81d30a3e0e1c0a9900d0192134408244898ab610a4212844f230e066c1e584890fda14140a981d3117622dc2d3c7050b25122621184290ca6213427a86611232245c470870522c1113e35b855b011602ac05080b1089e087421f90df091224dc4b288eb12061c141bd82310c720ab433d81d51cf224a2244c4230912239446e88fb0e0a123640190e11999122621184270c2a124c3e6885322c2043c3828950889f108c21388bb116622fc3828488885b108c2148425084e056c8ce851f011602ac05080b1008a235445988bf0c2a124c3e387cd0fd6214c85d810f0cea3bfc46b4045843a14ba00fc061084610a421281830ace007c227848d12da01144b1842d233a022c2d385050fda1f2440145a7a33a054c0aa8935008e0d9408d817e885b04ec25586b901ce266a022c44f0b12108c21490472022011409d839b09ee1f7c2b381830852109421387eb0fee10b4282448d80c2113c24685898a7a14fc4ac448d80c2113c00f848d0fbe16242118429202204ec27b81c112751236227801f0ace060c2148425084e1fac3fb85050b4e12340e089368b4f411c2c4448d891a40442c4448d811604ec1cd842d008a1344279896e885b108c212842c889f007c2b38183084610a42128427130e259c4ae9047202201142a2839b027613dc3ef87eb0fee1414216ce2d034e019c693401f8ace060c2118429084e1adc216901f0296461c27d853b011602ac3fb84b9091a1f1c425867502a6055400f8151038223c4097895c82a3108c21388e5025e24da00fc01f02a224a465288e2885b1b0c35b85670306108c214842702fa439c24e87f7091a0f043ef884b02aa169c27b842d0276245448c819b203202c437e844e8b4f0f0448d83b51256406402386fd058e166e8be86ce82fb259c216892080c3154c03087890166407c0d0904703a220441c48387028a01bc0be88c9130e0ffe2b189671242060c216417d8276166c0be88bb0e0a1682037c1a1070e168c0d683ff02c201bc10e45a381b6168a2d2d1c10b06168e06b80208b4310a44618277116d05f62ad813b084610a421288d512de253c0be853d09ee266c2c087df0d720dec3f586750cf6141449a815306d20d322cdc55b093a16260e0894e893b060c0e085a080c316242cd855b0b46169c030888510d629c443a85930dfa1c1429b825910f501862cd85a30aa601844619007102223bc0e4893b02b6209c0a280a9043a437c2cc89730a921cdc48240618b36156c2d185a70a82156c2a98423085210942138a711022) (ReplayFast.packedGroup 6 0x3e72302c2211d75107637f8c7084bf107412f8ed104323e92300c5df0d65168601085a101110d2611a83488bff0ed41d98a908bfb45b484a45f998561bfc61645f785f21c8c40745f5942a1c1451d45d98bb21c0c3828c928bb3311c37f8c44898b157423784d10989015e2ec80568be7150c29e8aa08be3134451245ef846e09ba2f6c35d06b627ba2f4c4d1144d11de302808708ed178e26e8c288bc31344510425f84be107220cc3db07ca4542184c419061117761ab847e8b43029c2d045db8a7a14fc63045d79856308c3938bb68bab0e4c03182f48ba714f429f8aee84c70dac739866f01ee007413191368ba306ec4d641c383e2070a2e7c1bf15cd173626d90848b972c3437f8b0a8b931344514437f87c6034c1bf45c585ea0e922e1c70d228516fe2ae84d108c916ee0e089c28b7328f437f8a3a8b670f941bf4349814e022429183488a6316cc38285308b67286437f8a16825b04b43bf45b1838e26b22d6c6390ea233322bec5af0b5a28cc2be802a8b5f116438685488a2f0e94039c0731efa135c2c785168107020c5fd42e38aaa0b8a2d6c5490b570ccc22c45a98c3607622d3cddb0409169610291588b4302dc01045818b0230e22c9c707018e125c30f85928b3f1c1c6ed80c70b26125a171c2a307f20f3c0c486bb1bbe1c1c2cf862322c619a4336802304120cdc839807305c644cc07f459f879e1c1c311861f042619a42cf42a38e0e376c1518de30b3f082434291588b271a0410445898c42187402845818e0632222bec1bf15fd15ee1fb823307960c0c02e8599040e08746ab900c80bb05740a2805c8ae7348442f445988b2321a29bc58f1f0911666428a33038a2a942b98a33037e117c57f854907fa11642848a330a4e14da2b9c549146607140738aa4827f16642948145027d1526642854918710c0e1e583028a930724519453796c221f4633452786e23dba22ccc3908b23212287c24b05aa26f222cc50f08b228ca287ca33037e143c29342cb8596417a293caff0a3b0f04165901a8a1f401c51980e70a1e319a28dd03b0e4d143e22f8c89091a2e82022c0a70089017e160805e897312e4265450b89ce3c12284c553209a20440ad80a9028a08742cc450595060d6453b45018a363de212fc22d1c6d095e12b825f0749024628080930122295a280cb4f011e2a6227ac6450df513ce0a480b7233913966668aa886f7333464441cf86f6210200fc01f039d132e00f87fc8987007c40944b9803e1c62255c7010919076e157823103b5128631b86e70bb2130a24ec2071c41124e3828c38891f0b54889448d914e1f5c666448987da1cec35782be802732e4845801305c5117e37f8c8888b30714552444f87de1c2c8bb44478dfe321a216c2db21b910a60a98156884f0b6c6c244258e1614720fed18f03fa01a40ab44238c16457a208c70b221d0ffe83f877e86e703241b9437f8c721344872437b801613ba1bac36f19590cd68088145208e471c2cc80a9043909662f390ef073d05f63c6877307aa0ac40f88cf680cf17b4033401f803e260c0e2888d003e260c0e3817d0a86060412c833506ea25441bd84a111fd0dee21484271306007c8e287ed0abe071c21f817902a624fc22f892686eb096419a837106ea0dea019c3bf00650dee0be801f1306150c0c089970942243a1bac3ed058a10fc8c480df02f205841c58dee866b007c4c181bb11a1096600f8983037623444c1855d003e071c0be8543030210a421284270352032412c80c7092e18c434284cb0e3e1fe40338e6284b31c2c4a5417d930609644cb817d003e260c0dd8259132e234437f833484b3007c4c181bb11a21bf44c1801f038e15dc24b80c70cea18c412c83750a0224fa1bac6310cea0ccc1ba4259a1be054c37e84970cea260c2b9825886eb14044bd43358666264212cc25912ed0c96162910e82630cbc10b833480cf418c22c806702610b8617086a684db008c8774259803e153c35b81810852109421387ee83a719d477f417d8e06252a05cc0a9017200820a8c19f208d01be0e880b30aa620440a2806e82870f2c88d412d84da15e200fc01f12ed040e8b082ad1979018633a8707092d007e457898300c2007c0818143202204b42ad8103084610a4212813b02a2256427b87df0ca61fac403850502a613642bc86fd039206fc49b88bf222e0e5c0ab414380c2007c096810309ba404409d9047011613cc0e481bf0b3e24ea096c10311021344808813b110a43ac279410383a605f409681031306156c0a1887b11021c142688423084e15e44058807064a21ba0a1c55b02fa108c21381c9126e13740a1818304b215e4405880711ca0c963e483cb2346123a12cc8bb0dfa1bfc21689510cea031c31885008287156c35b84110972201c33a8579037e10b2081c12d03a605f42118427233a022c0a1888912ba040c269848e8207259c21184290f8e1f2c42c87e309ea197433080e71242262c6d481030dfa14cc4974143825a467404581d302fa1adc21184270ab6050c12c888109a2123c3e480e7100e14dc2bc425982fa096426c8325037e22fa192c15b0a3e1094213852f07da142480642598ab6467404586b7084610a4212842709ba123c3e387cb0f921fac3fb87e3100e0e740c184f50af2054c32e86610dfa14bc6d488b68287156c04584230852)) (q (ReplayFast.packedGroup 6 0x45c64784910175041e1618233090a151205dcc8d174618b460a817d0dfa1b1405d8b050352437c24b80c70192054c33a863106b607c41588106817705f437e862d182a2e8c2a282b103e20d6c37483cb09f602c40cd851f17c204ec16a85350f021e34196867501760ba20bec62d182a2e8c64683af04762c140d490df0192054c0be835b05621e9c848423b8c5a3054646854b047518b65a48b050d961bf431646cb96922c145d183d7191a0ac42a284fb18f62f84360c35d0219045e08b8c8e85cf05e41fb86c0822f124417386fd17460ac408b8b050352437c5a48497018e03240a98c150cea18c41ad8f7e822f0b9c37e8c8d0a9618b460a8545075e0f2c27d80b118f62f840cd86610276045c368462d8d0e4324374854485cf32342a582e71746124611982c3053e121413042e7875e0f5c158913506ba0d6c5f08c1509f62d24130c63d155508ee2a283cb09f602c463d862d17c1065e647828120de18ac5b28c8d07561adc2a58197053e2c141738c1506b606e46428aab04760dbc5f090ff05aa1b2c3308c7a847715ac2378b65056e060c11d8be1230e31ec04584ed092209848dd474b88121dc232dc76b1f950b9e140862b20de065c14f8b0506d206e455586d317c208ee173865a832f0a046468b6517460f5c1568231032e2c140d48b49190a032460a856308de08ec37e80c70c621df4173c4cf237508ee1ad8102832f2e8c1408c8d034a41bc5b283ab055a08c415186fd032e08ec23780d318a61d2c642419786d20fd40c183d7191a1adc34390731b9e18c42ac80d31ef21d4c16981968547060c11882ad07ae152c35b83ab020642bc27081b91096214c55587390eda0b9c8d582a317c11e1608f80d08ee3101c7dc476b88063f8237cc07500411b4e16d8e3a8cb70d742718fd88547022c8c34281850244845558c8f026a18f202ac43f07ee037c0ae816100a90a261fc8707054504d638383cd031604d2140cc8f05120a7c1fc8b050e0e0b84140854583722aaa144cb6517460ab438385451556025c32a8c1503722c140d490df092e031c06481530cea1a1431890ef05120e7c5f046559e5a18f60dc8b048a8b1c1c5b28ba3055a155401e90472022407c31e91630c462c14045813b17c23054305865d01a60d5c64291530e9e42b2248c46f0a8a13b4248846b0fa20e0c3b88e66850306242aa9011203e0f3c19d86230502051432a8168828f051c0a680208c7b0cec8b185a7a1de41ca151c2a30a3e1be437b863d0b4d0b866e7868720e60da4294851f0c7e18f417080510cda07d436a45898a4218742c486d30b4e196a3b2c533201642b2130c7f90f9a09823b1c46f0e12212a23ecd0308fa1e823aec6150eba45823b0cd4d22c11d7643888528eaf0d6c20547098ac646a2346c2a9025515b62b682310c721a32013c181211a13b4013430b8e120c2a278c75709e11d460cf81a08e97133c406427197f209c2321c64318511d26886869c8e7f1c0c614473d8e1a014a39dc8630fce1cc632785788e5f33345c0472b84720082341c0c90ef917ae29f8c330b3f13b412cc68309f104d62cf83fb018e125c86f8259009e04d465c430b87de0c2c12e4493878243320bbc493187503a683980e90bd605da391c3bd2031117e55786ff1559111e223845f19151c861f7868720320d9c79a4719889a2faa38ac2ab1b4511ee425847b10a11a0e34187e48e270f048cc45a18b4203da231c65d08c61dfa388c0c9050d1bd631882268de3202c585425d87820fbc0c486bd0e12458c808904721da1c9419d90ef04ba00dc1d2833922fd10161e286bd0e0e19bc1cf8ddb0c3a1012245c0eb1aa508d611c86a682cf0b6c1f9818b091608d41e28cb902cd06d633781b48dcf20144038859109a14cc4e5916114151b964028859199a2ea21b1c3c32331059e1b1866f03c639540ec81671e151b8e8a585328dbb14fc367c4d108911b2626886c78cf60162360c0df1bf610fa0bac533199a297a02ac2c300aa028c1e6903f02e91afe35f8b470e0a2dba35fc7030dfe2d12344c6890a691ad60ef90e88d5b2db43818b428d3f1a7c3828ab08d5328543818a3c8d4f0fc484e40dd81b2037401046a395ce1c0c586469f95221bfc54943ff8c2a0ffa34ec3dd03e23f6a346c0d303a91a2e29f87e70f4a45aa344c7870d071f343bf467f97561bfc5d445b787ca1ae42db467d877e0b1c30144cba0da132a332c6391619195e5859161157517ae2f58bb48b430e446d9445d89b2117217ac2f50b4105f61ad817c89e31adc278461989a21862328c4d908c1193e26c85f08b4f1c1c2d3464d8bb242022ffc3a90bfd0b8634182e0889f0ef422743bb87f60eea215c56908551016383840483e71ae40f9464b81920752324c3d707aa2dd2323c3d707b627b2321c70518e118ee26c85c883d71ae40f5463789a230a225cc5430a7e298a21cc439086e12e2319cbf522c22cb20f5c23103d5146633085188c5b0d5c16a88ca86030eac1804103875e040a313c55f089107ae1db818105aa07aa312c245021d11762688a0e83db2d1c4188c2c81ff3fd47fd845d1fd9010e0f68043007e03fa2e2c3e10b89188631c89dc8b8b0f944ee450d8a1a171230dc0d51dc518662ae91148c2f147c86c45efa1de17bc322460d98fe1bfc640460581a2082e3028ecb0416) (ReplayFast.packedGroup 6 0xa7c0288c8d00aa014432686fd047e0b240ef835d00062c140058dcf20e6147c295829505220a5c343836902e607e402d80af095a0c64220802080170f640c18c850d6e08fc1d48003182a002c16a81550d8a06e47b68aab048202cc40881d103ca3bd40b68ef280ab014411f81df06ba323430580510c9a1bf4582800b0d0e41cc822836903e9002e1d48003182a0b540dc8aab03a231ec09d800b20860be2005c6611371000e0018055058e2d92001c00300aa2f8416280510552077c6468c6b09c208c45d140099f2610547b340038006014432682c7058a18ac83780ed1f0e002487f8f8e801340bc567902b20023b9410c8fae800f0e2409c40058016001c0b540038006001401290df00a20154163829f0c5641bc0d48009205e3abc7a74009818a00245da858b03cd03ee08c81a881df437c1fd818b0d7a105420781a9092e031c042c0850685009608a81a8800b01541638025159e045409090ff0009009602a82c7004a40bc00180510c5641bc1628f4f0bca07fc5da870b0e41009602a870b0049031629080c5042e08b475f40c59f52085477040098012031411082231dc1031676782251fb90096001805100aa0b1c837862b058a43fc00481e703ca41642c5858d0016001c32280370d0e35e2004cf671f1608b475940038d62014402a82c7058a105487f840f20de18ac0018acf022a0484002400380060fbc35e80c5004a03bc0f381e50b1616340048645047a0ce401b40258d7a03ec01280370c0e428a062c0030d7a345406291b103ce07942c7858d0012002c14c45219fba3b3c10c8fa089233dc42bf8672840304941008d7c84e330fc1588ba284cf099c138405180a200a40288055058e0072124c21d0a42147c0d881af0722036c2d182490271121e16d91c102c6160c1b080d7028e11ce71f817e87470ec411883a288a70da46c243bb8bf636b2198cacf06610bf625990c0819b0f946274051819a01440c98c3e819b03346478051187e0f0c5f0870d06e2406487690ff21ea30545d180ed06b20bf218fc6390d39033602880cd187d084e3178acf0245064e1b683c31ce619bc2d041078b6e2172028c49118d62d942a883ab020e01446478213182a152c58291191556013421f8c850a56054c0b0815d0cf602bc6298453056e0d6c22682e919da2f8487f814f05aa1ffc77b878f0326440a109c10702f212446358545160901462488c6b00a2041e5b283ab092231ac5d184870462084c60a83bb22322aac0c08c8f17460f5c2a886390ad20c7c5f08ced08e6041c666431f863e32121ddc49118d62d945d18487042630542a28b050ade062c2a8854d07ae0eac86f815d07761e9c20586fd009f125c06386811a4a013a1ddcc151746121c3b9878d0e0e0eea2a6c3570f762f82109cb65174608c424383ab092231ac2a58b050426323c31c86b907e60f5c88c91c102c62aac064818106d23de40d182d32095152e2488c6b0a8b44642a24213892231ac88c86551555053e2fd9175095901461fc87070c3e143c10983890a9608240a780508a971c1c334907c8a1f165431f85a489230ff423c805480870f3c2aa87d90085121e1568b6485030d841404427a11a04f43a242e188de18e417043cd88de1c221d6c2d50d72385c3ce86e10f22444a1d1c639063d0d7e29a825184620ab43c387830eda1ea4128835f06010dce0a3817e865b11bc35c854d030204f427687090f3e1d043ef87d51d1e131c24384f6864f0fcc6c242fd8c723da216ec2c3046612120f9c3610da5015602a8c6a820f21840ea877903e60a1205dc75f238215643254055987e02ec36f80550c9a041c17e8c8d160a152c0bc82e7190a305483782dd0a650b9e161823305cd0bf608380bb0dbe01543268c8d160a2e8c1d782b1064e11ca17ac4031fc50a8e1ae9134832f02c42d183a302c20bd2083c0bb07b61b7c02a864d032e041c646854b075e41bc5b281b915560adc89a835506b60d7460a86d317c108ee0a4819c832f02ec36f80550c9a32345d181970a8a13ec63d830f17c1065e646906f05462d9202ac055187d059e23782e080ab02ec0cb91211556015411d835b06ba30545f081670c7901560cb912115561b7c02a863c8477448455583ad0a9a060435c8ba3056206e458284730dfa31ec11d8c1508de15a431c8c8505c31ae427690d7222108ee63d9121155615340c083cd06d2059c3af83f317c2147c6c28c85027a1b64169846f0e1219743c082fc832f0f6c35c8b6507560adc11d82e1155606e4582804d02f232142b4851f182a0d6c0cb82e987b61a6a170cb65056e0eac8239011054a022c09d8be121fe0b841ae8c1522be0b5430582f922c61e0c37e913a84770b241748aab03722c1411d832786aa0d6c1ae8c1517c20a061f9842684772d9404b8181174608c415b83ab07b61ae411d8c1503e20a0437e832706de0e7c7cb802303fd0c9e5b28be121fe143a140c3ab05010ba65b28ba304620b2415b83ab07b61ae482382a5011618bc5f090ff06ba36241258f530ece0da4760873885c340440a2815106d207e434986970c450a0611882ad03020f6c35c8639199a0c9c42e88610f4e1c5c3bc831d060108ee11886b90ebe05f428f8559190a065e63d86fd1d02009c5f0417d8ebe47042ac8372817702ec61f41178e0e0b8205dc281032e))) (q (q (ReplayFast.packedGroup 6 0x2962145c2ad16d509ee08e827b0516448414b828b05324484148429985160a040e391210a5a0bb2145c2a505160a5e381829085170a9414883c9090e0a940e38a5907ae0eac1568231199a18e442f886108fe2a94550871d0ef219ec14582e884f70ff42ec827b023a071c1248aaf07fa1c3c14b80ed05310bb654d847f154a1b24550429986de02dc1d782490c723f8c14c81d908fd0a661ad8a82852f0924556429582ea139213dc11d07fa071c13d870304921a7a13dc27b04920a460e38aae84f7071c13d824914b10a2e3ee8321050909ee0e3827b04923d1411882ad0a82157c12481c707ae333431c885f10c2218c43280bb03aa1c743bc87e70f5a0a148488aa5154215e425b839d064211fa13dc24914b609ec2af8a9d1f321b3a13dc231055a0eac2af83d700de2a9c5518f4d199a18e442f886110c6219405d81d50e3a1de43f387ad150e0a142bc9091064212dc1ce4249a03e461c05580a1049109066f390b4823b07240e3811d0482276c15289a0848304740e381c90482268c01e89fd13ea157c381853d0c72333442f886110c6219438e87790fce1eb413d89c9200e1cc213dc7030abe0f5c1fe82ad0462075406491c1050a0c042a489ef06420c8c3ee42658cf614cc84187dc84830a940f14219839226b208ec1c7039204744f589db13421c141b78a71014e07d64f180f9138d04760e4811d13f2071c0e4836f014e26b20ecc2b106b60ba208ec1c7039207644fd89c913461c140fa89fd1692021c4f985ed0205021e86f815d035215bc35e818b0aa60474043853909de165c2ce868109e907d611882ad0abe27ec38283d70c7233340ea886101921de48e0828503e227ba0ecc1c907fa0dbc0ec81e314e2461c80f8f650a3e2f148c3808b14e20e441fd872d147e276475e8a290cba370a0f1c1c90b6107661b781c903b23d9422c81e30296461c80f808b0a3e1d7c0fa901f0a3e1d7c22c87030dce157c8a3420f821e40ec26041f5a186289c86289cf140608c4260885d0ed221341258cb504c9078e0e481c70e0626bc4cf862513510766381855f03920f5c0e38a71133e0ab41188639199a075443080c90ef2470414281f1134906be52e8533149d02de1e2836f03160fcc16d820f03c632e40ec40a78296461c40b80b7014e147c10e81af1d0a05fa0d1ca310a6628120bec6a102e729c46fb918682db1544740414f82c2055a077c1f52089033640881d104d205141c48d6f02d902160c586bd07f6031c24b81a9010a437a01bc2d507ba426c257400b87c64412001cbe1001600dc16280ef1f0e03340018789058e0aa40288b65191a2e8c55583b10d6e08c40c08e1702f903be0058037019a0b1416382a916ca2e8c647856d1609016e3938661027a46ba01bcbe1019a002c1628003058e014401b802501f603bc0d4870b018e211411e83bb0b0900de028800b191a000c3c48aab0a9e060416282c7019a2c1401b8119022a04445d183e305521c2c02d40e582a60dda02dc0c9174643fc5b283ef00b6182c1dd8cc11ec61bdc42280e4806f002c5828003058a0b1c154814f023e1c2c01b414f80160b145d183e301a601440058c8d00061e24555854f0d6e0b145d182c716ca08c487f80cd0552053c045862f04f63c7c20a8f10829f002c16390ff02e503365f0800b058a053c06680030f120b1c15480510dfa3e1c1f68b65191a2e8c55583b104621adc0c08e17182a40641c48452829f2f8400180cd00160b1c16286fd07da03bc20d83a70f12031c31882a900a22d946468ba3155608c435b81811c2e343460a40cd80160b140018789058e0aa4028814f019208645f08a471f0e2d946468b051746323c1d882310d6e0f8c0d180cd1c2e3de433a877b182a0b4c3aa83e906ce33141f3421997c2053c08881190006002c3c482c5058e0aa402883ef0192291c37e8b65191a43fc5828ba315560ec411886b70a9e0f8c02d860b19823d8c37b86311c2e1a1c60a414f80160b140018789058e0aa4028814f17c2291c37e8f8701da2d9464690ff160a2e8c64783b104621adc06981a31c2e3c6c33a8c1520f240bc1b386b2829f2f84001800b0dfa0b1416382a90432047c01bc4cd16ca2c145d18c5307c6034c2b580370c6243043bd87cf0842321201bcc5321fe00dc7b187db190a147c295844d029e3c5211ed0ef0b16411210cc00300161e2452386fd058a0b1c154805116ca323487f8b0517462aac1d883e301a6153c02d860b0d8a0eec78e821921821dd43b4817301161c5210cc0d1058a0b1c31884b5006e3c54348833111363c6475382191e19016e11886b70762016c8bc877505aa43041458c148017002c61f421582aa383c856415f82be3e0a0b9c3310249016e1da86b7109a0bb2005cbe100a232341ae800b00b60b0c154821480b7016c00582a9059205cc0bc8bb082e70a7c64783db02e505f65b28ba3182a08c45a4817d191d08565d183d702e7043463d416b8aa61ba202dc05b02d505b601080d91c4105ae154800b0d8231ea02dc3d9160901561b4834d071209a2005cbe100a2193437e800305520d74005805521be031c24b8d0d02a618c433a805b16ce305c16187ff174a335c3c987790e2206a202dcb65182a0b543ff878f18f61e0c80382a715550156005800316ca2c140dc88aa80170144326823f0592) (ReplayFast.packedGroup 6 0x134454d437583762a3a1a4c01b06910dce2a0853d15f90d26538899c84c72dc408ec0130692047427d825b958a06ec534411d958a06ec534811d089e096c33f8ac50ac2098c53882ff163a42cc5ca4349958a06fc4f442639752096e08e8263032504761b7811d04b60d240e081bb037e2e3453089df09f629c418c8b1317022e141078b7286930d2412d411d823a1adc2a08373038206ec0df8a6113be461c27d8a711706022c5898b81170a13b430a80f90aee11aa1b9c11d06932af40e481c70e0a26d452184fb14e22acc07c8ac0823b04740e081bb1716377c530431985b60f1c0a59187025f04bc23942058cde1c1c3dd8405073e376c28f83910c3a162410286b30bbe1bca12bd01f0a4a052c0c4836b077a0fa416d804704ae216a12dc11d038206ec5c582a514c1047655e8ac7038e0472040ce7d0102096a08ec2a5148500ce26c89de80270474009803316e209241408b891b360ccc33f8a691742156c5d5831916f601245ce431f80f614ca019c11d00262dc45c48033066229a212ac533009319ec42f871d03d900ce0e289e880270474024803300262efc113d0df02ba15bc0d486bd03161094385908906663d8c23b85571a25080607d8ee8802700cc2b783fb0026018c86f815d015e06a406b821d00ee012402782270e160dc477f8f630936443c11e80fb07761a64100404f8ade062c02741678fba46f430c403380922f9c1138013009209540b38033199a2174426833305fb2ca45ea916117c9059e024822704aa004c019816684ab0ccc0e741678092004c113878914f206041138371199a21843bc88650c720f9435c83ed00922ca411883b70f460b4c6c2869d1765004e02489f902ce012408e80130dfa2efc1b8901c8027059c024811d04aa004c5df42cb8e16447a14bc56f07f61af4143c18b06060f2c02e875f00c637ac2ea850d03360e9437d8f711ef9095602481e102ce01248038be7091a2f5211bc4f3069208740ab4167809227e4024816703c21bf408e8255177d059e11b811d00920a1c5df90df02a60ccc22c856f0e163bfc06386750c6213642ad8f4d02ce15e2143c237009204740738bbe84ab0fb41654237846e012428e81e0846f012408e8bc10e6e2c82009c3bf0ade3c24844870b1dfe15bc1fd86bd0316228c11b8012844f012408e8bbe83c3071453c41cf97ce1bfc5f2412789b226b2032c06504a902de2c2902f04bd012605b82871b360a5c86f81a901ae087403b81e102ba0fec2b78063014601240a386bd03160dbc113837519520e6433581cf024d0a5e86f81a901ae087403b8281105e0a5a143c0b71b3602dc08e856f07f6327419c8a8e82cf201426c80cf1b3d02de08e80b70502059c143837302a60fb480482c705520dac1de841b0dfa092439e8aaf1e9a322460d83dd0ab606045b68c93190208c40f886b705fa20142bc84d518b10bf6276855b0ee61fac3fb8283097a0e72143c3e50abe0dcc0a983ed20120a0416382a906d60ef420d86fd05fa1bac143885f10c21c743bc87dd063e30221b9c3ed20120dac0ab80d701b604541b9431f863e2d72143c55f07ca1bac430877903d2303c0f88285050e0df4064842920ad0bf612483ed20120b1c39e8f4d07ca0aa41b583bd08361bf414083770cf63024276862708fe18e4666885d10c22cd48e2877905f90dde1f2855f07da402414082c706d60ef420d86fd03d21bb44308779181e1a745b0416782ce311a1aec53317e5059e14081670687135460f416784922a3c2a18181187a0d0c1ae8c330c72112439f816717e50d7661e858108910d0e61e8449032f065c2ec41ed8a860604276805903ab10ac28140b7823a07b41a180b70263071451e40b783aa02dc0fe81c507da46442d79009055203b41f286fd141218e4666867b03e2217c43085ad1f621e443bc80c90d2a0a140ab8fab06fa054c09841d5838a0fb48c886fd20120aa42d783330a8606042ad89d5147628b411884ed0c7233340ea885d10c610ec3f384b30af10d0e08e81ed0673071450a41ed83da0cc4557833107da1e648c886fd0b5e26b426c8ccd20f6156c7a6857886630fb48c8836b203e029c191c51f064305f46cb41ed83da2a3c1b782a514e2029c29885f90d7e0c843b78c4886430a9435f8a711b8e17e20f6c1ed1526269c1908a8d016e29fc33d84d900b22a2a190c73714a107b61b782a514e2029c1908a1903da3122190cc3d14e20dbc15280a708b2052c40b851f0ebe0a64538912f05f311742bc4299900a201c42c884d0a6618cc5f6426da18229620cbc551053104761368b71023a09b40cb81c705f206a45ea83211652050c53c432188de13442ae80c907ae0ab411886f50ef9013e3838551009d02161e88084832f09b417c8be7230a157466688630fce2f5429f91468287050c3748303028a148c0cb42f9823a01bc13681c714f109ee3828be484db09ec08e82f9049212e41408227038e299c5318a5f14d6156c38186e2844f09240c586bd0ade06a486f815d04da089c2ab8f7108ee344a18ccbab0a662dea17cc11d04f6071c00d8a6885331bf474085d884f7047414c827a84db0f241fd866f0e0e101436b80c70eee09b214cc1a921be035c10e836f053232a43508693092d0a6686f81a901ae087403b8b49105e0ff414bc36f01d60b246a94291855a)) (q (ReplayFast.packedGroup 6 0xf9431c86ed10ba217c430871d0ef22d0c118909b051a0b4c61c8c3303de07b41a9420f8026311c5c48181041e21745a185b717e5083e1ae837a829b02940a681dba1be0574027414d814a05340d7d1c1035b03245478aaf07b60474430877914d20a4431c826c829b0294092ca8f00264514557811d10ca1eb4092829114d104961d485dd081504766668a68814b00e40fd829f087e037c0bc815302c2057405781250246133415480a5038e04745dc8c37185e2fbc16a83591dad04762ae811d029a20142bc414d90b21fac0d7411d80722f045fb8b4705aa04f41d881df06b217dc84240a58aba00e42bc8a8f100a203c42c87ad035a0eac55783db081608d42824039807214ec80f85f2807302941728039023a004c12481fb053e013421f80df02f2157428f815302c205741b7814d011202bc0a38125024613341548579100a201c40788590fd61da43d681db041e311c1ae8c38841f071c7a2847f07aa1d5a0edc66f22720c5430581dd041e071c0d683ab1cd60de40ed840a846b14cc23f420f988e30cc0d7cc390a661c641ce414d80720474172801300460dbc0bc829f049202940d781c709c60ddc0d781c70c561c3c2ae857918b605348718a9a83b70d6c23f41af8aba18dc2bc8c47053230e2011c36f087e0584026851f02f2037c14f866f2272008c8338e5921f60d020a6c80510b205340e381ad835e295a0a6cb4705322cfa08ec20f023a461c53882a505fe2aec57a808b09b62c2c8b086150d16215208ec20f014a036652481c715cd00e6052820f05ca00e41528a71029a036404f811d06fa156c0ed8807035a15e20edc769109a26cc0e48ae903b62ad204fca71230e3944899814b06de0d4404f414d94e2461c899901f0a3e0dbc172801307ee40346fb8207219600fc35086a501a9036657081c9137d00e61b780a505ca267400980d9046a04e40d4826b029a0b4423983150072122a1ffc1c503922a2a11ac0a505ca267400980d9046a0db42a48049063e136451d423585ca02944ce8013046a0db42a48651063f156c18f83c8835b115c0e4845c808306c402081ac87933ab40e381c913490db61b689b1038e28621b6c1c503922a4a1a4c5730a650c864028859063314cc03f414189aa0bfa052c3bd05ca0dac190814107da004c6af900922ce10b422780a500931b0c22c813100922a844d6847f09b21b1a024c55b038a28245168049098104c60988aae844329540e289d082830c84361820f05ca0d248b3837d0ab608845388319089e2aec17f83c9028215e2110c2e50692459c1be855b023a0c841b583bd041e113c1ff82db1e8e0aa421583b904622924586836d090e21744318743109a1f9c46082210af2182c32e84cd08aa251c188813b0b8e3a240ca448785ca333408e442b841e2aea1ffc349089e0b948b3837d0ab6083c5248b0d15f6095456d436d87721b0c1cf8af510a6185481a881886930c8c10783e886430dac1b6901f0a3e0d24879824906410db617283490026459c1998aad038a28ea1a4c20f03262c2a129ca5b038a275a107c36d04a60694107834903820ffc61485610c6e202a1ffc20f03822d0a1b6c20f090e07046224253838206ec547820f889e0db40d282530692121c0e0842b096a0c641ff8b3d184630d45f7820f185d0ffe1b6848704a610ac25a8319230e022c0d283490382158425b84b907fe0a6423b857909a22fb21ffc3ff184912e65968477167d12de5fa8477187512d68c3808b034a0d240e081bf142e283c4e683ff87fe043a215c1a5069207046248b4701f230b21b6c1c103762a3c129c487096a0db41de818305ca052c538919d011612dc8b38319023a0df41f182530d7201fc23b8c7f16ba10ac630425381162db41188c930d6e094c63944b7896a069419144b583762a84172842922ce04741be81bb095e3d1c1548aaf0ada12ce0dd8a58895f06ec256c47f037611dc55741598d6605643794487854a064c23a447782aa099223ac1c106e90f26402880710b221341e4916115aa2bc42998af687932b74587853316010e7e32b8af486a3052c1e3818905b60fc40b4845486470dbc0a5919d14e2394489986d3013f027c6bc431986c20c6211ac36f07921aec11a81b484433cbc5758a4081ab035430d8ed081ab03546cc8f6a81ab088406a8f8c846b0b6c6b78147031f063c11a41fb887e05840ae804d0a5605e406f83f700ee08741a88486827319ac0fd40d985b6058c00b83611ade1d7c8e0852901c2051c0bf81390b3200e425840a58646407a044c23901b211d4052808883f719c40fd433d8e0e0e7a0fdc4770412031a0d6c1ad03620cf466040419982010430b416982d207ea23bc6710cd61a3c23b41ed8cea07b2243c72b1bdd11de10486fa88e70a6c66d88e688430db43868421032511ae278800a88a7306437f8c1a8883055403f437d86fa098c0098aff037606fc519844109f62a92220caff03760f8c0c183bd06d6064c2208b61190e2a9435b8a710296461c633808b0855110637e919107de111a215c23104a745841dc861504a510a60df85d0883b10746394421858e107a207c2af2181101626a908487d329240e289c2878b01dc37c43bb8abe135422442539096214c39c876d05a6328412943a584620aac8b7439995ce1c14585437d802630e40e08afe86ef) (q (ReplayFast.packedGroup 6 0x76a013c02721be054c0d480c9005e012475c8057038a071c519820f00c3156c0898a0e80af009c86f81530ade00bc0248eb900ae0ccc22c837703a5015e2ae85490176437c0a9806106ee1f7482a8578804f00bc013822100922a840e28a21012e28c475c85e108de015c517810f0c2a41d202bc027005e2a840e281c706662842013c02f00ae07140248eb9012228cc2ad80af0666193c0fb8a3d08ca1ae40138252815f28cc276803913e604f413b8333144d02460e381c500720db44e689f1141e157c8468743100e0be202bc049005e030c02b8a3309b216bc048850a80af157401780af00923ae401c812500ae049c199837708ca2ab2093c039149a06b4405833314f5015e01c812509da030c1b689a714a2117435c809308de01642bc831f0cf619dc40291c102c61f4c3fb80c9053a131402b8ce4824b29cc54489a909b211941998a9c815f0864017c049005e02bc09281c7044e30ca092caa1015f00bc0248eb9015e071c09282271871049614f90df0352054c064855b02262d2486f8227002604f427682770302054c5f68b3b170230ac16a83dd0e0e125c33a87dd0fda426c0b78d64815f00bc14f80491d722a942ae90df02a606a40648b49015e044c1138a88815f437c0a981a9019202bc089c4d108de15e440287d30fd6131c66987dc815f004c1fe8a53022608d43d5402f805e31dc05781c7005e012475c8c8118c20494093855b09a211245ce41278ab607ec06f8179058a04a42668579100a21642998c08824b156c26884490af22e0c402817910b24182057c02f15410296156803186ae0ba2017c0491d7202940e380af0aba00bc018812504aa319c2688579100e1d0c8468449163104965b18c6923060ccc645403180722f4459280f906662f7a017c55d024a0954135828d09a21ae409e84ed0766060426a8b9507ca333442e885f0e86194c8e280310e3a3a3c27e84f708e2075432f8663005e049a146c6b9027a13b413b83ed030215e440288070fee1d0c3298e8f09ee12042248799172d09b62248b7484d7049409e84ed04ee157413588070af21344639426b87da1d0c135908d0f322dba135c33318e909560fd80df058a04a409184cd011615e48298e8e824b13b42ae83ed0072004c0fd843f01be05e41628153025213342bc8807024a09948e2846f175d049601c8b2b17ae202c3cc8be8815f02bc623855f024906be8e080c9184a16cc5c2412580722eec6128b3f211a13443a188070af102be6238125007202bc35c855b035e18dc22441af9702009c5894125807202bc35c855b087e05e40a9826517da009c59640af8ab6004c0bc8255175902960248eb90072029405781af06ee15740928579100a216408e42358fce0ddc2bc4125953e297407c8124835f15740fd843f01be05e41628153025213340d7846506662a9a0d7c3ed08ca04941328799150d04961998ab0815f02bc0d780af0249044e1d88a6315122a041568357212102be024817905da2aba052ca73002629f40bc8a770d9229b2024c5f3007202940578181038a071c0248b49022608844fa8a11140a0edc19982d5145e1adc5a48a0503520324385910f018e0aa47ac863110462792089c0a5015e071402481c71466437c0ae80390226083e19984ed03ee04f413b8a3a83ef00e44fc4113946613b44f8813d04ee285c2c9804e809302bc0e280a5145a02940578113007207140e38a1503ee133451984ed07da28ec02481630082182c46088510fc627e433084fc83ef07145198039038a156c4fc81e988ca28ea093c43d0cf2132a089c0a5015e0ccc0e38338815f2a8405780a521be054c5a4856f0226116405d812703a7156c0e940bb88b2156c01c81070176049c2324113a1be054c01c8113020e15241e480610fba1fd43cb87ff151d02be0578aa083b70ccc55141ad89b2268a0a6c4d908c902be05780a50b5602bc1f680a50ab605348e0836502c6049c2bc880510b204c402c8675069e0d341c48603199a0a4c534414d814a0534093804915621b1c543414d866602be05280ae820f268c0e48a6e81772a440e489ae815f26b40e48a8e814b029405d90df0352035c10e8077169202bc417803906e21c2c05b40bb814a053419981ad030202bc0838c8103b62d741188639055602ea0edcc8103ee004a083c1ad015e004c09e81070ebe147c10783e50aba076c27681e90dda21744268727190d076e0ed8ccc820f04f4107855d030208d46078b61020e0dea11ac13d09da09dc12a8c18841f324c13c8c8883ef2d7460483a318ed076e09e885d10c61d0c32991c50fce3a3c27b846d0af2022c21984cd094d074e2bc88050fd6074c3ee41ad815e2e7419980af002604f45d0801309da09dc5d4414d814a02bc009814d035a06a45a4833301922a8452c8aad0e4e212c3b9847f07ba0e920d6c0af06662a845578ccd10ba213400987271559053653480af83f610fc06f82c502c205740578122814b0294009814d035a071c61981c7027a3114330872710a230e43f19026835b2a3c05281db23822d240d641db829a02940ed41ed86ae0c020edc03907a2004c2ff818b024a1af40d490df07f6054c0ae8a6907ae0a4423f82d506ae102c3d3878d065e19d437d8f7103ed0536052814d038e076c2ae81810026083c8e0816307e603245c48c470d72) (ReplayFast.packedGroup 6 0x5740d485a300ee0fec2b78063033e109402c80130a7a015c0a980c9169200f40898097099a04ac1548c710c6e37cc03f40978a7a15e4232880f16aa30ac60187ad03d9021e2ad8027006a437c0ae81a90b4601dc1fd856f00c6067c2128059002614f402b815301922d2401e81130ab62dd45c08649172e0d5c232810d099a1a3202cc027006a0a7c2be8057007a1094327805921be054c29e855b0af2201c42681a9019200e408981c90bad0166327855b03d2037a02bc06f000e021a01ac0bf0176009c01a805900ae147404b40bf80b2320205dc05900ae28b204bc1c917061cdc59e4035817e136402c8027000e015c2be80390126439c04b80c101760ed401a80bf0392043c092853310ba21342cd412590fa2cc2087c007169a308c1e084010d69030602b8059004e00e40498c7e817f015c02c8027000e00e404980970afa27445108a2f021e212c42c8035034502ee4fa8b23179e21f45ed40979462320c5af887d18c9024e00380c080b3015c0138093012e04940a7857d00b21364009855f0a7a15e4232880510b214cc05d875f02c60fcc8e083690a3e090446f88270712053405f834c81772df405d8b3680b3004c02c812707e617a428d813e829f053c0138057012e0e5c2be91c1202204ec09280930666136420c84ed0abe14f42bc8805100e21643298533094613dc13684350365053e0138057012e0e5c2be91c1024a024c2af853d0e7604fe2e285330c42128a092c0970126015c013857d0abe14f401a864f064215e201ac75f02c60da4092851f029200d40ce40598be2037c2af853d0af2119451386e700b21d7c0b191c106d219d428f8f3511bd037e01c89c913e603e44fd4097812e009c04980570afa001c09f80df0a3a001c00984d9029b157c29e846508922e2a06fc4ed000e004c2a980df02b6058451d413f83920ff406fc00701bd049e2af853d08ca11244f540df81da0af4166870f1f9a02e631c89e8812f009c04980570afa157c27680970172404409d80390086411c00380130a7a0ccc15e82cd09b215e4403865309f2197426b849f01a20bcc0bd8fb481730ccc50a40978392001c00983a907fa204482380a9043a40440a280b90abe14f415e8031012e218c3f384610af1025e04e807f0cea0da4032834e800f2044003815d093a0872003c3f70b3206c40a2805d0a52001a049c0df00ae009c2be855b0126004c04b863b08ca324a04bc097029d024e2ad853d007218ec2bc8805100e1da4060812708ca28fc5b78c750762024c23782b903be092c1c083830e11049e01c8b2b17ae03e45f4409780ae15f406f8057004e049c00980970ab618ec232813e812f004c8089047072e04ec04591c10392025a093c55b0072049c060c3f703161aec80891c7208e08341e780c10472145a06fc05701be009a04bc9d913da025c50640df8072157406f814d029e05420b0c13b04ed05462ae857d002613b42a98c9308ca09dc26c813b02b628620a7c333188d0536284833514322f040a68c48824f04fc093846509b2135450f413f839228fa093c039039227f2092c75f02c604fa06fc1c9147902be1f683c100ba471c0a885a3029d01e65c280af16e5015e03c8b5d004e01e406f804d002601bc1d8805719020914092810f18fd0496873859b18c5015e02b8079066630ca06fc04d173901e602b8027012201342ae806f01be2d8429e801300f204941f68799024d04965a386cf1675037e02b8027009a004c09280df02c232241878c8682c30ccc61c41258a7a015c0138091009a004c2ae806f024a05840ba83ed0f3202ea0bacbf70d9e2fb20b0c53d009a004c2ae806f02c205d4299885d10c621343f387270af21344638417598e603e464941618a7a15740378333188e14cc43187e70c6e15e2092c057004e0244026801300de04945b98b7507da1e642df8b7c824b015c013804d00de02bc1e083ed00ba2eac13281530a5e055c0a485a2815f2e343648b8080af009c048804d002601bc1d4914500ae02bc5af8b1716b22d345988ccd0cf616cc16a83570062217c13a8d1c815f0244026801300de04946038b9918ba0d5c057810318f10496048804d002601bc5ce80af024a30345fe842f1815049615683a906ae00c4641810318c9015e013805716c214f4048804d002615740378079024a049a094c51b0a65049e29e8127199a112442e84d1109a1c9c5aa412796de16fc5ab412580de15740488127009a004c80890470276022c092412796721b3c597412596a613442bc88070f061f24231853480f32c7c58a86c91621015e0138091009a004c02b80df015e01e4609830f182101e615683571be60c0403c8c8a81bf01345d0405781220134009855d00de015c05780df017714f409284d101f202ea092cc05061e300a06fc2ad0a7a0ea41ab80311be60c0463a91490f5502ee2248c1c815f013400980912022411c09d808b00fe025e11882ad07520d5c12883010a6a1ea432e876919ce135a02bc091009a01bc02b4091809a1d7c2c183f306d2147c6c2838905be1d4202bc07f17561b245ca404d809a10fc06f851f0a5605840ae819f074208ec01040498e160bc2017c29502ea299a013c02f004e088402480c300ae07140e38a210bc2284404b833309ce18ac22d8f0080af00bc013822100922a5c4d583ff10fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd2025c04b004e050c09281a921be03240a9855d15362a9429f811315410496025802702860b9c2ae8aaf14d21b7454d404b804e401c5478027200e025c23c8027200e012c0139007005e2a8454a855d0249054633d8348829f0d84216414d87be0852053c4fb014d0506124833080b70ecc02d41339e92099a090c547068d045e04d81b681830ea40a040b782f20a02035c2e506f9012e02581c71852071c0148c4480972a6c55680298052009a017c2e70025009e0178027009606fc4ea404b804e00bc035804b01ce0f041b8878923122d4c5b6837f163901ae01384b3005f0304013c02f037e01ac0138afa805f01ac0178a2c80d7009c02580b701ce2c0c017806b08b200e417f8117024206fc51d8279216604ec39a8a24824300e4013802f016e01ac02580e71606045c17f89c309be1194585411795a206fc4fc406b80961c341e0837100d502de0178027013710a41f440758cc218540ef85fc805f012c04d80e7022e1584017802700ea05344054075809601d404d8121022e15840c180b7076200bc29f8c93190e31fc5d486b908ee13b403f80470552077c09985cd18ad04ce1188805100e1fdc3b4824d09061c5208bc0b7013601d4017804b004e039c0c8853f01e20ff45818121161645844258b0d15fe233457d8ac510b213b40e583e50dd6128c08b87590cee19e431a8437098502de01c8027005e01d4568809b0096048413180b717b104861e080bf86e2462205bc561030600e423c822b0a7e2f9417e8bdd0d6e0ee4405885309da11f43b691ac813700e40178075004e021c04d81bb154206ec2b081830a7e2ab440580b709da2a9205bd16110961adc3ad811681372924585918315f5021e0908ad080eb00e4013804b00ea026c823808b202204ec2aa83c3010e09741e18bdd17b22f9c8cc847700fd026e56890470116404409d85550786021e00e919922ca0aa4211807e80eb01d404381bb1549021e02583c306e2466439284af03762a8203ac02700722b4402583710e4a012c1e1802f004e0dc43cc919923120f4c57d8a49161a2b6c0f58ac4805f00bc03a80870072012c05b878918c21584025878918e2026c23240b78f122f52043c04b005e1e2405f4075805e012c389804b2022411c1cd807500720f041b8870d23120cec0ff80b6805f00bc01380870266053c0dd8aa10ac2049417f414f83762ab209bc68720e61c841a58165108d04ce0438039024306ec53c4087804e00e45688a4916162bfc2528afa805f009c02583710e4a0f0c01c870d21ea007415491892332021c0dd814f15361b6c30583b1005e29a442e82310ed2077c1264015803a04843cc839506e21c9438683c30d7600542a886db0b2e1b6424a8571026e14e4099817e805f00bc557414f94fa29d453b847714d9021e1b88725078646243868ad1158a03b433281df1f29012e043804b168503e650881bf15c503ce57481bf142d021e0258c39009630cc2ad804b01f2021c29f8027007213b45738183177e311408b86b722c2202c3ad884a810f03e40439011208e04ec045804b186603cc60f413f95c603cc56f412d8efe2d2c005410f8762077c08740f981f230a4025c1c10096030208bc4bb22c103ce29f84db086a045c40385790a26144407941178f92194c218404b8382012a039c5550e0e0f3c36c866d0cd21af40c4811707f2143c19b80732021012e025802715fd012e025812d027e156c01386f1029b136c17f414187aa456a096c13f01f2009c043904701161c1c8b1860b0ab6174c268812c827f03e405fc02715e9012e0e4804b004e16ea04ec4ef17f5012e0e0802701f2012c1cf88550fce0272025c1c101f2009c043804b013b174c05f8af480972bec40387c9100a1f4c42c9011208e0e6c025808b0ba62c0c57a8b0d119a2bfc23784d110061ae404e877f0e12128433b8611030a061c21c41279b7613e2092c4d508c9043e1ac905c81f3043c07c8125037e2852092c02715ce043e07c8027021b07040e489c281f3021c88c80f9004e00e46228bbf0282021c07c8c330e4e21543f391190aba448c2bc4103988a119461940f9810e009c88c81c106e609a41d381d1027600e408180f915f621443f18ad10cc2043428884f8821b009c0438afb04d20e9c88c837301f221543f3840505fd040e0e08b0a81f300e43668afb0cc22b4206fc2d506b245c2060c027157502fe2ae9146810f009c04340bb8aa21a5c349861f0b521b52010c36903f20fc40af8020810f021c04bc1c101b1021e54780618376036202cc615188900d61ac8dfe80630ea40184027804e00d4030803d00ae01642128c7f010e02ec0e48a2c810f28840e48c2280c3021c0138035007a2d2402c804d0026437c0ae81a90b4605241fd856f00c6067c8ce8061012e31fa05dc0f91679025e619807f06ae040c5ae4087804e00d402b805918c101860138035009a00f402b8059162e2e4407c8b9e80b30164013803500ae437c0a981a901922d2401e8425010e15f403080130176156c29e84d90226025a05dc55b002614f426c811308ca2e5a030c027006a021c2be842521be2d2402c805702a606a4064803d0ab6004c29e80610176044c5138a03218a37ca05dc1f513d5021e0138035007a015c02c8013010e157464385bf08ca13546254087810e156c013803521be) (ReplayFast.packedGroup 6 0xfbc09b402f806e013401786fd009e40641e1836507120c9c03a404f809a00bc01b804f002601d42108086809f00bc37e910f058e0aa41b8804d006e0b94027807507861e6487a83d304b601dc0c081bb07662c3455d8adb04620d641d6407788fe296452482d503e20d6411883b103be364203ac45f0376172a027c02f06e21bf4887804d006e07f41998d5f01da19fc22f83a708a60b942bb857507ba0b540f883591f3a36d47d181190c723c843068077192609fc28c404d8dfa00bc1f791910aee01340c081bb009e2b1456883b30dfa0fbc8c88ad1221e0dc43cc82a9058e106c5858abb071201d409b8ada80eb077c11886b707ba0b541ac91790d8a3db2027c3ef23222d2424d882f0352228c8878371022a04642c681e70c0901362bb86fd005e00dc2ad8a69009a29241f7919114f2443c1b8879905520b1c20d8aad14b20e241d386b70462037c09b847e809b0fbc8c88a791692125c06381a921be11fc33a86310192054c16a835900ea444a017c0370ab61bf42bb802f0e06071c0e080d9155e004c24b80c70352437c5a486750c6203240a9847f00ea1ffa017c04d0aee00bc01b855b0dfa2a3c0308b8903022d248e0816300260fcc623863901920da435c83e51866307c196844d0e7e132412180bb0faa2d0c1a682d32135013601b8375006e03645f98b89006e2a3c0c08575005e156c37e804d048604d46148c4705c230ca026c037151e004c2bb802f0dfa2d0c0c08b890746311c24b80c70352437c33a86310192054c0ae8c331b3e013c3a0908d185100be0268037010a19342ad86fd0aee06ec0e38399169200bc24b80c70352437c33a86310192054c03a8bf317120b541ee8359065d013601b864d0dfa013423a839881232d0c3828b6a810b2a3c3828aac81070b541ac842680470b94011801280eb1e4c3ca871f0fe6141a033c067092d013600982e5010900de37e803722c6188c2de804d0f124484314859d0aaa056c413830b0d760624057814509de020a026c0372242013488c82a50dfa0cec03a862322c619a41839011028a411c35d84ef033204ec045860b0cba15c40098091015a1c0c60d809d18e502b62f58c2880eb404409d86fd22c6411c045860b0c4619741a285a700ea01fc0e08ac515762b4402ac35700a901d68978ae7185201d4220812c813b404409d904701161a2203ac59f170501561d490472022022c09d835e806f013437e80550bb219fc3c483c122d2406404b8371083a0e441f690e70c1a38ec2e580750306324c03f8be516d61ae433d815506b200da03ac6ff00fe2f9c5b682d506b20ec403a4055813a1e240378399038202743c4806f073229c46199123177e311427681d1027609a41c38789009a19845c484f901a61f7c3a6800b215a054c03f868700a90276073809d049213ec1b7844307320704315864318662d0c31b8c1f00b210d42718fea813b190c026855b013a1c145d483d70e0a1bf4268846f03820e640a18b6b051608c406381a90c621a0a04ec643177e30cc0568399030613b429f855b08de027405883cb033604ec62286b70cc21cca056c6fd21be125c06381a902a619d431880c902cd02760c1853f0169013604e804d22321bf48b186230b7a0f3c1fc86bd0312377c18682890cd20cdc809915920e645fc808407385ba44641528072809b1bf40268493015a07041cc40ad85ba1bf404e8493061a013457380ad102229c40e8912318662efc09d814509da03740f28451017e19845a18c1f09f2077c22687df1e2a1fac0d3839c817f2d1461081df089a3c540d3816f1e6d02b616e86fd013a124c18686370c56190c2718451015902d6622846f0d6e19843848b4310961c6a056c0ad089a307a056cff300b22d0a04ec6fd0926176437e91630c46155435d804d031219a419d9011060e051404e4079832e2efa021d04700861e12025c2b70545007602581bb004e00a416383bf06e2105c1c980ad016a09bc30583d3003a104405f901b00962c2c460884b10b201e42518b0c815b00a401382c7077e443c80d8371082e0e4c20880bf01da012c0dd8079030e0bfc27181331fda1aac07f8ffb1e7611a476f40798cca2b1203bcc81027a2f9a014c0290376012a014c1ad004e01dc0178029033a15741a1810280ef06745738077033a01e201ac639006901e6013802f0c6e01e40d940a39712311c2d98c2880f3009c09a82c30096150c0518079033e311a051c027026a157431b82c30096150c0c091c1019215e40ba880510b205ec62386b9015a06ba03bc02700ee0b9c0d64077834606b4013802f0352437c09a80d701b6057410e80a300ee04ac266819d0367157408141ad833a2b9a0d1c19d1712311c0258543033f0eec60f407980f22e0a0cec1c70095061e2688af4830b18e45c44061832201820bdc72f185905d661b8b830b66308a0b2c1f100d504961d482b1229901ae16a83590299012e013804b058e01ac0eb878901624502035c027009619f423f83bf058e10441b89189203629240358a7905aa2abc1ac82fb154901ae03584ad1541025e163905f07261212025c027012e448405884fb0796066c09d804b177e30cc62282791871012e04b802701620f2c0cd813b09f6448402581c1024a2c2c57d827915fd04960e08ad082270dbc1024097951e012c04b403585aa)) (q (ReplayFast.packedGroup 6 0x5402185b31739015600a8027046e0efc0239019009b1d7c28f88270b6a012634b804e808b01148ce402f802a009c8038033007201240df802f037e2bec00a8541003a1b0c01384590ab615e4402885900c606fc0128ad104ae01d45864049809200cc01c8015004e401c00e8a25002a009c8038025003a172436184590ab6150451689c309da060c23b80550099012601c8015004e0164019801d0d8611642ad85410af2201442c80290092020a02cc015003a1b0c22c80631459015635b87270cc211ea019c039151e005400e86c3004e11642ad8541004a401c03c81bf0bc600cc2bd80f900c615e402a880510b2227a019c015004e401c03c801d0d8611642e78013013a033c0194039810a00e402c8aad0abe0054013900721ce311403984d90dca15e202cc0850122016403b8091810a00e454790110276411c04581bf01e2009400a8027200e178c048808701da139c04e80fd030a0b3c7e2409d804a00540514091802a04fc5704087802a15ec0134085810a00de01b89ac810b021401b8a3a810b01dc03c4083802a0c6203cc037142900e60128c9300f206fc078802500720db41998a4a807301dc01c4079802a00740128a3f1362286403bc0150b86009a03ac4c108fd01562bd82330796062402a8ac902960d8442d80010d4d01ce00a8527004d01561608046806700cc5c580631705013e0b18bc2808700946404029802a00740144039804a311a014ca3d004b00a435e8015008600e401283fb002606a40c6820706de04e46544025802a0074012810d009d010e00a801d0052009400a80550086009c014857b0025010e01480250085015608381c7038a27c2021c04313e206fc5644043838207244db4029804a0054014804303c6009400a802906720152031c55b002a119202ac025151e010e00a801d00aa010a02ec2bb1575010e0868015003a015401285490ab600540139007225e117407c84ed08ca15e407988070e0e010a02ac3fb0ade0b9435e8015004e15ec143404f8b9e2852026c07f0093095c4fc4025a24e009201bc0150039009601380158dfa009402e804d0bb200546df8036802b0174026801500921c0c1b6404d809e009437e804d00aa0d146ef8ad080ab01cc02e8015039217d2026c0250dfa018c02a816d067a3a04337851f02260dbc0ac8681009a004c06381a90412038c07085c1028e12c202ac07303920152031c05d002a018c2fa4073809e017401286fd009201cc1a28ddf159101ce024804f00ba009400a807715ce004c09c836f0af605cc0d4404980ba2a3c0e2804880c70714042404980ba0122027c1bf00c601740274063837e069402e80150bea01546ef899c80c3060c235405d80ba018410880150666026a030c05d0dfa018403180530b95018e00a8061037e16e2030c44f00bb018402e8333004a2b42030c05500ba00940e78ad1084a078202ec1bf00ab009400a89f8804b01540e480248087188c329865d024d0096021802500c21ab42c086fd0bb2017427682430bb6015461481c5010e188c8b1865d0c164044823813b01160962030c02500860184351823f0bb20b9400a86fd00aa018c043916301260b3415e9047116a07240768c47171213642254063838a0152030c1bf00a90176021802518661c0c640405580860094027c0150d51010e00a86fd008601543cc804f221d015602a804300b306fc0e283331491015602183c3002a1bf41b88333138606ec887841b135a013e394919e8087009400a86fd0b720dc402190f3037e172a021c025002a16e40e2845e804b013c0df81c90086009402a803d15cd015602781c503920094547404f8086005437e804f0382071c4e183451359013e0128049802a2852021c0250d7a0b9400a86fd0bea15dc0e481bf038a0e64042856f092e031c1fd8d0d0352015c0218ef90c8618ac0488059057213ac7e1404383160f2c031830300ba1432012c0430666005437e8043018e34340d480c90aee18c421282cb0092443c1d383bf0552013c0e2806100aa29a452c86b705aa0f74012404f809e06044d64061838a2ab202ac1c508fd013e4ea8a3b141227a435b82d51045013600a809a808700540738116805f137457a40238e92008a012c0cf04620abc280851480470d642474015809e008c01284470dfa15dc2108333005e1e2430f8243154a079c00a81bb01a22b340ef8ab8805f1bf4011804f004a111c2bb833306c61084876910f06e20b1c0218aa503762bc455c8ad715f200bc56640438676411c02181ff023e046c105402580c2013c1f786fd221e0dc48c8841b0712013437e804f058a0fbc68a8023058e1e242bb805501f60094100860480c3013c01180e7044e015655281bb15fd013e02780230b0201540308bdd1bbe01ca02ac0230b02013c37e806100aa01ce0e38aa480ab01cc2aa862322c61ba45d0833b0cba169c5b08055181d01860118c38809f008c0bb8705190d00be1d881df0105008e37e802f064a008a01bd185177d008e03a8037009e021c2ec802f00c2071c173807900462efa03ac037009e021c0e38c33005e00dc027808700c205e40e38bf305aa311c33d83e1087e054c1ac8074810f2abc3818a8e80ef09ec5df404f805e1bf4192802f053e01840274075a09e1f72027c02f006e1bf414f832514920704547404d86ca) (ReplayFast.packedGroup 6 0xf1c097405d87f208cc0b580b107960174480407d804e00d203dc039004206e400e401380263e1a03cc01304e1000e009800280a3004c0284075802643fa039c01320dd01c60098c5e80cb004c6424063802631aa030c0131829017e0098c5280bb08cc8349030809f004c32c404384fe1e6a01ec013005630fa017c1550e9a1e34027402b80260144646801304c2004c0158aab190a004c5f08013169230541ab80131692305416a856321be054c629844d18f613b415390ab0f0100ae0098051191a004c0288aab190a2f8432684a518f500860098aaa802b004c04c40098afa001e00a800700120fac80f805f06d6464428f802102fa4032010c015000e002402f83228013004c003801506de00240178021203e147c01583f7201a05cc09c80988043004c0178021000e0dbc00a89d3005629c48c383f7203e288c045851f08de40340b9865d2172133c50d402b800e0054017809e8043004c004800705ca005401e8a3714e20fdc80f8c6d18fa147c03e846f09a640340a980c918aa0412004c2a5000f004c5f080130042005400383c107d600ac200804306e2039c8b482bf0dfa00d402e80090aa6056c09d807f06b2048463d400980260aa4361862b20de077c6d7800906b22ffa02ec013076a2ccc5ad8b690cc2151c03b4043800e00541f5879900a900ae00a8527000d008600a800707820ca4023901908020aa401a802b00860174826881101521a5c010405d80261bf40ef8daf0d8638ac3158c5f03be19843508f908087004c1948b648057004c00383631919009e009802a800f004c021801d004e00d4009801500ba001c182405d80260054038857b006221f4635404fa15a3bf419540438dfa00ac01a403180262d92013c01300861b7c0138099146d009e00e8043002a013c0178093002600d401586fd004e01740188ad8805f004c00a857b005d013e0098015041a00be017801c8087004c646801505c6009200ac03300260054021804f00c205045f0406181ce064401a8025002600ac37e8b0508fe032c3b2405580263232027c043009e01841b78a71230e029c80f808b0a3e14ec664807300ea0154031865d19d21cb2031c3af056a0194380806300ef35343664055802629c402a8c4280eb004c5098a391446274c380875c80e7004c53882a5146e31b45b38dc71921018600a8056809f00540218057006a29c4027806100e306f401c4061802610345728c27186205542b384ed00c1013e152803c808700540218057008b095c0f9404380260054021875f1692013c28f8675203e2ef41eb80448087004c00a8057078e052c22a81b50cba00f4021807314e201c40de8af309562c22038c013002a015c1e3814b08aa19740da803d008601cc80f853b14e22b946218071184d01ce0098a13147228ac1d787010a8e09143664043878e052c1b482db10b6062427f918714e2020201ec013160e00f4021405780262f82022c01313ee2f8c2b280cf0c721bbc43087790e3e103c4538bd3164d010e0098c41054a2ef201ec1bd146d0056009803d008601145c3807316f200545d387010a6621744268727173500560098043008a2e1c17289e7007a005414b8b1b1736004c15d86b70cc2151c02b8b931b261c6c1c0876280e7004c00a803d0d86011402189e716920262022c013008600f400a83ed1736039c5d3804516f245a437e8128808b0f0400a8045203101960098c6f1b4e2da2027c75f0a3e0da48e0816307e6013a031c01317fe20c4599404f809e0d340328389216e0682021c013007a1b0c00a804307fa018c04c8a3480c7004c5a4803500560ad403f86fd1be631ea021c013007a1b0c00a8191008600d404c802b0dfa011423f80250a66217402cc84d009b1c9c01440458782406c02691c08087004c0738c3e807b004c5d18035002a010c01e801300561bf41eb8f87004a159437688650f5a049201ec015002600f464640438026011464680130666010c6214055984e371c5a04043802600ac37e80430e6e2d02021c013200e010a022c01301ce00f46204043891a309a00ac0150073004c5824015804e005201bc183076a1adc16a8385215900560098b0500262e8c0098015006a032c01586fd003a00a4393884b0e9a42b460a801307c6032c2b3802b0dfa13b4393884b0e9a06ac0a98161008e0dc48ce817f0d2e07341a74035802628d2019c013174500560098015005f2c14013c013037a28d200ac013003a00546468013078216440134029802631ea013c01313ce27043869019071e281a00ac01d004e005400e402781ce324a012c013191d00760098c3e802b039c00985911471004e00981c9038e00dc00981c9002a007401381c1004a15ec4e140258026072400a801d038e00a44d68015003a004c0e480250c8e009c519855b200e271432780b900f6128a014c013039200a2009c015004e00cc01a8015003a00bc0e28a330072004c2528a2c806b00d401740338a4e00ca01cc02f0066005401a81c5003a0ccc51d4035802a00740c8809a806700bc00a801d067100be00a80270066149c01c802f006a13640218015023a005400e86c308b2156c2a0807a8087005400e8025026100d601b802f8066005400e80390d86009c22c80250606401c0178087046e004c0648045027609e402a80431722319401a8bfc8087))) (q (q (ReplayFast.packedGroup 6 0x360288143053e01bc063823d00e61d2a005c01d05ca0644015400788220006032800d006a001c005804f00020094032800d000e002c019800900c200d401386fd0a6621743a180211d6e3dbc02b8031011e3a3c014400b80ca00340038035004e002c02a870d009d002e0128065001a001c08b800900c200d401386fd0a66217401081810d86005400582a90025002e00480612036363c1df800a8027003401a80270dfa01940048061004a14cc43087790385003601280650012018400980190dfa0034000800300a6007a00cc013001e01940048061004a14cc42e884d003200cc8b3804d00ad00660098065004a002403080190062016c1f6801f871e00e200cc00900c20094032853310c21de442e884d0e86004c007856507c21ae411883b90ec2018c3c480210302153c4608f2f0e2e16dc309860f0cba0b4c16c82d700ae0ef4189813b032a00a40468247012a13b400f843b050612fc1424013801e014401280650aca0024030867b07c21ae400e864d075e453c42e886110ca1de43d68019006600b401880a504620ab43b0830100ae018c538802103021c5c009831c805b0064028864d0e1e007402080ed00260bd47e6401980a2193401280650012018400e801900421c3c0dc8039087e3d5c02f844d06b63f5a00cc5650012018433d914f10ba213400782dd0062005c3b080570036018a00bc04d001d003602886fd221e1932005c0570b6e00c2004c36900121bf4013803500a2003c00580570006107c00e864d007a101c204868720e6432401486e90cc203bc7de803b005a1242005c027006a0da4391807f016e01ea004c009001600340228066801b00d416d8369022e013c5a48467002e3d1c01281ef0cea0aa4697800080170da403f80b7007201ec00c87231e8e19f43858033055200c42b680248013015c004800f00061adc00680290a8e1c9c425800b0286401c01c806300ca060c1e6400b801e00a4393884b0ee621643a68047003a0ed435b8369006201241fa8b490072060c1ec804b00660ab411880d30016039439c404b969200e41ec8031001e00a42a383b500a20da4066807300950126023801d00a20da4012870f199a00cc06680730c5600ea006c0570012003c1da86b700060da401081810a9e00f433e8411003200c4012803301da004c1f28ccd10ba1d0c426909b11823cbc17782eb032a091c7dd400980ae00d4013806d07fa1c2c00680250012008408b91c1019201c4018832900660acc2d681ef009101c60478317005101b601a80598012013a016c0cd00e5006600c8367058a1f0200cc36723120f0c02a806d00320c6c0124019858a107c0369189071600641f88389069a054c85f80c9005a1bf401c83e700b21d3a016c02d00ad01b6162841f058a0fc48c4838906960d3414d806d01120bdc0af83c5024501b6162918907860efc3158073005a0fc41c4834b0536084c355806d00e23d6c1148f8a80e3088c10d8fc680db3ee47ee821f1ecd019e003854880b740e4020c00309f6014402d82c3058e01c403380410c9a03ac03d404186de007402f807b00ca01b42268fd70c120102038c00306de13ec02882c70e1e1a84654807b0352035c2c3406786de019c038805e80cf01dc1b780510c9a03a400e803300be0194030844d06b607c403381711d923cc41128f6080cf01947ab806721aa3cf40aa803880ef0dbc02880770c9a03a400e803300be0194030844d06b607c47ea90d51f3d01de00e806d1fbd01c606a825f1e62226c184406d80f60d6c05b806080b704540eb82c700a2016c32681a900f5016e001811503ae0b0c163807b008302dc0d48061001e00740198065004a00fe1d781d880771d2c32d400f80a20152006c01d0e1a0152000c03f00660b0400780310002009c37e82c505820fac154807500ae01546d78063001a018401d81170132058c30584e9008100ee162800708b1003602a80270dfa0d6400685530052056c008c13b0241003602a80270dfa008402d80288003009c37e801100020b141608055077200340398a710042045c047814f0b5e018401d870b004900ee2a7853300ee217432e874309320c52006c055004e1bf40088001058a003401d80610e1601b401280211182212c6a585ae80db1a84036403f8122003e007803280770fac1de82db02d20c42008c2c500f90006162807d05820004317902f20b22b3c007802708261004018802100ae023c008813d005100467788eef045a3a8a007c2c500690006162803501260b1416082a90002003c08b81dd0062022c02a80270dfa36bc53883b900e601c412785472301003e00082c5230e045a000c09300760ef41608667058a0fac007808101060004008803f107a23a405e858b0b1a06a411c818f0c822b0a041c4e90951020603980c30102139c0418f011fb23e2480b80f50b163fe47938203042e3e9a049c0f700770fac1de841b0dfa00ec085819b0582182c0ee82c50552024c04cc031006a0154010808f0e8e2302049c2c1032502463868026810f1a9c002838c810b3c8c0d38f40810703c427380810106040478040839d4a042476e400f801e002203ec41500f9003e007808302ad003e00780a101560872041c00f02221222007c3ed0782066c0d0851f1b2e06c406b8149001d0206269806280ff0b6c8c3814b09f6) (ReplayFast.packedGroup 5 0x2e005800f0d6e01440008355001201841b8836f003a015c00183d5075e004c326829f07f20194015803905ba00c403a80150cc200a200ac18305aa3db4087822f005e1e02009c00106de0dc400e800b00560036000836f00ae0dc400e800900c20b7401882b7002e4084060400b81da002c2f38675006618c4000800900c20dc41b78057000600f40118031079602c42f7400b80021abc0198497000f00e403280d300020024030836f02ca015a002c065001e001400e83af001601e40049131231e000419f8007105e00e401981ef0d6e0d54030836f00ae000c16a806b00860212005c00900c2001c14f803907be07bc000835500ca002c006836f00ae0b54195878f109a005a006c6fd00ca002c0038051000200241b8836f061a0074001803d00ba3d2c018915700ea0adc799400783de01440008355001201840128065000e002c0a883710c99002e004806102a6055421f8038800f0094032800900c2003c0288033000a0074326803e800b0dc4000c005001a00cc00a8013051e001c01a800b003a000414f803907f2000c35e81b9004206240a583c7230e05fc0508069010d00560058005000e00d4006803300020a7c001811b230e01ea009c00b000a001c01a800d0066000414f807b0082000c028801b230e01cc3158f4f21420312006c00b000e00d4002804104e60b22005c005000e00d4001844f0001001e00080270e16002a002c007000a002e0788058800b00d4003800500f6002c003801d0002002403083fb053e15bc86f88db14ca00ca005c0070002002c14f80788017001c03d8005800a015c0288007003a13ec00d91870052018c039862b0156017c22284351f82100c7e94005800e007400783af0d6e002403083d500020b541ab800b0042001437e80110062005c42588570f5a0c0401983f9053e00e40c1800c800b001c0058021003a00240308357000200147df801100620ab40198013053e00e2009c007003a00240308357001600840028011006238947df801300010046007800900c202c41e5819b002200a2009c00900c20d5c16a800f075e1adc1ea82ad002e00cc42583f9001b1ce4032822f005d0016003801d081200240308001000e00740058021001a00e4028801300ca055416e803106ae0b940078f3f000a005401d86c500e63ef4059912b1c250056003801d001201841ab82e5001e014429b8029156e19847de40138002001c00e800b0042003401c803303060024030835705aa0b9400783d501a6004c0328037029a102413e8fba802700cc0078051001201841ea8631002600c405883cb0bde1244342860080270ebc35b82ad1a6d)) (q (ReplayFast.packedGroup 2 0x24030800f076a002c35b8051006208c41568df30dfa193406380df0071000e007866105ba004c0048061000a002c1728003054200e41ef818305ba003c1da82d50d6e0144000835500ea00347b686fd0c9a08bc1fc830d1201004e00786610a8e0ed4004806105aa0b94028800106aa1e2403a80730bf9) (q (ReplayFast.packedGroup 1 0xdc40368005000600041b8803c800b0dbc00040038002000c1b78056800700a400083550006004c04b86fd0021000e0018033000a050c0034005803a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31123 : (runProg 6 (evenMask 217) (s31123,get4 s31123 0) p31123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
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
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h56 h76 h80 h103 h108 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31123 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7833,(R u1 Z6 1)⟩,⟨(R Z985 u84 84),(R Z4839 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u16 Z1616 16),(R (R Z5676 u56 56) u120 120),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u113 Z2713 113),Z6488,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4015,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1167,Z5129,Z1167,Z1167⟩,⟨Z1931,(R (R (R Z5849 u56 56) u106 106) u120 120),Z1931,Z1931⟩,⟨(R u124 Z3026 124),Z6658,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4382 u100 100),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1333,(R Z5301 u107 107),Z1333,Z1333⟩,⟨Z2209,Z6080,Z2209,Z2209⟩,⟨Z3268,Z7011,Z3268,Z3268⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1480 29),Z5533,(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2494 49),Z6280,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3563,Z7540,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1003 20),(R Z4869 u106 106),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1658 u80 80),(R Z5715 u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2778,Z6526,Z2778,Z2778⟩⟩,⟨⟨Z275,Z4148,Z275,Z275⟩,⟨Z1197,(R (R (R Z5174 u56 56) u106 106) u120 120),Z1197,Z1197⟩,⟨Z1967,Z5962,Z1967,Z1967⟩,⟨(R u124 (R u108 Z3090 108) 124),Z6708,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z398,(R Z4451 u112 112),Z398,Z398⟩,⟨Z1368,Z5432,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u80 80),Z4754,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1497 93),(R (R (R Z5573 u56 56) u107 107) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z6384,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3595,Z7583,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3856,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,Z5058,Z1105,Z1105⟩,⟨Z1757,(R Z5745 u112 112),Z1757,Z1757⟩,⟨(R (R Z2834 u103 103) u120 120),Z6556,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z296,Z4220,Z296,Z296⟩,⟨Z1229,Z5226,Z1229,Z1229⟩,⟨(R u39 Z1996 39),Z5998,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6817,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4532 u107 107),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1395,(R Z5459 u112 112),Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z6168,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3451,Z7339,Z3451,Z3451⟩⟩,⟨⟨(R u16 Z787 16),(R Z4779 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1529 93),Z5607,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),Z6416,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3647,Z7647,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1133,Z5104,Z1133,Z1133⟩,⟨Z1824,(R (R (R Z5798 u56 56) u106 106) u120 120),Z1824,Z1824⟩,⟨Z2965,Z6596,Z2965,Z2965⟩⟩,⟨⟨Z340,Z4319,Z340,Z340⟩,⟨(R u93 Z1293 93),Z5259,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2056 u56 56),Z6032,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3216,Z6869,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4608 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z5495 u56 56) u107 107) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2386 45),Z6228,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3500,Z7513,Z3500,Z3500⟩⟩,⟨⟨Z926,(R Z4816 u100 100),Z926,Z926⟩,⟨(R u29 Z1566 29),(R (R (R Z5643 u56 56) u112 112) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2603 113),Z6452,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,Z7726,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z991 20),(R (R Z4845 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u16 Z1626 16),(R (R (R Z5689 u56 56) u106 106) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2731,Z6496,Z2731,Z2731⟩⟩,⟨⟨Z244,(R Z4031 u112 112),Z244,Z244⟩,⟨Z1172,Z5139,Z1172,Z1172⟩,⟨Z1940,(R (R (R Z5859 u56 56) u107 107) u120 120),Z1940,Z1940⟩,⟨(R u124 Z3034 124),Z6666,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4402 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1348,(R Z5306 u112 112),Z1348,Z1348⟩,⟨Z2215,Z6088,Z2215,Z2215⟩,⟨Z3294,Z7039,Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4706 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),(R (R Z5538 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6353,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3569,Z7545,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3816,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1007 20),Z4875,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5721 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2783 u120 120),Z6533,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z282,(R Z4170 u112 112),Z282,Z282⟩,⟨Z1201,(R Z5182 u107 107),Z1201,Z1201⟩,⟨Z1973,Z5974,Z1973,Z1973⟩,⟨(R u124 (R u108 Z3094 108) 124),Z6793,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4479,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1380,(R (R Z5439 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u109 Z2318 109),Z6132,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,Z7166,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z730 16),Z4759,(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u29 Z1501 29),(R (R Z5582 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6398,Z2522,Z2522⟩,⟨Z3615,Z7618,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨Z1114,(R (R Z5069 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R Z1762 u100 100) u106 106),Z5752,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6566,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R Z4235 u112 112),Z300,Z300⟩,⟨(R (R Z1249 u84 84) u120 120),Z5236,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u39 Z2002 39),Z6010,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z3176,Z6830,Z3176,Z3176⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4538 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1407,(R Z5464 u100 100),Z1407,Z1407⟩,⟨(R u45 Z2336 45),Z6186,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z797 16),Z4800,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1533 93),(R (R Z5612 u100 100) u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2575,Z6428,Z2575,Z2575⟩,⟨Z3672,Z7677,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5111 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1834,(R Z5806 u107 107),Z1834,Z1834⟩,⟨(R u124 Z2973 124),Z6608,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z349 u103 103),Z4334,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1310,Z5266,Z1310,Z1310⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z6050,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,⟨Z3233,Z6887,Z3233,Z3233⟩⟩,⟨⟨Z555,(R (R Z4656 u106 106) u112 112),Z555,Z555⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z5502 u112 112),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6238,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3528,Z7518,Z3528,Z3528⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4822 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1580 93),Z5652,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2613 113),Z6460,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,Z7742,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z995 20),(R Z4852 u106 106),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1645,(R Z5696 u107 107),Z1645,Z1645⟩,⟨Z2744,Z6504,Z2744,Z2744⟩⟩,⟨⟨Z262,Z4043,Z262,Z262⟩,⟨Z1178,Z5146,Z1178,Z1178⟩,⟨Z1948,(R Z5868 u112 112),Z1948,Z1948⟩,⟨(R u124 Z3080 124),Z6676,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z382,(R (R Z4408 u56 56) u120 120),Z382,Z382⟩,⟨Z1355,Z5419,Z1355,Z1355⟩,⟨(R u45 Z2302 45),Z6108,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3317,Z7084,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4715 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1489 93),(R Z5552 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6359,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7558,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1044 29),(R Z4888 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5733 u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,Z6538,Z2787,Z2787⟩⟩,⟨⟨Z287,(R (R Z4176 u56 56) u120 120),Z287,Z287⟩,⟨(R u20 Z1206 20),Z5192,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1978 39),Z5982,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6800,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4498 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,(R Z5447 u106 106),Z1384,Z1384⟩,⟨(R u109 Z2323 109),Z6140,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩,⟨⟨(R Z773 u80 80),Z4767,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5593 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6404,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,Z7628,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1119,Z5091,Z1119,Z1119⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R (R Z5775 u56 56) u100 100) u107 107) u120 120),(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2921 113),Z6578,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z4239 u56 56) u120 120),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5243 u56 56) u120 120),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u39 Z2032 39),Z6017,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3183,Z6838,Z3183,Z3183⟩⟩,⟨⟨(R Z510 u106 106),Z4551,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1411,(R Z5476 u112 112),Z1411,Z1411⟩,⟨(R u109 Z2363 109),Z6200,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3463,Z7500,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1552,(R Z5619 u107 107),Z1552,Z1552⟩,⟨(R u49 Z2579 49),Z6436,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3679,Z7691,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,⟨Z1146,(R Z5117 u100 100),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5812 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 Z2987 124),Z6617,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z353,(R Z4351 u112 112),Z353,Z353⟩,⟨Z1321,(R Z5279 u107 107),Z1321,Z1321⟩,⟨Z2154,Z6060,Z2154,Z2154⟩,⟨Z3242,Z6911,Z3242,Z3242⟩⟩,⟨⟨(R u76 Z599 76),(R Z4668 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u124 (R u76 Z1458 76) 124),(R (R Z5517 u56 56) u120 120),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),Z6250,(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,⟨Z3534,Z7525,Z3534,Z3534⟩⟩,⟨⟨(R u20 Z941 20),Z4827,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u93 Z1590 93),(R Z5658 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2617 113),Z6472,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3721,Z7770,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z4858,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1654,(R (R Z5703 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2757 u56 56),Z6516,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z268,Z4124,Z268,Z268⟩,⟨Z1190,(R Z5159 u107 107),Z1190,Z1190⟩,⟨Z1960,Z5954,Z1960,Z1960⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6688,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z389,Z4435,Z389,Z389⟩,⟨Z1359,(R Z5425 u107 107),Z1359,Z1359⟩,⟨(R u45 Z2308 45),Z6118,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩,⟨⟨Z715,(R (R Z4720 u56 56) u120 120),Z715,Z715⟩,⟨(R u93 Z1493 93),(R (R Z5566 u106 106) u107 107),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6368,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3848,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),(R Z4897 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1730,(R (R (R Z5739 u56 56) u107 107) u120 120),Z1730,Z1730⟩,⟨(R u39 Z2807 39),Z6548,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z291,Z4210,Z291,Z291⟩,⟨(R u20 Z1213 20),(R Z5216 u107 107),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1987 39),Z5990,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6807,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z455,Z4520,Z455,Z455⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨(R u109 Z2328 109),Z6152,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3422,Z7312,Z3422,Z3422⟩⟩,⟨⟨(R u16 Z780 16),Z4772,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1509 29),(R Z5601 u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),Z6409,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3639,Z7638,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1124,(R (R Z5098 u56 56) u120 120),Z1124,Z1124⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5785 u56 56) u100 100) u120 120),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2934 113),Z6586,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z329,Z4252,Z329,Z329⟩,⟨(R u29 Z1267 29),(R Z5253 u112 112),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2039 39),Z6024,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z3207,Z6855,Z3207,Z3207⟩⟩,⟨⟨(R Z534 u12 12),(R Z4595 u106 106),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u20 Z1415 20),(R (R Z5488 u106 106) u107 107),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2382,Z6212,Z2382,Z2382⟩,⟨Z3470,Z7506,Z3470,Z3470⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4812,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1556 29),(R (R (R Z5634 u56 56) u106 106) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),Z6444,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3686,Z7707,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4006,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1158,(R (R Z5123 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1924,(R (R Z5841 u106 106) u107 107),Z1924,Z1924⟩,⟨Z3016,Z6625,Z3016,Z3016⟩⟩,⟨⟨Z357,Z4363,Z357,Z357⟩,⟨Z1328,(R (R Z5292 u106 106) u107 107),Z1328,Z1328⟩,⟨(R Z2159 u44 44),Z6068,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3261,Z6953,Z3261,Z3261⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z4680 u56 56) u107 107) u120 120),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u29 Z1474 29),(R Z5527 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2456 u44 44),Z6270,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩,⟨⟨Z979,(R (R Z4834 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1594 93),(R (R Z5666 u100 100) u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2677 u84 84) u100 100) u120 120),Z6480,(R (R (R Z2677 u84 84) u100 100) u120 120),(R (R (R Z2677 u84 84) u100 100) u120 120)⟩,⟨Z3735,Z7803,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7845,(R u1 Z8 1)⟩,⟨(R Z986 u84 84),Z4840,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u16 Z1623 16),Z5678,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2714 113),Z6492,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1169,(R Z5132 u107 107),Z1169,Z1169⟩,⟨Z1934,(R Z5852 u106 106),Z1934,Z1934⟩,⟨(R u124 Z3029 124),Z6660,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z365,Z4387,Z365,Z365⟩,⟨Z1335,(R Z5302 u107 107),Z1335,Z1335⟩,⟨(R Z2210 u44 44),Z6082,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3274,Z7012,Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1481 29),(R Z5535 u106 106),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2495 49),Z6292,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3564,Z7542,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u20 Z1004 20),(R Z4871 u112 112),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5718 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨Z276,Z4156,Z276,Z276⟩,⟨Z1198,(R Z5176 u106 106),Z1198,Z1198⟩,⟨Z1969,Z5964,Z1969,Z1969⟩,⟨(R u124 Z3091 124),Z6714,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4454 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1369,(R Z5436 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2315 109),Z6128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3339,Z7114,Z3339,Z3339⟩⟩,⟨⟨Z722,Z4755,Z722,Z722⟩,⟨(R u93 Z1498 93),(R (R (R Z5577 u56 56) u112 112) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z6386,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3596,Z7584,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3857,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5059,Z1107,Z1107⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5746 u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2835 u120 120),Z6557,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z297,(R Z4227 u106 106),Z297,Z297⟩,⟨Z1230,(R Z5230 u112 112),Z1230,Z1230⟩,⟨(R u39 Z1998 39),Z6000,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z3158,Z6818,Z3158,Z3158⟩⟩,⟨⟨(R Z483 u12 12),(R Z4534 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1396,(R (R Z5460 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z6178,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z4780 u56 56) u120 120),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u93 Z1530 93),(R Z5608 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3649,Z7662,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z5106,Z1134,Z1134⟩,⟨Z1828,(R Z5800 u106 106),Z1828,Z1828⟩,⟨Z2966,Z6599,Z2966,Z2966⟩⟩,⟨⟨Z343,Z4323,Z343,Z343⟩,⟨Z1304,(R Z5261 u106 106),Z1304,Z1304⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),Z6034,(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,⟨Z3228,Z6873,Z3228,Z3228⟩⟩,⟨⟨(R u76 Z544 76),Z4615,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u124 Z1443 124),(R Z5498 u107 107),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6230,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩,⟨⟨Z927,Z4817,Z927,Z927⟩,⟨(R u29 Z1567 29),(R Z5646 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2604 113),Z6454,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,Z7729,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z992 20),Z4847,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1628,(R Z5691 u106 106),Z1628,Z1628⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨Z247,(R (R Z4034 u56 56) u120 120),Z247,Z247⟩,⟨Z1173,(R Z5141 u106 106),Z1173,Z1173⟩,⟨Z1941,(R Z5862 u107 107),Z1941,Z1941⟩,⟨Z3038,Z6668,Z3038,Z3038⟩⟩,⟨⟨Z369,(R Z4403 u112 112),Z369,Z369⟩,⟨Z1349,(R (R Z5308 u56 56) u120 120),Z1349,Z1349⟩,⟨(R u45 Z2297 45),Z6089,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3297 124),Z7054,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4707 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5540,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6354,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3570,Z7552,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3817,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),(R (R Z4884 u106 106) u112 112),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5723,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2784 u120 120),Z6534,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z284,(R Z4172 u112 112),Z284,Z284⟩,⟨(R u20 Z1202 20),(R (R (R Z5183 u56 56) u112 112) u120 120),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,Z5976,Z1974,Z1974⟩,⟨(R u124 (R u108 Z3095 108) 124),Z6794,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4487 u106 106),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1381,Z5442,Z1381,Z1381⟩,⟨(R u109 Z2319 109),Z6134,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z7205,Z3372,Z3372⟩⟩,⟨⟨Z750,(R Z4761 u106 106),Z750,Z750⟩,⟨(R u29 Z1502 29),(R (R Z5583 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6400,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3618,Z7619,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨Z1116,Z5072,Z1116,Z1116⟩,⟨Z1765,(R (R Z5755 u100 100) u107 107),Z1765,Z1765⟩,⟨(R Z2839 u103 103),Z6568,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z308,(R Z4236 u112 112),Z308,Z308⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5237 u100 100),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u39 Z2003 39),Z6012,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z3180,Z6831,Z3180,Z3180⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4539 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1408,(R (R (R Z5469 u56 56) u100 100) u120 120),Z1408,Z1408⟩,⟨(R u45 Z2337 45),Z6190,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,Z7493,Z3458,Z3458⟩⟩,⟨⟨(R u16 (R Z798 u12 12) 16),Z4801,(R u16 (R Z798 u12 12) 16),(R u16 (R Z798 u12 12) 16)⟩,⟨(R u93 Z1534 93),(R (R (R Z5613 u56 56) u100 100) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3674,Z7681,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,Z5114,Z1142,Z1142⟩,⟨Z1837,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1837,Z1837⟩,⟨(R u124 Z2976 124),Z6610,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z350 u103 103),Z4335,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1311,Z5267,Z1311,Z1311⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6052,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3234,Z6893,Z3234,Z3234⟩⟩,⟨⟨(R Z564 u107 107),(R (R (R Z4658 u56 56) u106 106) u120 120),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u76 Z1451 76),(R (R Z5504 u56 56) u120 120),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6242,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3530,Z7521,Z3530,Z3530⟩⟩,⟨⟨(R Z933 u84 84),Z4824,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1581 93),(R Z5653 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2614 113),Z6462,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,Z7743,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z996 20),(R Z4854 u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1647,(R Z5697 u107 107),Z1647,Z1647⟩,⟨Z2752,Z6510,Z2752,Z2752⟩⟩,⟨⟨Z263,Z4046,Z263,Z263⟩,⟨Z1180,Z5147,Z1180,Z1180⟩,⟨Z1949,(R (R Z5871 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u124 (R u108 Z3081 108) 124),Z6678,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z383,Z4415,Z383,Z383⟩,⟨Z1356,Z5420,Z1356,Z1356⟩,⟨(R u45 Z2303 45),Z6113,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3318,Z7085,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4716 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1490 93),(R Z5554 u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6362,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3577,Z7560,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4890 u56 56) u107 107) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1712,Z1712⟩,⟨(R u39 Z2801 39),Z6540,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z288,Z4195,Z288,Z288⟩,⟨(R u20 Z1207 20),Z5208,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z1981 39),Z5984,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u124 Z3100 124),Z6801,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4500 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,(R Z5449 u112 112),Z1385,Z1385⟩,⟨(R u109 Z2324 109),Z6146,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,Z7308,Z3382,Z3382⟩⟩,⟨⟨(R Z774 u80 80),Z4769,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z5594 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),Z6406,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3633,Z7629,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1120,Z5093,Z1120,Z1120⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u113 Z2927 113),Z6580,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4240 u56 56) u120 120),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1254,Z5247,Z1254,Z1254⟩,⟨(R u39 Z2034 39),Z6018,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z3201,Z6840,Z3201,Z3201⟩⟩,⟨⟨Z512,(R Z4556 u100 100),Z512,Z512⟩,⟨Z1412,(R (R Z5477 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2364 109),Z6202,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3464,Z7501,Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4808 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1553,(R Z5620 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2586 49),Z6438,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3680,Z7692,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3996,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨(R u109 Z1905 109),(R (R Z5813 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2997 u106 106),Z6618,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z354,(R (R Z4354 u56 56) u120 120),Z354,Z354⟩,⟨Z1322,(R Z5280 u112 112),Z1322,Z1322⟩,⟨Z2156,Z6062,Z2156,Z2156⟩,⟨Z3258,Z6918,Z3258,Z3258⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4671 u106 106),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u29 Z1470 29),Z5521,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u16 Z2445 16),Z6252,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3536,Z7528,Z3536,Z3536⟩⟩,⟨⟨Z953,Z4829,Z953,Z953⟩,⟨(R u93 Z1591 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2626,Z6474,Z2626,Z2626⟩,⟨Z3722,Z7771,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1000 20),(R (R Z4863 u100 100) u112 112),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1655 u80 80),(R (R Z5704 u56 56) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2768,Z6518,Z2768,Z2768⟩⟩,⟨⟨Z269,Z4132,Z269,Z269⟩,⟨Z1193,(R (R Z5161 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1962,Z5956,Z1962,Z1962⟩,⟨(R u124 Z3087 124),Z6700,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z391,(R Z4443 u106 106),Z391,Z391⟩,⟨Z1360,(R Z5426 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2310 45),Z6120,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3326,Z7091,Z3326,Z3326⟩⟩,⟨⟨(R Z718 u80 80),Z4731,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6378,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3850,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),(R (R Z4899 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1733,(R Z5741 u107 107),Z1733,Z1733⟩,⟨(R Z2809 u56 56),Z6550,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z293,Z4211,Z293,Z293⟩,⟨Z1215,(R (R Z5218 u56 56) u120 120),Z1215,Z1215⟩,⟨(R u39 Z1989 39),Z5992,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6810,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z459,(R Z4527 u106 106),Z459,Z459⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨Z2329,Z6154,Z2329,Z2329⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩,⟨⟨(R u16 Z781 16),Z4773,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1510 29),(R Z5602 u107 107),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3641,Z7639,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,Z5100,Z1127,Z1127⟩,⟨Z1819,(R Z5788 u100 100),Z1819,Z1819⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨Z331,Z4314,Z331,Z331⟩,⟨(R u93 Z1281 93),(R (R Z5254 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,Z6026,Z2041,Z2041⟩,⟨Z3208,Z6857,Z3208,Z3208⟩⟩,⟨⟨(R Z536 u12 12),(R Z4596 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u20 Z1418 20),(R (R Z5489 u106 106) u112 112),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2383 45),Z6214,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3471,Z7507,Z3471,Z3471⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4813,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R Z5636 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),Z6446,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3688,Z7711,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4007,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,Z5125,Z1160,Z1160⟩,⟨Z1925,(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),Z1925,Z1925⟩,⟨Z3018,Z6628,Z3018,Z3018⟩⟩,⟨⟨(R u16 Z358 16),Z4367,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1329,(R (R (R Z5294 u56 56) u106 106) u120 120),Z1329,Z1329⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨Z3263,Z6963,Z3263,Z3263⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4687 u107 107),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u29 Z1475 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2490 49),Z6272,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3542,Z7534,Z3542,Z3542⟩⟩,⟨⟨Z980,Z4836,Z980,Z980⟩,⟨(R u93 Z1595 93),(R (R (R Z5668 u56 56) u100 100) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2681,Z6482,Z2681,Z2681⟩,⟨Z3737,Z7804,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z988,(R Z4842 u106 106),Z988,Z988⟩,⟨Z1624,Z5679,Z1624,Z1624⟩,⟨(R u113 Z2719 113),Z6493,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4023 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1170,(R (R Z5134 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1936,(R (R (R (R Z5853 u56 56) u107 107) u112 112) u120 120),Z1936,Z1936⟩,⟨(R u124 Z3030 124),Z6662,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z366,(R Z4395 u106 106),Z366,Z366⟩,⟨Z1343,(R (R (R Z5303 u56 56) u112 112) u120 120),Z1343,Z1343⟩,⟨(R Z2211 u44 44),Z6084,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3280,Z7015,Z3280,Z3280⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1483 29),(R Z5536 u107 107),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2496 49),Z6350,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3566,Z7543,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),(R (R Z4872 u56 56) u120 120),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5719 u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2781 u120 120),Z6529,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z277,(R Z4164 u106 106),Z277,Z277⟩,⟨Z1199,(R (R (R Z5179 u56 56) u107 107) u120 120),Z1199,Z1199⟩,⟨Z1971,Z5966,Z1971,Z1971⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6726,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4456 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1370,(R Z5437 u107 107),Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z6130,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3351,Z7137,Z3351,Z3351⟩⟩,⟨⟨Z724,Z4756,Z724,Z724⟩,⟨(R u93 Z1499 93),(R Z5579 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z6388,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3613,Z7587,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5062,Z1108,Z1108⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5748 u56 56) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6560,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z298,(R Z4228 u106 106),Z298,Z298⟩,⟨Z1235,(R (R Z5231 u56 56) u120 120),Z1235,Z1235⟩,⟨(R u39 Z1999 39),Z6006,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z3169,Z6823,Z3169,Z3169⟩⟩,⟨⟨(R u76 Z486 76),(R Z4535 u112 112),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1402,Z5462,Z1402,Z1402⟩,⟨(R u45 Z2334 45),Z6182,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u16 Z792 16),Z4782,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u93 Z1531 93),(R (R Z5610 u100 100) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6420,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3651,Z7663,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,(R Z5108 u106 106),Z1135,Z1135⟩,⟨Z1830,(R Z5801 u106 106),Z1830,Z1830⟩,⟨(R Z2967 u60 60),Z6600,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z347,Z4327,Z347,Z347⟩,⟨Z1307,(R Z5263 u112 112),Z1307,Z1307⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6037,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨Z3229,Z6874,Z3229,Z3229⟩⟩,⟨⟨(R u76 Z546 76),Z4619,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1445 76),(R (R (R Z5499 u56 56) u112 112) u120 120),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2394 45),Z6231,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3506,Z7516,Z3506,Z3506⟩⟩,⟨⟨(R Z930 u84 84),(R Z4819 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u29 Z1568 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2605 113),Z6456,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3712,Z7733,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z993 20),Z4848,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1641,(R Z5692 u106 106),Z1641,Z1641⟩,⟨Z2742,Z6500,Z2742,Z2742⟩⟩,⟨⟨Z255,(R (R Z4035 u56 56) u120 120),Z255,Z255⟩,⟨Z1174,(R Z5142 u107 107),Z1174,Z1174⟩,⟨Z1943,(R (R (R Z5864 u56 56) u112 112) u120 120),Z1943,Z1943⟩,⟨(R Z3051 u107 107),Z6672,(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4406 u56 56) u120 120),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1353,(R (R Z5309 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2300 45),Z6090,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3303 124),Z7082,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4713 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5541,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6356,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7556,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1009 20),(R (R (R Z4885 u56 56) u106 106) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5724,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2785,Z6535,Z2785,Z2785⟩⟩,⟨⟨Z285,(R (R Z4174 u56 56) u120 120),Z285,Z285⟩,⟨Z1203,(R (R Z5188 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1975,Z5978,Z1975,Z1975⟩,⟨(R u124 Z3096 124),Z6795,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4494 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1382,Z5443,Z1382,Z1382⟩,⟨(R u109 Z2320 109),Z6136,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z7206,Z3373,Z3373⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4764 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1503 29),Z5587,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6401,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3619,Z7622,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1117,Z5089,Z1117,Z1117⟩,⟨(R u39 Z1770 39),(R (R (R Z5757 u56 56) u100 100) u120 120),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2893,Z6570,Z2893,Z2893⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4237 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1251 u120 120),(R Z5241 u107 107),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2030,Z6014,Z2030,Z2030⟩,⟨Z3181,Z6833,Z3181,Z3181⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4540 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1409,(R Z5474 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2338 45),Z6194,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,Z7495,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R Z799 u12 12) 16),Z4802,(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,⟨(R u93 Z1535 93),(R Z5616 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),Z6432,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3675,Z7684,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z5115,Z1143,Z1143⟩,⟨Z1871,(R Z5809 u112 112),Z1871,Z1871⟩,⟨(R u124 Z2983 124),Z6612,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4336,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1316,(R (R (R Z5273 u56 56) u100 100) u120 120),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z6054,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3235,Z6900,Z3235,Z3235⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u124 Z1452 124),(R (R Z5505 u56 56) u120 120),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2398 45),Z6244,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3531,Z7522,Z3531,Z3531⟩⟩,⟨⟨Z934,Z4825,Z934,Z934⟩,⟨(R u93 Z1582 93),Z5654,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2615 113),Z6464,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3718,Z7744,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z997 20),(R (R Z4855 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1650,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1650,Z1650⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨Z264,Z4047,Z264,Z264⟩,⟨Z1181,(R (R (R Z5153 u56 56) u100 100) u120 120),Z1181,Z1181⟩,⟨Z1953,Z5922,Z1953,Z1953⟩,⟨(R u124 Z3083 124),Z6680,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z385,Z4423,Z385,Z385⟩,⟨Z1357,Z5422,Z1357,Z1357⟩,⟨(R u45 Z2305 45),Z6114,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨Z696,(R (R Z4718 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1491 93),(R (R Z5555 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6364,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7563,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z4894 u56 56) u112 112) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1723,(R Z5736 u106 106),Z1723,Z1723⟩,⟨Z2802,Z6545,Z2802,Z2802⟩⟩,⟨⟨Z289,Z4196,Z289,Z289⟩,⟨Z1209,Z5211,Z1209,Z1209⟩,⟨(R u39 Z1983 39),Z5986,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z3105,Z6805,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z446 65),Z4507,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1386,(R (R Z5450 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u109 Z2325 109),Z6148,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3413,Z7310,Z3413,Z3413⟩⟩,⟨⟨Z776,Z4770,Z776,Z776⟩,⟨(R u29 Z1507 29),(R Z5598 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6407,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3635,Z7635,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1121,(R Z5095 u106 106),Z1121,Z1121⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5781 u100 100) u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2928 113),Z6582,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z321,Z4247,Z321,Z321⟩,⟨(R u29 Z1255 29),Z5249,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2035 39),Z6020,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z3205,Z6847,Z3205,Z3205⟩⟩,⟨⟨Z531,(R (R (R Z4573 u56 56) u100 100) u120 120),Z531,Z531⟩,⟨Z1413,Z5479,Z1413,Z1413⟩,⟨(R u109 Z2365 109),Z6204,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3465,Z7503,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4809 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5621 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),Z6440,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3682,Z7699,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3999,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1154,(R Z5120 u106 106),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5816,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2999,Z6620,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4355 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1323,(R (R Z5281 u56 56) u120 120),Z1323,Z1323⟩,⟨(R Z2157 u44 44),Z6064,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3259,Z6948,Z3259,Z3259⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R (R Z4678 u56 56) u107 107) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u29 Z1471 29),Z5523,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u16 Z2451 16),Z6256,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3538,Z7529,Z3538,Z3538⟩⟩,⟨⟨Z954,(R Z4831 u106 106),Z954,Z954⟩,⟨(R u93 Z1592 93),Z5661,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2628,Z6476,Z2628,Z2628⟩,⟨Z3724,Z7772,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z1001 20),(R (R (R Z4864 u56 56) u100 100) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1656 u80 80),Z5707,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2769,Z6520,Z2769,Z2769⟩⟩,⟨⟨Z270,Z4134,Z270,Z270⟩,⟨Z1195,Z5163,Z1195,Z1195⟩,⟨Z1963,Z5958,Z1963,Z1963⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6704,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z392,(R Z4444 u106 106),Z392,Z392⟩,⟨Z1362,(R (R Z5427 u56 56) u120 120),Z1362,Z1362⟩,⟨(R u45 Z2312 45),Z6122,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R Z719 u80 80),Z4751,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R Z5568 u56 56) u106 106) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6380,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3593,Z7580,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,(R (R Z4900 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1735,(R Z5742 u107 107),Z1735,Z1735⟩,⟨Z2828,Z6552,Z2828,Z2828⟩⟩,⟨⟨Z294,Z4212,Z294,Z294⟩,⟨(R u20 Z1218 20),Z5224,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1990 39),Z5994,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6812,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z478,(R Z4528 u106 106),Z478,Z478⟩,⟨Z1393,(R Z5457 u106 106),Z1393,Z1393⟩,⟨(R u45 Z2330 45),Z6156,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z7321,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z785 16),(R Z4774 u100 100),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1527 93),(R Z5603 u112 112),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z6412,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,Z7640,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,Z5101,Z1131,Z1131⟩,⟨Z1821,(R (R Z5796 u106 106) u107 107),Z1821,Z1821⟩,⟨Z2946,Z6589,Z2946,Z2946⟩⟩,⟨⟨Z332,Z4315,Z332,Z332⟩,⟨(R u93 Z1286 93),Z5256,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2045,Z6028,Z2045,Z2045⟩,⟨Z3209,Z6858,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z539 76),(R Z4603 u112 112),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u20 Z1424 20),(R (R (R Z5490 u56 56) u106 106) u120 120),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6216,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3472,Z7511,Z3472,Z3472⟩⟩,⟨⟨Z883,Z4814,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R (R Z5639 u56 56) u107 107) u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),Z6448,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3691,Z7718,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4010 u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1161,Z5126,Z1161,Z1161⟩,⟨Z1928,(R (R Z5845 u106 106) u112 112),Z1928,Z1928⟩,⟨(R Z3021 u60 60),Z6654,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4378,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1330,(R Z5296 u106 106),Z1330,Z1330⟩,⟨Z2205,Z6072,Z2205,Z2205⟩,⟨Z3264,Z6971,Z3264,Z3264⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4692 u107 107),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u29 Z1477 29),Z5530,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2492 49),Z6274,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3543,Z7535,Z3543,Z3543⟩⟩,⟨⟨(R Z983 u84 84),Z4837,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1606,(R Z5673 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2682 49),Z6484,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3738,Z7808,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z990 20),(R Z4844 u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u16 Z1625 16),(R (R Z5687 u106 106) u107 107),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2720 113),Z6494,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4030 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1171,Z5136,Z1171,Z1171⟩,⟨Z1937,(R (R (R Z5858 u56 56) u107 107) u120 120),Z1937,Z1937⟩,⟨(R u124 Z3032 124),Z6664,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z367 16),(R Z4396 u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1347,(R Z5305 u112 112),Z1347,Z1347⟩,⟨(R Z2212 u44 44),Z6086,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3291 124),Z7033,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4703 u112 112),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),(R Z5537 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z6352,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3568,Z7544,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1006 20),Z4874,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5720 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2782 u120 120),Z6532,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z281,(R Z4168 u107 107),Z281,Z281⟩,⟨Z1200,(R Z5181 u107 107),Z1200,Z1200⟩,⟨Z1972,Z5968,Z1972,Z1972⟩,⟨(R u124 Z3093 124),Z6734,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z403 u80 80),Z4471,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1375,(R Z5438 u112 112),Z1375,Z1375⟩,⟨(R u109 Z2317 109),Z6131,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3352,Z7147,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z729 16),Z4757,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1500,(R Z5580 u112 112),Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6394,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3614,Z7607,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5068 u112 112),Z1111,Z1111⟩,⟨(R Z1761 u100 100),(R (R Z5749 u56 56) u120 120),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6564,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z299,(R Z4234 u112 112),Z299,Z299⟩,⟨Z1241,Z5233,Z1241,Z1241⟩,⟨(R u39 Z2001 39),Z6008,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z3175,Z6829,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z488 76),(R Z4536 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1406,Z5463,Z1406,Z1406⟩,⟨(R u45 Z2335 45),Z6184,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩,⟨⟨(R u16 Z793 16),Z4799,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1532 93),(R (R Z5611 u100 100) u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z6426,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,Z7673,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R Z5109 u107 107),Z1137,Z1137⟩,⟨Z1831,(R (R (R Z5803 u56 56) u107 107) u120 120),Z1831,Z1831⟩,⟨(R Z2970 u60 60),Z6606,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z348 u103 103),Z4333,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1309,(R (R Z5264 u56 56) u120 120),Z1309,Z1309⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),Z6046,(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3232,Z6880,Z3232,Z3232⟩⟩,⟨⟨Z550,(R (R Z4655 u106 106) u112 112),Z550,Z550⟩,⟨(R u124 Z1446 124),(R Z5501 u112 112),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2395 45),Z6232,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3527,Z7517,Z3527,Z3527⟩⟩,⟨⟨(R Z931 u84 84),(R Z4821 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u29 Z1569 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2612 113),Z6458,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3713,Z7740,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z994 20),Z4850,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1643,(R (R (R Z5694 u56 56) u107 107) u120 120),Z1643,Z1643⟩,⟨Z2743,Z6502,Z2743,Z2743⟩⟩,⟨⟨Z261,(R (R Z4036 u56 56) u120 120),Z261,Z261⟩,⟨Z1175,(R (R Z5144 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1946,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1946,Z1946⟩,⟨(R u124 Z3079 124),Z6674,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z380,(R (R Z4407 u56 56) u120 120),Z380,Z380⟩,⟨Z1354,Z5312,Z1354,Z1354⟩,⟨(R u45 Z2301 45),Z6100,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3314 u112 112) u120 120),Z7083,(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4714 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),(R (R (R Z5547 u56 56) u100 100) u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6358,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3574,Z7557,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z4887 u106 106),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5732 u106 106) u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2786 u120 120),Z6536,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z286,(R (R Z4175 u56 56) u120 120),Z286,Z286⟩,⟨Z1204,(R (R Z5189 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1976,Z5980,Z1976,Z1976⟩,⟨(R u124 (R u108 Z3097 108) 124),Z6798,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4495 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z6138,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,Z7207,Z3375,Z3375⟩⟩,⟨⟨(R Z772 u80 80),Z4766,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1504 29),Z5589,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3620,Z7623,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1118,Z5090,Z1118,Z1118⟩,⟨Z1789,(R (R (R (R Z5770 u56 56) u100 100) u106 106) u120 120),Z1789,Z1789⟩,⟨(R u49 Z2895 49),Z6572,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4238 u56 56) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5242 u112 112),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨(R u39 Z2031 39),Z6016,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z3182,Z6834,Z3182,Z3182⟩⟩,⟨⟨Z502,Z4547,Z502,Z502⟩,⟨Z1410,(R Z5475 u107 107),Z1410,Z1410⟩,⟨(R u45 Z2339 45),Z6198,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3462,Z7496,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4804,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),(R Z5618 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z6434,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3677,Z7688,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z139,Z3991,Z139,Z139⟩,⟨Z1145,Z5116,Z1145,Z1145⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5810 u112 112),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2985 124),Z6616,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4343 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1317,(R Z5278 u106 106),Z1317,Z1317⟩,⟨(R (R Z2133 u106 106) u107 107),Z6058,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3237,Z6906,Z3237,Z3237⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4667 u106 106),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u124 (R u76 Z1455 76) 124),Z5508,(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u109 Z2424 109),Z6246,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3533,Z7523,Z3533,Z3533⟩⟩,⟨⟨Z936,Z4826,Z936,Z936⟩,⟨(R u93 Z1583 93),(R Z5656 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2616 113),Z6470,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,Z7758,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z998 20),Z4857,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1653 u80 80),(R Z5700 u112 112),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2756 u56 56),Z6514,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z267,Z4122,Z267,Z267⟩,⟨Z1184,(R Z5158 u106 106),Z1184,Z1184⟩,⟨Z1956,Z5930,Z1956,Z1956⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6682,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z386,Z4427,Z386,Z386⟩,⟨Z1358,(R Z5424 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2306 45),Z6115,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩,⟨⟨Z714,(R (R Z4719 u56 56) u120 120),Z714,Z714⟩,⟨(R u93 Z1492 93),Z5557,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),Z6366,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3579,Z7567,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1077 93),(R Z4896 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1729,(R Z5737 u106 106),Z1729,Z1729⟩,⟨(R u39 Z2804 39),Z6546,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z290,Z4203,Z290,Z290⟩,⟨(R u20 Z1212 20),Z5213,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1984 39),Z5988,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6806,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3417,Z7311,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z779 16),Z4771,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1508 29),Z5599,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z6408,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3637,Z7637,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1122,(R Z5096 u107 107),Z1122,Z1122⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5784 u56 56) u100 100) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u113 Z2933 113),Z6584,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z328,Z4251,Z328,Z328⟩,⟨(R u29 Z1266 29),(R Z5252 u107 107),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2037 39),Z6022,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z3206,Z6848,Z3206,Z3206⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z4576 u56 56) u100 100) u120 120),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,Z5480,Z1414,Z1414⟩,⟨(R (R Z2381 u106 106) u112 112),Z6210,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,⟨Z3467,Z7504,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4811,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1555 29),Z5624,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),Z6442,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3684,Z7704,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4003,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1155,(R Z5121 u107 107),Z1155,Z1155⟩,⟨(R Z1920 u103 103),(R (R (R (R Z5839 u56 56) u106 106) u107 107) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z3011,Z6624,Z3011,Z3011⟩⟩,⟨⟨Z356,(R (R Z4356 u56 56) u120 120),Z356,Z356⟩,⟨Z1327,Z5284,Z1327,Z1327⟩,⟨(R Z2158 u44 44),Z6066,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3260,Z6950,Z3260,Z3260⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4679 u56 56) u107 107) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1473 29),(R Z5526 u107 107),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u16 Z2455 16),Z6264,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3539,Z7531,Z3539,Z3539⟩⟩,⟨⟨Z962,(R Z4833 u112 112),Z962,Z962⟩,⟨(R u93 Z1593 93),Z5662,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6478,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3733,Z7786,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1002 20),(R Z4867 u100 100),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1657 u80 80),(R (R (R Z5713 u56 56) u100 100) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2777,Z6524,Z2777,Z2777⟩⟩,⟨⟨Z273,Z4146,Z273,Z273⟩,⟨Z1196,Z5164,Z1196,Z1196⟩,⟨Z1966,Z5960,Z1966,Z1966⟩,⟨(R u124 Z3089 124),Z6706,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z395,(R Z4450 u112 112),Z395,Z395⟩,⟨Z1364,Z5430,Z1364,Z1364⟩,⟨(R u109 Z2313 109),Z6124,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3335,Z7094,Z3335,Z3335⟩⟩,⟨⟨(R Z720 u80 80),Z4753,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5570 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6382,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3594,Z7582,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3855,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,Z4903,Z1095,Z1095⟩,⟨Z1736,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1736,Z1736⟩,⟨Z2831,Z6554,Z2831,Z2831⟩⟩,⟨⟨Z295,Z4219,Z295,Z295⟩,⟨(R Z1225 u56 56),(R Z5225 u100 100),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1993 39),Z5996,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6813,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4531 u107 107),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1394,(R Z5458 u107 107),Z1394,Z1394⟩,⟨(R u45 Z2331 45),Z6164,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3430,Z7332,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z786 16),Z4775,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1528 93),(R (R Z5604 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z6414,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7642,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1132,Z5103,Z1132,Z1132⟩,⟨Z1822,(R (R Z5797 u106 106) u112 112),Z1822,Z1822⟩,⟨Z2956,Z6592,Z2956,Z2956⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R u93 Z1292 93),(R Z5258 u100 100),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2048,Z6030,Z2048,Z2048⟩,⟨Z3211,Z6859,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4606 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1440,(R Z5493 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2385 45),Z6218,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3498,Z7512,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z894 20),Z4815,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1565 29),(R Z5641 u107 107),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),Z6450,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,Z7722,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4012 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1164,Z5127,Z1164,Z1164⟩,⟨Z1930,(R (R (R Z5848 u56 56) u106 106) u120 120),Z1930,Z1930⟩,⟨(R Z3023 u60 60),Z6656,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u16 Z362 16),Z4379,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1332,(R (R (R Z5299 u56 56) u107 107) u120 120),Z1332,Z1332⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨Z3267,Z6991,Z3267,Z3267⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R (R Z4693 u56 56) u112 112) u120 120),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1478 29),Z5531,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2493 49),Z6276,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3551,Z7536,Z3551,Z3551⟩⟩,⟨⟨(R Z984 u84 84),Z4838,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u16 Z1612 16),(R Z5675 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2708 113),Z6486,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,Z7811,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31123 ok31123)
