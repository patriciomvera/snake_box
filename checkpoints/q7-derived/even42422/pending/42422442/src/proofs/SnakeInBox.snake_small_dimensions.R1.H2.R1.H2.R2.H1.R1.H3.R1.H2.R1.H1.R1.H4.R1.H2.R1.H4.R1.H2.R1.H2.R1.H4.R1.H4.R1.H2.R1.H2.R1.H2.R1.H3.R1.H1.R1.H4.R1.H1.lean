import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s36306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 9445624779629170049080) (lf 57349)) (node (lf 10268893321) (lf 7379472332187444281368) (lf 10268893321) (lf 10268893321)) (node (lf 2056371) (lf 7379562420672666271798) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031))) (node (node (lf 9740205143287027277830) (lf 3375425) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 125905692565637) (lf 7822230220953321111580) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 891797947497889800) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911047) (lf 6789068426640514777096) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3219847) (lf 96216999387275) (lf 96216999387275)) (node (lf 96218744414351) (lf 9371909846634584522782) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040681671) (lf 1130534357884059662) (lf 16040681671) (lf 16040681671)) (node (lf 70926084202601) (lf 792710505600253964) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 83418980840614172431630340) (lf 7822203192758487072784) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 139654083887216) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116066455) (lf 1130500274633703462) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577896633) (lf 9076680872263355498518) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2483101701) (lf 3293461) (lf 8707908145663846449220) (lf 2483101701)) (node (lf 85837127663780156267462668) (lf 8265006119719660945432) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 864795044384964764) (lf 9371864829330008408128) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 876647) (lf 1130537660177088582) (lf 876647) (lf 876647))) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 126456052433063) (lf 9371846795140289593372) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535120453701) (lf 698136016963354636) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175145161) (lf 8707601867903835865096) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187857) (lf 7526956208386795044880) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 109962840309806) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 137998642053140) (lf 53331750395921) (lf 53331750395921)) (node (lf 111225898279995991998988336) (lf 6493992585651732906004) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 7822230220957885309074) (lf 105562780467216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107957927) (lf 7822320301741961707564) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745049) (lf 1107976778201088038) (lf 1745049) (lf 1745049)) (node (lf 1908921) (lf 9445795897723312766998) (lf 1908921) (lf 1908921)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 1153051255569743952) (lf 13221666949)) (node (lf 999903581552459926) (lf 7379409283991684235292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325175) (lf 139651399532616) (lf 17114325175) (lf 17114325175)) (node (lf 7315693637) (lf 1062977065811017832) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3514795) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 109961766567966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147913) (lf 85221547048972) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057823917) (lf 882780299124572168) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44533509398541) (lf 86871082516496) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 109963377180726) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 891797948437413910) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 8560172037099036901396) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 6420169582758764707864) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737953558581) (lf 7822284274044454305838) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810587) (lf 1071953478740197424) (lf 1810587) (lf 1810587)) (node (lf 9445881521099733975230) (lf 891803991053746214) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 4362313745) (lf 123155772080156) (lf 4362313745) (lf 4362313745)) (node (lf 1153027620231151792) (lf 129752774959212) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 1130538762238869612) (lf 1892455) (lf 1892455))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 7527091324072197799966) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 738675560569667598) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 1107960283043332104) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 1089971177462849682) (lf 123158724870216) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 121510330671253) (lf 882795697320525860) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386258998) (lf 7231871356900223533078) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7896026205551422750854) (lf 7822131139562495524888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 8855256909476329340980) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 1062950677531951160) (lf 15101305045) (lf 15101305045)) (node (lf 141303419248833) (lf 8707908134668730171440) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 155659) (lf 3522827) (lf 1153022668267192376) (lf 155659)) (node (lf 12416393365) (lf 6715425574329711493144) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150015983770) (lf 105565330604086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 1130538759554515012) (lf 1826975) (lf 1826975))) (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 125356406513796) (lf 100066027552796) (lf 125356406513796) (lf 125356406513796)) (node (lf 1468229558448218118) (lf 1044920334828765192) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 738675560972320788) (lf 16040648847) (lf 16040648847)) (node (lf 70926084202545) (lf 738668409583337486) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 117108525670547) (lf 7084360451406527102992) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 7822203208151649861676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761493) (lf 891803996086911014) (lf 1761493) (lf 1761493)) (node (lf 2023657) (lf 9445624760937472376854) (lf 2023657) (lf 2023657)))) (node (node (node (lf 4630618117) (lf 3293463) (lf 1062958370958999622) (lf 4630618117)) (node (lf 990878240020267148) (lf 7896107267041817853976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523358271) (lf 9371900858127027437632) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 127553751547984) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3391829) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 9371864809538799108124) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 1130485979237498892) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 7305703361494888349704) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898509) (lf 5829873768000938803216) (lf 44531361898509) (lf 44531361898509)) (node (lf 62125695672337) (lf 1425454) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 1130533258775068692) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 7231916391796985692180) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 8855355968876922372112) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 8855355984270085161004) (lf 135802102669479) (lf 135802102669479)) (node (lf 1646745) (lf 828759098861748272) (lf 1646745) (lf 1646745)) (node (lf 2089211) (lf 882795692287361060) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9076861061328427384936) (lf 1006706695)) (node (lf 2080612369) (lf 8855148809891132719132) (lf 2080612369) (lf 2080612369)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1099005862830047336) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318390243469) (lf 139648580960286) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012041) (lf 1062934733606715404) (lf 15638012041) (lf 15638012041)) (node (lf 1080994218402152620) (lf 9002893888271801679880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5436219409) (lf 7084261372214724771856) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 131953610063926) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509879364) (lf 1044920335768289302) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1675403390463279188) (lf 891794095449096212) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 100615582834823) (lf 7379400274593406222360) (lf 100615582834823) (lf 100615582834823)) (node (lf 1405158271937331252) (lf 7527172397661583638574) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1826971) (lf 1107982275759226928) (lf 1826971) (lf 1826971)) (node (lf 70927023743073) (lf 7231952435987167510576) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 13355835527) (lf 13355835527)) (node (lf 6509764625) (lf 7527046286976412385308) (lf 6509764625) (lf 6509764625)) (node (lf 46734412161093) (lf 1130481580922486792) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 1108016360619688046) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046286980976582794) (lf 3195253) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61027123601455) (lf 7527136360068471586846) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827939109294114947084) (lf 828747553117241358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194287) (lf 9076842994153359736840) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 139647641436176) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 116561923440716) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 137999715794980) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 7231952421693516349462) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301653) (lf 94568200896536) (lf 31337759301653) (lf 31337759301653)) (node (lf 94905178124558540946620442) (lf 7896071253637961613364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832803997) (lf 1130537659237564472) (lf 14832803997) (lf 14832803997)) (node (lf 3195139) (lf 9003074054247129382960) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8707755023276515573828) (lf 1204357)) (node (lf 237595) (lf 7896017195049270280216) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 9371864823832450269238) (lf 4094074909) (lf 4094074909)) (node (lf 8657838161) (lf 138001997496390) (lf 8657838161) (lf 8657838161))) (node (node (lf 684626317392527492) (lf 3342661) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1324087980348203014) (lf 7822284264148849655836) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 15503794375) (lf 1071941932593037320) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 7231799291609604079624) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 3539327) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 112161729380396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855441318030) (lf 792718756500865044) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 9076861011850404134926) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108525703317) (lf 7084369458605781860368) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 8264952087519248678956) (lf 1499191) (lf 1499191)) (node (lf 1761481) (lf 1044926383417786406) (lf 1761481) (lf 1761481)) (node (lf 2105589) (lf 1098960780235767830) (lf 2105589) (lf 2105589)))) (node (node (node (lf 9463472261) (lf 3440925) (lf 9076861042636729712710) (lf 9463472261)) (node (lf 1302559) (lf 116558433779736) (lf 1302559) (lf 1302559)) (node (lf 8523341871) (lf 123158187999296) (lf 8523341871) (lf 8523341871)) (node (lf 1990887) (lf 130852286480464) (lf 1990887) (lf 1990887))) (node (node (lf 42333143932939) (lf 3424599) (lf 42333143932939) (lf 42333143932939)) (node (lf 15772000427) (lf 9371900838335818137628) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 792718755963994124) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 7231952413996934955016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3288473615) (lf 6641530507245635469328) (lf 3288473615) (lf 3288473615)) (node (lf 11216124835161333678096) (lf 109963242962996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473473078722576) (lf 1153059503249293332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 141303419347121) (lf 7231952420594004721684) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 47832447000599) (lf 8855401004873196158992) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 139649520484396) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 891809493645049904) (lf 778267) (lf 778267)) (node (lf 70927023792239) (lf 1071946878650286116) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 9445804952201567518828) (lf 1543626759)) (node (lf 4362330137) (lf 95667980976156) (lf 4362330137) (lf 4362330137)) (node (lf 8657575993) (lf 131955757547606) (lf 8657575993) (lf 8657575993)) (node (lf 15638241445) (lf 1153059508886437992) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 95668115193886) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 1098963530625744908) (lf 13758980235) (lf 13758980235)) (node (lf 1080994217999302828) (lf 8560181037701221892104) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 97316510998665) (lf 86871082516496) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564880016) (lf 112163071557696) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14295916693) (lf 1071941933532561430) (lf 14295916693) (lf 14295916693)) (node (lf 16443662517) (lf 1044916484390387732) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 8855139800492854706200) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405158271937314840) (lf 116559910174766) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056395) (lf 882806692436803640) (lf 2056395) (lf 2056395)) (node (lf 17249067249) (lf 8707691961886615994416) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 7305658333200028598407) (lf 3309881) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10625756948515482959888) (lf 9371720694350722990108) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 11953940565910847266820) (lf 747682759421771784) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7986798663) (lf 1130538762775740532) (lf 7986798663) (lf 7986798663))) (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049777679) (lf 105563719991326) (lf 61026049777679) (lf 61026049777679)) (node (lf 121509793800333) (lf 1130512367651176462) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 9445795890026731372552) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 7527046280379342618640) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 1671244) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 1071946881670430756) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17114783927) (lf 8707691947592964833302) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677893641) (lf 105563317338136) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 7527172400960118521908) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 1130512371275055172) (lf 8523620447) (lf 8523620447)) (node (lf 3318163) (lf 7305793459875714990136) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 80273610948740) (lf 3260687) (lf 1062957271447371844) (lf 80273610948740)) (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 12953559197) (lf 109964048269376) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 1130533262130511942) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900803498022609030) (lf 3260743) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10847144912193109417990) (lf 105563585773596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15503777927) (lf 1107970729612066824) (lf 15503777927) (lf 15503777927)) (node (lf 16175145191) (lf 8707538817509052563464) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480967) (lf 6346364587667236257808) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622125) (lf 1409068) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 1130511268542185492) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084153425) (lf 675621313334919188) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117108525670533) (lf 7527136352371890192400) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 7896071249239915102252) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843413) (lf 1071947981182058534) (lf 1843413) (lf 1843413)) (node (lf 2007225) (lf 8781695096670051434518) (lf 2007225) (lf 2007225)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 1153049056546455632) (lf 10000375941)) (node (lf 105014031999119) (lf 86871887822876) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575583) (lf 112163608428616) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 135250333057104) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3318163) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416805) (lf 94568603549726) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057873101) (lf 8707691939896383438856) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 26939175837705) (lf 7822122127965194256400) (lf 26939175837705) (lf 26939175837705)) (node (lf 132503030849709) (lf 123157382692916) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 792718756635082774) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597586608) (lf 8707691946493453205524) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 84022336846697872777953286) (lf 139647641436176) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 7527091332868290822190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 1044931880975925296) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 8707908128071660404772) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 4764917767) (lf 4764917767)) (node (lf 6510092319) (lf 109961632350236) (lf 6510092319) (lf 6510092319)) (node (lf 141300197695665) (lf 139654083887216) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547845) (lf 1130537662727225452) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 8855247890182446678046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921925) (lf 1153006726154289164) (lf 44535388921925) (lf 44535388921925)) (node (lf 13503521126143666995246) (lf 1044909887320621064) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96766755192972) (lf 100065222246416) (lf 96766755192972) (lf 96766755192972)) (node (lf 12148170899) (lf 139650862661696) (lf 12148170899) (lf 12148170899)) (node (lf 16443416773) (lf 747687708499165220) (lf 16443416773) (lf 16443416773)) (node (lf 2023543) (lf 8707908119275567382548) (lf 2023543) (lf 2023543))) (node (node (lf 7895918115861830975622) (lf 6715326495137909162008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 139649654702126) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321749) (lf 101165472284728) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 9445624775231123537968) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9739988966106397196292) (lf 3473723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1315106069726666756) (lf 95667980976156) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1026937276964864197) (lf 828747552714588168) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16577798375) (lf 7231754255613330292744) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448974183116652550) (lf 3309943) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015240155303) (lf 8855392005370522796062) (lf 105015240155303) (lf 105015240155303)) (node (lf 1062962225558880396) (lf 1130531059349127182) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856946281) (lf 7305586270103599759372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190542357) (lf 9371720687753653223440) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 1753174) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038103) (lf 1130538757407031332) (lf 14967038103) (lf 14967038103)) (node (lf 9372058511608756486326) (lf 882787995705966614) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122774184073) (lf 1245208) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 112162266251316) (lf 1564827) (lf 1564827)) (node (lf 8523603999) (lf 1130531062973005892) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 9076680890955053170744) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 1044936275599687736) (lf 90117)) (node (lf 12416393367) (lf 7527046284777389129752) (lf 12416393367) (lf 12416393367)) (node (lf 1400987) (lf 7527136373262611120182) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1098986071620747332) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143287027277828) (lf 3506497) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 98967590576260) (lf 98966515908636) (lf 98967590576260) (lf 98967590576260)) (node (lf 1630279) (lf 1130512367248523272) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7231790284410349322248) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956875) (lf 3416479) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971431) (lf 123155906297886) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 1107970730014720014) (lf 13624729743) (lf 13624729743)) (node (lf 62129856913489) (lf 9445561705045130936332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86321931657363) (lf 8855220860888101011472) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 2080894) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 1130504672680280102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 9445615753738217619478) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4630585349) (lf 3162391) (lf 9076843027138708570180) (lf 4630585349)) (node (lf 103914386137229) (lf 105563317338136) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564735) (lf 7896161332227578953792) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1107994370387132486) (lf 942183) (lf 942183))) (node (node (lf 80396297311661228071944203) (lf 3178833) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 126455515504774) (lf 7822338307344378200092) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259987013) (lf 698139315498287116) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 8707610875103090622472) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9346855575561) (lf 7822104113566684741648) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 112161863598126) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 1044920335634071572) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 7231862348601457147924) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822230218758660702340) (lf 9371810759746200797200) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091751) (lf 8855337969871575646252) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843401) (lf 1130538757541249062) (lf 1843401) (lf 1843401)) (node (lf 1153056760913526968) (lf 747687703466000420) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 1153052355081388112) (lf 13221798021)) (node (lf 999903581552459918) (lf 7526983236581629083676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 116561923440716) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1130533264412213352) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3162467) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318390292621) (lf 112160789856286) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012101) (lf 137998105182220) (lf 15638012101) (lf 15638012101)) (node (lf 132507057627309) (lf 8560172030501967134728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3288473609) (lf 6346391609265000529936) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 112162400469046) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135158341) (lf 1130512368188047382) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 8707745989688981749780) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301511) (lf 6641530511643681980440) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339772813337) (lf 7896071250339426730030) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827027) (lf 1130534360165761072) (lf 1827027) (lf 1827027)) (node (lf 9445881521099197104318) (lf 1062940778772955174) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3309873) (lf 13355786375) (lf 13355786375)) (node (lf 6509797393) (lf 1277980) (lf 6509797393) (lf 6509797393)) (node (lf 1153027620231119024) (lf 698134917183275016) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449944167) (lf 1153059509154873452) (lf 7449944167) (lf 7449944167))) (node (node (lf 6346382602072256233604) (lf 3375473) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026184060971) (lf 8855256897381701435422) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 747682759824424974) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 1152996279988125704) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 131954818023496) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 891802896575283236) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 747680006884605974) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1253401) (lf 7895918115857467949080) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 7379562419573154644020) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1130533261190987832) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 8781695110963702595632) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1161938600137375748) (lf 3178765) (lf 9076861034940148318264) (lf 1161938600137375748)) (node (lf 12416393353) (lf 7084360455804573614104) (lf 12416393353) (lf 12416393353)) (node (lf 4362575925) (lf 109963377180726) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 1153029267149291588) (lf 17114587295) (lf 17114587295))) (node (node (lf 84122371432581) (lf 3195205) (lf 84122371432581) (lf 84122371432581)) (node (lf 1026919682631049348) (lf 9371765730346996776988) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12027736550504451858438) (lf 1130531058946473992) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908841) (lf 8707529810309797806088) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 3441023) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 100067101294636) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845455) (lf 1130493676355878932) (lf 16040845455) (lf 16040845455)) (node (lf 62129856716849) (lf 882783597659455502) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 7527082309176361648144) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002839869819446395028) (lf 8855220876281263800364) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150809) (lf 1130512369261789222) (lf 14430150809) (lf 14430150809)) (node (lf 16577798329) (lf 1044917583902015510) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 1107994367903793222) (lf 2483200005)) (node (lf 990895282651873428) (lf 109961363914776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309039) (lf 8855401031261475225664) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 138004279394384) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3424597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 7896161312436369653788) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 738675560435449868) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943787) (lf 792708306576998408) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 85771570872336) (lf 1140973577) (lf 1140973577)) (node (lf 62126769446929) (lf 139649654702126) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 1071941933398343700) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363505) (lf 7305703368091958116372) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 17044108140563) (lf 112159850332176) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669463) (lf 112161729380396) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008923978503880856) (lf 1130504673351368752) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056435) (lf 891802891542118436) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 9445795942803289505896) (lf 1543577607)) (node (lf 4362330141) (lf 86871887822876) (lf 4362330141) (lf 4362330141)) (node (lf 4362575929) (lf 117661971955796) (lf 4362575929) (lf 4362575929)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 130304007577765) (lf 8855211861385427648542) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 1130533258238197772) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 9076680864566774104072) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 79724190736521) (lf 79724190736521)) (node (lf 1080969475564880044) (lf 1490998) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544200348022960848916) (lf 1130531059885998102) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1675403390463279156) (lf 8560181044298291658772) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782161559) (lf 7526974227183351070744) (lf 118209782161559) (lf 118209782161559)) (node (lf 11511056563710617616408) (lf 109962840309806) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1728715) (lf 1130538758212337712) (lf 1728715) (lf 1728715)) (node (lf 70927023743041) (lf 7305739412282139934768) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208417415) (lf 3178809) (lf 11208417415) (lf 11208417415)) (node (lf 6510092313) (lf 7822194192156302082076) (lf 6510092313) (lf 6510092313)) (node (lf 55531042086981) (lf 698139315229851656) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986864231) (lf 1130538762373087342) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 7896071241543333707806) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 882790748645785614) (lf 130305886871749) (lf 130305886871749)) (node (lf 17114718443) (lf 8781713103371979554824) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161207443) (lf 6420241635954756255760) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 117661435084876) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672326) (lf 1044925283906158628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577880247) (lf 7305739397988488773654) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910025) (lf 95667712540696) (lf 1677910025) (lf 1677910025)) (node (lf 1564861) (lf 8855301945472603127860) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1130538758749208632) (lf 14832738461) (lf 14832738461)) (node (lf 3219847) (lf 9076861030542101807152) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 9076689904751377694788) (lf 1138823)) (node (lf 253979) (lf 8855247886883911794712) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 9371900852629469298742) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695248) (lf 1044943975603830854) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 7379382255801213173892) (lf 3162439) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1324114369164197927) (lf 7896071240443822080028) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 127008023060679) (lf 1130534357481406472) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 7305586267904576503816) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480971) (lf 5756068777307456864272) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783528078) (lf 1130500273425743892) (lf 130856783528078) (lf 130856783528078)) (node (lf 70926084186193) (lf 6789077440436839301140) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516071190661) (lf 7527091316375616405520) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 98967589650476) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430052505) (lf 1130531060959739942) (lf 14430052505) (lf 14430052505)) (node (lf 17248985273) (lf 1107967979624726550) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 10000343173) (lf 3490077) (lf 1062977062656868432) (lf 10000343173)) (node (lf 2080563215) (lf 117657945423896) (lf 2080563215) (lf 2080563215)) (node (lf 8523341855) (lf 131954281152576) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 138004682096720) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3490135) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053937981860438154) (lf 117658213859356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874249) (lf 1130500272888872972) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144652) (lf 7305739390291907379208) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5435957263) (lf 6715317483540607893520) (lf 5435957263) (lf 5435957263)) (node (lf 11216124835161333661712) (lf 112162266251316) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5839167571) (lf 738675561106538518) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837160) (lf 7305739396888977145876) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 30238650327059) (lf 117657408552976) (lf 30238650327059) (lf 30238650327059)) (node (lf 7010591510958326464662) (lf 7084360467899201519662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 1130512369932877872) (lf 680011) (lf 680011)) (node (lf 115457138711704186634747966) (lf 1098968476817162276) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 9076897092324469669996) (lf 2617368583)) (node (lf 6509813785) (lf 98966515908636) (lf 6509813785) (lf 6509813785)) (node (lf 8657575985) (lf 139652339056726) (lf 8657575985) (lf 8657575985)) (node (lf 16443613413) (lf 1071986464089030764) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 6715425577628246376478) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1130537656284774412) (lf 1925323) (lf 1925323)) (node (lf 1957999) (lf 8707754990291166740488) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 94567664025616) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1080969475564863632) (lf 116561118134336) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 117112149942421) (lf 1107970730551590934) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 1062930883168305172) (lf 16443547829) (lf 16443547829))) (node (node (lf 118208171532423) (lf 85772107743256) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 9371900848231422787630) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1130511270958104632) (lf 1663131) (lf 1663131)) (node (lf 17249067233) (lf 7305793455477668479024) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 10625756967207180632080) (lf 6715398554930970476572) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 125907840344261) (lf 1130494775062216712) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986798631) (lf 1153059509691744372) (lf 7986798631) (lf 7986798631))) (node (node (lf 25840603750411) (lf 3228023) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169894) (lf 109961766567966) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 85221681266702) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 639588118269378572) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190509587) (lf 7822194185559232315408) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573477) (lf 139651667968076) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134471) (lf 1098968479434702884) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 8781478923887937257494) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 109961363914776) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 7896107282434980642868) (lf 2056381) (lf 2056381)) (node (lf 6510338079) (lf 107762542051396) (lf 6510338079) (lf 6510338079)) (node (lf 3326211) (lf 882806687403638840) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1071964470836330564) (lf 1089541)) (node (lf 1269899) (lf 9371765728147973521432) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 7822338327135587500096) (lf 12685058221) (lf 12685058221)) (node (lf 843877) (lf 1071965573368102982) (lf 843877) (lf 843877))) (node (node (lf 900803498022609028) (lf 3293511) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 100617059360903) (lf 9371810766343270563868) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 1130538755527983112) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 8781325793804024987656) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 6420151563962208682000) (lf 11745222791) (lf 11745222791)) (node (lf 26941189365777) (lf 139649520484396) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 891797948303196180) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084153393) (lf 8559964871516177481748) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 117110136348821) (lf 7822284257551779889168) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258023) (lf 8855301941074556616748) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101239449) (lf 1130534359494672422) (lf 15101239449) (lf 15101239449)) (node (lf 2105577) (lf 9076843001849941131286) (lf 2105577) (lf 2105577)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1071986461069115472) (lf 11074117765)) (node (lf 122606218043535) (lf 6641539521041959993372) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 9371864833728054919240) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 138005219033168) (lf 7852597349) (lf 7852597349))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 95668115193886) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 1130511268005314572) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 8781478916191355863048) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 8264843985735028801552) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751783057) (lf 131953475846196) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309215443) (lf 1130504671606538262) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 9445561709443177447444) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 5829873772398985314328) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653869361651826838) (lf 7822239238048180518958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 1130531061630828592) (lf 1810643) (lf 1810643)) (node (lf 141304358887615) (lf 8781695104366632828964) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 4765048839) (lf 4765048839)) (node (lf 1946361873) (lf 112160655638556) (lf 1946361873) (lf 1946361873)) (node (lf 869299194305118384) (lf 85221547401228) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 1108015258624950299) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 98966650126366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 59928551710789) (lf 1153059502712422412) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584177088541573166) (lf 1062924286098538504) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 96766755192968) (lf 105562780467216) (lf 96766755192968) (lf 96766755192968)) (node (lf 16308936883) (lf 112163608428616) (lf 16308936883) (lf 16308936883)) (node (lf 14295802005) (lf 792723704772952100) (lf 14295802005) (lf 14295802005)) (node (lf 69826975031351) (lf 9076861015148939018260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7896026205551489900690) (lf 7084261376612771282968) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 138001057972280) (lf 6510321741) (lf 6510321741)) (node (lf 17248952545) (lf 1044931877553176624) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1315106070263537668) (lf 9371729701549977747484) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 954875284611965060) (lf 1130504670667014152) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638257863) (lf 630578719991365640) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961448981879765196806) (lf 3342711) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 97318524477583) (lf 116558836432926) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472097464460) (lf 1062934733740933134) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084202605) (lf 675616915288408076) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46732801155093) (lf 7084333429808762830864) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 131956428636256) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 1153011674963247140) (lf 16577650887) (lf 16577650887)) (node (lf 17249001717) (lf 8560172038198548529174) (lf 17249001717) (lf 17249001717))) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 9371900851529957670964) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1062957274601717828) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 9445615772429915291704) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 1062950674377605176) (lf 155653)) (node (lf 101715094446217) (lf 7822203197156533583896) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 7822284278442500816950) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130537660042870852) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432583) (lf 3522881) (lf 84122371432583) (lf 84122371432583)) (node (lf 125356406571173) (lf 7084369465202851627036) (lf 125356406571173) (lf 125356406571173)) (node (lf 47833655336967) (lf 85221278613512) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577781959) (lf 7305577260705321746440) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 3359103) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 131951999451166) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 1153059502846640142) (lf 16040681615) (lf 16040681615)) (node (lf 62129856913457) (lf 1062926485121794060) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99516071190675) (lf 95667175669776) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 7084333445201925619756) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 882796796832153638) (lf 15101255893) (lf 15101255893)) (node (lf 2105591) (lf 891795194960723990) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3211543) (lf 9076861041537218084932) (lf 1409392645)) (node (lf 121506572181645) (lf 9371810764144247308312) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592311) (lf 8855392024062220468288) (lf 4362592311) (lf 4362592311)) (node (lf 942187) (lf 1130538759688732742) (lf 942187) (lf 942187))) (node (node (lf 9597722763) (lf 3211601) (lf 9597722763) (lf 9597722763)) (node (lf 126456052375686) (lf 8855355975473992138780) (lf 126456052375686) (lf 126456052375686)) (node (lf 40136939708425) (lf 1130484879725854732) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 6789194527430081380360) (lf 1925227) (lf 1925227))) (node (node (lf 1140973581) (lf 8264825971336519286800) (lf 1140973581) (lf 1140973581)) (node (lf 35737416605713) (lf 117659421818926) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 1130531059751780372) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363565) (lf 738671708118220820) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957683957892) (lf 8855337954478412857360) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 109962706092076) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101141145) (lf 1153012774474874918) (lf 15101141145) (lf 15101141145)) (node (lf 2056315) (lf 792723699739787300) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8781713156148537688168) (lf 7231862348606289805445)) (node (lf 8191210140077751713934) (lf 7895918118056491204636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 117661435084876) (lf 17114325167) (lf 17114325167)) (node (lf 7852564549) (lf 1071984265065775208) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3195235) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 117658348077086) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 1044920335097200652) (lf 13490495625) (lf 13490495625)) (node (lf 130307497500845) (lf 8707745983091911983112) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435957257) (lf 6420178585559972954128) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 117659958689846) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 85222218137622) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 9002893894868871446548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985504407) (lf 6715317487938654404632) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 8855301942174068244526) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1098975076504469552) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 8707908129171172032550) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3408183) (lf 10134610055) (lf 10134610055)) (node (lf 6510092317) (lf 139648446742556) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620096901296) (lf 1130480481410842632) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986815079) (lf 1099009161364930670) (lf 7986815079) (lf 7986815079))) (node (node (lf 7526974222789667537028) (lf 3482023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 59929625468997) (lf 1130494775464869902) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 8707908112678497615880) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 131951059927056) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1638472) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086115580952630) (lf 8560036930209727168534) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 1677910037) (lf 8264852997332330070040) (lf 1677910037) (lf 1677910037)) (node (lf 12953526425) (lf 7527136372163099492404) (lf 12953526425) (lf 12953526425)) (node (lf 15101304989) (lf 1071957876786708536) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 9445777897618454413360) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 891820483728162884) (lf 1106053)) (node (lf 828746454143238280) (lf 7379508360984463310872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 7896125297933001785398) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1153059506470518852) (lf 1843297) (lf 1843297))) (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 1468229559387742214) (lf 1062934733338279944) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 13282160193960349040712) (lf 9445399573259522048008) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671497359) (lf 3473791) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 105564659515436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783528134) (lf 747682760227078164) (lf 130856783528134) (lf 130856783528134)) (node (lf 70926084186217) (lf 1062927584633421838) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657349) (lf 7822230214356251344912) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857884217955877012) (lf 95669054717996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843415) (lf 91269867634726) (lf 1843415) (lf 1843415)) (node (lf 2023609) (lf 1062931982679932950) (lf 2023609) (lf 2023609)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 1153030364848586822) (lf 4630683653)) (node (lf 990895282651873420) (lf 7822338305145354944536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341879) (lf 117660629778496) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 129752774836304) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3473749) (lf 1155085) (lf 1155085)) (node (lf 11745468587) (lf 8855392004271011168284) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874309) (lf 747682759690207244) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 8560081958509419560968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 6346382602065745772560) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132681342992) (lf 100067638165556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 1130534358286712852) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 141303419347177) (lf 792714903646765076) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 30238650343447) (lf 116557896908816) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 116559775957036) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 882802294390292528) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 1044925280483409956) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 9445804950002544263272) (lf 2617319431)) (node (lf 6509813789) (lf 9371657643955939688476) (lf 6509813789) (lf 6509813789)) (node (lf 4362543153) (lf 131955623329876) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 1108013062084804712) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 94568603549726) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167996939) (lf 1071941932861472780) (lf 5167996939) (lf 5167996939)) (node (lf 1080994218401956012) (lf 9445615746041636225032) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 97316511015053) (lf 7822131135164449013776) (lf 97316511015053) (lf 97316511015053)) (node (lf 1080961229026328720) (lf 139650191573046) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14295916741) (lf 1062934734277804054) (lf 14295916741) (lf 14295916741)) (node (lf 13724904574675183108148) (lf 8707754996888236507156) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 100615985488019) (lf 7895909108658213191704) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405154423445291032) (lf 112161863598126) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 2056403) (lf 1153018272033013808) (lf 2056403) (lf 2056403)) (node (lf 70927023611969) (lf 828759093828583472) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355901063) (lf 3211577) (lf 13355901063) (lf 13355901063)) (node (lf 6510092305) (lf 8855211860285916020764) (lf 6510092305) (lf 6510092305)) (node (lf 11953868503918762827780) (lf 698140414741495816) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7449927751) (lf 1153052356893474926) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980976582788) (lf 3309941) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 8265006123018195828766) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1130511268139532302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 9003074032256896827400) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 6715389541134645952528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 123158993305676) (lf 64324987297813) (lf 64324987297813)) (node (lf 12617996332616565440534) (lf 1130531060825522212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17114783975) (lf 828744800177422358) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 98966247473176) (lf 3825410071) (lf 3825410071)) (node (lf 1548467) (lf 105565196386356) (lf 1548467) (lf 1548467)) (node (lf 1008927826794610844) (lf 1153059505665212472) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227907) (lf 9445795912016963928112) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 9445624786226239815748) (lf 1204359)) (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 12953559221) (lf 8855401025763917086774) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1130531063107223622) (lf 17248821471) (lf 17248821471))) (node (node (lf 900799099506311300) (lf 3211591) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1324114368627269638) (lf 8265006121918684200988) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15503909063) (lf 1098963530357309448) (lf 15503909063) (lf 15503909063)) (node (lf 1621357445551800392) (lf 675614716265152520) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11745222795) (lf 5829855753602429288464) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783495310) (lf 1130504671472320532) (lf 130856783495310) (lf 130856783495310)) (node (lf 70926084186161) (lf 7231799298206673846292) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117110136316053) (lf 7822239221555506102288) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772698647) (lf 7084369473998944649260) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761433) (lf 1062940781927301158) (lf 1761433) (lf 1761433)) (node (lf 2007273) (lf 1153003976569520150) (lf 2007273) (lf 2007273)))) (node (node (node (lf 11074084997) (lf 3440927) (lf 1071984262045827152) (lf 11074084997)) (node (lf 4228112399) (lf 131951596797976) (lf 4228112399) (lf 4228112399)) (node (lf 12953575607) (lf 139650862661696) (lf 12953575607) (lf 12953575607)) (node (lf 133056612319460) (lf 134150821412944) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42333143965709) (lf 3359067) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 12101532526851584983048) (lf 828747552983023628) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13429734148749317144620) (lf 828737103596027912) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398543) (lf 7084252365015470014480) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 747682760361295894) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587504) (lf 828743700665794580) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47832446984211) (lf 123154966773776) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653869361651925158) (lf 98967723868206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 96767425773616) (lf 679963) (lf 679963)) (node (lf 115457138711704186634616894) (lf 1107975676206120996) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 9445840980998586548332) (lf 4764852231)) (node (lf 4362330129) (lf 100066027552796) (lf 4362330129) (lf 4362330129)) (node (lf 96718788228421268288241712) (lf 131956428636256) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906676933) (lf 1130534364192292972) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 7084360459103108497438) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 1107970729880502284) (lf 1663115) (lf 1663115)) (node (lf 69826572574767) (lf 9076689871766028861448) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 95667175669776) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691421747) (lf 123158187999296) (lf 3691421747) (lf 3691421747)) (node (lf 14832804037) (lf 1130538756467507222) (lf 14832804037) (lf 14832804037)) (node (lf 16443416757) (lf 1098959680724140052) (lf 16443416757) (lf 16443416757))) (node (node (lf 118209782210711) (lf 9371648634557661675544) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 117659421818926) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956932425629850) (lf 891813891691561016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067201) (lf 882802289357127728) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 40133315338247) (lf 3391803) (lf 40133315338247) (lf 40133315338247)) (node (lf 1351717) (lf 7822203199355556839452) (lf 1351717) (lf 1351717)) (node (lf 112713432342661) (lf 792718755695558664) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 1153059509825962102) (lf 6912794663) (lf 6912794663))) (node (node (lf 81604190059559036492267526) (lf 3252619) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 7896125284738862252062) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464516) (lf 137998239399950) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9372026984762366017710) (lf 6493920523659648335884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801122323) (lf 8855211853688846254096) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916265447589) (lf 1736788) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 1130537657895387172) (lf 14430134423) (lf 14430134423)) (node (lf 16577781943) (lf 9445561710542689075222) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 112160387203096) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564851) (lf 8855337974269622157364) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 138001863278660) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3195157) (lf 1107993268392165444) (lf 872488965)) (node (lf 1286173) (lf 7379562404179991855128) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 7896125303430559924288) (lf 12685058205) (lf 12685058205)) (node (lf 876645) (lf 1130534361642156102) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3342663) (lf 1138699) (lf 1138699)) (node (lf 127005875298439) (lf 7527172387765978988572) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575462789254) (lf 1153006725885853704) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638257865) (lf 9445408580458776805384) (lf 15638257865) (lf 15638257865))) (node (node (lf 11745353871) (lf 6641512492847125954576) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688749) (lf 100067235512366) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 1130512368053829652) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129454063665) (lf 8707538824106122330132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6641530511650192507012) (lf 8265006115321614434320) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424633159703) (lf 105564659515436) (lf 65424633159703) (lf 65424633159703)) (node (lf 1745097) (lf 1098969578946330662) (lf 1745097) (lf 1745097)) (node (lf 17248886969) (lf 9445777883324803252246) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1099008059235991632) (lf 13221601413)) (node (lf 855771350710796430) (lf 6715326497336932417564) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 123158724870216) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 140747891277904) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000833945388945089052676) (lf 3408225) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012103) (lf 891797947766325260) (lf 15638012103) (lf 15638012103)) (node (lf 130307900154029) (lf 9445561702846107680776) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288473613) (lf 85771570872336) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 882790749182656534) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 7305793440084505690132) (lf 16577896691) (lf 16577896691))) (node (node (lf 84023517546408279848181766) (lf 85772107743256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 7896026214343152943150) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 1062946279485440048) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 9076861023945032040484) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 4362313753) (lf 116558702215196) (lf 4362313753) (lf 4362313753)) (node (lf 9445602264933595545776) (lf 96767426125872) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15369543845) (lf 1108015261108060268) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 7084369466302363254814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 51132727140421) (lf 698139315632504846) (lf 51132727140421) (lf 51132727140421)) (node (lf 13503584177088541540398) (lf 1071931485487497224) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 96766755176584) (lf 109960827043856) (lf 96766755176584) (lf 96766755176584)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 828752501791981604) (lf 16443416725) (lf 16443416725)) (node (lf 13798732086116386390102) (lf 9445831925420820168724) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026202252887867526) (lf 7379409281792660979736) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 7527091336166825705524) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 1044936279022436408) (lf 6510321693) (lf 6510321693)) (node (lf 17248952513) (lf 1062946276331094064) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9740205138888510980100) (lf 3522875) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517413499013) (lf 7084360458003596869660) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 882790748243132424) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638257831) (lf 8707502788712033533960) (lf 15638257831) (lf 15638257831))) (node (node (lf 9961448981879698046982) (lf 3449251) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 8855401012569777553438) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854107422429315212) (lf 1130533258372415502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946257) (lf 738667310071709708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46732801187861) (lf 7379481334988652527632) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 1835104) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430036119) (lf 1153059504323035172) (lf 14430036119) (lf 14430036119)) (node (lf 16577896681) (lf 8707745990788493377558) (lf 16577896681) (lf 16577896681))) (node (node (lf 10268893333) (lf 6715389545532692463640) (lf 10268893333) (lf 10268893333)) (node (lf 1466539) (lf 131953475846196) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130533261996294212) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 891813886658396216) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 1071957873766563896) (lf 90119)) (node (lf 10268876937) (lf 95667712540696) (lf 10268876937) (lf 10268876937)) (node (lf 2056347) (lf 7896071254737473241142) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 1107993270875504708) (lf 2089183) (lf 2089183))) (node (node (lf 110510650499207) (lf 3547567) (lf 110510650499207) (lf 110510650499207)) (node (lf 125355869642884) (lf 7822239228152575868956) (lf 125355869642884) (lf 125355869642884)) (node (lf 1468229559387750471) (lf 137997836746760) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16577781927) (lf 666607517010395144) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 131404458746023) (lf 139648580960286) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966907023) (lf 698140415546802196) (lf 14966907023) (lf 14966907023)) (node (lf 70926084202577) (lf 9076861010750892507148) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339626131) (lf 6715425569931664982032) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 7379481350381815316524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 1130511269750145062) (lf 14430150857) (lf 14430150857)) (node (lf 17249001657) (lf 8560181045397803286550) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 2483134469) (lf 3277079) (lf 1044943972181082182) (lf 2483134469)) (node (lf 846763051944411276) (lf 7822320290746845429784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362592303) (lf 116561118134336) (lf 4362592303) (lf 4362592303)) (node (lf 1594336947366314084) (lf 1153059506604736582) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 11476770955) (lf 3244369) (lf 11476770955) (lf 11476770955)) (node (lf 1035927981531652230) (lf 112160655638556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874311) (lf 698140415009931276) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 7231916385199915925512) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (node (lf 62126769446957) (lf 131953073193006) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 1062934734143586324) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 7231871355800711905300) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957885309060) (lf 109960827043856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107859607) (lf 9371846803936382615596) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 1153059504457252902) (lf 1843353) (lf 1843353)) (node (lf 1040507) (lf 828752496758816804) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9003074085033454960744) (lf 1105927)) (node (lf 2080612377) (lf 8264852999531353325596) (lf 2080612377) (lf 2080612377)) (node (lf 17114325151) (lf 131955086458956) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 1130534363923857512) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 3260771) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915728511141) (lf 1294366) (lf 103915728511141) (lf 103915728511141)) (node (lf 128106595131529) (lf 1130531059214909452) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152652) (lf 8781532959386884407304) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44533509398537) (lf 6715326490739862650896) (lf 44533509398537) (lf 44533509398537)) (node (lf 132504104607889) (lf 123157516910646) (lf 132504104607889) (lf 132504104607889)) (node (lf 64327135043605) (lf 137998776270870) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9076680871163843870740) (lf 2007157) (lf 2007157))) (node (node (lf 118208171548823) (lf 7084252369413516525592) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542169) (lf 105564793733166) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 1130537658700693552) (lf 2056415) (lf 2056415)) (node (lf 2105473) (lf 9076861025044543668262) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 11208351879) (lf 11208351879)) (node (lf 4362280977) (lf 7379472334386467536924) (lf 4362280977) (lf 4362280977)) (node (lf 1613893) (lf 698136016694919176) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1130537662861443182) (lf 7047274567) (lf 7047274567))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 7379562407478526738462) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551661581) (lf 792718756098211854) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 9003056017858387312648) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 1179664) (lf 14161191059) (lf 14161191059)) (node (lf 31339638464533) (lf 139651399532616) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 90170356006948) (lf 1761367) (lf 1761367)) (node (lf 17114783987) (lf 8707655918795945803798) (lf 17114783987) (lf 17114783987))) (node (node (lf 13745439023113) (lf 86871619387416) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 7822284277342989189172) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832804045) (lf 1130534360702631992) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 8781713125362212110384) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8560181070686570725444) (lf 1138821)) (node (lf 1269787) (lf 7822230218754297856024) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 112162400469046) (lf 4094074925) (lf 4094074925)) (node (lf 6510338129) (lf 108862053679174) (lf 6510338129) (lf 6510338129))) (node (node (lf 110511187435657) (lf 3293509) (lf 110511187435657) (lf 110511187435657)) (node (lf 56628540203047) (lf 7527136358968959959068) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430052551) (lf 1130533257969762312) (lf 14430052551) (lf 14430052551)) (node (lf 1621357445551800420) (lf 6789077433839769534472) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 109962706092076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059348295822) (lf 1130494775867523092) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 8707908115977032499214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339658901) (lf 98965710602256) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 7822230229749414133804) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101255833) (lf 137999850012710) (lf 15101255833) (lf 15101255833)) (node (lf 17248985321) (lf 1071939182068891670) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 8707908146763358076998) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 112160387203096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228243487) (lf 9371909865326282195008) (lf 4228243487) (lf 4228243487)) (node (lf 1925351) (lf 138004547862608) (lf 1925351) (lf 1925351))) (node (node (lf 24740957888523) (lf 3408215) (lf 24740957888523) (lf 24740957888523)) (node (lf 11611234443) (lf 116558702215196) (lf 11611234443) (lf 11611234443)) (node (lf 44535120437257) (lf 1130494775330652172) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 8707655911099364409352) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 6420169578360718196752) (lf 44531361898505) (lf 44531361898505)) (node (lf 11216124826914795126800) (lf 105565196386356) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226405969936) (lf 1130537656821645332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057856689) (lf 8707655917696434176020) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 47830836387863) (lf 9371900831738748370960) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 131952938975276) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 1130511270421233712) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 1062939679261327396) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 9076870070726705397868) (lf 4764803079)) (node (lf 2080579601) (lf 94568469331996) (lf 2080579601) (lf 2080579601)) (node (lf 70922862534705) (lf 139652204838996) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638241477) (lf 1130538761970434152) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720901) (lf 3228009) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 6715398556030482104350) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679563) (lf 1130534357749841932) (lf 1679563) (lf 1679563)) (node (lf 1067481769849749676) (lf 891787498379329544) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316511015049) (lf 8264852992934283558928) (lf 97316511015049) (lf 97316511015049)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443416787) (lf 1130533258909286422) (lf 16443416787) (lf 16443416787)) (node (lf 16443662549) (lf 9076689878363098628116) (lf 16443662549) (lf 16443662549))) (node (node (lf 118208171532435) (lf 8264843990133075312664) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405158271937331224) (lf 7896161322331974303790) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1728667) (lf 1153059505128341552) (lf 1728667) (lf 1728667)) (node (lf 70926084087873) (lf 8560118009296671146032) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 10625612833327407104016) (lf 94568469331996) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 11953940561512800755716) (lf 738675560167014408) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7449927719) (lf 1153059509289091182) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 3162487) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 8855301933377975222302) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629957) (lf 891797947900542990) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 9076861008551869251592) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 7084324422609508073488) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 131955086458956) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672278) (lf 1062939682415673380) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114783959) (lf 8560117995003019984918) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548459) (lf 9371810779537410097204) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 891820488761327684) (lf 6510338135) (lf 6510338135)) (node (lf 3285391) (lf 9445804919216218685488) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3244303) (lf 1044942872669454404) (lf 1204363)) (node (lf 1302683) (lf 7379517368183718068248) (lf 1302683) (lf 1302683)) (node (lf 12953559213) (lf 131953610063926) (lf 12953559213) (lf 12953559213)) (node (lf 17248821469) (lf 1062958374113345606) (lf 17248821469) (lf 17248821469))) (node (node (lf 900803497552822404) (lf 3227975) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1324114369164140550) (lf 8855301932278463594524) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14430036103) (lf 1130537656016338952) (lf 14430036103) (lf 14430036103)) (node (lf 1621357445551784008) (lf 8559964864919107715080) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 96217938911367) (lf 83572547584016) (lf 96217938911367) (lf 96217938911367)) (node (lf 1450033) (lf 131952938975276) (lf 1450033) (lf 1450033)) (node (lf 1071978770662473870) (lf 882790749048438804) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129722499121) (lf 7305586274501646270484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 99516339626117) (lf 100065222246416) (lf 99516339626117) (lf 99516339626117)) (node (lf 65424767508519) (lf 7822284272944942678060) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101239497) (lf 1130533259983028262) (lf 15101239497) (lf 15101239497)) (node (lf 16443580601) (lf 8707908120375079010326) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 1108013059601662032) (lf 13221568645)) (node (lf 86441664369572064459407374) (lf 139648178307096) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 8855355999663247949896) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 138005084799056) (lf 1876069) (lf 1876069))) (node (node (lf 42334217707533) (lf 3440987) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 139648446742556) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 1130504670935449612) (lf 13490512069) (lf 13490512069)) (node (lf 110016382146554406048989228) (lf 8560117987306438590472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140957193) (lf 7526974222785304559632) (lf 1140957193) (lf 1140957193)) (node (lf 97318524526737) (lf 117659824472116) (lf 97318524526737) (lf 97318524526737)) (node (lf 16309199059) (lf 1130494776001740822) (lf 16309199059) (lf 16309199059)) (node (lf 1153054011731804336) (lf 8560117993903508357140) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 47832447049751) (lf 131951059927056) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 7084369475098456277038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 138000521101360) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 1153011673150914596) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617434119) (lf 3506477) (lf 2617434119) (lf 2617434119)) (node (lf 6509813777) (lf 105563585773596) (lf 6509813777) (lf 6509813777)) (node (lf 141300197744817) (lf 139653010145376) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 1099008061853302892) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479126669) (lf 3195245) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 7527082316872943042590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1130538755796418572) (lf 1679437) (lf 1679437)) (node (lf 13503584177088541573222) (lf 9445624753240890982408) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 792713258540826760) (lf 98965710602256) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12282405043) (lf 1572928) (lf 12282405043) (lf 12282405043)) (node (lf 14832803989) (lf 1153059503383511062) (lf 14832803989) (lf 14832803989)) (node (lf 1103514964915290292) (lf 1107966880113098772) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 6715326495144419672198) (lf 86871619387416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 131953073193006) (lf 12416639157) (lf 12416639157)) (node (lf 1810525) (lf 1130512370469748792) (lf 1810525) (lf 1810525)) (node (lf 141304358904001) (lf 891809488611885104) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 40133852274697) (lf 3440955) (lf 40133852274697) (lf 40133852274697)) (node (lf 1315079681447600132) (lf 8855220867485170778140) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 117111747289221) (lf 1130500272620437512) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 6493884492663606050824) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961376916589078724614) (lf 3277175) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524510375) (lf 112160789856286) (lf 97318524510375) (lf 97318524510375)) (node (lf 990904631520952460) (lf 1044920335231418382) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1974385) (lf 7231799293808627335180) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 94567664025616) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967038151) (lf 1107975678689460260) (lf 14967038151) (lf 14967038151)) (node (lf 16577650871) (lf 7305793441184017317910) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410057) (lf 131951596797976) (lf 3825410057) (lf 3825410057)) (node (lf 1564843) (lf 7822338320538517733428) (lf 1564843) (lf 1564843)) (node (lf 6376054815) (lf 1044942876092203076) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 8707746009480191049784) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409359877) (lf 3277077) (lf 1153029265336959044) (lf 1409359877)) (node (lf 1946329101) (lf 7822284261949826400280) (lf 1946329101) (lf 1946329101)) (node (lf 12684992669) (lf 112163071557696) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1098987171132375110) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3457353) (lf 1006739467) (lf 1006739467)) (node (lf 100067236438150) (lf 109961632350236) (lf 100067236438150) (lf 100067236438150)) (node (lf 1646665) (lf 1153059502443986952) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 738665111048454152) (lf 16175145189) (lf 16175145189))) (node (node (lf 6420178585566483398790) (lf 7084234350616960499728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 105564793733166) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 85222083919892) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926083956785) (lf 9445408587055846572052) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 7822122132367603810436) (lf 8855301925681393827856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 7527172396562072010796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14295834777) (lf 1130537658029604902) (lf 14295834777) (lf 14295834777)) (node (lf 2105529) (lf 9076861016248450646038) (lf 2105529) (lf 2105529)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 1108015258624950352) (lf 11074183301)) (node (lf 999886538786652302) (lf 7084261378811794538524) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 131954818023496) (lf 12819292319) (lf 12819292319)) (node (lf 7047258149) (lf 140754333728848) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90671650296583557193433100) (lf 105563719991326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13490512009) (lf 1130512367516958732) (lf 13490512009) (lf 13490512009)) (node (lf 132507057823949) (lf 7305793433487435923464) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5435957261) (lf 9371648630159615164432) (lf 5435957261) (lf 5435957261)) (node (lf 132503030849681) (lf 105565330604086) (lf 132503030849681) (lf 132503030849681)) (node (lf 1089988771796639890) (lf 1130511268676403222) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 882786896194338836) (lf 16443662547) (lf 16443662547))) (node (node (lf 87421443301523) (lf 6346382606463792283672) (lf 87421443301523) (lf 87421443301523)) (node (lf 1515577) (lf 100067235512366) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130533260654116912) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 8707655927592038826022) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 6509797401) (lf 117658213859356) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151800) (lf 16844980251) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 1108015258960576620) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 7379517371482252951582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928820162629) (lf 698140415144149006) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 1098953083654373384) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 112159850332176) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 117661166649416) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206597) (lf 1130504672546062372) (lf 134705007206597) (lf 134705007206597)) (node (lf 13798732086116386390070) (lf 738672807629848598) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 7896026205551489900678) (lf 7526983234382605828120) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 8264961099116549947444) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241820749) (lf 1130531062167699512) (lf 6241820749) (lf 6241820749)) (node (lf 17248821441) (lf 1071953475720052784) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229502117) (lf 7527082315773431414812) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 1130511267736879112) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16577847527) (lf 5534689829625983565832) (lf 16577847527) (lf 16577847527))) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221903) (lf 117658348077086) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097415308) (lf 1071941932995690510) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856946225) (lf 6789194529629104635916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 83417800140907063963435012) (lf 7527055287578597376016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 1966192) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577650839) (lf 792724804284579878) (lf 16577650839) (lf 16577650839)) (node (lf 2023669) (lf 8781532967083465801750) (lf 2023669) (lf 2023669))) (node (node (lf 101715094462601) (lf 7084324427007554584600) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 139650057355316) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1071964473856475204) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p36306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c9477e85d503ce04e427780791f5e201c388863923b721fc46a868ea3b318dc32c86551f663ebc388868f0e76233448091d791d21d2a8eac49f096e1a4c31e8fa8a3a7008400e8efca34b469444c51d18ce215a424551cfa32e013c8e6c8d3239701fc8e4c8b91009471e10091c580be025a8e1c6850777018c24e43b987720fd41dd51c18062052c7ee51bf80a2027c00551bd83ba076c008810d012546ee1cb829722521a528dcc2e5052a03d48dbc84b236b23d440b51b38c6246c62be849ca35f004400681d6a35b00340ec51ab8cd2015c14b51a98376469e42691a591be209a8d1c4c901350e3e3b7877103b50e2e1c783ed071542460379090a34317ec30c475d8c4e1d74462890111e11bce30386e70f79111622286f2a33f2df43e68b8283bf00c4048801301cd076e0ef801503b5467601d8282a337133c287519982c60672368c017019641ba366c6d10c561b3242ac8e510a9465e3338692a32b232c47f889322a5464e32e828aa323154c2ea518f814a038a121c3f107d617fc121518d822600628c5c6d30a19462621f8443054d461e0b181d8a30b18a431586f4a307182412151818b8e143a832c2f50f4e41928bfc87f11a9238e32a88e2a2fb45a43494fc18cce19a47e0517b804e0af413c517982c6068a8bbc0a5023d3f7e30085d49fbb02940734fdb9fba3f7c37c8fdaa0f3085c83c85d4a2eb1a1c15351738b7216f4286517184da45b61348a22848318241204c5798ae45b243ec91107d2221c43e516f873e242c433c8fd10cd45b68b689cf049227928b6c24f04b6291a8b5d16b22da09b412b89daa2db45ac4f28255144145ae127826904ce2bb284ec443213945a63f388ca845b085411641a7834e09b41348263138d09868b4826704aa09844dd5169a2d2271c12489daa2d3093c12d8a3ea2cf13cc3635165814a03928b1c21b042a03928b0c5370e89457e48088e8a2bb0abc00c515b8912447c0405123809e448a8acc397052d455e0278021224545563f387fca2a719d4244515185fe053c1a8514f80b6122a8a6c20121d5452e020819ea2931a0c31a514783d60e7403c9145852e450e83387fca28305ac2ba853ea27f087c0f88912a27b17ec287513b8d0601841515139812e026c02e81588fcf1f9c4498488a26f153488c513580fa20f641e913392021ffa898c8cf225f23d4430512d8d2244ae14a9129a0ce232a893c8ff10b9449688788a2a2471224890c07d223f224c47f87fca23b12cc2538c829a5f37a41b38d2ea237017428748ab91fa22aa88cc4c5222f00dc23f51158c6a1eac3a085d4a227109c22a51119076443e47f8892a21b17042e984f694830e5c5a049c9951a290412889c8a217087c4954f01826e05140a18f009e2707c40f581f71e25442648a824b123d441e1198940a20b019c8805103a20631b40f28c6aa20707c40f58d06a20301bc28750ff8c7a12b423750fd86ce18fc87dc02b04f543e61e6884711fe21aa87bc163033d03b630584470f8503a6074800f01d941b621f906ca1eb10ec3d487670faa1f02879c217048143c62ec8612a1df10ec3e150ed84d2098c4e94c5784d2098c12b89ba93d330c462a87cb18ad069e0d389cf04c228820d3c25b04ce2a520d0c1a10022069a232c9e9137a107c113446388ca0fac231409b8136003404c50eb80be0262874c04108f5439e00587eb8fd61fa2872d05f1175420619a9080a1c7193c23c50e18ca21a8a86fc7050cc61a5286ec63f04f1436e02382a2a1b31a241514821874e0a923f8c84302fe1fc441050d78af6127286ac67d05451fbe435886f0fce1fbc47788d121a71d8c30f8692a15b000485650d18bce13ea867c67b093943361ab83b4a19701040d143818082158c0d142c78cb2010c163838105154326858886ca18f0dac7d950c591fe232a861c16303b943063d487c4a17f237c43750bd8086006285dc65509de11e285cc5e70ba9340646588db91fe236a476c7f111d933fe6808cff0ba942de85888cca16b1974021847ca16722e444750b1920220f2422c3c113d91fd63fa8844a15f0064055c21b01550bde17c82f7081142b631e86932157241423850a98bc6429e26784f6a14b1ea415386830d0e1f12851c16303ad428620f8190831306640c48018832317a40c8509f8bd608b284ec609042e04741215087842a421a379c7a90c0e1bcc3e1509b8d120a9a84cc41908c1425e20b845ea12b2234407c8f5101d207e46f881e91b323d446c50939202222a848c6890549423e00086410d6e423623788d911ea2232845c82f117922ce46088b28fef1fdc45850899166230443450878bd610641165085911e22e442147f98bd61fe2841c0010c7a11bc34989059116240446648e38d521b22390c721120a241c4715081882e116a82ec3df20b941fe06e822ca0fb0ab416d482f920620ba83dc40d174941e60b58240a0ef14cc2b7507586ae0ab420d8408a0e714fc2ea5071883a063c82d506f845a08a420e81a2a0db085c0e28240a0d7196423f50699076419e47f8846910b244422a87fb8ff62212461c7e71186189a832c7b7121a216e472885a90b3241c42c506382c60062830c2170485417e4838904a0bb105422d47f9842a038420f822c84571fe44194191842a0644115505b842a08aa82cc6ad0806175282bc4d30a19) (ReplayFast.packedGroup 6 0x113c1e8886d10de240446f881d100601e409681391e12060477e52a591be226424652a381f2204e47f881291bb23d446e51a985761904273925c8aeb013c0f38161235108ee2ba823b0ba94a86893832e8aeb48641c881db099e15d28d4c39d0ad246a490c529f908e23fc4359226a53b081c939521f8db2214443f88e0a18f193c90f4181807a029423f80190a8215640af90c703014a6e0908127012600c477e524580b6491294cc5fd0c314a5e11980faa52b0aec27380bea37346e4004c00903714a4e1519291821e026a90fc55b243d21ce483887307d106f60de886ea3ef209c0dec8df100502267d681bd01121e84036806300de3e8c74f8fa7008e3d7c0f792110f1201fc7da880523ee020a476c39d11d94a3e31b8645251748ec88c8fa881133eb40de87a1011149d60a1808097e7499491f40899f564a2c02f806101123e8c7d38f5f072a13243c492748113017c7af808917e54a2e7d58e9f1f4e011c945806b1f464844946c1f724114a2e7d380471ebe1e243ca8fb51f6619c42b4839923a21cec47652898c961aa439186caa50f186c24451a58ad20e648d252859ebe3c241198d671f4a056c226894112b610e411e52839e4a3e9c7d9838b06d64a062a38b34a4ff0e5490c5271840e49b60198092a40f016c9039218837b06f474f8fad24da1e8492a8fa70cf613047af927d012e00cc79281e924e149f62ca849ca4f719cc041873b0ec623e442852798eee0ee293bc1f9012d49d61dc81ed142d49b60de8e9f1f5a1e84264926d04023e9c3c487951f6a3ecc39d9275012d481e9038850a4eb006c01b80331f523c94322836b0a8e11c4447874ca4db13247af8fa724da078c0f48f2524e700cc04b526da4da025c01992718f2a49be7928fa71f660e2c1b58a0ca4db3d7c7d58bf39f4e1e243ca8595040e3ed47d9838b1e4a15a41b58bf2a4d7079479252698066499e0f98f24a48b48640418391248a3ed2932c0f9236a225a90ec5e90451222e445890100b64872931c2950662449e8938846a47b08cc560482391fe208a0decfad247a06f2930c395052d494e2798480a49300f492448ed913623b43b1523b8ab6157491d8fa8a413482403f524d899e144a921c79b0f121e547db8fb51f661ec439d875ea47b48f4926924324414936026804924a63e8a921d2431f56154c92f807f100a22e442787891f6a020c9268fa2a487013c3c48fb5249a3e8c1cb9219108e23fc3fe92428aa7154c8e95213872e0e549098fb4a4bf07bc92a8f5ea4bb1a9c35b525b8f621b5a120c24122ed496679281610375495e09b8efca4ab19ec92a45538cf635a46b3801b0046007c7d48f250c9e12e423e847f09e213b424e85531fbd495625e91b0a4a73c24928c2fb21a9493e1ce91d1243247dc44d524da47a435417d812b1e11492e325803d09724926279847ca48f13c427685d4a48b15fc0ee5243a42207dc03f50d78cf212f486b52419f6248fe3368488a47b050c7d2523b8c8a3eca91cc7670c6948de30d9122a46b12e435148f990fe23ea462c901118a189a476c8b911f1223e476888ea46723fc47752318eca01ea917c1f11e49487644a9152837b3eb40de921ca45b11447db522b8a123c228acc04d010719cc8ac408181020004041522987520a92861c02308e107ee0fd90c2a43b3eb47d592110f124872913c44d079d489633a9122a42716047af51338a12056a3b2d13311151d863b286230ec106f633d84bd093a15f42bd8f5f1f6a012c9098807100a1ff443f88b911fe23ec4278823037a3e8c339839d052d06f60de9223872242420dec1bd24431e847d341bd8cf612f424e857d1ebe012c2bd8fb50ace07bc0de92210ec619ac7d8850904663c22910c73b0f2a3eca90fc041241d48767da921b8ce2448a90cc675052d485e33e8820a42b19f415252118036008c00f9210a427020403e81e70036008c908cf251f52156c327920f898611fa8a2c1ef072a4514040520d85ca0a52905c89b23ee0a52904c807240f21fc44e9152a4070bf486a4fc185fa0a8a166c121059a3f0424f92031d3e48147d391e51f6601847d1805f1ebe003400a839503da47d48d58f25108e081c2ad88ff034621ac1b183cca40704ac2558f0900d23eaa7e0c04724063a7c03180611f814816105809aa407011c0958f0900ce01a47e0cfc122fa3eaa900c4470c1643ca8ffc73b0ec547f64698692a3b7476c42851f5872a0dac87c91aaa39b003432c91958ab211fa166c0471f52465474f8023096204ac784806700d201947e08fab1ebe47d40f591cc85870b341618408a3f7424c44a51f98aba0df40d151a783da0e540dc91a7052d47de45c884ea32b011c7d480631f5601847e091951f4547ce44d91f30d191f9e3f38888a32b128c8ca91f589461a4a167c00d002618e47d7863d059e3ea427980e68af318e434945758af215d42ea51f1a3e21a4a8f9c8b911a547c688788ca8447088c8c751ef85ce0a5288bc4bb222d47b639e86590c6947ae02c84a30ad246968e891a5037547a603081e3012d479e0f68fa6a3cb19642ac9118a3c7012c0dd800500fd4786332873b0ec6159c2b48fab00de1a2424e849f096e475425f8fa911a63a7c45c804b004620148efc1eb00fd47761ce91aaa3b335a46b391d9223211fc23c8e9f0036010401e84cf0096)) (q (ReplayFast.packedGroup 6 0x3eba8a3ce9f009e201c43f889d21a70224508c667091123f646a88fb21a5045608a8018916f21bc91348199d3e022440c88b70f3e1e343cc92551f6e3ed47d9871b0cca18ec39d868f119623fc42388ef24b223f4508849d0ace15f43b18f5f16930e441ce90911f45284624f84b714223ea247ec6890d023e8c8f78fb0916f206474f80891f4e22dc2b385910aee15ec2be85730b2a16247da8f5f0cca012c0f7839913e627bc25892791f5201bc34482a3087a47641db836306ba432c792816106d606ec7d988290f2222e47db88710aa522de7d38e9f03ee3e9c40c8e9f01120c5c34591471e4a23f45a4849f0b3a12dc7d492830f221dfc7db8fb50e3622dc4fb80810e6e04b49154b499f4e23f493a8b4924f701b424e527581120c5c34586850d121a047da8fa31f62013428a87051f6649ec4fb48fd9f4e02242d488fd1693007c7d38089062e1a2c7af804b24ea12c47d488e9093a1a1434486811f6a0ee47d18fb1073247d43828fb3169249ee3c88736a4eb022403f8807100a21fc45c88d5109e437c92c8fb124e71a0424e514790323a7c8a3927324ea011c026804b00923e8c7af8f090d120a8c08e9186a4eb12dc7d48023011218f424f807f142222dc34b8fb50e361e147db5273811235a46b389f309623ea42ad804121d211fc2d5862d0c52497e2f1849d002a133c2fd9072a28f206474f83170b4216a40fe8f5f0096050c8a392850036008c0348fa9093a18a423f5147828601e440288b9109e496424e86610d0a1a247da91471f454966044806f00d23e8c9088f0891fb01b424e86610d121a040a1844d1f463ec402682e70e0a498a474c08900de47347d191f51f6522de403887f11aa23a22b5c56b116316dc45888fd116d4956026804b1f463d7c916c3a721214846334920ca2ff18f433187050d21206674f80891f5612ac02788190f323ecc91088d3117220147d6804f0f1a3ed404484ab0f323ecc91088cb11fe224c8e88f5f0cce122c2b388d311722014908884702c648b45088fa90082068c1eb917f03ba3e8c032920d1e11206674f8fa703ee2062921cfb324771e447db522d809e0224255855b24763ea45089196a45304e403e48199d3e20647d552218c76465a909c687245148460f18089095649d28bfc0890cca12ac027848b23a2159c7af806b03ba058c7d6cf25003e286e0f8807e9033013c04484ab0cce20642444a118046234c45c8805141f050c03e48eb920a465a474c08911cf19948ea48d78d521b1a463c80722fe1a42436d17f100d206604484ab112623fc3fe92748f7f1c4434840899f5a1e8404447af840a49ca3aed14300f1160603692548aa315442ea41bd8a0e175204cc06d0b021272044cfa7037a3e8c04c8fad0cf6022424f875d00c61274909856721ae3ed433987951f661cec3b188f1120223a4242929d1f523c941b583ca8ebb06f47d18fa701323eb474f875d00da3d7c1ca81ef0f5e3ed40268083108e23fc43583cf0f3648b23d7c7891f591d7674f81bd1f463e9c7d680990cf6022424f849d0ace484c3d78fb30eba435c7da47af8f2a3eb23aec04d24f5154e22783ce837b02647d6867b0112127c037849d1f4e49543cd87950b2a16247af8fb3037a3a7c242929d1f523c941c5836b03d2151c50741bd9f5a026403790d71f6a49547af83991f661cec7db867b0112127c24e85730c02159c92f804b037a3ec433587630aa623ec7d4887f218e20ac92c45539f623ecc7da873b1f5a19143ae87af0c963eba0decfad013201bc2a9925f240614247d28f09089e04b40de475d9f6619147da873b1f6e3eb404c867b1ad23ec43de866b0f62286c3ae86a50c6a0d7c3a247af8cd61a9c3b188c511e106f603c81bd079d02667d6809924411d2639486a2813302643a48e9f00c23e8c02f8f5f072a3eac33a80471f5a1e243ca8fb51f6615a439d8763254a23da3a4c099008e00347d58089093e3eb42528fa90f421e243ca864f218e11fc7d38fb51f663c941c585a10b1207d41b5851514223e8c2b4806b1ebd14560fa836b10390a6648088d681333eb43d080988303133c2ea40999f4e3eac044849f1f5a1e243cd87951f6a3ecc338873b03023a7c04c8fa5253a3c941b584851f520f2c47388ff11de0a6433e86771f463ec41cb924285331e547d9836b1f561e247da86710a2a3e8c02d83970f123ed43ca8fb30e7619141e588eb11ce237c47f88c7109a23bc313829924861d7c35282e11f621ebc39486f48a2b494490185118a22171428a40999f5a1e547d9879b1f6e1e247da844f0e923e8c33e80988e93113c39d867100b60e5c041884910a2211c480887f11fe23a447d886b0ec60f241e7856906c60dac0f18f5f1e4a058c019928f034615043a440999f5a1e247da87951f661cec044849f05460a9494e83911e4a0dac04c83cb1f52121601b864f2232168404b43cb8c8a151c3a640999f5a1e547d98089093e4a74792836b05c21e247da873b0ce223ac47388e911be23fc480881911de21b4921876307963ec42b38569090a078c1848f5f0132025c7848121002203ec11881d883033ecc7db8fb51f4e022424f8fad009e12949088fa90c9e431c792838b03ea0dac0c08fa5103a1efc7d1481d872e43e404147bf9f6e3ed47d68d69240643547d882f90f621efc59e418183ea) (q (ReplayFast.packedGroup 6 0x2cba8d2c73b073215a447cc1bb0ec623e441551919e4a3e9c00280891f56128c7d491e51f660dac1c589ec91fb018404b48b781123eac3338005116e3d7c10088fd1f52462631e917ca1a7020c74fd1290d252d2647e8fa91f4e3e9422689f313e216742318791250523f600291e5098a49ba45bcfa71e4a3eac0028161234a3ed474f8fa300c222dc7d58687054a0a8c1c882fb23b23c2444c823311be209c0dc48b79e4a05847d3800501123e9474f8fa321a627cc2628fa916923ed434388fd054a237c1c888b6a1a73e9c0448fa5089a46247da85a921a5462633383990ad21fbc1e750d39f4e3e942268b4f1f831e142314fada31208f274fc089249e47d47da877f1f652d261cc91ea91fb02243338899091123a607c809f1df92076267850c90330a9415183a105ed1b462f586d0800b3a7c04482cf093e12ac7d58005008e01340258fa31ebe0b3634491b0800b3a7c04482cf09623ea42558fab093e20647d28d691ace001416682090ab60104874847f0c6e18b431486550cb23ebc7d9881d0ace15ec2be8fb51ebe19945a4873b0ec623dc46f884d11a246ac3478fa30df201bc7e08fb0903b497c2d542cd800a3a7c04482cf09623ea42558fab093e0b34101857d00da48b424e8fa30cc21a047d8881d10a221fc46a87991f6618ec34788e78e0222a63cf8fb6903b01b424e86811f6218a43308d69052e0a541c882f103ba076c78480110c1208e4281847d08fe179c83c42cd9d3e3c9400f800501120b3c2588fa909563eac40c8fa51ace3d7c0b081e7059a159c2bb857b0ae63ed45a481bb104e237c4268803235601e47d1806f0d12424415183a105f60bf40b68f090a26048c26a8efd007a0062166c00501123a7c16784ab1f5612c47d4849f0f1a3ed440e91cd00de3ecc7d1863b059a477240ec0891d3e0b3c2558fab000a127c3c68fb51692199424e86290d121a047d18fb123ba21244288847109a240443f88ff11be1fa446a88e10ffa209c03c81b9024208c440e868f0c3a1b6400582e105e2027408f8f08903b022474f84b11f52127c37c8faf2492495a166c84711fe1ff41668078800b3a7c04482cf09623ea42558fab093e20742ad804108fe18a40028f5f105315f493d40059d3e022416784b11f5220742ad849f008211fc32c8fb321d212ac7d58fa71ad2359c0f780050ace15dc2bd85731f6a19941cc873b0ec623bc47d88ff10fe21ac41584cf079a06ec2ea836302be17ac0d240059d3e3e9c0f78089059e12c47d4881d0ab6127c020847f0c5218dc2558fab093a01a403782cd1e123e8c3349147108e23fc3fe823300f200148d3481d859e127c74f808909623ea42558fab1f4e3c940fa88290afa01b424e91b30c521a143448fb51f46207428a83631f6621c62ac875690533e9c74f8f2503ea0b3c04484ab1f563d7c0b088a90ace15ec7da8665073206ec413882b1052237c43f88b911a223ec43887610ec60f3c30f873b0d1e3ecc3e5923a91530b3c24f80891d3e12ac7d58fa71e4a07d42588fa91ebe23a424e86850d123ed41dc8399041a27ba402c903115115e62b09190859f3a7c0448579059e159c2bd857d1f6a3d7c5a4880510fe201c41581eb23c5201633288fc859f15e474f90d324aa434c2bc8e9f0112494c7af8805059e3ed433288e71f594656178829491cf01b404481fb07220e9c7d19285052d0b3e402857924a63d7c03690d31d3e1a141d5922f059d20162bc92531ebe01b486982030112201c40288e710fe22e47d188d5109e19a414b839103ba004434991d50c6e18ec31e8fb3232a3ea2929d0d301124a3c7d1866924a63ed48ee928590a221fc46a86930c761e647d952539d3e494c2bc868525094a3e74f92530af21a24942c1eb059d494e8698089100a22e442788e71f4647748bac78d1f69239e403887f11aa434c2bc808900de1a2424e90910752239a869c5791d3e02247d390d322ea3ed43329253008e01347d18689093a12dc8ea8fa911a242b446f886f03ee3a7c0268fa300963d7c023857910323e940248f0905f6426c1c88081079e048409b8efd22ee02940e68019007211447928fb70a8e49e2929c0891f4e45d47da86650af2494c34486811f463ec404191bb0e0221447db887f11aa1a4c31d92798f223eca8bac8191f4a3a7c93c804d009601247d18f5f1e120bec8ba52798af21a14929d0d31d3e07dc167c57910323e9474f8089010201fc090802323a63ea425b849d059e0b32869c57910323e9474f8089100e434c43f8047009a012c02488d51f463d7c784868905f612748ba88e6a1a715e440c8fa50112201c402887f1172235442790d300da494c7da8665010647547d192758d121272929c0890d0a02648ea86630cd23ec49298fa2a1a7201445c884f100e21fc46a857901123d7c8a38fa300de1a24869849d11cf239c7da51478cd24982869c5790d0a201c43f88d510323e94044806f093a475430d86630d2e3ec437b82fd21361dc43c286f51f6e1aa43868fae8af33eac8a38e9f009e434c44d88b911a615e477e91d324b304dc03e50d39d3e013c8694579811248848cb8fb30c7a3ea42ac803d0af1451e8a38faaa4a70bf48ba522f83f648ba920c2fd0a2145563339154a457048c03e517580d60ec48ba51d985fa49022bcc0890cce465c2bc863724a6) (ReplayFast.packedGroup 6 0xa5a04ecf5f11323e9c0f688991f4e00143f58f5f0112027402c80511f563c2434482f91f4a14247d886630e0a0b7c8f588611f6a1a3c46588d111fe237c477886f10f50be603082fb05450b7e7af809d00b2441c7d5409d800a1fac03082f9093e44dc47380050fd6018417c849f253a022444c8fa7000a08ec4308fb51ebe0e6433287eb0d12018417c849f093a15cc89b85671ace3c940b0802d03762094415890110fe1fa447d87630ec21cec0058fb3013a0b7c78491bf1dfa00c400c8fad02da08cc1ae89d885bf00144308fb50a123ec43d8923a85b30b641f782dea2d316f4289513784761fac344800500c20be424f927ca20f488c3f54899800a1fac0308f5f0416226411d8689097e0a8c3d7809701360b849488f25003600c40908f0902c23bf404f80f9102a24043f491be9133001410587eb00c23d7c02c80511f563c2434484bf25251fae7af8fa30fd62262862c14f023d427e37c868c904f187434747eb800a015c11d8063097e1fac00287af24d51fae0028057047621847da839d041612fc04486690fd63c244548fa523562144426887f11be235447d8827213e06ec0af81611e4a00cc8fc91ff1f65427e0448005097e47ac03186690ace12743408fb11f5f1c1434748a9829e48123f5c00500ae08ec4308fb5073a082c25f8063011219a43f58fa5253646ac42688df104e08cc8dc47eb800a082c11d84bf00c648143d7809702a23c9400d8efd02c208cc0dc91bf0fd6209244ccf5f1f463e9c1ca80892356211c47f886b00ae08ec00288610772479c1e78899040e3c9422891f5248522667d18fa7072a27ba449c131220d206e04f80f88fdf005c07142f99ebe0be4002823b10c23ed48f580890fde199474f91dc8fdf00141058089047621847da8665097e018c7d186890546025c04d82e1006204840878efd1e12027c07c881b10fe235445442f98112001411d88611f6a199425f91eb1ebe018c7d390d307323e8c344849d0ace15dc3f78fa5253a42441518f2505fa0be417d81e902c2144c1db8f09037613541ae88250032240400d80310fd246fc77e47ef800a12fc0318689093a159c4308fb50732022433291eb0d261fbc46588ff11de21ee8f08fb3000a12fc4308fb507321e447db844f079e07a4792803323d1218625f857b23851f9e2dc85bd0a1d0dde3338893218a465a11dc89903c63eac00280891ace45a43f3849f09463ea401b823b1f4a48148ec809702a23d7c00a81e51e4a156c865847b033e0ddc84f423ba2d21e347da879f1f6e00140448fab0fce128c7d48037093e47ac43d889903c6199c6b48d670e361a3c46588cf11fe23d4423886123ba0a547af82e500be3c24049814b02423bf4229833305763ebc32a913708fe11f42aa84eb047523b632a92488fcf45a48f580891f56199c00291d51e4a23b47af91d91f5200b43cc87e71f6523b68b4887b11da3eaa83ac43d20e945a644c8fab01123e9c8b4849f09463ea49338005006e3e9c0f1855b08fe11ec32a924124a945a643d8fa711323eac917926690f722640f180891f5600147d18061232245a2419c83307d2230443d5169a2d23c948eac0891f56199c8ea917ca4ab07b47af525386c6068a8b4cfa301123eac333925322d2226c45c88d311533e8c04491eb0d1a22a400280890e361c047d28fb122770bf489d5169800a475c7da80611132078c0448fab0cce122c8e885671ebe0e9c152829f0d0645a47d85253913207cc7d351eb800a022431d863d1f6647947d451d780c2484a8d2c23313ad23e643f88509127211c449829709160e44478c56703b9226644c8fab000a081c8f5849f0112128c7d4855b21d2446432a92411ebe47947d991d50cce494c7d191a51f4e1e347da8569073a1cec47c876302be23c4865890106c6475a8d2c0890cce47ac24f84a31f52156c874800523ca3ecc88c865524a63e8c10392411ebe3ebc8ea8033072a451c428884710fe23fc46a886b0d1e0f3438683631f6e068c3c2815f234a3ed2920c03300be49040495253800a4916103803311f949060b190f70032035c2f584d189a213ea917d1d5000a081c04486670d26232c47f8847228e3d7c02f8163248947ae8ea80890cce45f28eac005011218dc31e928aa257437c173912aa2eb087c05e48b7899e13ea44cc00501123eac8ea84a31f5247947d988b711323e8c792866723b23d7c0b0917511f31cec2b4839d11f1478e17387052259475645b88991f463eac8ea8f5f11db0224333878d0f323ed47d9873b0ad223b48e851d59f563c9400280890cce47547d9863b23b23ea401687e78a8e1f9a8ecc037098a471a8eac799116d1f9e3f38470a34f1aa482b4899800a22dc0308fab0112082c44c9191893e128c473c097006e3ea244cc8b71e4a3eac002806124263ed4044866723223d7c0b0856923a2226c44c88b911be234c41381bb07220a9434188e71f614646002820b00c2022433383a7053e0a943418fb122d2159c245889b1172234c473c7991f6618ec473868ca2d30b8400281db03ba08c400880910242042c784923f112e46d407d4fc18cce45a245bcfa71e4a02247d58667000a22dc24f84a31f5247947d9838b06d646441008f5f02c246947da8fc123ea3e8a7e0c005006e0184343809505463f040a792409f833e9c7d2844d1f82)))) (q (q (ReplayFast.packedGroup 6 0x1fd482790551fd643f417f814f23ce402a929c02f08e209ec2a092529f5719a47d5525f893e12dc812903f0e063e8a27fc49f0966433c82444f989f216f427f4d698cea016c1738d6891d718f44758e9ea4af0c2434182a6a4ab058c3e2918691eb0c2447a52518032073408f4fad9f5a3a7a2abc43f076d15462ab8550837305840f481b8a49f1c74346524987b2116a7dbc4d70d8d229601484e1114714bc45288a32126443c7db524380aa211c1759264a197058c865524186ae0e1291fc687054548ee4828696a45f233434651f3a3e61222911c5c90ba6143a90ec2eb0db148662d4809091f7018447d52178ac61202908c62f0d8d482e35580a7814e0aca8ffc051252d47e674f84e121c146ee21c8460a2f746ec3e150958c82027c01482bb017e4254237481585ca04d4029809f0052138407c8815212611bc30d917aa3e3137c87f51eb8c2214c2892d0ff21c34384297452d8f86449429651e9805a04cc04f84e122e9479e22c872b06a10d4e22c8352a3c718e4387868ca3c3015c8a34fab9f4e1c747d550d39f4e1c7483390d2a3bb122438191f2a3ab232c8e7d10f0f8546fe02a91898cce46228dec63d0d2546ee88788cb232d46e635491ec8317062c0b651b78c761a4a74fc0291d3d46ce38e8696a363191423851a9836206bc56f51a38ab611fa8c8c0371dfb193c23e40fb9dfa03ea8c1c5c50c3145ee1728900a2c31ba415151538832416a89bc439047544a61ca9206a20f0d640b650eb846643aa877c61b08dd43ae07b91b500154386437888ca0ff0e545a045c3847e170c83f50d391961a5e34b861b0d2942be2ff823ea157195445b509b8ac641aa840c063219d41fe11d823f07ea0fdc2e2816d215d41be6b18d650ba94166304823e9f7713842374fb7a50e11ba7dac64b1f671c8c3514fb18a3e2d8a7d6c9051f453eae8948fa29f533e8c31e802d21553e9e02992109f4b19a414a4fa38c7a1a427afc6670e3a122489285309e4b014c1728295236e03ea784c71d0e163eea77ed1b705213a7e27090fe91ff015447f4d69a4161f0a6b3c63b0d2d2d2632a847c91cb058c4724a218f121e544f2c6ad0c691ace14c86b2939f030c00c48398fc2118a408c5ff20c109ce04f821f004a02f413988391021241e1c8877892071794114490181f246dc14a48ff8f8619d4172920a91f7144447bc2fd11eb1a0c15148ef8bf6466a474c609088e4182473ca2113ca092c4e748e583b2077421f860920c103ce07990e691bf01948de48d58cd246ea464c4ab239d230610a906e917f19a48f147bf8c721efa45cc66921a522d610b8fac890b130c24248a78f5a4162450c04924211d2633b87488a2b013428a489f8dfe46a244dc04d2419226602d924e910f016c93f42378bd641fa110c2110441084e10982368f671e9c3d947b98f4e1ee23dac7a70f691ede3d387b68147221c051487f918222fa43dc8c111411fce43f87f2900f21fc40348799172226a43bc8e5113d1fb648187ec8b6f241c2db487591be23da41cc8df107121be47a88a6906f23d441b480d920220323f2c8ff0fc9189e46486268b6f22d42db43e990ee0fa2404c87907d11fb643a83e881472024051400b8fda002a3f2c7e500151fce3f9800a90d718cc3644851842a4872423c055247d20ae03691b2904b082c8d1482180b6486240bc7ab22c11fa6321917a8de71ea437947c380b6454a3e0c43721011ef63d490ee8ec301ac41047458cfa43820b6c21902d91ab63d58744890f1ea43de44658f521f02166c7a90f85089e10a822684530854114422f842a08ba122c7ad0d5908fe10b823e847b085c122423b842e08f204cc685013103f6035921681db019c928409d8f5203b2044c06f213500162438591000a121c2628fa9093e0b3407e8fab0476016c7d180551e12027402f8089029e04348c381db1e4a0e9c7d381f31691022616680fd1f5608ec02d8fa30112199c002809d00be359c0488011006600c40ee8f251dfa0e9c10f8fa703e6420c48b80b708c9121e3b0856701fa3eac002809d011247ac24384a323b23ea2243c66723e2121a3b0c2cd01fa3eac11d80551e12001404e805f21d6025c086801103b1141e0a790ea859b0014100809c83ff06fc00c40fd800a03f425f8005013a1a2402f91b081fb001425f8fa3059a3e9c044866901fa078c002809d00be47ac2be849d03fe46f434088a907223ec42838fa4859b03f40f18005013a017c934809681fb1d84002809d00be0b3407e47c581fe006207ec09d0afa02247d186690ec2001404e805f093a1a047d891eb040203f47d381ff115246f47d283910a0f0b9c38291db052507fe002809d1ace07fa07ec005013a08048f5876100be12743408fb123863ed40448fa30cd2359c6b483bf072e03f47848507237a1fa414982e105ce3e940a7927101263c940078031023e3bf421f821f076a1f141f68357044e270c4ea836b0f62490a3f4d1eb000a027402f808910a2211c43f88ff11aa21ac34783cd0e0a1c047d28fb7029e49c4792836b24f103f60448669000a027402f805305e2020c428884b10fe23d446a88170d1e1c147d287e90126004401881d91dfa08c404f80fc8fd7187436c47e98fd200120ffc05f03fe025c00881dd03b20e948c147e9824205444744761897e001216fc6691d3e) (ReplayFast.packedGroup 6 0x16042848f9f1e22015c1ca903f05ca04d411980fa879343ec1e45261804e0adc13c50fb8c6e43ec7de86470c92499a87dd17b209200947f588411f8e00d494282891f3e0d8c1ca9219109a1e6c94143c9a2f641240128feb10823f1c9308f9f072a4864424884d216242fc87d8fbd006a1944144879b06c60f2482a50fba2f64124945902523ca431c8298f5b06d643ea945d17b209200bc13d83690f2a414a930d17b209200947f588411f8e08042c0903100b64984788920d109242c48ec9025250a3ef4943802f1eb609ec019816306c60da40d1855d20a54a1e016836704f54a162648035238d49868bd90490b0240c426488411f8e49848ec9284a4c3016c02f8201004a3fac049801b006a00c47de8f07056e09e441d9067221e20841c89260a50b4094264814b1e0e13e481f84e109422d6a930c8df0ace123290cc05724c145ee0128feb10823f1c334917b206212fc89b927f0d1e232c8338fa724323c4402b85091f3e413c100857d05ce0a4c1c888dea4ff18f431d9267a04a479482952198cd23e9c14a8f1105ce499a8bdd17b094e40fa8bdd219204a4794829863b108245ec7e3521990823f1c02d86690c7a128c8be484180c221048249219093e12fc2629031207e4094475863d1e0e4a14018918900b23e7c1008090a4332104824921900c24a747ad928b166249fc94380970c521a242d091192062128c812528b86d60d9c8298fbd006a196c144528780c20a94151843d004a3fac420904924320efc93f91c7076e0fb4226845b165d49fe01b8035204a4a1c7de484180c200947f58e611cba132493f867d253a12147de8795054a3d6c8128649005e414c1c8836d04f61e6c4209283a0aa42fc1e4c44f0791486690c92830f2a4122941d21923ca40941b18061077e18f49438fbd006a4a0c81884a3232e234485f928b012e4a14048528b804a3fac0f1844d07a14a1e31e80251fd600bc13d90b1226e233434b84ad207d486603083bf20a648647de838b0c8e4a1a937c02f094649bc13d5287840e00cc94e8091097e1324818928520914866829836300c20efc0128feb1cc2397401a927f209218ec94190310cce4864942809703c6168422683d1217e234434984a3204a197488c52858cce127c2629197207e409446588eb221e3c1c0a58f1100aa122290cd21901294a0e01a8061097e1a2484891c705460d5c21e83b6a2630cbc8988696a4ff00d40309074a4f319441435271a16248ba937d0b1119a465a935c8d30d2d3f7e916900a8a6b14d47ef400980a2204c411800901e9280e81282751fd63c1c16c84f9056e1384501526591221fd413d523d8e3a47fe8ea8690a3cf07e404851378e3a40fa885c2d1050541d633e8651054a0a8c1449075050d43ae32e8288835706ac3f248fb882e116c285c3f705b5002e407800a84e747fc7cf42418cba0a1a012c025048209cc47d8fc6804b09cc7e38061004a3c1c0188151097e0252012c2411e2240fc09482731f8e142c7ad8025013e018425f92750afa3e7c028816121d5225616482868b873c1c7ad8227024a442a139c2730a163d6c2e184c5097e13248129031207e412401687c3112a424c85890ff1d3e135c7838151226e077c10582012253402c8948f9ea26f0ad416490dd1f79170e139850b1eb644dc0a8903f1e0e170c805820b13e607947cf91d9204a13e48e0c4e116b5170e89b850b1eb607cc0a8827304823c444f98085011608042e1923d1f3d44de139828d04823c44902900b013608047cf83b904660e5456fd05915bd09ce81f849f051a142c7ad82411e224704824879b20aa09cc412809b201608047cf83b9026611441198395132244dc4a342738f3641542858f5b04823c4409081511e0e18443d0900b03e6114413984d709c2464481251c1893e129c2569031204a018c01b91e523b2025c8298f9f03c6082c8fa900a8a1700cc103850b2062018c3f8c4bf012d142e01982411e220154285812102a240fc78391c123ce3f1c89d87f1108e413a8f3c50b207e47041208f1102a23c1c090805500661fc43e151c1894e128482491bfa18e40923f8c09f112a225c84991b501ee08cc7cf91c723b213248128e9f2091142e103809b098a4094264904904823c4424f91be88e7222c23842f98c1243ca120c14f00ba09048128037098a0252120c14f0482006c01a803300623ef47ad8f070c920be424f84bf099240c4824903f0cce479a17cc09b240a078c100900b1f3e0d9c10f81610fe209ea120c14f00ba025424f814f00ba090482484c90129090617c824124ca40fa17cc6610cd20be47e342418062053c02e809504821314812424188e63ef402e8031029e025424f903f0482142c22b8fc70cc20be2239c05d0062053c04a849f207e029416480e7050e18a423982f9204a142c7e35151831e10742f5905a88af00bc31f8691119a424c858846f04f2135c15a91c084831c747f5805d0e06413c17f814b22ee1c6482a86f7014a00c472e809122a2115c0ff8240a4d318fc34952678a12413a285c66923ce49940a580950122499c7d1871d0a163faa933c8cb239e12fc818450b82961bdc3818719209e415417f915122ee142c22b820121e549962338f0709f213847d6871d1fd6053c09f895ea3cf00d401980311f7a3d6c7838e9f1f5a224438187190e3a)) (q (ReplayFast.packedGroup 6 0x40c433680251dde09cc7308e5d00ce1b748ab8fbc8dbb010c83a45618082426a2aad04f09fe40c433680251dde008c89144ff804a3bbc27f804b21a913fe07c8feb209e09cc81f870b00d219ec0128eef1cc239742b08f5b003e44e403c87fd1002419c411912f223e3f1c36e849f09fe12bc2b390250b0215cc3278f9f037a05840dd8555072211fc153803d00860b847838fbd237f0adc19746dda09e03e47f580251dde15847ad801f227201e43fe9067223e3f1c400886f0ffe42c4139903f0e1601a47308e5d0dba40948fd8f07237e3ef401d9074a37f0094777801f0c9209ec943836d25691b76400886f0ffe42c481f80691cc2397432784b9219e140c29784d721c642d450185351f7a00f42af8f0720a6191c930456184e640fc03480251dde398472e91bf0dba006c0108023003a3ef48128f070ca212e423f90b5219e15842768534a37f009477784af237d1b760128eef00fa1ff44009067225e1b728f7d0751f791b7682780f91fd6447c7e3827300d219ec36e82a2837b140c0de511f8cde47ba36ec0f91fd6413c81f870b05c20cc4226845320161e7482a427381f23fac82780251dde3c44175812d0dba402c88f906710264af47e380fd04e54b1629792c390de200288fc6dd20164b040128eef01f23fac09680490ffa01f403c8819223e40c2960c0251dde006c010801f1f7a3d6c95fc651254f0de414446dd804a3bbc36e8023003e4a9a95ec66f11354aee1b492be8dbb03e47f5904f05d60094777812d00924aa4400912f0dba1c2c81f46dd889a0cc236dc6db0c421b72954c0251dde01f403c81ef03ea3e7c7ad8581218e40c42529024a507192423743c98cde0074091928281f303e495d92bd1e0e0094777903f02760f247de801d2552431c7ad87a120160d9c0fa80790f2a1ffc82990b1257f191c13d52bda07e3c1c0128eef204a13e425791c0a5770f247de903f093e009477780f91e0e0074954904f027601f43ff9093256e4aec81252b78c923eea1e4c3c9207d4ad6829879720154abe00e912287934ad481292af0792009477780f91e0e0074954904f0276138427c807d12be1ffc1a2909316de11bc383864520aa1e3c82952b5a55e0f2432880f91e0e413c0128eef256a40fc09d92b7257712e481892b98cda4aca95bc6a3068a257295ad2af01f23c1c0128eef0cc219ec818903f2567007409d9122a55f19440128eef093e1e8480592af204a010c863847f1eb607d42d089f897e719ec35143c98ca2009477780f91e0e00748278287001a010c81283c91f8e4abc5f952ad86ae0eda1e4c651050e00fc02183c9114511ce322854708e50f26827866f1eb6409407c8f072552009477781f5255a1ff483392191f3e4abc81f83c92563160481852af804a4aac77752ad804a3bbc00e807f255712bc81f50c9a1920f32954c0251dde01340248fc701da3c42951c02503ee3bba07cd03f004a3bbc3d0900b01f23f1c0768f11025e4a6c0128eef01da3c44024904f25464094011807d0ffa443c423903100de12f4867911f0b2a27ca951c0251dde00f432784c3218e11fc7ad85a103ea27ca94dc0251dde127c25784a9204a40c401e864f08fe01bc95140f9a016413c0128eef009a19bc94d8f11025e0bc414a884b109e46d48e480f900064a2c03c84af03ea4a9e81292a5a18e3d6a951c589219d4a6e0a6900b004a3bbc0a281f7122e4a6c24f84a9206201a42ca90cea5370094777895d01021ff48e784bd20614a5e0128eef003600841438fbca527051403e528f8c9e4092945c66f009a04bc941c2f124ff01f48a18294a3f7009477781390e1613842975139804a3bbc0f390d58b023e7a5f9c0251dde03b486a8f1105c2012404f812317e640c488f807b25461ff288fc0251dde16040f58f9ea21701ac83a4f25804a3bbc0f781e720160de47ad4a03897211f2451c7a120150f26336804f003a04ec1e484889033009477787f1895240fa3d7c02503d63bba17bc0fb05920a1c8ce86290c560dbc40c82f700260a8415983a308110f2688f807a81f70dd488540258f5e00948188063006203ec805820b0fe100963d7803101f6402c10580250cce19d48248fc7099223f2012c7af006203ec805820b004a3fac1e4904909922094090814b012e471c78880611f3e08cc7928fc6879300947f5927f0792018402e8fc71e223e9c83388cb102a40fa1e4c7af006203ec805820b012e49fc0128feb093e131481f9025102a0f2442088ca902b1c7425386908f5f1ebc81f480b8f4241223d7c02501f6402c10587af006e131489c47af804a3fac783814123f63e7c812802909c2228c5018f11013e01443d7806300c240c47e384a110291ebe8fd8f9f1e0e03ec805820b004a3fac3d780971eb600d40b08fbd056e1f9440580be940703ec805820b23f63e7c012805d0f5e025c7ad803503ca280c7de48a3804a3fac24f84bf099240c482480590e3a228a8fdcf07004a3fac8ec902523f6127c264903f209205042708e9f0e3a4382933c86f0a5d47ee78391d9204a00947f591c7006a3ef416c82b7207e45ee27084f9162143ee26b848923f611ba420d1cf1f8d0f2625680251fd61c747d68f0700623e8c465910f00c2122402c80551f3e3c44100814b012103ee0128feb10823f1c8bd9049079219d43379031209e) (q (ReplayFast.packedGroup 6 0xa8484882a5060e0c0c8188015001a0e847de80fb08120dbc1b0862d05110bde80580251dde1bdc09680f90dd20bda1d1d12f065d03ee0128eef00920e847de80fb0aee3c1a1d0c6670956207a17bc3a1074603e434180251dde01241518013001a01bc81884ab0cce0bdc7de881f804218ae31f835285ef398472e82f70aee3c1c07d91dc8aef199c0128eef09564aba17bc283050e0dd431582b308110b8e35582b2844b03e43418f1105c64124901872900de01ac8188f9f0aee0bdc3ff90b1044a009477787a10b52402c0f789f8844b03e434182fd05421ca40128eef0e8a1a8c7de86370c561934010827904f61bd482982b50c0e11041b4834b044a11922bbc0251dde127c252928f0d450b8e78880251dde0b8c0bf82f7804a3bbc0248fdf1e0e0bdc7de802125690bde07c82fd0d0600947778e611cba0b2401d82a3050e0bdc035865d20163e7c81281ef0abf008c03f42e3804a3bbc788804905c513fe0b3853e85c7009477787fd221e03e417e8683054601bc81884ab142103e682780f920920b8c2bb8fbd09fe18fc33188c70d2113fe27f8f9f05c6028c783904f01f2412433180251dde234c8e48fdf1e22019440f80251dde028c78382e311a647242af51398c7e198c382927124c13f7e00e8049245515de82780f9209215dc463c703207d15de2bb91c911a60b8c0518f07209e03e48248663004a3bbc7d18691204a18dc31d903f0086414c95985592062497c23f457789fe3e7c17180a31e0e413c07c90490cc600947778577008e207e026804f1f8e40c481f87031f5a409434ac57d096e49d22bbc2e3004a3bbc0518f070abf007492c44ff85c6009477780a31e0e007402591df05c6413c07c90490cc64724469903f0e061a52278c37b05111336021847e88b31224818443d803a198c09d870306a7231c03e4301804a05fc77742e3804a3bbc07c817f2091088e2bb85730ba9028e07c9049004a3bbc051817f896640fa051c0251dde0d4c81882e3009601347cf8fc7245a0d4c81880251dde0b8c0268fc70d120124788804b1f3e011c0bf80f92092028c7de863f22ae413c3318e611cba402c22c8feb0e0a42441518691087a0eb418088cd11a6102485891c921ba43f404082b51eb6048401c822288b3009477782e300923c44052804d1f8e012c7cf804701f241240518fbd0c7e0d4c818904f0cc6053417d808924a200f401c903f204a3d6c3818fa3216e4a1a171c17f01f241240518fbd0c7e455c8278663004a3bbc171807e85d3135c237422588b2402a0bfc0f92092028c7de863f209e198c112817f05c747248fe422586a640c40128eef009601347cf8fc703ee3f7a0bfd157004a3bbc8f9807c8147455c0128eef01463c44024817f00fa04bc81f417f81463c4482780f92092198c3fe91c92272236c4698feb0e0a1a4430e921c82bf00940f88eee8147028c01d8353206201a4052801902be08947ad9157004a3bbc7308e5d0a060b8c7f582c91fba463c10e85eb09ea06f48c9816b06c63e7c02581e700fe05fc40f880285c7413c07c9049207e1c0c0128eef062e051c8fd40a380760d4c8188069014a006407782251eb6455c056904f01f2412433180251dde398472e8121029a40fc7f5870303e202048e488d31f461a4481286370c76414c051804b1f3e05ac0de84f10abe1202051d04f01f241243818663004a3bbc7ad81f10102472446986910c3a200443787fd11b61ffc0af8e5b21ce1b6429785310dae0ba417184cd0c1e18443da80a31221089601d915706a640c482780f92092198c0128eef257a3c4405280690032058c7cf804b23e601f48e488d3044a40fc3818fa30d22409431d84ff20a508960128eef00760d4c81892bd1e2201a4052801902c63e7c025915723e601f4400886f02ce0d4c81880f92092413c7308e5d037a40fc11287030a5e135c8b251f3a3e640fa95ec03b22ae4b1c95e8feaa58f00947778049209e03e482486630e0a0bac096807d1002472489788d3065e3e8c34882b5204a18ec8c9838320a54af60128eef0092455c89c92b5825601f289cc03b2392234c89c529785e23e928abc0251dde00840118fbd204a197481f915723e64ad41649296a56b413c07c9049207e1c0c8fdc73512c947ce01281451ddd47761628408a2af40fc07c90490036009477780211f7a008c812801f1eb613fc829863b02420d4c818904f0cc61c0c34888cf10de14bc26b8a1b896e42d227fc65d0ac60e0c24080d905150d4e82780f92092198c0128eef009e0d4c09084892246225c00d80210046007c4378fbd204a3d6c32e903f0e0609cc297863b09ae485c8294353804a3bbc027904f01f2412433184ff003600f401d8039204a3ef47ad863d23e60094777804f06a6472450d435381f24124827870120aa1c147f586f70c7a210c94390dd20160ad41a95139a09e03e4824866305920a1c31b8692a1ab156c87444ff89fe40fa831c06520c513fe0128eef009e413c07c90490cc61c0c13984ff028a122431b863d0c76007c44b902520a63d6c43785630a5e135c24044ff804a3bbc027904f01f241243318273224618dc31f81471f7a22547f542738cc6477207cc0251dde03e47f5814309fe40c440c82728aab07c403c4273a09e13fc81880f91fd609cc6b48fc684e71554812904f09fe) (ReplayFast.packedGroup 6 0x11647de8331082e0b242e143319eb600947778301201607d40048fc7003e3c4402483310c3640fc09780790ffe1ff48e490b120ce234c90682951fd60b84278834f056a133422c8fbc89e303e40128eef0dee1ca482484b30d2d13360128eef1eb6007c0048fc70602402c788804903ea04bc03c87fd221e1ffc40682b505923c1c04f80bf09ae138481290b5093e1f0c25b903088b30d9c13b43818cee1a8a198d03f1eb600947778301201607d40048fc7003e3c4402480f9025e01e43fe88012392419c89788d307021bdc1988feb0e52412433484b30d210cc637b80091f8e3c4407c8fa705ca41241988727089e41521c0c0251dde3d6c00f80091f8e0c048058f11009207d409780790ffa419c1c09049099a3fac1728459241913361c09049004a3bbc7ad801f00123f1c180900b1e2201240fa812f00f21ff4833835105c20a5422cc291072a3e7c33a92b0879f1f0c95843ad8c9e48d21c0c0251dde3d6c00f80091f8e0c048058f11009207d409780792392234c33484b30d250c061808f5a860f08947884301804a3bbc788812b0f4241240048fc70cd20094777801f1e220124180807d2392234c8de902506071a4c31b863f0c763ef4829804309e109be32e84cc844b00940958eee82e3191c1b68079107a09ea05dc03f257d0026004904911460e040049049004a3bbc78882251fd604b402480bb1f7a008495487ff100242c441b92bb20a605c47cf81ef06060d8c1b38f5b0aba09bc0d04171804a3bbc0fb80bb1f7a3c4407c8683044a3fac004904906060d9c7ad816300d600947778021009204b495487ff21624aec8298803217e0e043c790550aa60e4415390a303ba0c1c07dc60520c102ee0128eef044a3fac1c08009209203ec788812d01f21a0c0248e611cba1d14261902500464aa43ff8803101a42fc1d6806b22160a9401d803f07223c1c7ad809f03ea27dc1e783cd21ce0c9c0b880ba875b002482480fb004a3bbc1128feb07023e7c0f789f70f3640fc38f90548703002482480fb1e2208947f581e3070240941d6900b08b23ef4261874488b30c0c1b392a4875b193c0128eef025a03e434180490d461e7425c9055206240fc38f881e8703078c004904901f600947778f11044a3fac096804901f2008c1c090530c8a0eb480584591f7a01e43ff90b104f60db41048f5a88b31a0c32883dd07c60a940068288875b0094777802325521ffc85892bb1f7a16a43a243818012412407d838084df0874119844d04dd0e0607c86830c9a16a4351437d82b603a2181c0251dde0084096804900f21ffc85892bb20a6200c85f878f20aa113c1e842d1804a3bbc02484b9093e1162004c0251dde3c441128feb025a03e4341830105a2078c04087fd100642fc18182a3054a0b841c880091f3e1d84913900a801308cc00443038602009477782251fd63c4409682d103c602043fe910f009201bc508903085a30094777822501f21a0c7308e5d06fa3d6c1c08fbd116a01ac3b082a3054a402c1838303075a07d420480251dde3c447f5812d122e054c226803b05a227c420a8282916b009477782251fd60df47ad80fb1f3e079c89b4381860200947778f11009208947f5812d06fa3d6c00f807d0ffe42c407d80f90d0618fc87e827b20160db482987611f3e079c4fb871b0f2641521bec301004a3bbc1128feb1e2204b407c86830092398472e837d00d6058c15182a5060e0c0c1d383ad0812402c45a8fbd004218fc8d1807d0ffe424c8589253257609ec812905306c60e0245ac03f06fe0a0c20f919886fb0c0407d80251dde3c441128feb025a01247cf837d23ba22d400d802100463ef48759024916b00947778f11009208947f5812d01f60c047cf837d23ba01f43ff8801216220dc8ad8fbd2346437445a81eb046600544fb819d064e0874137515b860200947778f11009208947f5812d00fa1ffc84980fb1f3e0df48ee90530c7600fc144865d204a11c42a0915b03454776829863b06c647743ff90b123d609ec8ef51eb804a3bbc01091df9f7a3c9489bd13713ed47760128eef00fa02040108f251f790df67cf80251dde08947f58f11025a01248b08fbd004218fc8ee836306fa09ec805884303de472403c51dd9e2208947f591611f7a468c8ad91a58aba068a8d1c0251dde00e40208f07204a413c258884323923f7a8b0c03f0cb60e0c144515b802a22d67cf80251dde03e43418f11116a07ac8d2456b8bde14cc2b55157807a11ea83ac4b72345413e31f9260918f197402184808dbb15dc03e42f7886a417207dc6f7004a3bbc78882251fd604b407c80fb20921c9c81f9055118e1b747de82f71e0e0b640ab82b712a50bde07c82f720161a0c46382a305c24b040128eef025a012494d807d100244bc22983308dbb398472e903f004a3bbc78882251fd604b483a86dd0076409427c8f0702ae13844d548c785ee402c0128eef025a01240379031103f009477784a92582207c03e42f7804a3bbc0968049089e0bdc037806b20623e7c25481ef0102207e400886f23d50bde0128eef01f21a0c7308e5d05460b84198886323924aa400d802123dd03ee0128eef025a03e434180fb05ee45822bbd1c924d50bde0128eef009201bc03590311f3e12ac33381ef22b503ee0128eef0dee04b407c86830092398472e900b05ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4322181c049025a01e217ac1f5250e20f404042ef8cea0a52176d261027244d20b2c16506c10b460339256844b18fc01087ff0ffa42c483390dd04f63e9420782ab004905fe0108139226a413a07cc13701010096334804d1f4a05fc14b4003800603e4284802482ff0d5421582f510b620220afc6690c7e493a012d031207e057c7de80f9000604ac7e3867502fe00947778021028b0514891417f800603e428488192061057e00180f9004a3bbc0af85090fe240c20afc0f90006057c284903082bf05fc07c800302563f1c7308e5d02be412432882251eb60bb416882ef1f3e0c0c1b7837b06ea414c183828722ba102411c83a507c6075a183c0251dde007c021847320490c0e17680251dde08947ad801f02be412432880f9000604ac7e38289008640943cb847320a50c060ae895e85df009477782251eb6007c07c800302563f1c02681e724110b4617680251dde08947ad801f02be412432880f90cee000c0958fc70cea05fc0268e611cba0044144836f06f60dd482982d11f3e05b40f3853900fe1ffc84982bf241e4092168c01702d61ab431a86ab08120c2c11c82d1023d0bb60128eef044a3d6c00f80f9000604ac7e3804d201607d490442bf8a8e46c2112c15f209203e40bf80251dde000c0958fc7009a00fc95f900b044a058c15f87fd25460c0403f42bf81f2000c095884082bf0094777815f05de0bb47ad803f22c20de482982890c760afa176c15f01f2000c0958fc7004a3bbc02682ec85df057c07c800302563f1c0128eef009a0894177817f00060094777916102c6414c31d88c90603008c00e90251e0e029485e415f804a3bbc0af81f72015057e0128eef02be0de40f88f5a85a30484891415f83c61ebc7cf82d102be3d6a168c17f004a3bbc07c800302563f1c026803f02c60a2431b837682ff0094777800300ca3e7c0f5800300ca01a481880251dde05fc82484ab044a03e40958fc705a2009477784ab009a0de4177cf5b05db007c90442d1804a3bbc0018069206205fc824800d051218dc15fc65d204a008c464422581f2000c09591291f8d05fe07c800302563f1c034903100ca3e7c006865105120d8c79287a12016221c1ca90f88257019c47a40098cd21a4a001c17f004a3bbc788804900064094011830700fa47244698009025646f4824412b8f4204aa004c12b00123f1c334880a8257402c0128eef1e2200247e3822503ee0afc0958f9f072a08cc82c89d8825705fc0128eef00064094011830700123f1c0959225206104ae11282bf0256058c036857d03b90afe0128eef02fe3c440248003204a008c183807d0ffa419c0048fc707220ee414b8821057d0896805817f004a3bbc788804900064094011830700fa1ff483380091f8e08947cf83b9110e0e548a39031209208cc25e8ade844b07f4095417f804a3bbc00192ab204902f60d990e6800704ac0048fc7004a3bbc78880491cb6397c05e90c72092000c7de8021037208940bf41b98c7e008433480490ffe1ff4858906721ba09ec4508fa5052e0d5420782ed05de03de43988530581000e0048fc70256010486390490cd2156c0128eef1e22012432e88c720ea11fc26b9031093e40fc3e1812f112e2274891852d236a201c00180f704a6020205ec1b9209204ac02082d12136414c31d80251dde3c44091809f003a01242ad847f08f6197426b8fbd017a1ffc0bfc17f00f902f60128eef003a203485880bd257609ec10e900b06c608240d042d180123f1c0128eef037241243348f11093e3f7c3fe906700920a5c8e488d306020b44805430180123f1c334812b00820e547cf869302c618dc31f863b1f7a414c1c185630516231c3fc81a485a300247e380251dde3c440dc90490cd23f7c8e488d3060506e6863812b80123f1c0128eef1e2201247ad801f0602402c0fa812b024201e40798f9f037219d415fc6692062160482441b99e220094777804900123f1c7ad801f0602402c0fa812b024201e40798f9f0ffa443c0dc9049057e409481f84af079d0b1e01d8286857f00247e380251dde0c048058f5b003e3c4402481f50256048403c87fd20ce48347f581b92092193c07c87290cee0094777801f009207d409080790ffa443c16886a2837300247e38301201600947778f1100923d6c00f81f50256048403c87fd20ce48347f58803217e1ffc85890fd1f7a06e481280430cba40fc15f83d106c6133414542bf804a3bbc7888f5b0602402c0048fc70256012400f81f5024201e43fe9067052e48347f587ff216243f47de81b9204a40fc259865d00860e4c14a82ef05da0b848e488d301f21b4c72d8e611cba397c34b86930e3218ec82a84cd20a60a2c1638373066202b4905840908961eec40487ed10aa242415f87b317610cc60128155025506e6180900b004a3bbc7ad801f1e2201240fa812b024201e48e488d30b8503ce3fe882320ce1ffc1ca8161052203cc0dc412b804a3bbc788812b1eb613c41988449004a3bbc180900b03ea007c788804900f2200c85f85531f7a0f441b1836b20a6196c14245c3896246f22a9c803217e009477781f506ce0f42278d03f056a0cc42248f5b004a3bbc180900b03ea00247e3801f1e2201240978079100244bc2788feb05ca0cb2278cf5b004a3bbc00f830120160ad4788804903ea04bc03c87ff2162) (ReplayFast.packedGroup 6 0x174c10c85c1043642f427e8863211f051c09c8cc090c700fc10d8219217a0b8400d8217211e48ac37f921d23fa0aec197885f10c60a648e4889f00f2345c0f181e703ea34f46e89249874e46ba90ec6ff0436086485e807d0ffe2004849912f243948ae6668dff23f70aec904508f8436086485e800723f6423c04087ff1002424c406912f2456333494a8dfea4571bfc90ec32f057632e432091b108dd423e025804f0436086485e821703c6487484781d903ae48ac1d38d1b03ea3752915c04b0afa423e37f86a7194e34f415d84e7211d4876025804f1a56386c6a881f5245a37928fdc00723fa47ec901cdff095e38c28feccb9095e33028fdc6ff05760cbc42f880d236202fa8f7c01b22a632ac6b881390dfe0cbc42f8863053220348e4889f1ac201046848d5d00f2001c05f84e30009357610c821703c607d40f38d5d1a660e9c0eb5127a2b60fc420182db23de454c8fe86ff243a47ec9158c6f0272480c8938d58a40747bc1f8840305b6456c8fe86ff22a6480a91ac86d00f9480e9018b16a45747ec1f8840305b6456c8f791fd0d4e454c37f86430fd220fc46c86b4a3f70fc420182db22b647bc8fe86ff22a60fc420182db23f62c5c6569203a4060a8a90ec3f108060b6c8ad91ef23fa454c90e8cab0c8600dc37f86a7003648ac13c521d8b82174c8ad803709fa0fc420182db23de47f437f86a722a6487432187e9245720fc46c9227a3621ada90fc2eb024e0cba90ec037241235828fed15323f9483e01b920ea3fb33342e982150b82293c8fe8d2b0082483e27e92091bfd47f610f8ccca3df456c1f8840305b6174c10c82150b82086c85e803f09fa47bc6ff8ccd1a56139c15d8a69843e29a28f7c5c10ba6086c10c90bd09fa456c01a83f108060b6c35386ff23fa32e4631864123de32b415186890cfa32f466284a5009e09cc66051fd857647f4904c4e71621480e33e8734a3fb0aec63e91fb1b0a0a8c344867d1bde37dc02784ab0c7210f46f951fb85ce2c22893c2e70cde01341979127052947ce2bd83b6a3df0b9c337804d243e0a528a9d1ef22a633228f7c2b7057635ba8f5d1eb05d60b946cc51eb8ba617242e085cf19c60b9c67f51df9b0a0b9467551dda28601f28d8d1b109c6137c65c51b19982139c6f951a3894a448a8ccc66722454576466868ea2b7086410d8018a2a70ae465546b98d721afc31a514784ca09ac4894603839e074c00c43838706180a0eac43f0c0a075487951378bde17c461741c5887e071411d50278c0a071c11f50178c0a071c8794af381ba08ba515d0171db2129481347b5894212bc759479d8f6a2bcc3ce825114551e763ce8c188f6b1e7457985a70f69426e3c88fec8f6b1ed460c50878ee211043b7c60708c9180e32d828a8b6716cc26c854a862b1dbc301846486230c541fb8310a017107484d49c98fa21dbc37948b581ae08a23cecaf320161e742d383e5139222d423149c9939230fc1a389a691f714f40b6479d95e61e7484388faa25310dc1a6510b892e466a87cc3e521f108ae1f2822aa1f31f7c22f4c39882a0f7c22f4bcb80ce0a7a451d0910a211e768058af30f3a421c61c88a307ca10645e590c9886e0cec22d4c39a1921f5461c50c987ca432421d845f0832228a864c3e508c60cec61c8b20a137063c1134c3991463f1c620842f0bf230e45d247218a3e1c8261ccc3d18721f24358909aa147195c143509b8a3e4202843c5a720153ef621b8fbc8e831d0429f5081863a202282ac74302c9414e3ec9298a0172bcc80587df1456094c61e500ba0162bcc515825316c241262f291a0a07f0f8422f50318c0e1ef2812c06b053d402e5158af3048e2a7a7f5c7dd0ec116be3ea844489d313a42d786128457106422f422190ae08ac1104fc781ae421a7dec33b20b93e7e155831d05813bbe26784f489ab135477746bb8d821aec31a4f5b886a49223f8c7dd0fe11e763ce8af293ef13c42b74085883e03541138183031a13342de8085003245744fb8f25829e02aa783c0d11e0d3c4636a87b69e0f031400c4eef820602aa730c3570711397e2e284fa9cb7195423f47b584b230f23cec79d04b21ed461e479d8f3a3062573c5e520b52b7e20f85e509992b2e1f2845a93ef035411389f705b523d621d87d5082e21561f2845e8f3b1e743da88f510aa0d0447dcc3d04ae269a42ac9c9187a093454f841708b60fdc4d3885501aa089c47d89f785aa06344eec657051127660c783889393095c61e48f587ca1e7245ac7dd187d228e61e824d153d215661e89a7049a2a7c0c780d5044d21061a1881f8fba20661f2846290131b5439044738c5a11ca3dac5a70f391ebe2f287ae8f3b28ac0f1824704a61e7440487b490171b0c06c82da901330f440484cd153d20262f28a9e8fe30f8423147bb8faa1182390c7210f6d1ed612789a68f5f1f848d0479d882e107c4e4879d04ba092c4ee479d943a091c5734761886a0f6c22f45638886158a0cdc19b20b51d1619d843708c11c9e2f291528d571d6c3da45c3881e177c05c817d0441158e08588108aa7042c189452d806a025a278c8b3121d133606a822c88e718cc363444b807e0a0a1eccacb017229221e7c65105090e962f2822c872710d41ec845e86eb1924930437383f2461a1b7c651066300d4143430b89824202183d2bb06d2)) (q (ReplayFast.packedGroup 6 0x122a841c71d190930ee35491489443123c3ce4045808a36e48ad8a21187631d42598db4987700dc6d684ad1b692fee10c82170afa0762510c0451b72456c6e6801b1962174c10a85c1144200dc01a80331b5a356c6888db509ee3a7c27088910fea09ec87e8da9041627d40bb8a5a944301146dc915b1b9a006c6588c75144249645fd8c3b1b51373631e863f1b5a010c6ad4c3b98761e346e44c3ba392234c349c6650d252fee3ff90b121262fec6d68e9f1b692fee02180411ab643f46884a218432085c027804d009636c46bf8d390d2a15f40f083b11b5a36d46e484e10cca420a452c07d2392234c8db40458432086c022801890f31c8c46b462f8c960ffc2e7862f1b821aa4510462f914a1c1c3cd8dcc89fb1ec461d448d8cee19ec28641238c5e1b3a022c48d1b5a006c658840307f2011433086770cfa19ec1878db1024631d401984fc8247048c8d14045891a36b400d80071962100c1f88045006600fc63a82d51ab621e46e08db5027612bc95c92b71b6222442c088071a72012c03e4b93893e12f46d892b91b6921e632585d30b821c8c35484f70d9501162468dad0036001c3258cb1042a344443c87230d523ed424f84bd099236c46da910d18ea0114027813b09c21b2c03e827d0ffe2ccc52d909302fa11b243cc48d09fb37046888dad07e217241fc85c107fe173c3ca879b0f121e846e285651b9a0b346e48da90712151c3d8836b17f5123600d8cb1008600dc0208d5b18ea3444261848d1b6a04ec27e8d7f0f2a1e846e282a51b520e440fa830689fb13f46d885758cea12a489144fd809a160486790d71a72159c6e481e702c229a41ce91f7037512366888c75042e198433e867b0cf235fc6d88dc9009a15d469c82850ace13f410191af0722208442788790919048e10d82170242048c08f8ce689fb37246bf8d111ab60fc41fc83ff1b520e141da836706a70e5c596428584320fe41ff821703b2078410183b4817f1e846d44007a2b60d4c6de8cb1050a36b40218d5b057a00dc63a801b0fd220fc421880f239213f46dc8db509c604ec25980bf000e01f24b8c6f90d1d13f60218cb100820fc420182db1ab636f415e8d1107e20ffc3ca8dc5071a0db45c9428586a632c46de915b07e2100c16d85d30b82119c32084e709fa25c415e8d5b007e344401a8c7508ce006c10a85c10b9e449c8bd846f111a22444078807050a196c6e285650a8e2fdc55180b302ee45d28bdc4b1079e36e2893c03518ea00fc1f883ff224e12c46dc87a10f2a0e22893c03f1a2200d463a801b08de2234448880f100e449c09b917580f6001c8ba5127807e344401a81f118e925c62e085d308ce13f41a98cb11b7a139c1f8840305b62eaa2aac14109c225c222cc2170f390d4e1a9915b0aaa323401a83f108060b6c22c8dfb1992454c8bd8e2c8aab0d4c8ad84591bf6332400d8139224e35bc01f85551c8212c48d891fb1c2e142472987050cc63eb471651fb896246628d8c35322b611646fd801b1992449c6b7803f0aaa39042588cfb1fbe1ffc8498e9f1c5915566fd85551bf6349c8d887ff21260afc3ca8e56a36304e4534807d1a9a013c2c08e16a24f0dd442190b30aaa4adc7164555895e38b222cccc90036010c01b804122a635bc6468d27027211645348d4d0aaa390486e883b20ce449c07c80790956013470b86951b29449e10c821703c607d48d781d91bc20e442be83a71c2e20846ca4555803629a46a685811c2e013c2aa4a698096079c03c445999921ffc8588279209e11643238e411bc21e5c72b4643813e049c05f435387e2100c16d915b06a6190c15d85d30b8229a427d8c8509c605049044a698c860aec10a8037006629a468b8b8f843e293a534c5c10ba600dc27e91fa90c7085453446438036318c01b8035006632e48a98cab0c8633143ca8ca3195632e41f885c107fe173c668838d0aca2e3a321d0dd108642cc8f88cc086a7449c8ad801b0432086c6608717028e0d4c85e8cb92362190425790e108dd0d4e8938cc1028e1c5c1a98cbd00e6218c8ad801b07e2100c16d821522a632ac321924f107e210c89791c9066614246508157060609744964353a24e218c8ad925119420d4c2548cc086a7006c0968353198a013c03e87ff212642c492b8cab0c86493a92bc01b0432086c85e803f1972328c15f92538f2a3342928c01b244e330425491230cea04ac656524fa2a609e46555227828e33021a9c04f0e2218e4255866706a5487625985091c2548260ae8970a3df1d9403e512785760fc420182db163142562739094971f151c1b68b8e90c7100c89382e122b6006c1f882db10c647bc904920f0572190c13c883f11b2487464880371bfd4876907864305721a9c37f86b7244e00dc8d8520987e2100c16d82e123de174c2e0846709fa482490e922798c60504642521d806a04f465552098c82006c15c8279107e236490e92091999487632084670d4e1bfc91351ef803647bc37f921d18c600dc01a8cb922a632ac320832f04f248ae858885ea43b1bfc15d832f10be0a64858889f0fd2483e9078043006e31ba907cc7d006a35828f7c5d30b82333464882bb241d218e20183f9224e0c3c170915b0036218c8a991ef0c8609e441f912f211e0cbc38886ff0e2a3914736c79b1cd9218e20183f9224e0c3c8ad83f105b6) (q (ReplayFast.packedGroup 6 0x318c2e983f90b820ffc27b8c7d09c2435c2c08c99077a31b41ce8bb88daf1e5c24f889b0cf61b5a3cbc89b0cf61e5c25e86d68f2f18746388c6311360114201821907e20fe410d830f19220b9c3cb90bd09720b5463782b7170d1e5e6428c630ba6170427b8c7d09c22c8a3aec64b07fe173c35486350f2e1e2c356461d808a423c44d80070c96174c2e0861d195a01343ae894309ee260c03e87fd20ce447c43c8ccc92871d7430e8cad009a01148478219043642f44a189b1199a269603e9143223d1d7630e8cad19820114847889b0432086c2578cb9217a250c8638581136233346518ca703ce1d7230ec61d113619ec4d24943913619ec4a180069ccb431c2c08d2b03ce35424d2c49f0ba6100c2e483f90436085c36b830f134a144a6d2cdf31ac21c2c8df475d809a1d7488f46d79f6a001a30ec045211e226c003864b0ba6170430e84f710f21b5a5d3c7230d8d1b5e00e821904361b5c00c803f174e013403e87ff0ffa424c833911f1bfe34ac15f87951cc92e9e36b821b0432006401f801d1b1a36646c28d0d0e1613849628a690b0234d236bc01d0dae36346c28d5917470dd484292b68daf0074026807d0ffe1ff48589067223e35c41ba8dfe8c3b0114847889b000e100c10c83f10b920fe410d90bd09720b548d1861d009a012c6c68d991ab234d438582b701322e8c8608da10e5a2e9c3d88da48c3b086c10c90bd003a01f43fe880111b644bc43791b11b1a36646ac870b056e0bb429883331746187430d872d0dae1f346d251b1803a01f43fe90670436086485e911f1ae20adc58751a38cf6250e39183ac913706ac022840304320fc410d8cc5191238a46c881392346391444d8df7217a0b546b582b72362254a44dd1a31c8a013409c801d09c212bc03e87ff0ffa424c833846f0c36226c4a151a3809a04e400e821904361c2c173911f1096213c89791c9065e01f415b84af1ad642f46fb4e698432085401f8379041206724cfccad1b3236248d18ce2930700740118cb892d725ac4ba896f063a267a4bac319064225d24b5c96b13060c9c4bd4e238cda448a62dd069052926c6010801d1955250e2848cf6870700fc1c148d7893e235c25283811c25235e24f83811bed15ae64084a318f906ae00388d70d5215ac022840304320fc410d89a90caa42f416a81ab18c631bc64282b7004e413c253883f1902203c2848c670c86135c36741ab87e2100c10d82190ad626a485e82d511ae127c0228217096612ac8478cc123a6001470782b7209e1424939883b1086055c679857d2392250c04f80491a8a06ac18148d78ad6086410d88d7217a26a64d484b1096637ca4d4cc85095a31f246bc56b008a086c10b88d718c632446378c850e0a0adc8278141107e44bc90f832f18ce0b844d2c15d023d235e10c821b096212cc255908f1be633048e98e31000a383c38282b7209e20fc421912f23920cbc1738d8d0d2a00646a2804114d2347a2b5d24f008a26a4003820f211e235c62d8cc10e3a39a491a8483195618fc01092430ffe20048e4909310de234c34886630cca3334711857b24e612dc2848cb90a6214bc0ab84710bb213642b589b091af1a2c10c821b042e269485e88d72107132c3ce48d78ba6170410d8219134a42f427b80070cae493c46b80451352423c4d290830e3a49628fccbfb1a79420e10d8219217a38c46f9870523f1269602289a9211e420c9479257008a26a48479083251e001438e89a51ae2198c7d68d61096e11624d2c045000a1c744d4908f21064a3c92792510ffe424c74f8d61096e46c44d2524f808a26a400386f7211e493c00e926124d64664947c5d30b9217042e7906f02fe44e402680491c3636240958ceea4e337bc1d08d60a4d70074847868b0ba608642e0821b217a13dc265926b233237ba935c01d2382383c333804f244d498600380451352493c37b821724ae49849358d71000a198c7d68d61096e1e72935c007008a26a492792610dee423c92cd2570432086c85e8019007e47e46ff8d1724b2437a92fc6330d9d496600e88cd11a6424c8e480f914d2078c5fd9258a3f300748fc88cd11a6424c8e4925f1d3e03e453481e317f635128fcd17f23f238c2930c6f7211e15dc928525f8432086c85e8019007e347c74f8d16a4b3086410d8d331a8a42f474f8d3ca4a3007407c8fdf00fa078c0258bfb24a1495e827817f2272210c024804b239203e40f18bfb1aa249462848cdea49f423c37b8e69246a32ac01092432392234c37b8696a48745ec03e81e30096490a91ace690432086c32b90bd003232e400d803f194648d48bd8a6903c6490e5fd8ca6a46b1ffc8e4909311a60afc8bf8fa319a2333433286690d523354656873d229139a610c821b197a39a4333804f217a32e40119227a46a3e8a841c01d233139a66558cbd0743013c1d049a99352324402287051cd231f46319083190947ee2e985c90a1947de02d88bea347027c09392429353001c8d187251cd231f4631868b008a174c2e08c8509ee1c742708141186e26a426591b18a12055a8d1cc631cd231f40228c9d190a1c6c841ce9f09c205048704e6998c6011410c821b217a31bc82790b1119a420c34b4e2399aa35dc0bf9139009e01247348e230a12340a8bdc08101f2489a8bad1750d0619fc6d051759cd21a1c6cc5127809e) (ReplayFast.packedGroup 6 0x167c16a864b0b151b5e24185d30b9232b465586d7198a030428646d7894e47540af461d856e35822cfc0af00150e0e20183f90436085c08f8509061d06ae0058219043606ac13ac035003106ae660800b008a100c1f882d5000a0adc8ad821500662e3c68f41738dee0cbc15b8005015f00d48ad407b890647ea005c0af190a002c7078275008a423c2e985c90a1a143c03d92250256363203dc00b015e383c6428045035601ec003840304320fc410d84a5018237cc85e82d4815f001c02281ab001601ec32585d3080608641f885c9043602bc26b8173211e09d4286850f0e464a2416a90bd11ae04ac1c184e11bde11b69128d84870732f49128cac84eb086410d89b1217a260a0b9c0af09ae01140d5800b00f6001c2e9840304320fc42e4821b18c6138463e90bd05aa05ca057c007008a06ac005807b0c96174c10c85c1043602bc13a8c6f217a13dc43c91fa84eb002c2e985c90a1a0fc4201827505aa011400381ab001601ec060c64b0c3902be00380450356002c03d864b080608641f8821b015e12a42578def217a0b54060861d1c3503062e985c9231502be022908f0356002c03d80af197a013c10c821b018232ac85e8983197209de03e87ff212648dc23740c1809e001c325804508060fc413a802105aa01f4400886f0602187466640af808a06ac005807b000e174c20183f10b8200741c1827511c20b5405784f71bde4a2495c8dfe815f02bc1c183f1080609d416a8b110432086c00c83f1080609d416a8045003a423c0058215008211d423b8a671742030468d817902fa020441e82768183007402780c0870701140d5800b00f6001c2e9840307e217242e085cf07060b54837864b25721b5a1c1c0af0016174c10c85c1043642f427b83830436086410a8b1116b6296c00c803f04fa346c599817702fa27d42cf8b6887070074022908f009e4484027821b043242f400e8045211e01f43ff90930ba6170427b800b12be055c2e985c90f86122430d850d08de04ac6c243018e1614ba057c46d0ffe011415b82b5003a001c0d5800b00f6192c18080af25720e0c36bcd710c3b1aa42c5c7230d910e0e15a85d3043217242e0821b217a13dc0b9d2890a1902be84982b7056a174c10c82150b82086c6b190bd09ee37bc23786451c3e0e0c68d8a5b015e05ca180c045211e002c2e982190b82086c0278d63217a13dc180446d808a0adc84781ab001601ec236804f009a012c6c48d631a82456c07e803f1baa346c0fa808088db011400e908f00f90a9e6b88de5017634aa03dc5d3043208542e0821b198a32247148e13003a423c254804f054e01ec15b8d6b217a13dc2658df7153a02bc00c803f1a4605cc3ff807c82e7424c873817308d901ee6628c891c52384c84782a7009e12a400e85d3043208542e0821b0b1635ac85e84f7099637dc54e8b9f003200fc13e8d2317e205dc0be807b0eca11b22c5c04f0952007406042a7809e12a400e8219043613846fb90bd1ad6030691b82ec801706ac0228007080608641f8821b0c3a0a9c6628c891c52002c32a90bd05aa35ac15b80c109ae1b5c10d8219003201046918695096e352493a847903ce162c50046d789ae086c10c80190082348c85e8d6b07e20ffc24f851924ea11e42ac85851c920e341b68b908183331410d8219217a35ac15b80190082348c847801b0d2a352453487ff101a087c060400b808a06ac1538e29001639143858c89211e331410d82190c3a006400d8df7095e13844708d6b007e348c42e86d71a91217610d82190032006c6628e2911c235ac01f8d2309c212bc847922d1bba07d442e46d78096079c36b400b808a06ac1538c89211e38a4662821b0432187400c801b0ba608542e0800b09ee37dc27088e11ad600fc691812b02ae087c49b48e1895e2e8a005c0070d5206ac1538cc50436086400c804508060fc432a90bd05aa35ac15b86cf0082348c644908f198a006c10a84d708ee14240ab8cf712e624b4024809f0c8605cc00542a78c3a001c15386db8c961aa439186890ba617041d684f70d8d0a9e3d082a68daf14bc961807a854f1e6c30e86db113617242e988e10b8213dc02283f107f20b3422e82a7190a324463e8c79193a13842278c2121ae1b5a153c3f90b920b342e985130d12423c90190d70fe60a9c0878943095e376471e89191c71250e6e88e0b1c0e246622787b1134523868fe8c62913712f422c485f8eee0eda42ed2c522f51e5e0fa836714191b6e02280070c3a0fc4201821b043242f416a8797211e0064020801b0db632ac6518581194e012c0f3817124a51b6e2e485d30a26086c10c8019008242f400d86db000a347c2c08d450096079c0b887951c691b6e36d90d88fe70fe41ff90d70b020eda3f5c70b0e3e39b236dc4b924ea086c10c90bd021e1b6c6b88e65056e165448c46db85c2086c10c8019008242f400d82150b920fe43858953056e342486b8581218235dc699804b02c21b6c3d8879b1af51b6e36d893f11c202bc3f947978b92174c25c851324ea086c10c801908ce1a246318c851922483c0a082b721b242441d6810f0e5a27243bb8c9d12f21b5e3d88c988c3b0114201821907f2086c44d861d18c6321463881410dae0c3c64882e70cde1c2c3cb90bd18de009c15b832f10be217485888db0fd609e23cbcc71190a)))) (q (q (ReplayFast.packedGroup 6 0x1f966ca801d0092204c7ef87ff0ffa424c88787c31c2e221c833829707221f92443c61b0cd219cc7208e5d013212e47dd8dfa902712a42598e170b0239023f2c7fd221e086410b87c31c2e01b451081e083670bc4337890081eb204c833829101ea06cc3f2462b896619a4315486385ca25fa41fcb110166296a3f4c21b042e017486280068f0712a490e46db8d0a127236bc6390d2118762e985c9098214322cfc9a9244e37ca2c5c94f048e24ea2aac1b70eb6354a260c06f21b10e8e2538f5e84eb04944b341cb8ba6172428941ab89524ae2098cd951a9a385c6f08e2d0cea12a48a24071801600340388c6700ce06ac1f8840302620b6c6468c6300d23204638806518da49e463787e91076419c443882118f20e743c58c98826306ac005807118ce01a40338c7100ca31d420183f9026209d4648830f05ce1c240e58783193904c60058c6318ea0034098800b00e2319c0338c7118ea04940238375192209d60d5832d093e09d21bac2e72542447a196c64b056f19dc7d942758356002c0388c6700ca31b40338c7100d2320444c8789193106ae005807118ce01a4640806718e219d40328c6d18c631d40928c8903560b9c6488c850e3a129c44c8fad193231f433f82750d5247b464a863b247909d66428c7518c604942e9840307e2170416d8c8d09f60aec27192088357319c63a81ab1911072e6368c71190217241fc83ff0b9e32641de85830ad20e745de41ab80ce31c40238069190219d414a884b225e06ac646800d042a085c098832d0396041c4a0824b1255072e10a82171576092c5284137872a2c72038c00b00e232040368c6d18ea01bc63882e507f203bc201830d026d06ae15d8711065d01c6005807100d631b40778c75042e054c4494131856a04c20b9c0ef244504de0778125042e054c119894480e3120c0778c750016100c1fc8c71061a01c41728c63024a085410b8153125e251410f824718d607f448d4131856e428c6374125801604c46588137024a31d402e8ce68263050c09e813118c60174650408d805e19242aa8374808b06b40598ca68017001c0d581cb011a002c1d18e288017002c10c821b04ea023466080450356072c0958cf3024e1a0c15182e1001620346f980070d52174c2e084f708060fc410a85cf05aa1304002904f22b62c4441f803311ae44bc587817308d21b2c58986530ac91556842846e87bb129c2568dee811b01142aa81ab0ba61704005880d09ee072c34182a3025602340a0840304320fc410d8019006a00cc16a858b07ba3a7c4468891101e1fd48278ce123d234221eec035042a0f7446b8b0e8b171c7425686e907ba2c5a2aac0070356174c2e0800b101a13dc0e583a3008a0234201821907e2086c6fb84e1003200d401982d51ad6348c15b8862874704ac2e985c9074502360d581cb000e174c2e4812b011a33141d1c6db0a1d023602281ab039604ac0058219043609d44068cb9095a1c7465081350432086c00c880d197200cc651808d242633543328fa90a8e1e64668408d8066328c65583f107fe32d41c28367166202344ab41cb8396174c2e0800b0356203427b8045080608641f882150436167c2aa8cc11c6238a438291fb21b20064170803505aa00148278a4f162220fc05a83a28aab002c10c821b04ea011400581ab0396167c2e985c1101a13dc20183f107f20b548ad801b006647ec86c82e10626162c0a0861d021e155230ecdf71ac237fc6d2922b209d162e6628cb9095a162a2cfc0af098220341ee859f095a331415b8d6a8b3f20341ee8219043601ec5068019003600cc2c58141056e13846b58f092249162e10a8cab198a333465186490e3a198c7d4917f119a42c425f827b02fa29620e5c5d3001606ac20185c907f219f415182a50626072c28644c199820adc00243dd8c3a32e20e5c3f907fe0c2c260929107ba072c42f41ab8016100c1fc821b042e246450081ab061e047c10c821b0032085410b808b1576294412389ea83572464022800b0356167c36b858b128528362e985c90b82173c65e82b720dd280648c86d70b3e06ac0058045141a162c022800b0356167c1f8840305aa28042e985c1153a0b9c6ac82b7101a13dc5338d84953b174c2e08d71056e203427b8dff14cf13845884a0d928628045068d5905ce35c2506c80d141a36446c28d99095a44e2506c2e71bfe3914256871d0cd23eb2500ccad05ce33324a1c5d30b9217042e78509197a41bc709904f108642cc74f880d1bdd24661f884030b3e0b540d5800b008a001c48c894323d603045008a0d209e210c859880d1d3e477a506ccf705ca3642500cd5905ca33824a1c1ab008a24641fc8403061a0fc42cf82d50016001c2e985c1101a13dc4a18a0116120adc6b084ad1ad528062e985c91401250e0d58045123205041fc8403061a0fc42cf82d50016174c10c82150b82086c27b89430031280694485129287235c590491988060fc42cf82d50356002c02280070ba608642e485c1043632b46508513003200dc27b8cb912324a247d58cc49233174c2e084f719724a242568cc48daf120c1f884030b3e0b540d5800b008a001c2e985c10dae47ec2c5880d09ee24642538937894237da48cc141042a085c8ad879d11af023442ec92b12be02e44a9480d8432086c01b80188b17001c35483f10806) (ReplayFast.packedGroup 6 0x7bc1ca830322860a42051c40307e2085410d80e501d200ec16b40a191164a0a003c5d30b92028c28780b1000e3324050803d0432086c03180188163001c66480a1007a028c67d80b11ade31841078c8d004204bc024817501ee36540a28de101e601f43ff87fd037242c48338e412576020c72b877d1cb903ce0a28de10142001c664803d02ea03dc6ca8c8d014633ec024812f016235bc01084b3102639046a6864f20ea07bc69380f300f10516646814509661e8472041458142001c664803d02ea03dc6ca8c8d028a028c67d8049025e02c46b7802118c2083c03e928b0372394c72086810e520eb20bac0a32445051605180b1000e332420183f105ae056c09840f78432086c0378018814302c46b78dfb0c9200bc2e085d309ea028c67d800719923184107821504360514090817f191a12bc024807d02521ffc40082b5212642c441b80eb250611c413d803909ba13642078d270a8a0d940bd817d02ea439c050815b062e03dc160823510a609c430785b682ff100c1f88215043600c40a882d701d505162e085d309ea37ec0518cfb016235bc0038cc90262458c15a8031191a04bc257804902531924017913504f1028e0588d6f000e33242e985c10436085c0518dbd029a04c415a814500d204a408f8dfb09ea0b8417f82fb005e19248b18e531b2a00c43378c8d009a316c13c4145800e33240518dbd029a05cc0338d951c2e028c6de8007199205340b9805d191a12a40588d6f004219d40a241738ba6172410d8217023e0bfc2864129800e332401e8219043603f603480188147086410d80a300d2006405180b1000e332420183f1062e0b5c098814b191a048410b803d007237ec69384af03e21e7404091c911a612f4720850922fe394a051c0b11ade001c664840307e20c5c16b81310296323401081210432086c10b8e1709521e74094804f00fa36543fe8067221e006401e80391bf6132c693864905ea378407e8d4d0256484c8e880a28253001c664840301620fc418b82d7025204c62e982150b82086c07480e3007a13d2094c0b11ade001c66481210296323401085748163001c6648219043600ec00c8007199200ec0b9865d016235340bf88951b7902c609485d30b92143c0038cc90076085410d80b11b7a053416480e28163017464681a9036636540948e17008e02c410b81470262226472e8225036a1e72112c1eb010106d60d98d950252385c05881730cea1ff48e4910f11a612e472087810e3a1a4431d8e5682e7001c664803b0ba608542e0821b09ea03ac1648dbd02fe05cc6a6417f8252385c05881b31b2a019447f8cfa82e7001c664803b0b82174c27a9163024237ec0948047016206cc10b81a902e633ec0a58c8d02621e74265865102fe0a22094c047016206cc6ca8007199200ec2e982150b82086c031806900da323467d8d4d025e04a46fd84f5004603ac1648dbd05ca3eac03e8e410ffa419c14a82910ce60e5472e878b1bc104a60348cfb016206cc6ca80071992100c1fc8129059236f418682e5096e2c82058c007199200ec24f80b1036a323425984af1c8237ec86391cd0ca20fc41ff87a107120a220dac0b1093e001c664803b07e20ffc0318e17094e12847208dfb0ca249e48c890c7239a0a2406c8825071106ce2e985c9220a02c20bfc02301760dec6938e5703ce48c415f41298076174c10a85c1043603ac12084f481db07bc04040b1800e3324057c03b22b5001e056812919f602bc05880071b2902be07680af191a174c2e080ad09f6127c25790b51bf502c607680af191a04ec0948cfb0ba6170405684fb0432085410d80b1217a37ec2708a5b003200fc0d940b1803a013403e87fd221e419c3ff85d30b8202b427d8215042e01a40328e171a9a19d4410848b036e06d45618a390162439a076c0af191a007409d812918c2083c6b780ed1c8212cc31f85891b2a013421e807d02fe08922c4c12919f602b4003c067000e0bec03388f70c3903b60948cfb015a16246ca80ed00ce002a2c4cd6f0fca37ec3f4864f015e32342e985c1015a13ec2e483ff0b9e127c254858908fa438c70b88a7001a19ec86b855913c91fa60578c8d009a007409d821700fa1ff4887879d097312e43e18e168fcb02bc646801d027604a467d84af11c24adc6de889101da201c6ca828f809a01f2057c12919f6174c2e080ad09f6100c1f882150b9201743f4800705fe053c286828f1bf6138405782dd107e21723a4c4ad1f5904a63a485d3025232342e480ef097e143a3a4c5d30b8202b427d8129191a1724077850f051e37ec2708063000e144c10c83f107fe173c10d8019006600d46938d6f0fca39043a4864d1cae0e342b2836d0a8e2fda3f2c4e1095a2d6a147c063101906ce10f8d26825303bc2e980ad0b9204a40d99101001506ce09480ef0ba6172428980ef0ba6172417e84c10a1d04a66ca80490252027c05681b31ca616247ef9143051d16262e985c109f6127c25484b3095e385c7208dfb0c9e280c871800d0b1249ca147c09f025201246ca81b31ca61f946a6801d0ba6170405684fb07f20ffc7ef87ff0ffa4724849910f01ea234c3e182e51c2e36f4340828f052e46ac3398e4100061ca43c583b3075a2d0c2708dfa851f174c2e080ad09f60e54147839d1bc2000c3c58e411d3e37ec50d92691add)) (q (ReplayFast.packedGroup 6 0x9616882750a2e162401e8039007600940af81b90e3a083c284862b0c7a1a5c394c00d119a234c84990b1239211c403e80810096078c3948bfb1a0d1ca63948d5c8c57085c6b08d170c7e37fc3318691119a234c85891c921fa02045348dd103c6492469e420f8e3a00f40af803b0072001c3158d611a2e33ac31f804900fa1ffc8e490b111a609ec348836d0cca198c7018e07041e37fa315c71d007a057c01d803900e6001c10a87e921fe135c0ad80e9056a204c3ff91c92162234c86e917f1f46342433282bf0c55204e03e8081009207c466e47e9842e22448498807119a01f40408fa30092012c0f1866519be340c1d891ae8e5305ec13d462b9ae235dc6b9820f8d521cf43299148837316246e682750076356c01e8dad05a2145c0af80391a220bd46d481f101021ffc84982bf0f3237120afc007042a04840a3812f1b5a339c2848dc10cc61c0c7d188cd212642c4412881301d100962c4800d05a200940908147025e0e0c67340258b12003428b82d1004a01f4040804d0096078c5fd8d34804b09d42c4803b007200f428b82d1015a4724469872902be0134012415fa392234c3ff9093000e35fc6c282911a1a1c743548681057e3e8c6ce86650ca6368439e8634804b18fc3ff90b104f6437420791c911a61ff4833820f02be18ac7d28c5d0e060aac0dc80248e5335846ad8d590c7a1c7433486908b13145c1688275000e086410d80f70b12135c279883f102a1fa403e87ff0ffa424c833882521fe3614450801900d21ca240ac2750a2e162441f82d101ee205441b483f800e085410d8121028e038c4099085104920de3f4807c902b001c27984d70ffe472484988d3104a43fc0af8d848fd3086410d87e48b130b4428b82750432085410d80eb22c60ad4090858921ba210c8e4807d0fcb011c00c4589a2c60484003821b042a03ac16982b501ee356c6ac871d009a19a41ba807d1ae21ff48e4906711a622847d187e48a2f0b4413a8007042a086c000801b0046008430e80f7028e1c7428b84f301d60ad41698d5906ea162486987e58a121ca228bc2351ac10b4613a8073000e085c8fd87e505a2006c0118021003e145c10a821b01d60b4c6b08d090caa156c24043a18e5e03ac16982ce85a301cc003821504360e841688815024203940718575056a0b4c44887e9059d205616891991c1d15d626b85750e5d0b461d08147102a1ffc03e8081009e0134024804b19de36246a082d1074e07dc6ea4815a1621b2c0a380070ba608542e485c10b9e086c32a84f3090203ac2ac82b505a643748378d73009e199c31d807d10da2052365c073042e420a1d0c0070d52003401e803b107e1b2c26b80d3106e424c2ba8def0e5e35840a3871d074120fe01d800d0ba617242e085cf056a034441b90b121ba41bc0a19198906f20dc3ff8a0e906f086c10b804f009a01246c48cef0612047a365c03b007200f410a821701d2048436587ff00fa0204027804d0096078c6f78d1b1ac636246a0863d05ea49246ea46cb800e42c441b8d1724e2358437b863f04f61b2c1b686531c0520de849863d2332346c6b182f5057e37543cc8e1e8fcb001c10a821b1b62013c3f2861d00fa1ffc8e490932162234c409882501d637348cb482589ae13cc6da90ff1b59204e00382b505a643746ad461d842a086c30e47e5809e001c10a821b02421f9400d802301ca13cc6d647e58242001c10a821b0fca039407184d709e636d415a82d31b5a43fc6ad88910fd31fd486e47e58242199c10a803b1ab61f9401e8dad1b9a199c87d47e581d20ad43c5d0dd222212223c1c2b501d51cbe2798df28b13085410d8dff0b1235c2394c215043633ac2c48ce08c3b006c01180211b5a356c2c4c4f305a603aa2a2c01b2245145e3ce84f309951366334804d225509d6005827509b2019c2a285170b1232b46c48d99257236322c4c00b09b2019c2a282750a2e18740328047024a19a4394801d196232f46538589199a47dc8a2863b196a1e0466847298cd2002c023812500fa1ff48338fa50e520b9c8918db08e5319a409291231c3518760058047024a36e46628d911c8a00744d24545801613640338275024a18742a28e13198a3644307c01d2449151613a84d90a8a187400386a90016011c092860f0cce448c2448983003a225c32a8cb1198221bc38e8fb70a5d183e13a800b008e04946d88e0f0e3a183a30ec7831c5212ac7074589998a329c6568cd5095622622a2c6f700161364032806704ea011c092860f0a8a007400f89b1198a329c6568ca30956199c8a28e6919691516092800b008e09d426c80670dee183c2c48545244a3642307ce13197a383c00e84b30db9162633384ab024a448a2bac63d08dd15ae8dc8e488a2f145c2558545895238a228bce130966383a26ecce1108e35c226cd22304eb002c039806902ae09d225cc66f223e0a541788ce6852336446cc917f1b0903ce6798d4519823634148801d013e0b94079429181023f7c148443d933e35fa1e5c3d707c6076a11ac03b04690eb6021814486cb15ac3ce4303911e0f2a148c1eb194d06d60da8e2884e30bec28b42358cae0b4c14342258296053c00541b5926e384a0bfc26102fd06ce397864b17e505fe884891282eb017491141458596428a003c0071c5903d63d0838881e703d43fe40b185ca) (q (ReplayFast.packedGroup 6 0x1724096850d025a01ec0038025013e08d46b1827500ea192c3548723017a383c0a3821904361f9405840bda2ce37ba058c02100fa1ffc8498215043604a405f9282814319ec3258276813f027c03a827500f6002c09280f30142011c00380250c9632f400e807d0ffa419c91180671b12447c43c8e1a813f01d413a807b0016049407980a1008e001c012864b00e6100c1fc867b01ee01b40348a03061a055c4c1807d0ffe0a9c04f8cad194e32840588cb4813f0ffc1fc83b3042e05846c28d3519c6138404f894b017a264a0b0c2a102c234f41488cde854f001c3ae81ca85433744674829189c2218a0b0c3f907fe0efc1ca80b1076633ac270899281e7011c70780f700da01a407940a189ae002c092827500ea001c012864b00e6100c1fc8161014219ec07b8069061a055c4be91eb04ef1aa439186f5052218d2050c00b008e049403d8275004a001c65e832d003a01f4400886f0141058688684c3004902861808e1a80f7009403d801d003e02844c190c719450286003802500f6008401180a11ac2130c47640a1846a001a03dc07b02c2120c13a8007004a192c2e486a90e461b1c36484d709e60ad416980d904ee466c15082a7028e3634050872e854f013c094846c8543086c10b830900ce047a13bc04f00e60b3c6b0814704ed0586003802508b2058432586a90e461b1c261910c82c3013c092807d100642fc3fe910f20ce1ffc005827500ea001c012864b0ba6100c2e483f90b82173c168831305d219f403591230c3619b46668cff1aa20bb404f84dd21ce0a240b082a106c60a9c1c881ef07990b46092800b00ce0b42174c483087a47ac17742d1a44a448c3368d98852317241fc83ff0b9e1d9c232878f0d5909d616880250f1209d42e985c90a1a09d46d8804f052236d401284c31b5a008c17a837d1b9219c41749123042e04840978ce7061245da1becdc90ce2086410b8d7f113234e414285670b26122c0eb889d072223e441042f59b920bd40978ce700ce01946bf88991a710bd690d8dc885d300942618dad1b6a001c13a8db10522013c0928cb11726370433b862e85a309d46d88459052312a46da427585a2127c148806919ce01d407b8d7f009a0094003832d1b8212e4178884b236a09d4092881b196109d692582751b590b46148806919ce01d407b8d7f009a009400384bd065a37041e48cb10c3a4a2c6da429180ea456a05fc4d70f0501d6006800b007a01d46d680bf04eb12bc6da40bf80ea02fc0968db0817f0034005803900ea344401d8d5b007a36b400d8025009e02fc0ddc15f03ea472c42141b984ca09644dd4171849a271a03ac075001a002c003802523f6192c35487230d8e037c364415f8c924a1a0a1c143123a05e4498414382fa05ec489407580ea04b644d802480eb0094006800b007600e40968075004a0034005803b0072006c2578d1f000a16043d086491a8a3764534883d250d01d62578d1f00ea01dc257849f219e159c00290d70b02192471c8d4502c21e846ec9287073220ec41181ba825b00340058039007a345c0a1812d028e37ca096c00d001600ec01e8d610072345c012801b0b0234f402581710f2a380a012c073000e09d4012849f11da26a4096414383c6079c8fc412d804a09d4003849f11da37dc2578e28804b00946dc82911b2204b4709815f028619d42a2415f804a0a446c8804d04ea36e400381b9046a35aa096c0250522364402682751b7204b46fb8023000e085410d82d1001a01a40af81b919ee01f46b587ff0ffa0b4c849906701d6483426b90ee85a3009413a821904360b446b5803b00310b4613a8291004a36446dc804d025a37dc011815f00fa1ff4833911f1c8a1ffc8498073042a04a494182b509ae44cc0744291804a09d46dc812d1bee085c16880f7007200ec6918d6b0c92057c17a82911bba012c6a4820324910a460128275025a37dc16880f7007635ac32480390522348a168c12d0d950a46011807d05ea1ffc6ee9093057e1e6472441b9825a37dc3248023042a086c0af807d02521ffc15a909305d203aa0afc1471c5104b60038219042a086c32a803d09e612040759163056a0b4c0908d6b004204b46c880f70032384c023806700d601f467b8d490ffe1ff4858910f04f2211c8e886471c8a39348ba856a825b0084090804d00fa1ffc85882790c8e1564724402584ea01cc003821504360094096801b004600841d0412d804a0b4413a815f025a06e42ba412d84ea0b44012815f025a06e607b803d1be504b6168802502be0df410c821b025a42f40028e311b6a363431f820e825b36b46c281b9009a36b4675812d00fa36b48f5829086fb011c037851682bf0094168815f06fa011c28bc0691b6a145c6c6437d82be0094168837d0aeb36340268db50a12145e679812d23ba22821bec15f0c7a119c01282d11b6a06e48f5837d00920a441c1c12d00f90a463fe91c920ce234c7d2829086fb338c718820f809a22fa0dcc073070638c409086630e0a3634026859e82bf0094168827502be083c09080f70076001c10a81b9119a424c858857501d20ad486e8004841f14246da812d19e5057e13a82d101ee00e40128d1f05a203dc13a8039007618f4394802500e6001c10a815f0ffe424c85885750372142400290dd056a0df20dcce3122fe36d20afc1f10101) (ReplayFast.packedGroup 6 0x216414541d780ca075a44ec43b113923fe3ea8c3891f310e483048eb8bce13d2470c7530ea216b246bc6092499229e304906c91431f741a6489d8fae1b5a0f0c20d0b2a078244dc6870f4522660e19058854b1bc4152830c9047106c13e88228d5710e422f45c58b8a0324055453b8a761da43a886aa848b1aec1228634912b128c767488f86ae0eca445c609110f43cc032906090f3106c0cb80db044d21ce048885d0066089a431d05f05a12176018809090a7046411d484b80be075a423c3fd05a9210e0188092907f2424168483d80ba0244007811e859b181c0da815705990dc61b884088f67182487987b320c120de1ab87710769209602f81dc904700c416a481b8022077240ac0610549204e3b88274901717d427540e181c2200e2f588b690031f4436b47fd83ba1fce1ac816307091fae1ac83868fd30fd41ac87e5823241823d9c1bf02311e3e33b86348dbf1b0c16c4129813a1b7c09446b585321ad236bc6e70dad1e2e303924c823b071c08e47838b72397a3bac5d720e10a2e14582f283ff070c0ff476f80ba02523b6c7c70ee21dba13fc27f0ea60e2a08cc11923191b5e30382cc822b046c08a4117822e1b5a3aec27d03260e2a39ec19715e51cbe03582a28e53182c83645ed8bda175238fc187032e0062371c5471f511b5e08880188da3061400c46cba1e641e40ee46ab86b61ab2181c303057d1a561c38389007e0a1a122c4d304891a4e1ac80188ce3061c00c466da0b608b401c80e68c9708b482d80391fb918be3e882248c570d6c204461d80d6429230dc01703b9174e030829e8b9f02a415945cb8c16111c86042e98bd20ba22e0c7710de516ce01d8894833710740cd45b18b9613d22d6c6e10dca18d22abc3570aad167e20e905a8b2710c48404085854202122c4c4a11f81027e253809e8af319a436b45758b5a16ca139c4a704e515ae324926e8a8b129c4754517895a3eaa279c4a3231113be00786d089d710c478842a7899e0a9a26ec5ef20ed02fe33180be8163093c05844cd8c761a4a050c6470141131e18f8974897b09b48a344b9803e29a2093c1272129122e20e89d889030d14405446d809a4a5a013c027256d11660f491f485a310b4168443d8bf649320dac60703690f762f188b685df016c17742bf805a0afa1b9c05f06e50f2620f84cc833717a40cd43a1808241d21cdc65105110e06036869486fb10e44084237842a08da1b2c41903210476304811c81fb195c07e40c18cb20302120c04304810cb62639190861301bc93a42f58086464a176c439202d0ba682d822d014a0622168c5f50d550b3e3b587750d710ade2fe844108c90476221811d04790a9e85584f68543035480542918ee20eda145d05f0f6e1ecc2d8839b10e50a16086815484f3182413bc10d20c109d6305844708c90896373809c839741843ce41b58dde1db42434175808215e472d41618bd608b20abc6eb0c6904b63b692388253111c305809d08ca1b8c91c40fd80760b4c14540f789d613bc2ea40f3804218fc46440c18082485a05fc639213d02f602f816303f20772058c24704a624ea03dc06d013201ea050c36d04f5027e02d8272811301b403dc57d050901d61ca82de80e301741124025804a01ec03180bf22b5009603d8025000e08540388c7500ea127c25e84b7190a322463e871d0c7a022407b801b007200ec6358c6f0162325432980a1013e23348bf86911922199435491490e7a326204fd093216243fc04f84d7056a03a2050c02500ea127c03d84b718fa12f4644863d011203dc00d8071007231ac01d8c6f0162325463a80a1192245fc46690b121fa1e6463c40a1a26601ea044c4b718fa12f4644863d18ea321438e849f18e219a47d58fa318ce232c833850900d231c4334849f18ea086410b8c91117e0b9c02b8293091e31b41c881e080eb0094038800700ea08d4637407580f600940508c890b0201d40908c7507f20ffc64280bd00d2142486b8c910fd6043c06087a1076e0222060cc990cd631b410a83f907fe085c63883bd00ae0b9c1ce9263159e092c53940bd804a001c03d80750142322463a80710ba6172463380bd0182144a05ec58118da014400388ed18fa00bc32482b501a209e407b883b18e2419c88f832d1921028622c802500e2001c47689a880eb11640128071000e23b403d80751352322203ac0710c9619ec05080750d450286038800d007200ec86790d7193231bc635858118da0fc41ff8c850f4231e43f9838503d20e641b389871412149c2c78bde80f700940038217014201ec05e807111da0d9205ec07b0142001c10b8175001623b43ce83dd1c1e128c6f9407b80f6009464480a1000e174c2e4911b042e002c47681b50f39028605080bd017f0034018800a817b174c2e4911b22b502c615f836d24c9028603d802500e232246408667093e001c10c82150436132c32a803d09e6006424080eb008e156c15a82d318d631bc015878a80f7001c2e985c900f61c8c286407b804a01ec2648c7500e2001c11a87a1099231e46378c8507e20ffc3cd8795193a0e1c64a871f06d22cea03dc07b000e192c1c091fa813f00bc324827880f7001c39191fa80eb085410d80e30d860392012c007004a01ec24f864b056e47ec03a8219043603f4003807501ee009420183f9061a02840e5407b8ba6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x157a6b7c57b0ef135ae25584b11be125c631c89709acf38342528c9e9a770e5c1ce8d3a95db0e546aa4a959a7e361c6e98daf23c20e540f6929e948f19741d048e782e2239c5238251048e2a52523caed04ba291a6b1cd63094e12b46f84d639c22128c6fa4d619b76364c20283fb061e391c1738dbb1bbe0fcc1fd845b089a2eda6aecd8f00b6384246fc4bf0afa080446f4d5b8e0636cc3408dc29ab31eb43d5865d0c69354e34b90df0e3a38ca3dfc7ad0f561efc31a86610d0246f486f8e008f7f195c32d87bf0cd2365c6cf87111acd1efe3df91b71cb1354633386691b15353670a8df9094a322a6a4c63d0c7638126a2c05305ca34d2501c7dd07c2280a6a0c9b70d6226aa69ec63d0946465a69cc419044d34d6334912c9a67178c8d04d2b882e0d0c2304d27a1e61e7247fc44711fd0c1621d830498c317fc21c90f296ab133c85c496398c22d544b14d2380be00cc93b4d1f8e160dd21fcc3ff07f20eca68dc36706d23d7268bc05d0125344616482409a1b19d48a7489f89ce00a4846889e9a130db479a4d038f9a3162680c24d14dd2e4e20c8b9299ff1aac2318417069926a600a89a896331ac458c4cfb886a0f6c22d4a2186aa2882193c32708a910ce1e08454842710cc109483787ae20da050c02b014133de20180250d5e0fc416d437780b60dda679c06524a933be20e871f0d260e32675c42d176d33a624a8ca699cf04340ad4cdf99be338e4eb825f14713386304810d2499337e1268253137933761c38561070933461f583b684fb064c13e8384999316a493e40eb802600340754b018be217cc2f78b0091d7156c4754cc58b8e174428940e3802600340714cc18d1218d2158cd010d1d091631a82b1048932f64ad8cb984d6245a65ac629093932c684e8348995b0fd41f583869957013446a40e7802e00440734ca78b8e174428649d993b2463a058c60d0161062e29c818a99471c7c82d4ca18bb6176460d4c9d8cae1b3a171c2e31fb9316e5e5923f2559149e2938c5b12b9326685a847921d219641c54c958c9a19441c3497592ea11ea610c64f08fd245654d8c21016a268a489c5dd0bb6176455140b198ae02c43068c57122a097c49440b1816209344894c91922e32361298940991309a412b89d692eb10740cb803d044d04f609e8f01027e052473b435b833e25d21acc35906b53216316925e86b710041ad907299031074349871f0711034e069801883170d640c543318cae0cc2091c629024531f62ed89aa98f3003c006811e98eb31bc638c95b04c6295a637c26d04ca24aa51fca3f04b231b61328a38957f17742ec8aae947f06e455f46d180721b424edc2590373093452b4171837205c40dc89db04be28fa0dcc26b037105c612981708cab195423c4bdf97be2afa635c063006a025248fc99104c62a120c2c193030a0462293c5270a32257a25ec60d097a069c49a825f123d25563318690863f0c7c4aa4c678bb6307a5fdc41d042a2c36349840892ab2c7c5fd8b0c863f0c7c4aa4c638d8603820b0c0d702c131863198c5d92b6095c55f463384b209b44a045cf883a085431985cf0c55316e2908b5a97f70c6c4ad4bf38bb617646214bf18c1a45ac5f8825304d625225f8c91504b2247a5efcabb06322ae2584c3c512b125565ef8954863f0c9418f8b088c37004c30d4bdf8632254a5dec10d204d069600a800d0349071608681c49773133c06c90d0974710fc13c4ba1821a23a24eec2db007e27725c8c3db08c507ee0fd8b1084ef182421c82768fdb0d543f64b5597222d525cfd19d0896089a0ddc02303752e4e2f4822c9723095458143afa0761c0481942c3858610221d5c0db06c3063411342c3875e0d820fdc27508321aac223860b21e60eac44388e9013a08543d48361081202a41618227062a07ea09ecf011cf604f47554743806a02421b0c1690e860d825c7c5a90f3908a62f5818d0451221644282d090ab10e442a4b8788720be23dcc42d0f712cee894845e8eef1ddc0ec4a69886a29a2114c0dd04511dce01e8fdc8ed31da43b986b8962f15fc3bc48998232226400c4b138d0a44522a4c4690a911fb6155840f0fd92c4620c91ba961f003c00b81a28ce318242f58237099e41e43384af38cae1b1a3b6c4410ed90e7e1e1839e959f0d7c1da4acb8b7245a254ec42d0f721d6c0d8916e81cb005c00880e494e7005c07247b98bea1ee2534c3db08b9299e21c9096949f10e45654a218362286a33dc67b0c690c163ea846481530c140544a1b885a1d6c8b782d0902f0b5432b8a1a8e9f1d3c40b4a1b806a0a22506c04321d5280e19e843708b9280621b833508b9279600880150121276601d80390709206e4cf881b01cd26c631f827a935300340cf49a5871200fc1c3499f802600340734983883a25f24bfc975006a0e124bec18f058e402a451c8a30621226e34c889a92eb0e1449b82868d93195c36447b98eb61ee2376c6ed0de218d24a2c1d1039a0062315c7ab0c550b8e01c803b07150a961528312815302a4171473d8bd6107439e47e58a7a1752338c6090fc913be0cd841d042a17ac8a8823709de19c42cf49438a7e06f2163c937058e0e1249bc3850cb60e223f4c6090fd124be20e8197071600ec113491b80da077248cc3870cae1a52480c033033d21663e382248b831f1c2e0428b8862) (ReplayFast.packedGroup 6 0xde432b844b19962d942658209148203540d04c5b8eaa2dc2043c3f30b7e021c64080c30459315e2418ca697bb37a43d687ab07f6100432886350cfa19e41da8d9f1ce20e5c5a14b9f8eaa34845b884df09c234a411a8ca49697137c5b84b278cce42b42794471a33e2d5a000c4710002284254ac257124d290601a8379040a27940d1438380460e0a4cec3b51481253e1da8937872e2d2a464c03f254d1a7601181f711910a8e15183b489031a6431a42738d3a18d207ac49f090203d485a8273126e12a42528df4926f321c2508c7e84e7120424f80f5216a09cc6418df1095e384207ac9370eaa283424f826f218e03d23aac5d10b7e13dc11a84f481eb0fcc200875501e924de49b848104e624ee6458e15095238aa492cd6b1906128c63f458b98ae02c42c58924834f0fcc2e383fb0b7e069c82d87f9045a08dc0658b9f030e00644438bf122d624944ce8251129d069e0d384bd124a267412e893a94ef447464384ab1c2124de1398481223a24dc2558c86926f09cc240911d1c211206240805d0b8e09cc2e8850e911f0a6485a44919c2a37e42508e2a8903127c01a809707e61004248849f006a02542408017012e0fcc200929d0416223c78382c70505223e01a849f012e09cc2e88405012a1204105929d238e358c09087ad0f560fcc1fd85bf080202ac27b814f0202116c1448c5b111e25fc49b82b505b618d436386f714ee2a542508d8b1bae36cc6a18395089a2cfa54ac3f307f6116c2df905b1976361c6d78d191ba634fc10f844d072a2a1253bce2b1b6e363c6ae867706ea38ca240c035093e10042e68a7684e7127c20285d1080217341398bdd006a31ac031848102a2053c0558a7789320062144c40507e60a0c144865705b512668e3929d02d9120624f849904e62f74240803500c6025c1fd840114ee471c1058db1152929de24f827317ba00d4031809707e61004248c49114191b261738b26892347946b74481806a018c04b8c6b1b6a10141f983fb1bf2090432e8a0d1ab2445c85a82a119821a040ca80d90902364c7238d25198e0a646dd830f05ce38ac385821f14ed09ce24c8db5093e09cc6fc90b505320b4e6da865d1982364c1698240853317442df83ad1a2213ea139c499093e12cc1398df50cba356466086811b1e38cc6ac86610cba330424182990d1e25c438287011b6e0eb43648e630f3e378a14cc04d216a135c12082b5119a232c14c906709221a9c37c86b68923120c71783ad092109ce24c849f1bea2834137875504e52f7624c8db5093e322c63f8a0d04de2f7431d8755192d2f7624c8c7f0cba35643408c930b8e16fc3d685d1080e2c4c64d8db51916321c24f826f0a8235643308a0d06c61c0c2ac8c970e761d348af915c89331eb43d58d610c6a12646b08bdd095a12c424f8dbd190d2c766498c73080a0fec1878b1d18ed36f620284010b9a00d46358287238e4a740b680191b733c1c26a4d6fa53a082c1c44d6197ba12b4258849f07f6100432d8c871c6e00d40318097238e4a741058d471a4236c46ed84591b1d2f766da8d6f191600d46b086570cb6392c721849f00c6025c23385d107e60fec2df84011c5613d426f91c7253a082c4308d4b076e349449b8ddf1c9e0e641b58bdc9ac336d46b78c8b093e018c01a809718d61eb420285d10f56101c2e383fb0b7e10042e68cc1162618d41438e4f0d02471c94e820b1a960edc0b68ddf073200647838f251ac136d6328867a9adf12bc7154b1d85ce2c72342c7ab0f521a146b74db1a12247cc1844dad919e44bc6d4c44d0665157e02581ef0abd369648282be9b431c3c34888cd11a6424c8e48d991b5e346469f814709711b8e6ef8dd31bd2345438786e29b3b058c00c85c707f615f40fe9187022641826ccc02323e133063d687ab198136566f180030d2e234c8e480ed1a9e0ec62bf83b09b231c743818dc29a27241468943b18f561ea434383b10ef136366ac86811b361c142e3865d0b7e1eb42e884071626368c25981470f3212dc6cf90b5099a135c93388ce9b131c746434d5b9ab2231431d82731b8e12cc8d94d138c7a12c486148c5918a12cc348871d1ab523166db8e110d023ebc7194871896237d2248cdb71f4e447c7198e1105eb142467a42738c7638da07ec905001103060608db32442371c32e87ab06f621c2060cd59009a232c88780c11b861a045088db2818336dc38188d32392233414c865d009a19a43d685d1080e171c2df8d8905ea0ad4248807d003a007c6598d1301fa36fc31c86a704e61adc4628db309ae2c4c0608dcb0e76371a248c2f5056a356409d8cb301fa36fc31c86a704e61adc6d984d7092242d26c4c3791a26007c949486d8d2221b414742d3856a35640268dbb0d02391c6c48cc705a6390c71586ff028e0dd26c4cd590d02391c15a804d1b7604e41ba870b1c5519ee3d687ab0cf5361601d82c9029a3f726bfc4ab009e3f026bdc16303fa07726bbc01d003e329245cd1db22b11b266ac86f70d9234b46c58e19009a18e437c8e1d0cfe389445c849f04de156c2ac8d1d0a2a3882696cd590cba1eb42e884070b8e16fc58986811a5a39ac37c80029a5b35643408d771caa366c31c804d1172127c1378a470ab234b428a8e669aef1be43818e2e9ae7007409d807c9ae3139c23746c98f5a0b2c364455f8962)) (q (ReplayFast.packedGroup 6 0x8166db83f30f521a143c28a6904090e6e31e82bf0606424c311922e85971eb45d342098ba2171c1cd41df8592077c0a8828320e203a20cac7ad15e505162e8918080ab1eb432b82cb0d9d000607a80011bea065468c916100aa37e43338d49028a32ec11a8dfd0e1e1a4446588cf221e44bc1048daf02920a2446483790c52112c15a832f05c21f0c50890db1b0d0a266d783f307f6224c6e942098002051465d81951a3200fc3aa82c91482316a0a2c001032a346401f8df50eaa08246d781451bfa138c5b84209815a015400081951a32458401f8df501ea0c5c0a0828906f2082415a82bb214637f2104cdd31c0a37d46fc86670e3a36b48db419580020fcc2df816f032a37f411a8cbb045e087c531419581ea2d9400080551bf218e433380f51bea1c3c34888cb20ce120c3d587a909960654314865b041238241d18d871042164448343a39c0a37e431c870f0d22234485f816f23ae0ec440a86e31a7e0e441b581e90799082600080551bf218e433380f51bea1c3c34888cb090617442e387a90412315c6c3839b8256143a0cac055000237e431c866701ea37d4387869111961eb43d587a9032a382462b82092292361a104d10f20ce2084686875b1705065600080551bf218e46fa87ad0f5618d4343867f1b0e027c70040bb8f0a1ce202ac65109061eb43d58635005b19dc653400181ea1eb43d58ca901760004016816f0eaa03d42df85cd00aa196c2b28209032a38dc2a38b74832b47c44828194841338ac72584df0a8e2da202ac0bb0eaa01545a58e2a80ab082405d875500aa137c3878b6e80ab02ec32080f5073616cc661805509010e6e33382090176000407a83f307f61ea46db871116c63ea42a38e370f321e442d1833188ba11c471f4209817619043578001005a03d437b83310cce1a441048fa9119a16cc2a390930e7247c43c88e3686631bdc05d8641000200b43aa848301ea1eac71584df16b611bc265888d006a236414382b524ba16b472342098c82199c34888cd212647c42408cc2817700043aa80f50f5a0fcc1fd87a9017638bc32b86cf0d8e0b2c37b8db7074638ac3338fa90a8e38dc3cc87910d3a376a102c46b1c7d02ee000875501ea0814198839b09e602ec2a38b5d0a8a082472145458f5a1eac11a8657198e18d434d86c689e705bc1f985bf015a13841178b6914b6151c0be81791c962ccc4fa83e317b90e6e0008755066203d42a28d3d1b4a02ea198c0f507e60fec3d4865b0f321e443ca83310a8a0e6c6f18ccb1cc616cc2c48dbe873703d43d683f307f61ea411a86cf196e336c165858919650cc607a87ad07e60fec3d48e431bbe394436782cb0b1236ea102c00102de1d5407a85bf0b9a159419885c70ba2120c28687ab01ea196c2ce859916c216b47d84059a292329a02ad093119a34f2000c75501ea0154000805909c20cc202cc001173e01543aa80f5040a01620cac6670e1e3e8a02cc0590a8203d40ca8235198e199c85684f2832b2c9c72140bb9cb208d466940598a82458401f8483073606543a180bb00b2279411a86451cb102ee05d80f50b8e0fec3d484010b9a13249428b67253a27cc3c4858300ba0edc5af823d168246a43ad8d5493cb194407a8059046a16cc6478dbf009e008c861814723dd1d0e07a820589be0cc2000cb9f00aa1d5407a80011c56194405d8ca51c5e0cc42738cc30b6627946db4001973e01542a0875501ea081471780011b6e1d0c6618c5b040e077a3a1c4e7066316745ad41df859205440ef40018a820814717866722c238dc32280f50e221a4446688cb2126443c0004205a2c238dc07a8331190e344c9104055973e00fc3aa848301ea01541028c87009e008c3a18cc31a2238ac2658b5b09ce34f471788d3028a47249148db69a2303d43d687ab195319441398b64994b19443d683a30d8d1d0e07a87ad080a1eac1fd8c5b1b6e1d0c32886350cfa19dc6c7830f1c660b9c594474389061d0a62dc48301ea16cc328874389962d92102c055173e00fc3aa82051b6e1d0c66182c91483054414181df031e03a23a1c0550eaa2e7c1988e2f22c238dc32280f509ce12045ad9093119a132469e8e2a840b00fc18b89e506f208142258743051127966ed831707e60fec449c45b089a2d5a3a1c1a1034603544f24481805235c2198d1611c6e191401f80f50f5a0fcc1fd87a90cae051419886c7119236dc15a86f71bb60e8c7158207090238cc392869d9c7e162622e846a8903199c07a8691119e44bc8fb8d8f00c21d0c0908da888d7113c23883c98b462d3a1d1c7ad0f56120202acb9f0eaa120c3d68c5b09be138402a865104121b1c3918ca68413194407a87ad0f56332c2d98dbf0c6a19f433b8d97010f35a472a40598ca203d43d68c651996008c0a286c719661c8c0a38e23199d015627084df01ea082402a8b5d08d601640438cc718ca013c2c48d3c810f08d46f18e430d3a323a02cc0f50b8e0fec6918d2680ab137c2708209007e1d5424184cb040e0f2404390f7033e279402a8ca900b213ca02ac12107e6171c1fd823502a2052c7218cfd1b7e43cc22d805502e20e8a043c4e109be00fc2e383fb010e0244023805d00be08f4279823503be0b2467e8d4f112636fa279c4f3198d021e8b0803f010d0f2601f85bf089606840d183c913c9082624180f51192) (q (ReplayFast.packedGroup 6 0x1cc6cb84c10da60e0a039c055007601446fe84e1199600046da8e430c7a00a4011875501ea013494588bf19fa36146df405580a200046da802900761d5407a87ab046a195c02a8195050e1aec660868100e613846638ccf196632bc31e820e80e7000432b8cc10eaa01546da802901ea37e41d18daf09b2361a028c0010eaa10141fd80511bfa0e8c32b80550da633046d7830f1b0e0b9c591405180e600046da80290eaa03d43d5802300a2390c32b8055032a0a1c35d8545198236ec33086811b26391c05dc2e701f901460148023000200ec3aa80f50c7a43fc4489093100e23340288195079a1bdc4aa40518c7a03d402880091b2d0146000802901ea330432d8e59099a000c3c683b100a2378a039c75501ea2d6a000c02900e600ec3aa800101ea37c405d84cb024e386411a91c1197d049e0008df1017600ec014807309961d5407a84df16b502ee01480011be2008c01d80f50ca202ec70c864109be11bc44688d9026a0ad409f81271c3904fe37e925c826b00046f8803b0176386426f8029004603d4320846f1112419c32887ad0f560f3c31a86790cfa0c0c7128d8b1c4245641bd8dd68053344401441278f5a1eac3c740bb800236d46f8865100761d5407a87ad0f561ea411a8195059632fc3968e1d09c2389c31a86790d3613f471240298076000407a80bb1be2320c70a80291c32137c3878127197e3a7c446886f027d049e09380350eaa16fc0ef4127807600046f88e150052386401a875501ea0fcc2df8db3024e32fc09a8d8b0a2e33c402e844a826b082465341278e1e18f444f8127026a38740958cf0805300046f8863d00761d5407a823500aa06541438cbf1b661bdc15a802909c23a7c4469093101e23343218cf1026a04ac4aa8e1c826b35443a440bb80761d5405d81350576323c63f8235032a0f3463286f70cc61d221e6c03b0eaa1eb43d582350cae065431a86f70cc21a043a48cce87471eb43d58dfd1c02195c1bcc6810c690aee01a80f50b8e0fec25f91c71a4d04d605d803b0eaa03d43d684050f560fec7218df9191608d432b8055198e330431a8dbb09c2364c3408e47061e0b9c25f8bc881770de405d80f50b8e0fec15d81351c010e6e47b838385f63312164c20b012d0aee01d84df0eaa03d425f8b5a826b12fc28481ca81770de4357803b0eaa03d43d687ab1916324c63f86390e1e1a0426f86350cb6325c15d8c650176478c46688cf22be21bc3598625026a31cc1c18c77059246741b1874a8707145c2848c68826b01bc47b812b18ee31a409a852e8177322c334866518e6326c03788f701762dba15dc4df0e1e18e474f888d21262364466868d0c4219a435b8c73057601bc47b8c7686f300ec07a8379191631fc331838318ee0e8c632839b1d3d0e8e36987551b0a33121c1c03b06f231fc26f86fd0da61abc3aa83170e6a311a1bcc03b0dfa1b4c357875501ea00d41c183a3062e1cd41bc83170c72018c37e86d3080a0fcc1fd85bf079a112c1898ced098235146c3444b829602948b280910032060c82d43cd862e1abc20283f305b632ec27182bb17510e8e1c1866300761bf4353875501ea0e8c1e680bf1196233c46d886f089633b46c28cbb09c604fe09f852e88971b6417082f10982361a1e6c383079a00ea1cdd09307350f3626f86390dfa1a9c07a80bf0d6623321d1c6fd0da61abc6d7873506f3137c1bc439b919a478a1c1c6af00761bf46fc84df070636ec0318035080a10042e684bf093231ac00c815109a90e0e369875501ea0c5c39a8379897e30da181c6610cee19e470e8e250d4e1cec46142f580be479a15fc04d1a690a4e1bc844a840b0b8417384c118e504e63b2828e81fb04e4026927e80a3157c6a7403b800203d43d684050ba21eac20385c707f616fc3d487551c2237d46da8e2b0076014471786570d8e015435d8cc1162636dc33086811b1e0c3c71d8e3305ce45fc5958b211196124c8338b250eb60a4a028c03b056a37d40008e111b6a38ac31e80f5074600047088db51c5600ec6fa863d01ea1eb43d4868100a21bdc38886f51b6e0b2417e8cc31b1e03f4240405180761eac3d680011c221a0431a82811b6a38ac02883031bea18f407a8697119a424c2408cc3059238dc6fa9093057e34846ed82051bb638ec17a9091126e363a17ac3fb08020ed41db806f1b3901460008e111b6a38ac1818e3700760ad46fa863d01ea0bd46c7909100de48b41c883a91a8e38ec39d8665073638cc47b812b1b6e33d438880510d1a232c469923323921d8c2b39273097e0e0c643439b8c7a0e6a17ac0011c2236d4715803b056a37d431e80f505ea0e8e719839b8d4e1be405f86b511990bd66da8e2b0c7a03d400488cd2126120466182c91b6e1c446a282f4860700047088db51c5637d407a87ad0ba21eac20385c70b7e196c6608b130c6a19843408e330df21e6471d8d8f0c7a0fec2008ddb076a0e5c45c8303168100ee3aa803b19860a1c7178df509ce2dc2181c4bf190d0a1e3d68c9c807700047088db51c5637d407a823500764674717828706c6196c71b83a306f23484181839b0e761c3471d87871c7d0e8e0008e1100760a1c32d8e37046a38bc6fa8c5f0eaa03d43d287a91bb62d945c18b71097e168c2d4859d09b613942c88c8716fa27e45ba8b790be207bc2a188b10ad9) (ReplayFast.packedGroup 6 0x33c46a183a7179500ee000803b000219746608029003a01246c68d80809300046ac86811b222834014865d1982047c2e385bf0f5a17442038b13003a0dec01680230cc203d402680cd00fa47244698d5a80530004016802304820ad46ac80f5191e320c11a83ad1b6a1a046328c77191636446498141040a44c200ec02d0002356432e87ad0ba2101c2e383fb0b7e1004024801d190631ec6608b130d0231cc1da8c9b072e2c7200ec049005a000412082b51ab2197407a87ad0f56047c00e867d0d12452470a8db31bae38746c88dad21bd0076024811f005a000412082b51ab200741698e151b66362c33b804d1a3e387200ec049023e00b401180011ab2198407a8051046a00a465f8db31bae362c00e871d01fa013446a82e71c4a19fc70e40298d16047c0008d590cc2090415a865d008603d43d685d1080e171c1fd85bf08022c4c34083b51b2200a404080591b56379c05d8d8280b301646c08d9b1aa644c446788d305d644bc8e48ce5066603e407681e303ea2c2469b8d0f0afa33ca02cc04d11aa372c1ba8e6a80a3000412082b51ab238646df8de31b2e1a04696804d06ea3952024c02d0046000444783ad096e3862016c0010092120c3d680010f56197402c80011ab200b40288c771b121c2c645867719250146016802301ea047c028871d0e16021c72a8d9b046a183c06040878002356407a86771c86364c11a860f198d014608f80230002356433080f51b7e08d49578cb2805b00046ac80f500a200b408f80871b7636043e1889710de0244297408781ea00046ac8051005a047c0118661010e19dc33f8e43046a02048914087823e013c0008d590cc203d40438d931b36122444b886f0602024626b84c32169021e01180010cba090407a87ad0f5635a472a8e4704e642d43618b62805b120c0168c8a80a303d4028808718ee31cc6b48c92810f008c07a804f012215dc08f807d003a030411a80871b7d047e0118147027636fc11a8cb2818332cc6b48cce8123008c6cb8d9b046a06ac65740518d16008c0008d5901ea19fc028804f0122365c6c08235028e020436e40918002013c6ac867f0906008c07a80cd0122372c46a80c11b55024602780f5028e024414740cd8d16000432e80f5003e020411a80031a5223544648de2812303d48aa40818002197407a801d1aee232401440518002356433f8a0d01ea31cc64d805b11aa31ec1bd8c9723aa1332011c0011ab2198432e80f50ba2171c357802300a234440408c8b0e1e18e40488c830a1a1a0c8ff8c72812331dc20283fb19821a04639873519260c3c364408180020904357840507e6014416d80cd010200046ac8a0d008617442e384010b9a143c378805d0296029408f8091217a061409ac1ff02d9033600082410d5e10141f9805105b6329c040c001048212ec63580d9216901ce6da802c80a30004024c299118e1674447403b896e223a014ccc7195e335c6558cb68047000401480230532167446340238002356401d8683005212dc33080f500461c3c31c86911196443c02481471b661f0c6c0404980461c3c0008d590cc200a407a86390d22234c8e4804900a22dec12086af080a0fcc16d84b7028a259404080d5021a01560f18cde804700040248d59007619fc3418029096e130c01180f50f5238546dd8d931c9e1c5c5c08b770eb6481a028c5a300510126000803b0cba1eac2d6403b800200a425b8ca6805303d42e383fb1a4e0fcc000826f0ab2283420085d10d5e42d447583890406166400083f304de156450684010ba21abc85a88eb071209042df84fb01b20f840d340238d5e00046ac8241008603d42e885c707f616fc2e6802309f60364066859104de00ec0248029039501260008ce91ab100ee0008d59141a126c2be818b217900a633f85830c060194378811e804742d42c388c68003000402a84c100de0e6c0008055198218dc0248db5005200ec07a80511bf236ec01184df08de051c38b90e080a30124014803b01ea1c3c0288289007600a46d7814700921c3c0008055198218dc26082e1212203d491683a91c1219948988da1056a0a4a02ac049000236d4014803b01ea0154039870f0c7204d46d78d871a8a013467688bf0a12380209ac03b009203d401480011b6a0154039870f1b32424c46685790f7e3602039cdf91b76364c011864109be051c09c846e80ab01240008db5005200ec07a80551bf2364c011864109be01342378891100e01f40008db5005200ec3aa812f027633e46c28cc680ab0124014803b0eaa03d43d687a90e1e18e402a8d870cd201342bc82bf1196233c170906710de0a5c03984e3197616cc6c2862919da11b40978e010dea1cac2988e0d0c1a11c41a3896680e70e44000875501ea1ea45ad8b730d0a38243ad859116d5015607a8029009200ec3878051a4763662024c0011b6a00a401d875501ea1eb43d5805100aa37f4721802309c218f466580731caa1a0431a865b1cb201246cb8669009a049c6df8d8519fa04bc45241278cd2051c38e886c809301543d587ad000201cc72a86810c6a196c72c80291bfa008c6da8e43007603d403788f7025636fc67e81470e3a012403e91c911a61334001878d1b2901ce02a80011b6a390c014803b080a0fec369870300e6365c26081271b7e1cd41898147021e2592093c0550002)))) (q (q (ReplayFast.packedGroup 6 0x4242037c2d300ce008c6f680011afa01d464f80210f2a39cc95d883b20ce456490a8da680cf019c0378e2706121a241fd84011052217a037c0670f5a1eac0378e510cfa04bc31a4079859e09ea037c0011afa01d464f8ded03ee03ca033c3911bda00046be8075193e00841fd84011b4e0ed41d9809900dd008e6f680011afa01d464f802107f61004011839100f2019c6d383b300da01be7138821109242c495d8e730efa0b3c4d88e5080cf008c0008d7d00ea327c01087ad0f56171c1fd806700de01ac14e829b1a0a08f47138635025e3944255866716422b040789122825f37b40008d7d00ea0fcc200864d0c9e32547398d6706d22cc203cc3fb08020ed403583b6804737b403a8c9f0b8e1734011806f00d6389c6ab81ef00f239d42c183990ad22d1203cc06f1c4e327c0008d7d0f1203cc7284023804639d403c809f8d0a389a03ccda70cea008c73a8ded000235f403a8c9f00421eac3d4877f1ce64aec41d906705de48646ab80650afe34143bc82f10cfe39ba011cda7008e37b40008d7d00ea327c01083970106212485892bb1ce6008c0368e27025e481a011cded000235f403a8c9f0042369c0238083109242c495d8e73109e47246ab802303de01e4097809f1c4d04be8e68d66813f01a4682812f1c7d01d66f6840507f610040d98dcf00ea0174030805f1a0a0c346d38d5707660b9409b40759bda01d404f80011afa0da43ca8e72813f01d400083f30b7e10042e687951ce60e1c94e84851a6238342b2928080eb00046be8ded0366373c3d583f30f521004728809f10c2389c16782b90efe15ac1c38e3f1c1a1c742538075006e2fd46d3889b0e721de43b48b48859f00046be83690efe39ca15cce51013e218471380011afa06cc6e783f308021dfc2b583871c7e383438e84a7006e2fd439c82cf1691027e72880011afa37b40d983f307f611742008e750f464794706809f05720edc16f856b1c4e0b9e344882885bf08040008d7d06c60d9c69880330aba45e215cd1e51c1a19940008d7d1b9e10143d583f305ce34c401982070aba0b7c1b187570346194c0b18e6305ae355c15c8399172a0f1c4fe42df800235f4017863f1b9e0b7c13d42e7800235f431f8dcf21fa0b7e85888cd0d1e1c7471f409f9cea00046be8ded07e60fec2008da7076a0e5c94e8d31070a0d9c5964075800235f431f87ab0f522184713805b013e39bc33f82df00ea0e4458b8d56836706cc5b242d38f1239d215fc3fb08021d644ce41b39c7e37b42e883fb0b7e100415f82d31c1a1284713858110c206cc6ab83b71cea398c27a839909be2d0a169ce3f057e37b40008d7d07e60fec20090c723ca47643c483851a36355c1db8e7505970e6459642bf9ca2129c2568e271c1a21848f287a285771e8472841758bca17ec089817507f60fcc8798237056b418c82d4175899e179410a85fb0baa05d406e8119054b059c83c83eb20b505d62f2821509f613dc0ba8902853313ec0ba90a681a70ff41f78384818f031c0694297819e273a015cf131d0207947474029805600a2125c9d713e2092c4de42938cae30ea057c0af00150a4600891ac851f0ab4144c4430aa50a1e2928273810213aa024c605009109062fe8486846b16fc2e38618845f0c8c2188808835710d40d5420f87a64332104c5f109d5081621c8d2a83bf035416a41ab87a64ab20d3cb3b08c506560878310831710647ad41478d62164a093c405024d051625384b31d7d05063ed8618827f10fc87940498216012209dc10b054904e63e98618824f000416b411f924a353207ec41908b503d621d80f481f702743c285ca81f312ac76040f58faa08aa076c447062903361a387f0818317ac06b822e817f17ac45a40bb86ae1104148409186ae0f4c21a83b2811b10e481f4087888220da040d0e50c2501f621c80fa80e70d1c40f40598b72416a028c66312e1012e30383048093110c83040438bf6175201dc4b1112900b620a8a02805705ec0bb8a5c80532cd4529817913d9008e025802103de01fa00fc4e10119007601583068013422c30940019a220074715801d000238dc31d801e8003002400e800107e60fec3d4855904de231c3c885a305320cc200fc009003a00046ac8661141a197407a83f308021d1c1c48a470ab6384488c8c87009e45f2004c01d000235643308a0d0cba03d43d687ab06f600248a480231c6e38cc31d801f017e1a347178705075a36da00fc01d000228341bd8e370046356400486871c7618ec39d86891c2219744648d2106c603d446688d322be47243a68541118e446414c8c871b6e007c0278a0e804700046ac80090cfa008a004c01d0002356400480731c5500263c6801d000238ec506837b1c6e1cec6c7836301ea18ec00488cd1196457c3a6854104de12dc8e78e10804738ac00ec001141a090402183f30802007401184c523ca156c85a888f0712082c04b809b00ba03640ac40238002197488c801d8046000432e802d003a2324014803b009236d416983ad1c8501260008d590cc203d470c8e151a3a08d41d686770cfa007c65f8db31c3a02ec6c5403b8052000432e801d119228341bd802d004635643308241056a03d43d687ab007638647108d1d046a0eb431d801f197e047c6d9871d024e23146c588cf11a6452489791c91c3a0cbc90f84b905c2) (ReplayFast.packedGroup 6 0x1634037405b800210041f983871bd6355403381b2808f000420083f3070e0fec1d986850b8e43cc0f1805b041a01042ad90e90742396c31485a71992011c0d280e102c2258c224845b0fba0d341708295109a42fc0378d3b1bd6019c1e8406f968e2af412b895880cf00046f58d7906d239c202dc0630b4233243149116803b1a2c00083fb080201bc53b812f006e47943c283b500ce471c03a81e3040e016c2538dd71c4a34747108d651a76007203ac78514ee1a2c09791e5000210041f9838714ee1a2c09780370b7e026c04b8151002a08b40ce805b005e129c5968d3b1c49019e53b868b025e479401b806f080a0fcc2e383fb08b601e403391d921e603cc04b805d00ea0c341728bdf163e09444f540f3800210041f983870b7e169c103905b005e28fc59c4061953e096c4d3404d8046007c03085c707f61e744438d2707e616fc0798b61023e058c0fe89f304be09a452c804d12b9047e1f9800108020e145988791005d03ce2d385c707f6072c1f985bf13e603cc3ef8b4e81e709741338a5912ba01fe0a6822c80c3008c2e383fb0f3a221c69383f30b7e116c5a7806116c2169c4f9825d04ce29644ae905b045a058c14b406184d609944f98a5903fa416a013cb65023e018407980230042009c34583fb080204bc8ec807e823f008c010802714ed03ce01180270ba2171c07982fd04e103ce011802701e6008453b8b6481e70fec01183f308b60004200801f00421a2c3d687ab0b8e1ea407987910f0a4524341812b102a41841db820123b2471c32f82910e4a16343f140f38046009c653409f806e11ea03fd23f076e0a7a02dce371bb6351c22c8d2080af326c63d83fb080231cc1da8352804300843cd801e809f00cc02f816303ba16140d1402f800200bc6af8d7506d6342a017cd2f06d20db468a40218046007c010802e809b0a5c116402f800235b46ef8dbb07e60fec200845b089a1e441c38e4b06d22cba013c3fb08020c242be8db08043008c6ef801f07f610040178c8b004e364c02680f30042253c72740219b2600046b680211bbe02646a581ef072a1dec1838e4a809b007c011802f004e364c6ef83fb08020afc727804d0132352c1d9907e809b008c6ef801f005e009c6c980011ada322c0268021251a3852013c5c707f6009c693802707f610046d880f2804f0b9c03580011ada322c0108ddf1c2a013c079802703c601fc3ff90b125761e4472540279bbe03cc645802700020fcc200805b00ae15841c380838082156c0d14057800235b46ef83f308020e1402b405b800235b46ef83f30fe6058c02bc7971a49009e6458e15009e00046b685c707f637e408f81bb1a4a058c0138cc70072006405281ca804f00046b68e2b004e1d946b9402f8046171c1fd813b005e015c283913b11fa027c01b812f0395015e0008d6d1bbe364c8e28011006600dc6928df902be20ec8338057104a15fc727808300b6014c70a88df19f1015e6c983fb08020e441da882101323852017c13b000235b40118ddf003e0fcc2008d4b024e0d8c1c383850ac200cc6fc88fd0c9200bc6c9805704f620ec83380830ef6393a093cd4b027600046b680231bbe17442e383fb0b7e1004093836906ce392c6928561006637e447e83b31b260e541058093029e05447158cf9047a331c27b823309c22b82105c033002a4692093c13b0046082c89d81268417352c6ef83fb08020ecc6c981b3872a07b4504413b8402007c0118e2b000235b46ef85d107e616fc200813b0e621cac7218cc5041600cc01b8031070a349482d8df909ea331c1b3821f09be29fa09dc0230b8e0fec8798d27027637e401b80011ada377c2e883f30802081c1c28d2506ce06cc287820b829e1dba0d9cd4b1bbe0fec20088611c9e0edc165413b9a9638ac0008d6d1bbe0fcc1fd840108ce04bc43082071c9e0edc1c28d2507320d9c5698be1046614a467c814f130d04de09b84b3095a31fa09bc871190d04be6b18490824f027c65340f394ee24ea04fc383098101e66dd8db7094e36ca03accf5094e33c2037cd931b16129c6c74067800210141f982d511da049a011c79f003f007c0378e50803f008c3c680671c4e007c64f84ab000235f431f8d7f232d007e73a8023080a0fec105807500be01e400f83a70136471c2e9813b235d01e601180670ba2171c454850e803f019c7138da70046199c6e7809f00f2383400f8e3e80f3017c10580011afa18fc8f28e73099a0ddc4668163216201e4698409f80ce389c2538e3e80eb39d40338e270b8e0fec20085cd1aae160c2b480751b4e0ef41ce8b4480eb019c713806116be025c25180371c19019e01182bb00ea008c0338e3f0966327c03180370591019e2e383fb00ce349a03cc0011afa02843cc8e7280cf01d40338e75004600046be88290c521e641d08e731a62133485b80a080eb01d45b2401f800235f42e383fb0e3a007c66d8457039501d6706806f1ca212b471f406f8f42008a033c78d004737b403a8c9f00ce01bc7288023013e00046be863f004212ac8cb88cd216201e2011c0011afa01bc728863f00ce008c6f68075193e39d43328137025e389c25580f3232e078c0f781f51196355c698910f02c623c4893413780de39d43d18e511bda00046be8075193e369c8ac82bf109212c48588e0d21fa1584698412f80ce)) (q (ReplayFast.packedGroup 6 0xe22000c00106e103e6515803b01f24032117c429086233aa116c28105b102ae2de80aa819303241d441c784c6292a0b2c51921e1044658387c9160900fe01f81110b2a3242093c92104a6252a088c25704d200fc2ca89e681b709644a8407d84da2bc201fc2170c0a0754271841f0ff201f422182ad20c243cc088860301b621e4113822d007e16fc16a82dd08120ce4239816480fb138c0e38439045e049c3e38d2b00fa07ec0e4c9b90f9226da093c127073226e2093c6050ff2049c5f985f1130a26ac0e484f3136d08be0e3843905da138c134822f0f8e34ac03e81fb077b28dc3e48a34845f09a40e3822f05da0a7c51b422f84d2071c11784e280fb0ef403e422f8c0a10e487981cf00fa0bb40e485f101de107c51a8a070a5608bc36a83230d5e0c3c154811901b634e401f82dc838f13d40e38cbc89eb071c8b843bd830e0ef2178c2f11341071e27183ab202e0fd481381c7022622641bb88fa89e7082428f808089df1fd431344e58be2082429290e521e1138e27184e504c6139e1368a9889cb24f427182651341138e17690ed09bf24ac12f891689b7439410444d9802a00340d144d383ce3cea266c7b1203512e646188ca8937005424e43a981b6006208bd09d1785016622182ad083e0eac02c83a9022e07fc2e2906080b306fc0c18058893310e4115c7dd045511be03c846e892f18b443543ab883e0eaa249c3e50f8108a652783e511421aaa09ac0c90b7604d444c40cb8c1208a42f582b520b2032c037449187ca1f5467f448f88721ecc244c18d01b634e2149c2930879121e202847e890b1fbc0ec41158a9a2d5206fc0df022912061ee8e5b215111f68ab90e9120511d620e80a488df1dec2e5446b911613ba232c25f156511763ee8b10848b1f44122445988761f5481f44578f9231421ccc7d507310d662f29052814b17941d2905b007210fc1ac80a51021112e20c87ba880f1f5440c433190f241c4805818f0b7603240ff833107ea05b444c42cd8c0e0b32202c0110a7d0b362328767059909fe1f1827e8197032c0ff43fd8d42433a122c6f30dce1d9c0da86bb048a1a7c39943ef8fbe1d821e8c7dd14d10d8614b8360856f1e8c34f82b70c69055e1d89060808f17ac10a84cf0c02055c02385d50206042429e8018879f125c06580dd00310ad608982b4879b10ec3eb8394877b21e408c41c98fba0d0c58841878a7a073c0c39106838307040e4829680cf019c1d8c1050f890eb621c87b28753110c08b823a874710fc17c418983122142093c4190872049a1cfc063196a445a1cec06324e50e6e3ee808c873302340fd4395868e42621c1c7c700390df622387b286f734cc3e3802686f311ec23c800d19690dde0c1889886eb20142a5436d8bfe179430c436b811e05521afc069219d067e01c8a73033d0d662ff894521e50c9e2068326856b182426785eb02320a941fd83f3056a43ca152c215054a1752116c41f045909063e9824086a717ec40e433382962172198c5b921e50cbe2c681dc86271e541c5430f88624192186c5e123410c1e20e81608607035c2f58609021a01ba180c0d710050bf6373878a85eb45042ea41418bfe0502178c7cd1371016602c90f285df18a423e42eb8a6e2d52033c23f047616e403342e98a9a1752173c011001a0772172c7cd14450b8650684f88497092c563824704a2295a011c7ab0045011e2f58046811b1054046403b895a00ea16fc3c314410a761a2829c84131f2410442d380660bd2167c4171401005e0088016841f10d410742cb8992491205dc3d70175084e2fc821280af1f4c02b42c9910e1b2a15fc61b10350af620e8ca2848b16b412242bb87fe0d6215cc19b12e904a63e88128856f0d7c356429f88761f5418a429d81b21b7a14ac3eb04f1077e20f81de852749cc8cd422f8be208ba145c5f10f6d09ee3d382ab0daa0a2a138c78d04e908f67908ef5057a3cba105c8330b85081e3f08d3283971f6c82441bb8fa603b20d2c75b034906ce0d981bb1e9212bc79e41bb894a12a479f41b39d0a3a0c2508e86834b0d541cf417580ca01b43f3416b9a8225da0afc15f1d2a3db40fa8f1882bf057c74381ef1e69057e0f481e71d69055e300848f2335053622188108277043482c41398bfa04e209bc319222501d620c85e5074a01d482d412f8c12049e830888705d1005e00b8015190101d6630807506f9047e156830d20fa0a4c16a40f38bfa1f6421d846481c317fc408906321e501e6377815680eb029401c906280df4184033c3eb0459016e5ab87cf16fd015e3b882b6809b1aa41bc404788ea037427b4027842a133c2fd85e30b4616342d3801d02ea1754408919b20b205ac21f891a804710041f98001070a1d5a010c5e30c31007e30384d30dd6144a00ec01f00460084013801d009900be2ad81fd2195007600085d107e6171c1fd87a9080200740238099105215f41da86290d02144c46f813707420e143c8802f165a015c59e8b3709661d6c71d40478f2200741fd840107661a140238d831b46363c69b84b3073231cc031805a808f00741fd840107661a143348047026e018c02d8d3b15da37aa02dc00108020fcc1c383fb07662cb494e802e808f000420083f3070e0fec1d986850b8e43cc023805b1a762cb401780410ab643a41d081a3034218a400a8161093a) (q (ReplayFast.packedGroup 6 0x2b5456e83c30c221f1c379878d1ed901fe36b83eb0de61b9c303851120ae45cc096869f00fe1cda0cbc055113a05c208bc1b1035e2b7202ac0bb022e01542bc819705e2073c08b80550af2065c1448395186a30b40cd8c27181206c43ad84dd0fee242c3dc86d3021a04ec56585110c36167c036871e8513045c02a8579032e02ec14482f0855306c43ad90768513160c08b80550af2065c05d81cf226e17e46168bed186a103c3d38c0903620f0c0d28355085a1d6c432886910ce2a7445986d30ade16d42ae83e9178e0aa414445838176045c02a8579032e0e54178c26905e10e565d18578832f02ec3e381cf087210641ca808d0ec22de40cb8269132e26e40d885ef0eb6263c4d681a50477422483b4197883210e42f48b930c960afc11d405580aa160c0cb4289867e0a222c1c25f04d2162208bc0bb0f8e045c10284718c1a11c208bc0bb00aa045c0efc2530ba1045e3e385830686077a05dc26b022d021e3b880bb010e141c2e5459183622b9218dc31b12d514de20f80d50a6d045e134811687a70f4c920444b8f1a012a08bc44b0b22045c1cc825f0b11112e129844b15e2073c08b862700aa094c44e86cd159a10641298b050d621f543b081db15ca06c47d0462784a62bfa2d9c1b1035e251a225c44b0b23094c4d0811717422bc2225c11704a61644225839912a114de90088e905ce33cc113444b88760d04225432b84ee2bfa08bc26b022e0cac1e8c26913410cae08b832b04d226e2195c117065609a42c183d10b060e6c0e78b7904d214dc16f898e8b3b22ec82f82d1132d15c63ad89f687a317c42ed85710c2642741e845718a3e26da1e8c8bb20be0f444c24537932e131e20c8fea87a308244db432b822e097c139c2691279045e08b8c3504ee16ca08bc5710656176c0e785f107a2131c29b86270a3e045c30988bb20be0824168859c822f09cc08b4627982e30ac168875b05be06c44858beb0fee066c83b8c248a6f17c42ed85370a3e1884129861315ba218c45d44c787a22e8c263462184a62baa29bc25315dd0f462b8832b04a60f4413b85f10bb6073c29b851f0c4e184c45d905f0c41189e0e78ac484e7147c2f885db04e514de60b8afd05a21d6c16f81b1121614dc3fb819b09ba2be21e8c2530ae20cac13b84190be2176c582851f0c2622ec82f820907a22b42310c2d115c915c602a857104ee30d22b8c5710bde015419585db04ee097c54b851f0c2622ec82f82d10c41167684e8bb68ae3073c26c825f1525136613b805487a30cec67d432b87a230d431381cf07a20cac61691370bb604345d1909d04f204ec11783eb035215c482d816311ca246c28886d30f6e242c48787f710fe3024309875b05be146483b84d90336309a26cc4d90b3a2f8a2b8cacb0fce1b4c24187b712161fdc604875b0ae1189e1e884c68c471b9439b432b839e0f4489b825f1536097c54981710bb62e8c09d8a8503520b443ad890b121e1fdc43f84dd0c262a4428c859d06550f4612981cf068e188c20c87dd0fe20f445888ac5160e2b9416f8ada8c470d1c129825f039e1f743f8846307b6188c13b8a4d14760b7c51e462384ee2912310cba31509183e1e38b328c071f2462340ed8f8e03b422c45f98bf22ec22fec2e5144917e63e68b9c8ba71ba419f810f1145040608081070031174657887cd160d173601880968b8f1ac42e2c51f09d2215c7cf4127824e095c13489de8b7f094c56844e98bb621fc43d84e88b67094c58345b184ee15da2d6c2690b23097c02a858984ee24f222ec34708b9161e4e182631239073e4fc81cf04d2259a2c1c2530aff09a44a841cf839e09dc4fc857984a62b1a2bbc9d304c6249a2b6cbd90f922f5a2b5c6b11569077e1ca83f70fe2077a2b2c27713cd0a36146820e835706ac0d0455f952a279a0efc41901aa077c4ee8d388abb10c43d387ec8aa7105c1a08cfa8a8b0edc1f6845e8a0f1a0c39744bb8d622b321bbc7cf188d0d860088360864b06341bb431b86360484192437f8e2e141a000c37f00010bae3d582ea8283178c0a041a5885a069222cc4e313d10e7e25d839e8667105422c41f980ba0cca027c1f9009d06960d881a48053078c01445438cd6496a206c3c5181d0cae50e825f15190ca6155820a83a705e45f341cf865609ac12c89e7081a0cac135826d124e043413c813b07d60fdc0e781d306511036195826b04ca274a09bc40d026d0cae19585419446131e1298af08657288c1348cbd144604ec0e981cf04f20fdc1f5810d032e0ca614b84d5044e180c0198154832f097c54c40678c0a061c03380cf01860ec4301823e80cf18140c3819700ce180c1d880aa8417104c10883550415065e20e8197044d0c8e1298ae886370c6c5e2832917090c6e191831b173502ae83083f7015601ba192c32b098e0c945c540a3804a028c67b40d3806a00cc069882289a7134c7ba453d8d5219dc39186f486d30da468440a38d5e028a29bca1304a62b62298cb7f0f922e0a297c6292421145e7ed850720661c1481d45078dfe1c4481a44fd8bb628ba27cc07716c90b6e72d90a685ab0b6c32b82d489eb26843e789b689c7138c3e78d0289c730d43e48c3288e73014601846918010ea62dd85b0871b40e437c904086e308643f24143828626b219cc6c50d7a18d216ec38d0f020e12140c77b0f0e) (ReplayFast.packedGroup 6 0x111c3d48217097a23a49008887083a19c408981cf0e3e089c053808710f21fa458682c507d233bc16e879304e9029e30580a7057d0a161408a22814f0f5c3b88440800300040e880a684ff14fc2f6427d863a122a0e8c3e304f204ec13e83f507d60a140fe82c6814f00040e8816d0002029c0b6827384c62682053c0a703a310e461c83df03a20eb43c8875c83a30e6c21c834d20b9061e21c8c3907be41c419885b9067223e2053ca990b2a0cc45bc8c35031e167c2dc906d083a0644613853322a2307c63383e318121d6c1be8747014e0fd487981a909ba16a44578c19100a1522053c3e31305013645d905f05a23022000c16d06d6000413b804d144a0b94026827f144901360938307153100061b5816d030e1f1c046816d06d6061c2fe816d06d6061c54c8c35024e138c026819b18c6133c3048b790e7a17ac20e8217184e0f4415d86d30dc223841548c09087e0f5c7308017070e214c08c800103a2466c0539273096e429a026c73d009a138a0c3c273030e288a1e8c73d056a235a0c3c27307a1013629d81870c0a0132139c3e104e6274c0e78421087203f420a860911f243cc44381130e3e34e46c292410ff909ce21c828108d609ca210c43908d50dae1b0816d04be09dc511428d8eb20a321b0c21d04be15da0c9c6d319c10276210809c82db064c1b5816d04ca2a0c0e1c10d0c1209e409d83eb037e070c14b836101562262142c27907ee04ec14284d50c6911be5fc805514290dae1b58ba103250dae0b6846f06d5122e2f886d50d621c82237c26502da064c1818a8286d7049c50a416d83262e840b642cd8f9e28d213ec41b04f218841fa827c82db064c1358265059a1f3455b816d146d0b36132836b02da2adc13282cd06d50b8e5de82e2859b05b42ca85a115662abc0e2813b059a2a22171c10d0c1204ec0df81c305c50dae1358a3704ca09ac13fc9d300ce066c5188a33174604ec50c8589035209fa0b6d0712016033c061816c85c7466c063924d06d649ca166c1a9053b1d6c13fc2d109e213720c9c26d05c20a744c7833118dd0616474844707c6064c3d981850eba09fc3a8846e853b09b44c7826d05c211241f182cd18de454483885b909164184171829d09ea0d3c18d86cd02d6426a245c44713710b36170826d0be21f34166859516f231bc83885b920da167463e86130b52149a1bec48b125e1fa2166c26d04ca454449e4193888e0b3413f819306f90f3e4d782d113290ce63c882e3a2a20b8c80542e184d609b4493429d8c5e26e2026c119053a49348cd86bf00990a762f58605099e046445b83cf0a1d02a606c86c305c20a7204ec2170f52111c04e827511d202a490042eb97720bac19c463b899e179c86888e3214d011e2f5804685873ae40f88f38815302a4161401f8fa2007c09686f28c7301b40ec463782c6452a154c2a909e21ee2301c0bd02750c4608786ed06210ec61a2860282db07fc2dd85b921e608fc1fa810507621b440b64635811607fa154c5f505510dc64bf820c832b0cfc374819484770dc406341a58bea06943ad81b1047513de27b81f703da3a6a27bcebb03d63dca23bc55d12110d6e00a800d06b50a6623b84f6808f180406b8215099e011c14c46038c42022c301462782120062310c27902760fdc0df81c31b7207fa30dc4291109180e09d810d037e070c78381528a0f0d5c4c1444188824334956850721810abe15784d48bd30ff439b45c1999a33643d88cd48b6b245c4de824913ad16b63ed85a30b1a18642d5c13b021a05d456592730fcd06ee02b81ba8b1328643ad8a328b0721144f74579878227122b8c10d02b115be4e38a1f02fa282a29bcfc91f9a138477f44579ff63c0c270900883771f4c04e81bb0bca182c22387a911d21414164437786ee307a206c40d183d0a0602a8281089615c21f4c60b088e480444387fc85030fa422b812700aa073c225856f064610743d484470c1614dc900888711d2186c173869317f61c7c054809d0502172a2b7c44b00aa15ba225c3e90666049a1f4c3e900aa112c2b8c26b04d22662225c2f1024e0e640e78b7908ae049c02a81db08ba2fe43ea8c0f0786112c7ba456f84d6097c54743e987d22e84093445d836206bc570445784d201544d58ba307d10c8e135832285bf0b7c53f817b15450b7e0bb817917ed049e02a8c490be2049c02a81cf0c0609ac12f825304d2115c60e8ae9151e26645d18c0305a20b7c0d8875b12162f943fb819b20ee306a22bc3e904d2015413b89aa87d3094c02a8af6872b0b440d88570824f049c02a8c48824f049c17880550f9a094c13487c7183e2bdc4d583471621049e1358055024e31220e4c90b0fee41da093c2f1024e015412981c915ed049e02a81cf04d22de4093839517ca11744c5439585be0e54601845d1325049e0e7805504a62de45748ad7024e10641a382df19f62b821cac4c7183d0bc602a825f154d07261cd8c1e80ab09ac02a40bb8f9e314202ac1c90af2015405d860d08b209a45d084f4839315e402a80bb0b5a09a41cc827703910a2620c8744848b10543b0419788ae314a02ac0bb0f8e0154112819717e2227402a4197839e02ec02a8197051210743e3860d05e21a8436b86e70de609141fa87330f1a1dfc48c42f1833616aa144c055032e0f3405d81cf0c4217040ed811704a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2ef4617417d842217bc2998c350f4e07040be8ba3027606a414e8c03172a170c4168831105e16dc45588bd0aea184a0b2c27702c907861768ab28337066c55b41659746427404a8165177a297a0b2c1c1027606a40b2819b853a29520b2c5ef155229c45458a9b14f60f0409b888310fe05942d48aa0812b0b8c5318263012a09940cd889d1341066e0ba89a0831f260445389af132a11dc1e7409594c6098c10882e3031e0bb44d9909d0002030c4dc8985114e02544cb418f84ca09ca0bad09d092102c6136893c814f139c49e40958aba20fa03ecb970aba3012016c02d0bba17642ed807d014e0254058819b060e05d41348253129905d64f08257124502c603e80950c1a239c1b180cd082a09f405840a78502272c0cd8a2c812b0d8c0ba807d8b420784016c363012a01f4066802d213a2fc2016c07d014e0a0401689e700fa0d8c0bad09d0199029e1b1807d019a0254306909d014d01f61b181c1058e107403e817507c625f41fa880082eb00b4163819b22a21b342d4879d05722b3457b8519160a0ab457d407d858e01f40ba9151005a16a42ca879d1602063c309851915ed0b36582851f15ed0b1e0168095051b31b4578407d812a00b4146807d12a10a361b181c0840b17bc102891f04ca09b4499415182a224fc13289a282a3098c1368a9a812b0d8c04a80cd213a0d8c04a80cd082a054413ec3e12191054604a802d055102b6535826312e502561b181c1051a45440168363159a2bdc04a8fbd02ea02b40a88ae5160a10ac199827c812b0254146c36303820ccc0168363038e3ef403985a1015a04445c741c1a13a0002061ca6f04c625da016c02d04b22d5a016c33304b2094c0168a230186066c0168259184e030c01681c1051a16540ba825918120a64616428d84b2095c4d041c184b230d2061c9db005b094c12b8363082a0f8401680cd2192249a016c02d033617cc1188363038245441468fbd02ea16a405680c30f3a0ae41638287182e0a6462642c7989e1b345d88c5918921494156c6b108d24062146c02d04620252016c41504620d8c1f0802d019a4324058402d882a093412b8363051a00b42d080730fba030c49c893f07260a64499428d849a1684557836305763ef405680c3049a0ab417b8317156e34041558ab506c602b421780c30be613ac36a890b121a0c3c3fb885b04660bcc14684dc855b0934544824d05322ada150c2190a72060214cc1b7053907863ba8abe831f22ec82f8ae5160e0b4457f409587c6063c69c9151133e039c28381e1006216a404a417587aa05d2147c201240108de11b8c2684e32adc3e68a98846f1f34627420d85ca28da0b6c79f04e1021e11b8086823f325434a410b8216110c10b8337055a106c14780d90c56047a066c0c302da000415082c7019a0a64126820d13a60a8410682c706660ef416682db1f8e17bc27e86130a3e28d216dc333077a22ec82f82db101628d216dc333146d0b367e38a2e858f0a6412b820d124d02062f7852b0102202a150c20d05320964511429993ce08361298ce3041a0ccc09382531f8e0aa2106c26b04a618345f880a700aa2ba2081c62d0c521de2063c5e7099e042408180c7053200620c0c7a90c0e060207ec2cd1445033e58287cf15e1030e104820d00022bfc129824d04ae26cc0618a3305422aca061caff04a6093412b89b314662acc1ef841501860fd44be40c3a016033c0619071031e0f7c20a80fc858b18ec289427d84fa2c1a15dc257049a24f2088c111160a2c1c2728afa838f071c4a842a98afe279a13fc7d1099e0bf437386070de606d4084850d0ece0ff435c873284eb17ac18080d705b50836104800115fe096461642098b2a073a05cc4130d6202e42e241878c02442a0b6cbb5015b05b4000818706660f8c5ec8ad1049a095c53c898522a2063c69c80cd054216540ba8bcd015a2f5c2b68b8d17aa2efc358851f05a213a448741c1882a0f8c0c7822b1a720fd4163417586ae10740c7900b03820dc20a8c34720ba0fd41ef841512f903f607e815112fa08340ba8692830f2b4412c8bc682db281c00085be814f0c1c473400182da0004053818703a20822102c08105a1061e0b68001014e2ed45e3818704c626120c3c18714f1029e0b68001040a029a104c2771765081613b8bc681f748040df860b11d21ea410b83990faa43d43de85a10a0a09fa000c00104ee0aea000c00112ae03ec053800102da08241028275055108163e38205058a0f9453342058f8e08145f6420981f6029c000816d04122fb413ac4170faa2152104c00117fe03ec01f80a700020c745bc827517fa14ac2d08209121e21fc2f78abf0c2509d605380fb02da000401f848f17de2fa489b82dd04e90c7607d80a7000205b44208bec85bb1fe48508ca10ff22f942908613114e22ec4318bda81f7000407d898e858b2fac3e48bee84eb098c53e40fb814e0aec00082c504ea0f941a680fa858b029c15d8439000208ac13a42bb80020aa60b68bec84eb098c54140a7800205b45f6846f030a029a11bc4d303ea07bc78f41858c12106411b82b511f103ee21c80fc814f161c12f82691261021e74e8ebd03d23a32000c001088e09e40538001030a021a053c001010e23fc043800102da31c41f1844711d20df42e7875300f203ea043c0011742000419980010c16) (ReplayFast.packedGroup 6 0x4747e3846480ab015400f8fc704ee029a02ac01f053e000404a8c4500aa28ca04ac01f0c1a03d4053829f01f5007e061801f0f8e183422c800101760c541f580ed019e058412680948187007c00080bb0b2a034205dc0bb1859007e00f81cf0b2a007e000801f185a1f34629401f90b2007c000825913922bfa00fc001139230b2000c001003e029e531824d158d000613b8000813b0fb466840018002007c04a860d08b209345d080ce812b2a643e78ab4811f06bc2c84001800201cc00f807f94c6093412f856480fb15bc03c81d28003000400f827100fa097c106407d8002007c13882650002007c138807d049a174203ec2e303a22fb42d08001183e007c1388567046e0ec42fc807d186a2f1c3d384310556082c0e28c0880f305dc0bd8a908003000403c8231003e05c203cc0a7003e00043e38095044a279a000c00104b2007c0dc80018f8e11143e3801f0002007c14640018002030c1b1809c803f183400f80ff01ae3f1c22c807f00f2023a03fc07f003e03fc7e380fd0c1a116406c80cd0ace1f1c0828253019d04169008813017e0b9c8bc40ff80fe007c07f811d077903fe00f807f01a2036406687c703f603fc57b8253145d03fe02a89f881a30ddc02a80fc80ff007c29880f500b6007e00f807f01a23f1c106830303bd034600f811d13f201fe0398471003f029c1e6801f174203fc4f38259003e2e841e680ff1445007e5d080d117420f3457883cd0f8e1db436b807f07d606442d487c7036a1bcc30885670f3a02648e1849d001a042423d801f0d3e041474a8f8b09623de2082c233036e11cc78540d98f8e111406c40ff80aa0c8a03ec33f032a043c374851100fa0c2206cc7c70512159c2718195021e0cfc37485d3053617a4288404d810a01340008a15018f0314085802c809b2e84062830304ee031c042844904ca2e8c09d81a9138e275402689c481ab288c12c89e6818b021406289f8818f021451140ad93fe09944df40858b520214126800301160d0420b840700e60444527879d0b4202b203cc60701b2179c5dc8151054e1af4063812d249a1bbc03c82eb07fe1d3a061c345025223a4900810501fe1b040df81ff1e0e08b2042c08b0006105c1a08a63010a0354113848902a6060c061862681172d5c04580d184b22b1a045c0030c42022c08680d102a901fe3e8807e82cb17d41ca40cb8816032a0a8c5e70541051e0848186824f078c22540cd86c6033208ec1e3024d03160f1828080ab135c02a40c3818a0aba04ac1e305e1023e30384cf0bce0a8406382c4800716840018bad0006023c0a381510186047420c87dd01ea1d8412b8979012a25b20a8c14700e6030a0a3c1470006023c12b8976828f000c5d78003011e17cc0a380c307ca10648648fc702a22eac28f85d90c26136c5c641518006051c06180f51761051e0018d01011d047612b824d1259023e001808e8173095c56340b192a226e414c8996812b0a640584003800602e412b896680130aec0e340038b2a030c03980c3001203d45bf80030be6025428f86b10186002408e8b290b262e0a001c009012a030c00180f51602051c08ec41902230f948644009805a02540018111023a00242f78afe8013292c2ed84d7059a002457d414789ae2c1c1668b05028e2b42088c11115b5002600485c2812b030c03980c302a23f1c04a8c4501863f1c5f98c43018603d40618fc7000605940c5833b189217cc6238bcd050e2e3a0b2c0c31f8e303c14c8c48812b030c0a88fc70129054605c811d849a298a088c24d1505030e0618b568197109421940c384b202e60018ac6815b044456840a7939209fa04ac00315ed023e0018acc80fb023c0ad404d86aa0f0450d40038b424274000807d009a032c1cc80030c5e02541368b9d183e30cc20780b70b8d02561368bc6800701f4026809507324804394860b088e427430e80cb037e23a4317811906360d3c366816b031a3efc7f68f2f051e05b43c287911d5e3f4400185151fd1013684e809500fa013420c8228809b029c026826d184d029e02680951359013604a807d014e02b484e804d016316545bc404d914e259c136804d0a5614846238499183d013613685f10bb2184c45d804d20be10e4168822b177e020460b40a7814e02b404a807d213a26e40008c3517b22ec462484390456103c05b85c718b1029e04a80a6815b032c03e40a784da26e204ac1c300fb02b403e8095213a029c1318265134226144d580c3017222744db40a7a13a02b403e80a7113a1242056c07d005a02c40568aaf0422098c132898d13360bb44d9909d031d02c603e809501624274453800104c6047417689b3082208444cb89851372030c216835505a20aac3d3887c823b0994131802d02a225bc4c489990f4e182484e906d12f626441178328816302c408e81e115310476058807d012a244c08e88a70872182487981a9033504760a88935151e1484304906d040902c6058807d974204740b2826500fa09dc5de8c2280fb0594132811d02fa09dc108802d17ce42745d18bc1180a01f441f417d84ee30a20b2c11d15622ef4555816504ee2a420b2c02d150229ac207909d174629d454383190782186a08ec095122605941328277005a05f40e087a7023a427413c8bbd1746108c60e8b9917860ca4603411d800204745f441c182fa)) (q (ReplayFast.packedGroup 6 0x254c48b895702ee454c11e4045815e006605c83e10236007c19d82fb066a02e421b82ff017e011410c83f107fe086c05d8018808b172486690c1042e08640eb80b301621f7c02240b387e208541ff89d8808b085c02285c10182030c059894112b215544d940c3842a085c51c8a550aaa297a060c21715722c2c2aa8b14808b085410b8ac913f62c6c4b48a65008a2d3205fc33b003e163405840bb8efe269205cc2fb003e08641ff8217086e02e41ed83b3076a01943bb40b98676007c10c8215042e075c05880b90b3206842d188a9220616d205cc7df067a0cec19a83f1034d02c610a82170b15007e1f283f12192007a057c00b015e02c200fc3f1086e43e410a8217008e007c12480008163100c1f880250d5e0b5c09840ad806600c469c40ab858607dc0f98e8a80eb01d400140a986fe145c385871d2089029e1f68846812b1ec433580950ebe189430f82b10a85025633588f310ea237446888270a8500060008a60810b00045b64081952e0944524407784ba292a013c00f1342093c0048a22801f0004618800f0b1a30b2007c0011862003c57885ff0ace01dc2d385991446309c29985ab17462e8430c8c09186a1f1c0b2400f800230c42d38a23004e000461880771832166400740778002168c6184027848e2a62007c001184e30c456f8b9d001e127c03b8c1f08f611a401381cb186501de24f800f04e9009e37b851b0d621b3480c400f800230c41e48081185a009c578800f134200245118291035e01dc04280dd0062307c28e8e94810b0004511807715e230b40d782911862240c0008c31008200cc0cc90a91d22309c2348c1e801f00040138af1010230b42fb800d0022003c61885e5052e0af40c48903074a2fb46138033031a0fb41f5815514460a4407781af027230d40d28213181220d43fb90770eb20edc3cf9048810300042c68c30804f000461885a3183242745e385a70b3216345118c27185a14cc04087c70fa61f6c3cf8027186a30cc60f847d0a36202c2ef846912123fcc40281f30a950206000836d186101fe2d381ba80e70fac285405980023152026c503044501262f2859e808f0004581403f800230f2016d0af21e60fac325401f800226d2009c73f0a7d00262d3800396fa0006000800304ca09641358009002603140168429007e26ec00f888120be064c145401f8006099401f826b001209644dd8013003e273402489c1018e270c0ea80c9138a00040628449026e032c05683210152274201fc001002603141818013000203140b083f3017e007c004800304d60964023402d8012000c1358094803f0004009800304d6112402680aa8027000c1368cb90013000c1368001010a099449e8013000609b4000808501b5000e001800906c2007c13b800304be0024511401f843a337a004c0030002098c0428966800700040168009024209a400f80030aee030454c40038242000c053812104d2157c05d8b79087210640008609025e43cc51881a9053a131c50c40038002000c42081210026317200fc009005a298c00f826913f1007e0908001000642843fc803f17e62de400f80c30026095c0008b0501022b4200fc1210002000c01f8b790ff242845f98c3318ba01640408bc680130004039807f019a0024058801f01a202e449340d18162000424780028163002400f800112a2094c493800306ca00fc1a189ad16f2062c0584059800201640014073805a0004039807f927a2a64042807e819f043c3008147099e08ec0ac4073803e03340048073124e04741298185055101ce00489b70be2000403980c318fa26ac2798984819b00044d08085018a0c0c2a0402d805a095c134801f156e28dc0098b06805b007c067802c818f000404280c70199033e61a8009156d03261e385788187000424980028183210400140bb85da073a05cc1850239025600f8a3681171a9c25c402d9372007e016801f012a111c04582790979022e000801f011600b463a4095805a007c51f402d812a2e84016826b012a007c0554047808e278a055c001010a035204ac02d012a004c17040958c6600b60168ba1000200b4042801f0a8100b60168094814f45b44d04095803e181c0538447002623a444381130156062404a80dd056902ae00f80a70c5e23a40098607042a1ea404a85eb0ff2133c0c082b5054a14fc06e8497116d029e00f8c5c802700040098002812b0004142407380021fe4001405b82ce068a016c001039e00fc001401f8b5e000400f8127005a3f1c26c402d803e09a4016801f0732097c49e402d803e09a4646801f93f223d400f83990002000c2d8801f8faa007a004c0010011007e0008003005a227421d87a90c0e40c484383050dd6016c10a8419003e11842049055069a0304062405b8002000c66f401f8832482c1598b93161e089a004cfc70189000600480010a61004e02d8183064a007c00980c880b70eac3d983f5083e089c09a905a800300240008470803f18240c68183064a04640554001800209a44fc801f093202e4000401f8002098c53140018002259a004c009003e016a004c00907320004039809504d215da04ac00109bd01ce004801f000205d2004c073001203d4644400980020022039c001001203d4648405580be076200fc89d10b218344b180018412015400081970002015400f80731466) (q (ReplayFast.packedGroup 6 0x178c2cc80d5a14e0a9c88c815c818f0d9c7aa40c182e22cfc1e18b2e81573b2c0b98ed4814f4074815817d1dc1021e0188035014d011e430804680b307ac4fc404786120ee201cc59506f10096001858d0615008618b80c7068e008400187df0b322ebc07482ab209209dc69985a713f246842eb8059188e2be4524814f07b2011a010c0030b461f7c1a380c704ee008469991a10b1a1b34012808701e245cc1af80c100720eba043c003018e0d1c2d187df061a412469991a10b1a0354043833b230a037423c803b0d02142424e80eb02a9021e2d389f901e60ccc3c681a1010d008600187df1a66008201cc7070e321c4c822402181d200e45c186d5068e031c01082770006168c3ef830d209246842c685a701aa27e40558415048a0f8464c845f03b60fd41ad8101007649cc27b41018f2a047a055c9f90342021c1ed82471511021e3668101015500e61a380c70d9a09dc00185a30fbe03cc06483590b320ccc8d080d50b4e27e41c781a10f1a057c01c8713010d0086001858d026a00841c882770006168c3ef8347018e064c69985a715861b344fc81db028a06c47c641939a66009209ac32b0043000c3ef80212092169c4fc824714bd00860db839104ee000c2d187df068e031c2fd80210d9a41242d381db13f204047c68145048e296a078cacb234103a619d8b28816b16642d18e5a80030d1c0008966810b0a4407184848003000c103800300020d0c0428193068e03a407880b50b4604d205ac0b51cf6168c0c640f1868e318410085a3013500060c9800101e20d0c0428193016a0d1c0748195031a39ec09ac4f9026906560c985a513f2096c1278a3881e3064c19e83470002066407885a5107903c60ca819b01e22b1a0cdc193067a29441248aba8333064c00083470b4e026a0cac3430326021405a8001068e03a4779818d0fc206520cbc0b115f5065605c84bf2279064e3d78002810b02140c9825b0269064e3d78aa682f31a0493d404782f2011a039c3f7102e01ca013c255004d064629780a8807f12d401f418f896200fa0c6c51d007d062e294803e831312bc01f4187895a00fa0c2c4ab007d060e254803e8303129c01f417d894a00fa0bdc4a3007d05ce250803e82a712cc01f40b386ae02ca03cc0790add03fe2618152815f05cc057405380a603fa06fc1fd01bd05de00789a082eb0f1c1e28b2c82e3160c4f8416983ca07cc7b641678bca240c01988c082cb00244fc41618696031c1a8415393f2166c871415180ea163405d81da829f0094582410d8e6a26dc054c0a90a2e043428b87030e1e3f9a0a3c03b0a121cda093c261024e25241238934816f07cc0f68f1a812f004400a8096809b02dc01f4013837a01342a78012828b146c01f4137837a056a06cc03f01b2433c0d941319746180c673407983c601e205bc0b70f6a3ac42548ff081670f5c66e403b899600ec01f40b188d200fa030c54d075100fe01f879d04ee02cc4fc8061007e01d43ce403f98321e74098803f016230fa01fc03f0b4e27e413389a6826300fc09881358b4e27e2098c03f0f3a1f6c12e836d153d036606c81311e7e12cc7a04131896212bc7a8412f89820ee41da806d02d20762096cb3d078e2d62094caeb048e2a4a093c25104ba24a2092c58508f5047620a83d28237014c83380fe8233094400740cd819a1174606411383d63a2a088c7df172104367f086fd1fc5042e3e387a2820f041423140438bc6133c02141058fbe000a080cb7f16322dc207fc66f232901f64cd825d127101e603e807914f903f67e681f31e5902fe5fe8177017d03e607c80fb9342097449e40f984ce096c54c40f58bc214d2060c0c1071a1bf4381904a816f3fcc7fe84a51d6902d605a80b714dd03160628a4304ba2ba2076c73b09dd037e2ad863681870a448e3403b818603e401d814481bb168c2fd879b0d4602e424640db8af612dc36d40d99d063a1c2568e8881ab053c3f3839d159503463ce851b0103020412e824715dd031612880c4819b11740d68af48197168c00140c98b1a000a063c003018e00244fc8adf04ba298a063c341001d03161238a8e818703e406184af09423b42061cec30952403a060d051209a1c3c82140b98b7a460a02cc2510172091c02c9049156902fe5fe817b155902ee20c83ee817301643ef8c3281632e84620803f01621b545d1813b035202cc05c8a170b1a16645148a270f721d6c2fa81c8817302ec05c8c410f9600fc0588ba3084e0c8483d80bf08aa2204605827b174902fe05c8ba3078a302a05dc03f15be2a7c12e80b984ee3062059c5a7007d02c613b85a70ac602c40598ba10b322f4c5028bc1179e02e45d18bba81731f2c21483c505a224443fd825d064e29d456f8b88816702c42b1858517a102c6058858d0ac62f52058cba1001e169c2b18a070a66158c5ec87cb02ca158c5d18bbe811b1f7c04640478826088416040018002092402340a38bc63bba022cf8b200607a47a8403980723c747b881f51d3100e601c8f3903ce3ae201cc1ef03d23a2a012c4bb15ed007e536856b154900660d781b115c5002e00c801f04320fc410b8437004a040408380710016116c01c89f922060f6c0eb402580320fc421b845b0032086401280a301be33da012c019004a1abc00f8219042a0f84022800d01c60a0c0ce81251256) (ReplayFast.packedGroup 6 0x3d5c7a781731e8d03ce7c181731f2903a610881e3020203a4079811183b216ac0eb40f38332083c0628021041e03c40cc80f3028a06ca080c021020103a60f1802101d2040613b811103b503a60f18211004206a410785ab01e2076c84380e9001e05143e58101036904961778124803f053c123801e82af07cc74340bd86e602f4019843f039a055a0b5c16b1ea107160b884e11eee06560c08f7a82ff3bdc77d81731df105ee74a8e91030e3a5a0b4cee7032a3b22093c0f301a203140588f3f03ca3de2069c0bf028a0b7a043c1c5135501160ee804480ab245412e8267127d0116022805500e7002404d4055808a039c2978009039e1e7c3cd89f90caa00ec0d2882903ee07b474a4045804214bc02280c9093a018c034815a808b049c01086cd040e14bc08280c900121e7c3cd81fd0f0a27e401d816900220034019803101a6021c039804500aa0b9c84e82a2808b011487980d080e70fac0394169824e1e6c01d878503fa1e7c0e78009004203243668207020a469c3638169238e0be482c83eb07ee052c16a416993f2031409480f301a202c480e900d1fe615a40f98f7921ee3cfa068c0d101890116022816902d73d240bd8f3e824f02445a440ed8ce603b208cc02106160d7c0ad4027829e009c0a7811902d5031e093817e81470da406340038146000a092c1250005013e0278002816b02d400140ff81fe000a0a8c1510005059e0b38002845344f400140f581ea000a021c043000504460888002811b023400140bb8176000a05cc0b90005089e23e8002844b0d6400142218902000a10ec241000504e609c800284370db4001421986a6000a109c8ef000505060a0800284230c34001405780ae000a070c0e10005083e6998002841b1c9c001420b887a000a104c3a50005081e56f8002840b240c00141ffa152000a0fec615000507ee2c2800283f3166c00141eb8b1e000a0f0c5fb0005077e2f0800283bb1f6c00141d98bfe000a0ebc6190005075630b800283a71794001410f8bc6000a06ac07100c60352038c003038e01c485480d50296074a067c003038e17ec2f18021021e033c14941d3a4e610f206bc0d70005035600185e3214e052c47740718006178c01085fb03a623bc0a58071022a03520e9c0030bf6018c1cf880d022907460e881d31dc2061c77441d3831e062481b41d1a0463b2c0a9901c839f166400141cb87ba000a02dc5d50aa2016a0e3c003003a1f1c11a41b995ce000a08bcb790b66099c08b41a9a342000a0ccd049000505c67bc8f8502f63e2a02fc05f02e1039e0df80e7135505d60f28f5281db191c07692ba82bb00840ad414d8ed62b3a098d0cf001a3bf2096cc210123008401b8090824705cc749410d83da3ad2074cc1f0f963122073c145037e26da06ec19901d102960fb8e90812300f40ae408392be02c44b0407f889a019a03ac02108c5019e80084531f9611447ec404f800220e2024c309012100b6001837b0012000c027804900ce00b2037cb0912b500b60278475083a0e940e3802d0b1a0afa033c02100ce04c202fc1750181013e027800300fe071c03a805f213a0c7a035c0dd0371017e065806b00be000c3cd836c80d7071c001802d0bca17fc121806f014a416c336899f01ce07742c28b0e80bf071c001802d00be019404187730352071c001802d00ca020c7ee85e50c960fb411c806b13f201d40f98599025901ae0e38003005a017c4fc807500d6020c08681f70b1a166415f830908fa10fc09181cb102100b62f285ff005904360e781d507ce4244812810d05f605320e7c2bf061210fc1d38811021a072e17d834883530db43cf81a4827b04f4058895f04ce2d42096c9f903520efc2c6812d16f20b9c2fa83b50eb204f42999077039622bc05885df06e9072e3078b50827b2d4c133896082473a9c754817b1d5904367e58ea5030a3f3a041c0031206058c1d283f30bfe1794037804f00be071c03a836d01060cbc854810d0f3600ea086c1d5042e16042848cb1027a04340918c851052165c4a1405f8396017c169885d1205072e2ff90af21e601741f58872809f000c2f28295014a0e9482d81c903f2013c85741c98042339a0e3c00300ea00244fc81c704ce2d5a0e3cadf12cd071612d8267151d070e010815c838307040e1902f02e640ca0e1c18702f640a20e0d0212022060480c41bf8316063462341bb9eda27e40f581691d6a3cd4031926c82fb05f47ea40e981d2407a0dcc1b9203105f6755817d1fad06e6814817d1db506de7c681eb1db5037606e817303063b1206ed01103123b4a06bc0d7004203720dad01f08a63f520d9c0b1203d04a6094825104ba29120d3ce8903023a120d2c1a7034a06240c38eb6834f3fcc75a818f2005069675881531fe906760f881eb1ea23c6c0c1857d1e9505de7c581891ef504d63d083128043059409a8121004209440bb4135826a2b1a0cdc17d1f0906660cc817303063b320ccced7031240520cac187031e3b7a0c9d03303123b920b0c187031e3b6a0aad0051d7206247fb4135800617fc2d68021213a058200fc01f14de1ac45534113822607c40f28e988227044c78e4125896e049424e411fa05220a47c641018162313a079cafb048e094454840f1a2ae027c0ae40918122026410740eba0063fcc0bd8ffc81d33b8c0be902c81bb)))) (q (q (ReplayFast.packedGroup 6 0x5e40e781c700c902660e381cf00c205e4016809900cb455c0e681e10426019403d4099839e00240308179005a00d401791d9040a02d40578098816b27e464c8029034e02240fb8f36815f077405c810f028213ec14880b4813300b48ec8031006a073c01780610012071c0bc8039013207f410981cb04420194057812b052203dc21f814d22810266107803880f700f4276847f22b618b417a40618012073c016807b006a00bc01891d901321e7c0ee8219007327e4073803900c102660e7802d00f602e404c40b3816a42ec089409983c21432017c26f01be00bc20e80b28113069c0f181531e9101ee1c0882b06f201ec1059141021e071c0de405780ae00d2036c1b3156100d60648035005a073c00482e708f6396c0e54035805a073c01e915708fe18b48a081c7019200d492381d9029100d610b8148806300b48ec81cf038600f423f862d2282455c010815b038e01948ad8042805b073c0168021006200ec2be809924f620ac0bc806d0612078467380890c52450418880350012461c06c80e507961e7c069802913f103960108ce7025e0fec02180e503aa04da072c0210c4614bc0da8b7e806b00c401d857d005a00846738148806300b40108201238a00c42b88201238a00d46918097039e030c425857d01ca025c8e2803102ce092a072c08313f2083408e8028810708b40b5402da29a073c01d857d013220ac1848089228200b40e38042805b00ec2be817902aa020c00480e7005a27e40ee8737000203ec0c68b70810700ec2be8179013205542e581d1039e039400489f903ee13e40d2808312d21e7c266901e827b13e407d40e582aa03940048ec1005a073c4fc8061027a02340d040e5807615f40bc8edd1db202640aa85cb005a07440e782030f3e1e6477181690e021ec4072839101290396760806d0afa35ec48d80d901ca151c73d821f1561055601d857d02aa080c0ed879f07b6055a0acc7010129055e0d481d3018d055601d857d02aa00ec2be81a500da058c06c81f302c905560048638829300240ed413382f605dc0c781531ef1048e0918e908263060c0c28f8a82433ad475981811d6d044e14881d903ad03ae08980ea81430084050817c823f00840ad815900c6173207ac06301e9044e0898173030e3ffa08dc3890716106c1b74115812211fa089cff503023fc207fc14b045103d6010830b01df49cc39b407f80fe2d42069c1d303ad033e08781d6814302840b981891d51028675381831fa501ae08480ce80c3055c75a403983e207dc79a4007814200e4035800721c6308401e81ca800f034c07f818300c213e4717803900d6153400380f50141018607f81df01de034c0c1803900d602840fc81a9218e3d4c717800703fa0184102913f1e0903fe06980a1007201ac0038e19218e15347a681f101eb010c07f40ef807201ac050800701ea386407740f5814200e403580d3000e060c71780ef81de0842030c03d1dfa3084030924681df07f409681c3012215349238efc81a70284069879b1de1034e0698039191e0284035800701de1f1c069810f0f06075a077c03d1842018402140d3807201ac05081cf21c5028601c80a11da63b6c0c08ee4814302840a98183205d02868198185205100e6050803902c2064a050c03908ce000c02981d303be028476d80d3024205240c681bf02663abc73e800106be021c0f589f881a700e42c08e9901a639f4064835e81a703bc119905915f602c40ae89aa814300e40c48581036e0592029c79b035100e600380d300a600e400184cf03c2043c08a8223024900e6069803900a7390c6fe864f0cf500e601c811301a640842c08f7d001227e40f787a102a900e60f0811301a6001c02980a101ea43a4871819d00710286003837903be0ba2029d0b501a6140c280811b06120de4098855921aa3ee478790451f8a411c7ac805320d2028208dc11301a6125441481fb21aa00e48718f5903ce3e5a069c0d302273b1408d857d023e43540898038823f046c2b98c8f000e010a08dcc8f000e05d41848ea3191e001c85a90d506f23a8474581df0ab215340f081bd1dda175473e80a10a0220ec08d8eea81a7054c0698231046a0c2411790b521aa0de40ef85590a9a3d4c0f381530906001c7178fc3000a40f408f81bd01421a04786883b2076419c236422f800e08ba11ac23102a615f40db423182a6001c01c8e2f046215cc0214231800e00e4117ce2f02eb04942a68042824b072c021803d08fe18b4314849b0a7d00e64fc81f90071034e0a99018816f27e40d080b70226049478e80bf01a60b7c26485231f2e050c38e80211ecd04964fc81e503da3ce43d08f59013e3d0c0658186813f131404f40b782ea3e32012c0cb13f207b40fb8e7f004a3c5c1188f18804b27e40f68f1913f207b40fb8e7f024a08bc0c38025016d04960318037024908c60c08173016e0cb478a422f83da3c52038c06300e108b61168181030e3cf2116cf4b02e63d02115cf2902e63caa0d3c1a71d0d02ae0109204814f029c05581890306404a0f1c18503023a1a0e6c1df021e455a0dac1e3036a07320f1c1e3036a3f820f1c1b520961c2482241cd839a41443828fec839b1c6c3808fe6836b06d40e686f90e223fba0e6c1b5209a1bfc7f241b58df61c543868fe283672aac3ad8a86829f02c4570410183ca) (q (ReplayFast.packedGroup 6 0x18f439d808b00a1004e0c380e7002e3e5a007c0cb01920014184800913f2000c7b48f61001e3dec052886100c6011c7c09273072e3dfc7bc8703012a3e0c0ee8c16801f032400489f906160292002c0cb00260014001801b0f36023400e84510002003c00480cb0006001400d809b016900767b68f6b02e63da200dc00913f20004064801b003a008c0128128804f26a494e4025835e01da011c025003a004c3c48005001227e400181cf0052008c0138557034100a60648b78804b032401280cb039e312c0588c44804b00244fc80cb039e06bc0d88025004e053c57d40278026032c0008003001227e43c4879b0036009c02680dd014e07bc2278569014200447674027802600244fc801d00361e6c3c48795000a000c00080cb039e026c04b802105f2240408083f50ad2046c02f8066804b00244fc81af000a0e8c06581cf004a2bea00ec0130f3600244fc80cb0192073c10d8b79035e2bec00e802581622bda00ec0130f36086c00489f901922de40d7800515ee000c3c480c916f21e6c10d81cf035e2bec0d880cb0bbe00745724023804615a47f881e91e79008e7fc81e91e8d0076299868b0772027400e854b115a21dc01182cb0371008e02680a703de15a401f401d82de06e200dc0c916f20024002801b000227e40d881d9027e302200dc00913f2000400d81af15e1006e00080c9185900560b8808501123dda009c0030076002400280cb01d6004c01989f903da05c4000801503ba011407381c1002f04ec013820701a100560f0803b13f202e40eb822903a6345c0a5813b02fe0714062401393f207cc01240058012032c009809b00260324002837303b202f2002c021002600244fc80030002032c0e7800501d61e6c9428015026a081400b807905be115c2298536802f3cd479881731e6500160108013001227e400180010196005c07e81f3089a020c3ca9285026a00140518b2e802f0084009800913f2000c00080cb0192073c0f9808304561e543c4879b250a1134074813518661a6406191c701822d4c0ec909d0036075c39785bb056e1a9400b8f231e8e3c9c0768f44802f05cc058807e802b1e6c05c80fe8027032c001803b0f360374026800108a22d5a008c40d031a01ba006c0611d25002e0988f8702a63e12001c0cb001a0764009800300ae4802001c1cf00120324065800b001a005400881d90026000c1378001002e00dc173806521e60fd41f5838500bd005e0e780090192032c0068011038e000c23f847b0282088408781d909da0b242219185043100560ec81c704de01042b090e908fe396c316801509fe491a00ac10f09a203841f58cad04120682008c00d03b2004c06580108027032c0e7879b019e438a008c1d9087e00bc879400d8196073c006822701ae073c065800d002211fc3168227038e002c0648009002607f400e80150126088400180cb039e0044610906b0012032400581c7044e11fc316801d002e00540e984ed00f6016c01a89f8803b00440e988c10a7e491a009c1990019004601e8041040900360008009018e032c0e7802101e2043c0d480210196073c078810f0272024472d8115025a000c000800903ba27e400680a9010100368c2806b0425000e00580030192073c0658379002200348e68c211cb61e8c1c181248023000c06481cf01960de408790cf093a49cc31886290416121c1d081bd003a008c085400b8012085410b80010495000e06481cf01960de43c2820e8003032c0648009039e27e40828039170e01d40278001009609bc1bc8003041a002c3d1838b0086036c0148685001a396c0248d070249002e1bc810f239a41ac32c92730022008c1058013001631e2025c001020a01d403980390196012409940038002013c08280cb019200240e7826f074215840594001809e041c000810500ea01cc01c8009019227e406581cf0f120d7c867804b000606644d4400380ea08340af800301cd012601c8b87001203244fc8b79011e010e06580c9009e0c240838001020a01d40398039001227e40e78435017601241dc83b307f20684200835d02be1d0402180e6809f041403a807300722e1c00480c913f2032c0e7804f00761e240538b79015e02d404780bb035502d605a8f7903363a5205ac123030606247bb40af809a057c05780bf03ea048a057c1ef015d013e0838001020a01d40398039170e002406489f90196073c13780b50f12431c09a820d02be2de402780bf011e10d42a240bf9e2e060c73f40b58196073c137810500ea01cc01c8009019227e401a80410ac211fc059c7a3016602ec1128102816706848a584150fd5000e0068c2100ea0884105800301c60b3c29e40af8ad207a4742408d81e63e22039c0cb00e502160c381731f0d013e05f818b028500e60828009019600e42318021013500e60048151020a032c06481cf0172013c231808d0042068401c810f03ae07640ed8761082e02140ff80b309f5023608280c90012023412281da8133096c5254089832a05c201ac0350061019609080651ffa054c7ff4065830a060c8014035806a057c0f381f503063daa030ce9703023a5201ac0310242057c0f48e9703023a4a017c0c9005d00c60d380891e96060c7a8402f801227e40e7802d006a00bc0328205006202641ed91d900c205e41eb8029027a069a032c02d00c2) (ReplayFast.packedGroup 4 0xe00180cb001e00bc099801702c9003e007806300020174109400f8012000400180cb0192003c06a8842801f00040878003214d00160318071108607fa000c0030196032400489f9000a004c007800103aa004400b8063008e4a740f689f9002e079400d8f37030e3cc200dc06324e627e48039009200606ec38080f50b56006200bc1ed0349000600087850351000600d80530026003c06580c9000a0c2400489f90006073c00080170392032c0098003001227e400781a503de039c0864017834a07bc1dc80cd003205145bc8ec1035e065a000c0cb0192001418480130772006c0298017001e00244fc8001039e007400c80230042045a011c06324e606441dd4019803230540d68afc803b0eec31881e1042e08fc09d81bd080a345a00dc1dd0351005e06581c68027032c0028581005d003e00780130023032c064800506121e241dc90cf061600244fc8001039e074c4d48119005600440af401380a6003e00180cb0266032c00280c9077619840319273008e218400783090002004c7b681871edd004e10e80cb039e004c00d8017030e3d947cd8f99072e1ec460980b11821005e7c58f631f1e3e4c1cb8158802700244fc80cb03ba011400b80131f25006e7ca81871f39005e00489f9019607743c8804500263e2c7c88f8f1f1a))) (q (ReplayFast.packedGroup 3 0x1e7c3d080cb0192002401d80030026056c673820f033204240a38509001a27e424e852f0266001c054801f0102154c00c4013801227e400087a10196003409980c900260f6c5c3808f16f1004e000879f0012055c000879f043603e2001c0cb00021e343d081d100761e7c0648009039e00840068133002605940f281e10352083c0e98b79035e005c063808702da43cc11f843f00d2142400180d90162067c7668ec71cf21ec402a4017970e02644b3401380021e84065800d0266002402c40118156018c077400d80021e84065802e8017002c006400f821e00043cf81a8800701f412d806c80030004001879b041d) (q (ReplayFast.packedGroup 2 0x1e7c0648111002a0034003800300021e7c3d080cb019200240e78027002600440028126802b00043cf8198800f000c000879f0f42032c0648009039e0f840168097170e001c05681a30419001e01681a1002600140034013802a079404140078156004403183bb023e14bc296814b05b2007c05b40038002) (ReplayFast.packedGroup 1 0x244fc800300021e8406580c9039e0014007837921d2003401881e50015001600180010f3e073c107809e8007032c0048003013600244fc80010196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36306 : (runProg 6 (evenMask 217) (s36306,get4 s36306 0) p36306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h80 h84 h103 h104 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s36306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,Z7704,(R u1 Z3 1)⟩,⟨(R u108 Z600 108),Z4956,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1495 93),Z5653,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3614,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,Z5120,Z928,Z928⟩,⟨(R Z1763 u97 97),Z5994,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2613 113),Z6753,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3868,Z329,Z329⟩,⟨Z1186,Z5302,Z1186,Z1186⟩,⟨(R u103 Z2015 103),Z6156,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2845,(R Z6974 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z483,Z4819,Z483,Z483⟩,⟨Z1351,(R (R Z5414 u20 20) u84 84),Z1351,Z1351⟩,⟨Z2235,Z6404,Z2235,Z2235⟩,⟨(R u124 Z3082 124),Z7360,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3418,Z7754,(R u1 Z38 1)⟩,⟨Z696,Z5007,Z696,Z696⟩,⟨(R Z1552 u126 126),Z5724,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2495 49),Z6592,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5156,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1819,Z6030,Z1819,Z1819⟩,⟨(R u124 Z2671 124),Z6801,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z353,Z4742,Z353,Z353⟩,⟨Z1210,(R (R Z5330 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2045,(R Z6204 u104 104),Z2045,Z2045⟩,⟨Z2864,Z7203,Z2864,Z2864⟩⟩,⟨⟨Z508,(R (R Z4857 u62 62) u126 126),Z508,Z508⟩,⟨Z1388,Z5466,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6442,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7391,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7811 u104 104),(R u65 Z70 65)⟩,⟨(R Z773 u80 80),Z5063,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5788 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2528 49),Z6654,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z273,Z3763,Z273,Z273⟩,⟨Z1119,(R (R Z5198 u20 20) u84 84),Z1119,Z1119⟩,⟨Z1854,(R Z6070 u104 104),Z1854,Z1854⟩,⟨Z2773,(R Z6840 u104 104),Z2773,Z2773⟩⟩,⟨⟨Z369,(R (R Z4768 u20 20) u84 84),Z369,Z369⟩,⟨Z1241,(R (R Z5353 u20 20) u84 84),Z1241,Z1241⟩,⟨Z2136,Z6258,Z2136,Z2136⟩,⟨(R u113 Z2933 113),Z7251,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,Z4907,Z541,Z541⟩,⟨Z1414,Z5535,Z1414,Z1414⟩,⟨(R u109 Z2317 109),Z6478,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3260,(R Z7597 u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u16 Z791 16),(R (R Z5083 u20 20) u84 84),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1656 u80 80),Z5935,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2575,Z6684,Z2575,Z2575⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨Z1148,Z5249,Z1148,Z1148⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R Z6861 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4792 u20 20) u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1304 u81 81),(R (R Z5377 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2180,Z6362,Z2180,Z2180⟩,⟨(R Z3022 u60 60),Z7322,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z564,Z4930,Z564,Z564⟩,⟨(R u124 Z1452 124),Z5594,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3310,Z7673,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3370,(R Z7711 u104 104),(R u1 Z12 1)⟩,⟨(R u108 Z607 108),Z4979,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1499 93),(R (R Z5661 u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6564,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z176,Z3632,Z176,Z176⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5136 u62 62) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6006,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2617 113),Z6758,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3882,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,(R (R Z5313 u20 20) u84 84),Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z6178,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2849,(R Z7087 u104 104),Z2849,Z2849⟩⟩,⟨⟨Z492,Z4827,Z492,Z492⟩,⟨Z1356,Z5424,Z1356,Z1356⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6414,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7369,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3428,(R Z7771 u104 104),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z5015,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),Z5737,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),(R Z6606 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,Z5164,Z1042,Z1042⟩,⟨Z1825,Z6040,Z1825,Z1825⟩,⟨(R u113 Z2708 113),Z6820,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z357,Z4751,Z357,Z357⟩,⟨Z1217,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1217,Z1217⟩,⟨Z2049,Z6216,Z2049,Z2049⟩,⟨Z2873,Z7228,Z2873,Z2873⟩⟩,⟨⟨Z512,Z4872,Z512,Z512⟩,⟨Z1395,Z5477,Z1395,Z1395⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6450,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7523 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7835,(R u1 Z89 1)⟩,⟨(R u16 Z779 16),Z5069,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1606,(R (R Z5816 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2532 49),Z6662,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,Z3774,Z281,Z281⟩,⟨Z1133,(R (R Z5207 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u108 Z1864 108),Z6082,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2782 u126 126),Z6845,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u16 Z373 16),Z4773,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R Z1248 u84 84),(R (R Z5359 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R Z2157 u44 44),Z6270,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2967 u60 60) u62 62),(R Z7257 u104 104),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z546,Z4911,Z546,Z546⟩,⟨(R (R Z1435 u20 20) u60 60),Z5542,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2321 109),Z6486,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3272,Z7633,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u16 Z795 16),Z5093,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1723,Z5960,Z1723,Z1723⟩,⟨(R u49 Z2579 49),Z6694,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z297,Z3843,Z297,Z297⟩,⟨Z1157,Z5259,Z1157,Z1157⟩,⟨Z1948,Z6126,Z1948,Z1948⟩,⟨(R u103 Z2823 103),Z6872,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4798 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5383 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2209,(R Z6372 u104 104),Z2209,Z2209⟩,⟨(R u124 Z3028 124),Z7343,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z568,(R (R Z4937 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1483 29),Z5602,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2362 109),Z6524,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3319,Z7679,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7736,(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4985,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5679,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2455 16),(R Z6572 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R Z188 u84 84),Z3641,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z957 u17 17) u20 20),Z5141,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u103 Z1797 103),Z6014,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2651 u20 20),Z6769,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z340,Z3886,Z340,Z340⟩,⟨Z1197,(R (R Z5318 u20 20) u84 84),Z1197,Z1197⟩,⟨(R (R u103 Z2026 103) u104 104),Z6186,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,Z7165,Z2853,Z2853⟩⟩,⟨⟨Z498,Z4838,Z498,Z498⟩,⟨Z1360,Z5438,Z1360,Z1360⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6426,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7374 u104 104),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3454,Z7789,(R u65 Z62 65)⟩,⟨Z724,(R (R Z5040 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1568 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2512 113),(R Z6614 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z256,Z3719,Z256,Z256⟩,⟨(R u93 Z1077 93),Z5177,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1834,Z6054,Z1834,Z1834⟩,⟨Z2750,Z6829,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z361 16),Z4755,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1226 u20 20),(R (R Z5342 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2055 u39 39),Z6232,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2881,Z7238,Z2881,Z2881⟩⟩,⟨⟨Z522,Z4890,Z522,Z522⟩,⟨Z1406,(R (R Z5508 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2305 45),Z6458,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3216,(R Z7542 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z7845,(R u1 Z99 1)⟩,⟨(R u16 Z783 16),(R (R Z5074 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1625 16),(R (R Z5858 u62 62) u126 126),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u113 Z2552 113),Z6672,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨Z1138,(R (R Z5233 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u109 Z1906 109),Z6090,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2786 u126 126),Z6850,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z391,(R (R Z4782 u62 62) u126 126),Z391,Z391⟩,⟨(R Z1252 u84 84),(R (R Z5364 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u108 Z2166 108),Z6278,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 Z2976 124),(R Z7266 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,Z4917,Z555,Z555⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5570 u62 62) u126 126),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2325 109),Z6494,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3295 124),Z7638,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z139,Z3586,Z139,Z139⟩,⟨(R u16 Z799 16),Z5101,(R u16 Z799 16),(R u16 Z799 16)⟩,⟨(R Z1736 u33 33),Z5978,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2589 49),Z6704,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z308,Z3852,Z308,Z308⟩,⟨Z1167,(R (R Z5266 u62 62) u126 126),Z1167,Z1167⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u103 Z2832 103),Z6877,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z465,Z4804,Z465,Z465⟩,⟨Z1341,(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),Z1341,Z1341⟩,⟨(R Z2214 u44 44),Z6386,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3032 124),Z7348,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4941 u20 20) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1487 93),Z5608,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),Z6536,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3326,Z7688,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3386,(R Z7743 u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5000 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R (R Z5715 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6584,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z192 u84 84),Z3647,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z962 u17 17),(R (R Z5146 u62 62) u126 126),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u103 Z1810 103),Z6022,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u124 Z2659 124),Z6774,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4736,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1203,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1203,Z1203⟩,⟨Z2041,Z6196,Z2041,Z2041⟩,⟨Z2857,(R Z7180 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z503,Z4850,Z503,Z503⟩,⟨Z1370,Z5458,Z1370,Z1370⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6434,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7384,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R Z7807 u104 104),(R u65 Z66 65)⟩,⟨Z767,(R (R Z5057 u20 20) u84 84),Z767,Z767⟩,⟨(R u93 Z1582 93),(R (R Z5759 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),(R Z6622 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3756,Z267,Z267⟩,⟨Z1108,(R (R Z5193 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨Z2763,Z6834,Z2763,Z2763⟩⟩,⟨⟨Z365,Z4761,Z365,Z365⟩,⟨Z1231,(R (R Z5347 u20 20) u84 84),Z1231,Z1231⟩,⟨(R u109 Z2116 109),Z6246,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2892 u104 104),Z7243,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z533,(R (R Z4903 u62 62) u126 126),Z533,Z533⟩,⟨Z1410,Z5523,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z6470,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,Z7552,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u16 Z787 16),(R (R Z5078 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1650,(R (R Z5871 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2556 113),Z6680,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3813,Z289,Z289⟩,⟨Z1144,Z5243,Z1144,Z1144⟩,⟨Z1925,Z6098,Z1925,Z1925⟩,⟨(R Z2810 u39 39),(R Z6857 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4787 u20 20) u84 84),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u93 Z1286 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2176 108),Z6350,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2999,Z7278,Z2999,Z2999⟩⟩,⟨⟨Z560,Z4925,Z560,Z560⟩,⟨Z1445,(R (R Z5586 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u45 Z2330 45),(R Z6502 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,Z7659,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3594,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5113 u62 62) u126 126),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),Z5986,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2603 113),Z6721,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3856,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1179,Z5294,Z1179,Z1179⟩,⟨(R Z1973 u104 104),Z6148,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2841,Z6923,Z2841,Z2841⟩⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨Z1347,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z1347,Z1347⟩,⟨(R u108 Z2222 108),Z6396,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3051,(R Z7354 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z593,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z593,Z593⟩,⟨(R u93 Z1491 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2398 45),Z6548,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,Z7695,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7706 u104 104),(R u1 Z4 1)⟩,⟨(R u108 Z601 108),Z4957,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1496 93),Z5654,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6558,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3618,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5125 u62 62) u126 126),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1765,Z5996,Z1765,Z1765⟩,⟨(R u113 Z2614 113),Z6754,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3875,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1187,(R (R Z5305 u62 62) u126 126),Z1187,Z1187⟩,⟨(R u103 Z2016 103),Z6162,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2846,Z6991,Z2846,Z2846⟩⟩,⟨⟨Z486,Z4822,Z486,Z486⟩,⟨Z1353,(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),Z1353,Z1353⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨(R u124 Z3083 124),Z7361,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3422,Z7757,(R u1 Z39 1)⟩,⟨Z714,(R (R Z5010 u62 62) u126 126),Z714,Z714⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨(R u49 Z2496 49),Z6594,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z218,Z3689,Z218,Z218⟩,⟨(R (R Z985 u81 81) u84 84),Z5158,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1821,Z6034,Z1821,Z1821⟩,⟨(R Z2677 u84 84),Z6813,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z354,Z4744,Z354,Z354⟩,⟨Z1211,(R (R Z5331 u20 20) u84 84),Z1211,Z1211⟩,⟨Z2046,Z6210,Z2046,Z2046⟩,⟨Z2867,Z7205,Z2867,Z2867⟩⟩,⟨⟨Z509,Z4858,Z509,Z509⟩,⟨Z1391,Z5469,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6444,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3100 124),(R Z7493 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7814 u104 104),(R u65 Z71 65)⟩,⟨(R Z774 u80 80),Z5064,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z5800 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6656,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z275,Z3765,Z275,Z275⟩,⟨Z1124,(R (R Z5199 u20 20) u84 84),Z1124,Z1124⟩,⟨(R u108 Z1858 108),(R Z6072 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨(R u16 Z370 16),Z4769,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1242,(R (R Z5354 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2144,Z6260,Z2144,Z2144⟩,⟨(R u113 Z2934 113),Z7252,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z543,Z4908,Z543,Z543⟩,⟨Z1416,Z5536,Z1416,Z1416⟩,⟨(R u109 Z2318 109),Z6480,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3261,(R Z7607 u104 104),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3550,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u16 Z792 16),(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R Z1657 u80 80),Z5954,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2576 49),Z6688,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z294,Z3826,Z294,Z294⟩,⟨Z1152,Z5254,Z1152,Z1152⟩,⟨Z1940,Z6118,Z1940,Z1940⟩,⟨Z2818,(R Z6862 u104 104),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4794 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5378 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2182,Z6366,Z2182,Z2182⟩,⟨(R Z3023 u60 60),(R Z7324 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z565,Z4931,Z565,Z565⟩,⟨(R u124 Z1455 124),Z5598,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2357 109),Z6516,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3314 u126 126),Z7674,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3372,Z7725,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u108 Z611 108),Z4980,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u29 Z1501 29),(R (R Z5670 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z6566,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z178,Z3633,Z178,Z178⟩,⟨(R Z934 u81 81),Z5137,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1789 u33 33),Z6008,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2628,Z6759,Z2628,Z2628⟩⟩,⟨⟨Z334,Z3883,Z334,Z334⟩,⟨Z1194,(R (R Z5315 u20 20) u84 84),Z1194,Z1194⟩,⟨(R u103 Z2023 103),Z6180,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2850,(R Z7129 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z495,Z4829,Z495,Z495⟩,⟨Z1357,Z5427,Z1357,Z1357⟩,⟨(R u108 Z2272 108),Z6416,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u124 Z3087 124),(R Z7371 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,(R Z7774 u104 104),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),(R (R Z5019 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1564 29),Z5739,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z6608 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨(R u29 Z1044 29),Z5172,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z6046,Z1828,Z1828⟩,⟨(R u113 Z2720 113),(R Z6821 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4752 u20 20) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1221,(R (R Z5339 u20 20) u84 84),Z1221,Z1221⟩,⟨Z2050,Z6218,Z2050,Z2050⟩,⟨Z2875,Z7229,Z2875,Z2875⟩⟩,⟨⟨Z513,(R (R Z4874 u62 62) u126 126),Z513,Z513⟩,⟨Z1396,(R (R Z5479 u62 62) u126 126),Z1396,Z1396⟩,⟨(R u108 Z2290 108),Z6452,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7531 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,Z7836,(R u1 Z90 1)⟩,⟨(R u16 Z780 16),(R (R Z5071 u62 62) u126 126),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1618 16),(R (R Z5841 u62 62) u126 126),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨Z1134,Z5218,Z1134,Z1134⟩,⟨(R Z1867 u104 104),Z6084,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2783,Z6846,Z2783,Z2783⟩⟩,⟨⟨Z380,Z4775,Z380,Z380⟩,⟨(R Z1249 u84 84),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2158 u44 44),Z6272,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7259,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z548,Z4912,Z548,Z548⟩,⟨(R Z1436 u60 60),(R (R Z5549 u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2322 109),Z6488,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3273,Z7634,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z796 16),Z5095,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1729,Z5962,Z1729,Z1729⟩,⟨(R u49 Z2586 49),Z6696,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z298,Z3847,Z298,Z298⟩,⟨Z1158,Z5262,Z1158,Z1158⟩,⟨Z1956,Z6130,Z1956,Z1956⟩,⟨(R u103 Z2827 103),Z6874,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4799,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,(R (R Z5384 u20 20) u84 84),Z1323,Z1323⟩,⟨(R Z2210 u44 44),Z6378,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3029 124),Z7344,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4938 u20 20) u84 84),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1484 93),Z5604,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2364 109),Z6528,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3320,Z7680,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7739,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4987,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5692,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u44 44),Z6578,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z189,Z3642,Z189,Z189⟩,⟨(R (R Z958 u17 17) u20 20),Z5142,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1799,Z6016,Z1799,Z1799⟩,⟨(R (R Z2652 u20 20) u60 60),Z6770,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z4733,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,(R (R Z5320 u20 20) u84 84),Z1198,Z1198⟩,⟨(R (R u103 Z2027 103) u104 104),Z6188,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2854,Z7177,Z2854,Z2854⟩⟩,⟨⟨Z499,Z4840,Z499,Z499⟩,⟨Z1362,(R (R Z5441 u62 62) u126 126),Z1362,Z1362⟩,⟨(R u108 Z2277 108),Z6428,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u124 Z3091 124),(R Z7375 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3456,(R Z7803 u104 104),(R u65 Z63 65)⟩,⟨(R u16 Z729 16),(R (R Z5045 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1569 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),(R Z6616 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3722,Z261,Z261⟩,⟨(R Z1091 u81 81),(R (R Z5181 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1837,Z6056,Z1837,Z1837⟩,⟨(R Z2755 u62 62),Z6830,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z362 16),Z4756,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1227 u20 20),(R (R Z5343 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u45 Z2084 45),Z6238,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u104 104),Z7239,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z524,(R (R Z4892 u62 62) u126 126),Z524,Z524⟩,⟨Z1407,Z5510,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6460,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3233,(R Z7543 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7846,(R u1 Z100 1)⟩,⟨(R u16 Z784 16),(R (R Z5075 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1626 16),(R (R Z5862 u62 62) u126 126),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨Z1140,Z5235,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6092,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2787,Z6851,Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4784 u20 20) u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1253 u84 84),(R (R Z5366 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2171,Z6286,Z2171,Z2171⟩,⟨(R u124 Z2987 124),(R Z7267 u104 104),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z556,(R (R Z4919 u62 62) u126 126),Z556,Z556⟩,⟨Z1440,Z5571,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6496,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3296 124),Z7643,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨(R u16 Z803 16),Z5103,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨Z1750,Z5980,Z1750,Z1750⟩,⟨(R u49 Z2590 49),Z6708,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z314,Z3853,Z314,Z314⟩,⟨Z1170,(R (R Z5275 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1969,(R Z6138 u104 104),Z1969,Z1969⟩,⟨(R u103 Z2833 103),(R Z6893 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z466,Z4806,Z466,Z466⟩,⟨Z1342,(R (R Z5389 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u108 Z2217 108),Z6390,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3033 124),Z7349,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4942 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1488 93),Z5611,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2386 45),(R Z6538 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3327,(R Z7689 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,(R Z7744 u104 104),Z35⟩,⟨(R u109 (R u93 Z664 93) 109),Z5001,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z5718,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2490 49),Z6586,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3649,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z979,Z5147,Z979,Z979⟩,⟨Z1811,Z6024,Z1811,Z1811⟩,⟨Z2660,Z6775,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z345 103),Z4737,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1204,(R (R Z5326 u20 20) u84 84),Z1204,Z1204⟩,⟨Z2042,Z6198,Z2042,Z2042⟩,⟨Z2858,Z7182,Z2858,Z2858⟩⟩,⟨⟨Z504,Z4852,Z504,Z504⟩,⟨Z1375,Z5460,Z1375,Z1375⟩,⟨(R u108 Z2281 108),Z6436,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7386,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7808 u104 104),(R u65 Z67 65)⟩,⟨Z768,Z5060,Z768,Z768⟩,⟨(R u93 Z1583 93),Z5760,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),(R Z6624 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨Z1111,(R (R Z5194 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1848,Z6064,Z1848,Z1848⟩,⟨Z2764,Z6835,Z2764,Z2764⟩⟩,⟨⟨Z366,Z4763,Z366,Z366⟩,⟨Z1235,(R (R Z5348 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u109 Z2121 109),Z6252,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),Z7247,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,Z4904,Z536,Z536⟩,⟨Z1411,Z5525,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z6472,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3246,Z7553,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u16 Z788 16),(R (R Z5079 u20 20) u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1653 u80 80),Z5879,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2557 113),Z6681,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨Z1145,(R (R Z5245 u62 62) u126 126),Z1145,Z1145⟩,⟨Z1930,Z6100,Z1930,Z1930⟩,⟨(R Z2811 u39 39),(R Z6858 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4788 u20 20) u84 84),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u93 Z1287 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2177 108),Z6354,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3018,Z7285,Z3018,Z3018⟩⟩,⟨⟨Z561,Z4926,Z561,Z561⟩,⟨(R u124 Z1446 124),Z5587,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2331 45),(R Z6504 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3307 124),(R Z7661 u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z163,Z3595,Z163,Z163⟩,⟨(R (R Z907 u17 17) u20 20),Z5114,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z5988,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2604 113),(R Z6723 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3857,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1180,(R (R Z5296 u62 62) u126 126),Z1180,Z1180⟩,⟨(R Z1974 u104 104),Z6150,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2842,(R Z6924 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z475,Z4815,Z475,Z475⟩,⟨Z1348,(R (R Z5408 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u108 Z2223 108),Z6398,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 Z3079 124),Z7356,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z594,(R (R Z4951 u20 20) u84 84),Z594,Z594⟩,⟨(R u93 Z1492 93),Z5637,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6550,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3339,Z7696,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R Z7707 u104 104),(R u1 Z5 1)⟩,⟨Z605,Z4972,Z605,Z605⟩,⟨(R u93 Z1497 93),Z5656,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6560,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z172,Z3619,Z172,Z172⟩,⟨(R (R Z931 u81 81) u84 84),Z5127,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1774,(R Z5998 u104 104),Z1774,Z1774⟩,⟨(R u113 Z2615 113),Z6755,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z3880,Z331,Z331⟩,⟨Z1190,(R (R Z5308 u62 62) u126 126),Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z6168,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2847,(R Z7011 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z488,(R (R Z4824 u62 62) u126 126),Z488,Z488⟩,⟨Z1354,Z5420,Z1354,Z1354⟩,⟨(R u108 Z2269 108),Z6410,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7362 u104 104),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3424,Z7761,(R u1 Z40 1)⟩,⟨Z715,Z5011,Z715,Z715⟩,⟨(R u29 Z1554 29),Z5734,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2499 49),Z6596,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3690,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5161,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨Z2681,Z6818,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z355 16),Z4746,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1215,(R (R Z5334 u20 20) u84 84),Z1215,Z1215⟩,⟨Z2047,Z6212,Z2047,Z2047⟩,⟨Z2868,(R Z7207 u104 104),Z2868,Z2868⟩⟩,⟨⟨Z510,Z4864,Z510,Z510⟩,⟨Z1392,(R (R Z5471 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u108 Z2286 108),Z6446,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3105,(R Z7504 u104 104),Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7833,Z87⟩,⟨Z776,Z5067,Z776,Z776⟩,⟨(R u93 Z1594 93),(R (R Z5805 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2530 49),Z6658,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3767,Z276,Z276⟩,⟨Z1127,(R (R Z5202 u20 20) u84 84),Z1127,Z1127⟩,⟨(R u108 Z1859 108),Z6078,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2779,Z6843,Z2779,Z2779⟩⟩,⟨⟨(R u16 Z371 16),Z4770,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1243,(R (R Z5357 u20 20) u84 84),Z1243,Z1243⟩,⟨Z2145,(R Z6262 u104 104),Z2145,Z2145⟩,⟨Z2942,Z7254,Z2942,Z2942⟩⟩,⟨⟨Z544,Z4909,Z544,Z544⟩,⟨Z1419,Z5538,Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6482,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,Z7618,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3574,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z793 16),(R (R Z5087 u20 20) u84 84),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1658 u80 80),Z5956,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2577 49),Z6690,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z295,Z3830,Z295,Z295⟩,⟨Z1154,(R (R Z5256 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1941,Z6120,Z1941,Z1941⟩,⟨(R u103 Z2819 103),Z6869,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4795 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),Z1315,Z1315⟩,⟨Z2187,Z6368,Z2187,Z2187⟩,⟨(R Z3024 u60 60),Z7326,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4932,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1458 124),Z5599,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2359 109),Z6518,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z7677,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7733 u104 104),(R u65 Z19 65)⟩,⟨(R Z612 u80 80),Z4981,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1502 29),Z5674,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6568,Z2435,Z2435⟩⟩,⟨⟨Z180,Z3635,Z180,Z180⟩,⟨Z936,Z5138,Z936,Z936⟩,⟨(R (R Z1791 u33 33) u39 39),Z6010,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2649 u60 60),Z6763,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z335 103),Z3884,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,(R (R Z5316 u20 20) u84 84),Z1195,Z1195⟩,⟨(R (R u103 Z2024 103) u104 104),Z6182,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2851,(R Z7147 u104 104),Z2851,Z2851⟩⟩,⟨⟨Z496,Z4831,Z496,Z496⟩,⟨Z1358,(R (R Z5429 u62 62) u126 126),Z1358,Z1358⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6418 u104 104),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7372 u104 104),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R Z7775 u104 104),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z5022,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z6610 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z247,Z3712,Z247,Z247⟩,⟨(R u93 Z1070 93),Z5174,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1830,Z6050,Z1830,Z1830⟩,⟨Z2731,Z6823,Z2731,Z2731⟩⟩,⟨⟨Z359,Z4753,Z359,Z359⟩,⟨(R Z1222 u20 20),(R (R Z5340 u20 20) u84 84),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2052 u39 39),Z6220,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2877,(R Z7230 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z518,(R (R Z4887 u62 62) u126 126),Z518,Z518⟩,⟨Z1400,(R (R Z5492 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z6454,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7540 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7839,(R u1 Z91 1)⟩,⟨(R u16 Z781 16),Z5072,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1623 16),(R (R Z5848 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2550 113),Z6666,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨Z1135,(R (R Z5220 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u45 Z1880 45),Z6086,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2784 u126 126),Z6847,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z382,Z4777,Z382,Z382⟩,⟨(R Z1250 u84 84),(R (R Z5362 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u108 Z2164 108),Z6274,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2970 u60 60),Z7260,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z550,Z4915,Z550,Z550⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5557 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z6490,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3274,(R Z7635 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u16 Z797 16),Z5098,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1734 u33 33),Z5966,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2587 49),Z6698,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z299,Z3848,Z299,Z299⟩,⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z1957,Z6132,Z1957,Z1957⟩,⟨(R u103 Z2829 103),Z6875,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z455,Z4801,Z455,Z455⟩,⟨Z1327,(R (R Z5385 u20 20) u84 84),Z1327,Z1327⟩,⟨(R Z2211 u44 44),Z6380,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3030 124),(R Z7345 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4939 u20 20) u84 84),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1485 93),(R (R Z5606 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2381 u126 126),Z6532,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3321,Z7681,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,Z7740,(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4989 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5694,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u108 Z2467 108),Z6580,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z190 u84 84),Z3644,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z959 u17 17) u20 20),Z5143,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u103 Z1808 103),Z6018,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6771 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4734,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,(R (R Z5321 u20 20) u84 84),Z1199,Z1199⟩,⟨(R (R u103 Z2028 103) u104 104),Z6192,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2855,Z7178,Z2855,Z2855⟩⟩,⟨⟨Z501,Z4842,Z501,Z501⟩,⟨Z1368,Z5443,Z1368,Z1368⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6430,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7376 u104 104),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3463,(R Z7804 u104 104),(R u65 Z64 65)⟩,⟨(R u16 Z732 16),(R (R Z5052 u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1580 93),(R (R Z5752 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6618 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z262,Z3733,Z262,Z262⟩,⟨Z1095,(R (R Z5188 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1842 u44 44),Z6058,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2756 u62 62),(R Z6831 u104 104),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z363,Z4757,Z363,Z363⟩,⟨Z1229,(R (R Z5345 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u109 Z2110 109),Z6242,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2889 u104 104),(R Z7240 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z528,(R (R Z4896 u62 62) u126 126),Z528,Z528⟩,⟨Z1408,(R (R Z5519 u62 62) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R Z6462 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3234,(R Z7544 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,Z7848,(R u1 Z101 1)⟩,⟨(R u16 Z785 16),(R (R Z5076 u20 20) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1628,(R (R Z5864 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨Z1142,Z5236,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6094,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2796,Z6854,Z2796,Z2796⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4785 u20 20) u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1255 29),(R (R Z5368 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2173 108),Z6288,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z2988 124),(R Z7269 u104 104),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z557,Z4920,Z557,Z557⟩,⟨Z1442,(R (R Z5575 u62 62) u126 126),Z1442,Z1442⟩,⟨(R u109 Z2328 109),Z6498,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3297 124),(R Z7644 u104 104),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z148,Z3591,Z148,Z148⟩,⟨Z883,Z5108,Z883,Z883⟩,⟨Z1751,Z5982,Z1751,Z1751⟩,⟨(R u49 Z2591 49),Z6712,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z321,Z3854,Z321,Z321⟩,⟨Z1172,Z5279,Z1172,Z1172⟩,⟨(R Z1971 u104 104),(R Z6140 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2835,Z6905,Z2835,Z2835⟩⟩,⟨⟨Z469,Z4809,Z469,Z469⟩,⟨Z1344,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z1344,Z1344⟩,⟨(R u108 Z2219 108),Z6392,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3034 124),Z7352,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z579,(R (R Z4943 u20 20) u84 84),Z579,Z579⟩,⟨(R u93 Z1489 93),Z5613,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),(R Z6540 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,Z7691,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3413,(R Z7746 u104 104),(R u1 Z36 1)⟩,⟨Z671,Z5002,Z671,Z671⟩,⟨(R u93 Z1532 93),Z5719,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2491 49),Z6588,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z194,Z3651,Z194,Z194⟩,⟨Z982,Z5148,Z982,Z982⟩,⟨(R Z1815 u97 97),Z6026,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u124 Z2662 124),Z6778,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u103 Z346 103),Z4738,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1205,(R (R Z5328 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2043,Z6200,Z2043,Z2043⟩,⟨Z2859,Z7183,Z2859,Z2859⟩⟩,⟨⟨Z506,Z4854,Z506,Z506⟩,⟨Z1380,(R (R Z5462 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6438,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u124 Z3096 124),Z7387,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7809 u104 104),(R u65 Z68 65)⟩,⟨(R Z771 u80 80),Z5061,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5781 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),(R Z6626 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z269,Z3759,Z269,Z269⟩,⟨Z1114,(R (R Z5196 u20 20) u84 84),Z1114,Z1114⟩,⟨(R u108 Z1852 108),Z6066,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2770,Z6838,Z2770,Z2770⟩⟩,⟨⟨(R u16 Z367 16),(R (R Z4766 u62 62) u126 126),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1236,(R (R Z5351 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u109 Z2122 109),Z6254,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z7248,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z537,(R (R Z4905 u20 20) u84 84),Z537,Z537⟩,⟨Z1412,Z5526,Z1412,Z1412⟩,⟨(R u109 Z2315 109),Z6474,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7559,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u16 Z789 16),(R (R Z5081 u20 20) u84 84),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1654,Z5907,Z1654,Z1654⟩,⟨(R u113 Z2558 113),Z6682,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨Z1146,Z5247,Z1146,Z1146⟩,⟨Z1935,Z6102,Z1935,Z1935⟩,⟨(R Z2812 u39 39),(R Z6859 u104 104),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4789 u20 20) u84 84),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u93 Z1292 93),(R (R Z5375 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2178 108),Z6358,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3020 u60 60),Z7291,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z562,Z4927,Z562,Z562⟩,⟨(R u124 Z1449 124),Z5589,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2333 45),Z6510,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3308 124),(R Z7662 u104 104),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3596,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z926,Z5116,Z926,Z926⟩,⟨(R Z1761 u97 97),Z5990,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2605 113),Z6743,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3861,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1181,Z5299,Z1181,Z1181⟩,⟨Z1975,Z6152,Z1975,Z1975⟩,⟨Z2843,(R Z6951 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z478,Z4816,Z478,Z478⟩,⟨Z1349,(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),Z1349,Z1349⟩,⟨(R u108 Z2224 108),Z6400,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3080 124),Z7357,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u108 Z595 108),Z4954,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1493 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6552,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R Z7697 u104 104),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,(R Z7708 u104 104),(R u1 Z8 1)⟩,⟨(R u108 Z606 108),(R (R Z4977 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1498 93),Z5657,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6562,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z174,Z3620,Z174,Z174⟩,⟨(R (R Z932 u81 81) u84 84),Z5131,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6000 u104 104),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2616 113),(R Z6756 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1192,(R (R Z5312 u62 62) u126 126),Z1192,Z1192⟩,⟨(R u103 Z2021 103),Z6170,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2848,Z7029,Z2848,Z2848⟩⟩,⟨⟨Z491,Z4826,Z491,Z491⟩,⟨Z1355,Z5421,Z1355,Z1355⟩,⟨(R u108 Z2270 108),Z6412,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3085 124),Z7364,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3427,(R Z7770 u104 104),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),Z5014,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5736 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6600,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3691,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z988 u81 81),(R (R Z5163 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1824,Z6038,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6819,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z356,(R (R Z4749 u62 62) u126 126),Z356,Z356⟩,⟨Z1216,(R (R Z5336 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2048,Z6214,Z2048,Z2048⟩,⟨Z2871,Z7217,Z2871,Z2871⟩⟩,⟨⟨Z511,(R (R Z4866 u62 62) u126 126),Z511,Z511⟩,⟨Z1394,Z5472,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6448,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7514 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7834,Z88⟩,⟨(R u16 Z778 16),Z5068,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1595 93),(R (R Z5812 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2531 49),Z6660,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3771,Z277,Z277⟩,⟨Z1132,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z1132,Z1132⟩,⟨Z1860,Z6080,Z1860,Z1860⟩,⟨(R Z2781 u126 126),Z6844,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z372,Z4772,Z372,Z372⟩,⟨Z1247,(R (R Z5358 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2156,(R Z6264 u104 104),Z2156,Z2156⟩,⟨Z2946,Z7255,Z2946,Z2946⟩⟩,⟨⟨Z545,Z4910,Z545,Z545⟩,⟨Z1425,(R (R Z5540 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2320 109),Z6484,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3264,Z7625,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z794 16),Z5092,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1712,Z5958,Z1712,Z1712⟩,⟨(R u49 Z2578 49),Z6692,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z296,Z3842,Z296,Z296⟩,⟨Z1155,Z5258,Z1155,Z1155⟩,⟨Z1943,Z6122,Z1943,Z1943⟩,⟨(R u103 Z2821 103),Z6871,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,(R (R Z5381 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2189,(R Z6370 u104 104),Z2189,Z2189⟩,⟨(R u124 Z3026 124),Z7338,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z567,(R (R Z4935 u62 62) u126 126),Z567,Z567⟩,⟨(R Z1460 u84 84),Z5601,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2360 109),Z6520,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,Z7678,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7735,(R u65 Z20 65)⟩,⟨Z618,Z4984,Z618,Z618⟩,⟨(R u29 Z1505 29),(R (R Z5678 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2444 16),(R Z6570 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z185,Z3639,Z185,Z185⟩,⟨Z954,Z5139,Z954,Z954⟩,⟨(R u103 Z1796 103),Z6012,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6768,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z336 103),Z3885,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,(R (R Z5317 u20 20) u84 84),Z1196,Z1196⟩,⟨(R (R u103 Z2025 103) u104 104),Z6184,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,Z7158,Z2852,Z2852⟩⟩,⟨⟨Z497,(R (R Z4836 u62 62) u126 126),Z497,Z497⟩,⟨Z1359,Z5436,Z1359,Z1359⟩,⟨(R u108 Z2275 108),(R Z6420 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u124 Z3089 124),(R Z7373 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,Z7782,(R u1 Z45 1)⟩,⟨Z722,(R (R Z5027 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1567 29),Z5742,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2511 113),(R Z6612 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z255,Z3718,Z255,Z255⟩,⟨(R u93 Z1076 93),(R (R Z5176 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1831,Z6052,Z1831,Z1831⟩,⟨Z2734,Z6824,Z2734,Z2734⟩⟩,⟨⟨Z360,Z4754,Z360,Z360⟩,⟨(R Z1224 u20 20),(R (R Z5341 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2053 u39 39),Z6224,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2879,Z7233,Z2879,Z2879⟩⟩,⟨⟨Z519,Z4888,Z519,Z519⟩,⟨Z1402,(R (R Z5504 u62 62) u126 126),Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6456,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,(R Z7541 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,Z7844,(R u1 Z92 1)⟩,⟨(R u16 Z782 16),(R (R Z5073 u20 20) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1624,(R (R Z5852 u62 62) u126 126),Z1624,Z1624⟩,⟨(R u113 Z2551 113),Z6668,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z284,Z3795,Z284,Z284⟩,⟨Z1137,Z5223,Z1137,Z1137⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6088,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2785 u126 126),(R Z6848 u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z385,Z4779,Z385,Z385⟩,⟨Z1251,(R (R Z5363 u20 20) u84 84),Z1251,Z1251⟩,⟨(R u108 Z2165 108),Z6276,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u124 Z2975 124),Z7263,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z551,Z4916,Z551,Z551⟩,⟨(R (R Z1438 u20 20) u60 60),Z5566,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z6492,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3284,Z7637,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u16 Z798 16),(R (R Z5100 u62 62) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1735 u33 33),Z5974,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2588 49),Z6700,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z3850,Z300,Z300⟩,⟨Z1165,Z5264,Z1165,Z1165⟩,⟨Z1967,Z6134,Z1967,Z1967⟩,⟨(R u103 Z2830 103),Z6876,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z4802,Z459,Z459⟩,⟨Z1335,(R (R Z5386 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2212 u44 44),Z6382,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3031 124),Z7347,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z573,(R (R Z4940 u20 20) u84 84),Z573,Z573⟩,⟨(R u93 Z1486 93),Z5607,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),Z6534,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3324,Z7684,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3385,(R Z7742 u104 104),(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4992,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u108 Z2473 108),Z6582,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3645,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z960 u17 17) u20 20),Z5144,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u103 Z1809 103),Z6020,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2654 u20 20) u60 60),Z6773,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z343,(R (R Z4735 u20 20) u84 84),Z343,Z343⟩,⟨Z1201,(R (R Z5323 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2029 103),Z6194,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2856,Z7179,Z2856,Z2856⟩⟩,⟨⟨Z502,(R (R Z4847 u62 62) u126 126),Z502,Z502⟩,⟨Z1369,Z5457,Z1369,Z1369⟩,⟨(R u108 Z2279 108),Z6432,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u124 Z3093 124),Z7383,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R Z7806 u104 104),(R u65 Z65 65)⟩,⟨Z750,(R (R Z5056 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1581 93),Z5757,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2522,(R Z6620 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z263,Z3737,Z263,Z263⟩,⟨Z1107,(R (R Z5192 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u108 Z1846 108),Z6060,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2757,Z6833,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z364 16),Z4759,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1230,(R (R Z5346 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u109 Z2115 109),Z6244,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2891 u104 104),Z7242,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z531,(R (R Z4899 u62 62) u126 126),Z531,Z531⟩,⟨Z1409,Z5521,Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R Z6464 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(R Z7545 u104 104),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3533,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u16 Z786 16),(R (R Z5077 u20 20) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1641,(R (R Z5868 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u113 Z2555 113),Z6678,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z288,Z3811,Z288,Z288⟩,⟨Z1143,Z5238,Z1143,Z1143⟩,⟨Z1924,Z6096,Z1924,Z1924⟩,⟨(R Z2808 u39 39),Z6855,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z402 u104 104),(R (R Z4786 u20 20) u84 84),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2175 108),Z6292,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2997 u126 126),(R Z7270 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z559,(R (R Z4921 u20 20) u84 84),Z559,Z559⟩,⟨(R u124 Z1443 124),(R (R Z5582 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2329,Z6500,Z2329,Z2329⟩,⟨Z3299,(R Z7652 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z159,Z3593,Z159,Z159⟩,⟨(R (R Z904 u17 17) u20 20),Z5111,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1756,Z5984,Z1756,Z1756⟩,⟨(R u113 Z2602 113),Z6719,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3855,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1175,(R (R Z5283 u62 62) u126 126),Z1175,Z1175⟩,⟨(R Z1972 u104 104),Z6146,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2840,Z6922,Z2840,Z2840⟩⟩,⟨⟨Z471,(R (R Z4811 u62 62) u126 126),Z471,Z471⟩,⟨Z1345,(R (R Z5404 u20 20) u84 84),Z1345,Z1345⟩,⟨(R u108 Z2220 108),Z6394,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3035 124),Z7353,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4948 u20 20) u84 84),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1490 93),Z5618,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2395 45),Z6546,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3333,Z7692,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3417,(R Z7747 u104 104),(R u1 Z37 1)⟩,⟨(R u16 Z682 16),Z5005,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1534 93),(R (R Z5723 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),Z6590,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3656,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z5155 u62 62) u126 126),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨(R u124 Z2665 124),(R Z6798 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z347,Z4740,Z347,Z347⟩,⟨Z1209,(R (R Z5329 u20 20) u84 84),Z1209,Z1209⟩,⟨Z2044,(R Z6202 u104 104),Z2044,Z2044⟩,⟨Z2860,Z7187,Z2860,Z2860⟩⟩,⟨⟨Z507,Z4855,Z507,Z507⟩,⟨Z1383,Z5464,Z1383,Z1383⟩,⟨(R u108 Z2283 108),Z6440,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),Z7390,(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R Z7810 u104 104),(R u65 Z69 65)⟩,⟨(R Z772 u80 80),Z5062,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5784 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2526 49),(R Z6628 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,Z3762,Z270,Z270⟩,⟨Z1116,(R (R Z5197 u20 20) u84 84),Z1116,Z1116⟩,⟨(R u108 Z1853 108),Z6068,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2772,Z6839,Z2772,Z2772⟩⟩,⟨⟨(R u16 Z368 16),Z4767,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1237,(R (R Z5352 u20 20) u84 84),Z1237,Z1237⟩,⟨(R Z2133 u97 97),Z6256,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2927 113),(R Z7249 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z539,Z4906,Z539,Z539⟩,⟨Z1413,(R (R Z5530 u62 62) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6476,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,Z7573,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u16 Z790 16),(R (R Z5082 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1655 u80 80),(R Z5922 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z6683,Z2574,Z2574⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1147,Z5248,Z1147,Z1147⟩,⟨Z1936,Z6106,Z1936,Z1936⟩,⟨Z2815,(R Z6860 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z406,(R (R Z4790 u20 20) u84 84),Z406,Z406⟩,⟨(R u93 Z1293 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2179,Z6360,Z2179,Z2179⟩,⟨(R Z3021 u60 60),(R Z7312 u104 104),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z563,Z4928,Z563,Z563⟩,⟨Z1451,Z5593,Z1451,Z1451⟩,⟨(R u45 Z2334 45),Z6512,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3309 124),(R Z7663 u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3613,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z927,Z5118,Z927,Z927⟩,⟨(R Z1762 u97 97),Z5992,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2612 113),Z6748,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z328,Z3866,Z328,Z328⟩,⟨Z1184,(R (R Z5301 u62 62) u126 126),Z1184,Z1184⟩,⟨(R Z1976 u104 104),Z6154,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2844,Z6971,Z2844,Z2844⟩⟩,⟨⟨Z480,Z4817,Z480,Z480⟩,⟨Z1350,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z1350,Z1350⟩,⟨(R u108 Z2225 108),Z6402,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7358,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨Z599,Z4955,Z599,Z599⟩,⟨(R u93 Z1494 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6554,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36306 ok36306)
