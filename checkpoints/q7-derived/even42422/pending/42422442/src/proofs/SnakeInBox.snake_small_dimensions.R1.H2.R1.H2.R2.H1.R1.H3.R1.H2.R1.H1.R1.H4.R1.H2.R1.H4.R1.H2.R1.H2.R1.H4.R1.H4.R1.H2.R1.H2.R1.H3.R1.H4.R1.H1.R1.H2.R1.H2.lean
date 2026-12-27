import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s30062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 8560262135479863541828) (lf 57349)) (node (lf 59926672416781) (lf 8265096191712208519192) (lf 59926672416781) (lf 59926672416781)) (node (lf 99740291179273090748661770) (lf 8265096207105371308084) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 138004547862576) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9961593105863866925062) (lf 10201096216) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702322573477) (lf 963856087936253980) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307415701) (lf 13422411848) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 3221340168) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48929945346069) (lf 107214598160438) (lf 48929945346069) (lf 48929945346069)) (node (lf 516147) (lf 117658348077086) (lf 516147) (lf 516147)) (node (lf 1007711) (lf 139654083887216) (lf 1007711) (lf 1007711)) (node (lf 1139548161054703836) (lf 828743699054886924) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 7084360467899201519662) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827427) (lf 747682760227078164) (lf 827427) (lf 827427)) (node (lf 3522847) (lf 6789149506826970382372) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3375457) (lf 9076861052532334362712) (lf 1335443)) (node (lf 26941189349391) (lf 6420178592157042720796) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 8265006136212335362102) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 1130534360702631992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980732527781374738436) (lf 878296495940796446) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424633159703) (lf 138548935098396) (lf 65424633159703) (lf 65424633159703)) (node (lf 47834326425623) (lf 1144026463994495052) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 747687700647411720) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877015) (lf 918844280247222307) (lf 14563877015) (lf 14563877015)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 3221446664) (lf 1663131) (lf 1663131)) (node (lf 8523751521) (lf 972868784883023886) (lf 8523751521) (lf 8523751521))) (node (node (lf 8412526040113556504708) (lf 7822194189957278826520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7896107279136445759534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 828744803063103510) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 8560262117887677497380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622125) (lf 6715398554930970476572) (lf 35737416622125) (lf 35737416622125)) (node (lf 131956429390024) (lf 9371954895824997842998) (lf 131956429390024) (lf 131956429390024)) (node (lf 139104127590605) (lf 1044943975603830854) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 94568939372588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1144030862041055310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980628) (lf 101158828245000) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 51129237020685) (lf 1144026468625399884) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953559197) (lf 9371810775139363586092) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 130852286480392) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 7305739396888977145876) (lf 3482023) (lf 3482023))) (node (node (lf 7046750245) (lf 7822230218754297856024) (lf 7046750245) (lf 7046750245)) (node (lf 98531217821732469624815622) (lf 9371900848231422787630) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 972867689868099620) (lf 16443613413) (lf 16443613413)) (node (lf 3375425) (lf 1062950674377408560) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 12282388627) (lf 100066027552796) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610133) (lf 8265096213702441074752) (lf 64327403610133) (lf 64327403610133)) (node (lf 140203907735787) (lf 1099005862830047336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 118207768879239) (lf 1008901980485435427) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 9371810767442782191646) (lf 3825639449) (lf 3825639449)) (node (lf 103971162662587912732344344) (lf 131955623329876) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140204310192311) (lf 972885277557686280) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302685) (lf 14362894422) (lf 1302685) (lf 1302685)) (node (lf 4228243487) (lf 11543363628) (lf 4228243487) (lf 4228243487)) (node (lf 15101321431) (lf 138004279394316) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 972859988790083606) (lf 3277077) (lf 3277077))) (node (node (lf 7046897673) (lf 7896071238244798824472) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1071947981182058534) (lf 6912794663) (lf 6912794663)) (node (lf 3293511) (lf 1108013059601662000) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 8781695121958818873412) (lf 77978150488493595035746308)) (node (lf 90673421184014633310388236) (lf 8265105198911463276568) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1679437) (lf 8265105214304626065460) (lf 1679437) (lf 1679437)) (node (lf 131957033566408) (lf 138005084799024) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 12013707411) (lf 878297595318222876) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 8855392004271011168284) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 8265105225299742343240) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194665) (lf 127550328258568) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558540946620442) (lf 131951999451166) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 10401972232) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 891802890870751244) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1400995) (lf 7895909108658213191704) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 7084369475098456277038) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 828743703551475732) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 882795691481890852) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 61026049777679) (lf 711654508266242076) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322848423038629232654) (lf 8265060179407863906358) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 110016824881924623630434348) (lf 1130512371275055172) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 99516339626131) (lf 10603749406) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104703966975552176150) (lf 7822194193255813709854) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 117661435084876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9224480056519836713138) (lf 972867685371379720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007061) (lf 13423370312) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 8855247897879028072492) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 101165472088072) (lf 6510321741) (lf 6510321741)) (node (lf 8389533761) (lf 1044943972181000206) (lf 8389533761) (lf 8389533761))) (node (node (lf 100617059360903) (lf 94568200896536) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 9371846805035894243374) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 972862741730230294) (lf 7315726437) (lf 7315726437)) (node (lf 3391797) (lf 882796790993518630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (node (lf 62126769446959) (lf 7895990175650529263644) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 9372080996614564446262) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298240007368016167116) (lf 1130537660177088582) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 17044108140563) (lf 11544059948) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1135024762163740750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298262528114529304756) (lf 127550328537096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164998020038606860) (lf 639043) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091061) (lf 109962706092076) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 135250333057032) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 8560181044298291658772) (lf 3211529) (lf 3211529))) (node (node (lf 3825524745) (lf 9297969744653746339864) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575462789314) (lf 9371909855430677545006) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 91269867372582) (lf 16443547813) (lf 16443547813)) (node (lf 3522881) (lf 1071964470836232240) (lf 3522881) (lf 3522881)))) (node (node (node (lf 24740957888523) (lf 774708756306296856) (lf 24740957888523) (lf 24740957888523)) (node (lf 1482805) (lf 8855301932278463594524) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 8855401031261475225664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735727) (lf 1071986464089030764) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 100615985488007) (lf 1135002774548742190) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719513) (lf 8265060166213724373022) (lf 106115288719513) (lf 106115288719513)) (node (lf 12691792317210304249880) (lf 139652204838996) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1112522164304265398) (lf 972886377069330440) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1581215) (lf 15033983072) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 9371900847131911159852) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 138005219033100) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1107967979624464406) (lf 3424537) (lf 3424537))) (node (node (lf 11745468587) (lf 9298023787849274884120) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 8265006135112823734324) (lf 13490512069) (lf 13490512069)) (node (lf 15638257831) (lf 1107976778201088038) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 7969876246530466807864) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 9002983994349209714758) (lf 1335429)) (node (lf 130303739125925) (lf 123155503644696) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285601153092) (lf 123157382692916) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726091) (lf 1130511270958104632) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944596496403) (lf 954870333855924252) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 8855401011470265925660) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107241) (lf 828743699054886920) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330428896601853558792) (lf 105558351306816) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 85222083428360) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 1062950674377408524) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88255274414894044026257412) (lf 7084261376612771282968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 8264961095818015064110) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1044920335634071572) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 1062939679261065252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630618117) (lf 3342691) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 86871887822876) (lf 131403384971431) (lf 131403384971431)) (node (lf 1679561) (lf 12214452278) (lf 1679561) (lf 1679561)) (node (lf 139104127639757) (lf 1130531062973005892) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136316053) (lf 783720904101576748) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 94568603549726) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415315) (lf 9371954907919625748556) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724904574675183108148) (lf 828753594659684360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 237595) (lf 954875284275494988) (lf 237595) (lf 237595)) (node (lf 4094074925) (lf 7896026213243641315372) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 108862053597192) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 675621311187435540) (lf 3187075) (lf 3187075))) (node (node (lf 819750800901554310) (lf 783709903281045528) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412670172896167502018) (lf 112161863598126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1071941933532561430) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 7969822193439333613606) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 4765048839) (lf 4765048839)) (node (lf 7583834161) (lf 9371729701549977747484) (lf 7583834161) (lf 7583834161)) (node (lf 16309215443) (lf 8265060184905422045248) (lf 16309215443) (lf 16309215443)) (node (lf 9298226494919463764140) (lf 1130533263338471512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47832447000599) (lf 1144008874291871788) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 7896026205547059920926) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 16107044942) (lf 53332287348809) (lf 53332287348809)) (node (lf 69826975031351) (lf 135247849455624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696838159) (lf 1080980469741125716) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 85222217662476) (lf 6510338127) (lf 6510338127)) (node (lf 3195149) (lf 738672805482364950) (lf 3195149) (lf 3195149))) (node (node (lf 3288637449) (lf 7822239225953552613400) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575395639430) (lf 9371954891426951331886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 882796796832153638) (lf 7449944167) (lf 7449944167)) (node (lf 3227973) (lf 1071965570347876400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9887652997285959254020) (lf 864774695835664408) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538661720085) (lf 8265042150715703230492) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311307530389) (lf 9371954901322555981888) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762366017710) (lf 1130538762238869612) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 918841538447507508) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 864792845495992472) (lf 963857187447881758) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123709622509769) (lf 138552827412566) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 1098987168514752520) (lf 2072827) (lf 2072827))) (node (node (lf 1581213) (lf 1135039060579942512) (lf 1581213) (lf 1581213)) (node (lf 12819292319) (lf 9298122878036193493036) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 137999849668622) (lf 15101321433) (lf 15101321433)) (node (lf 3473693) (lf 8560181045397803286550) (lf 3473693) (lf 3473693))) (node (node (lf 15772016811) (lf 9371846792941266337816) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 7822338320538517733428) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577781959) (lf 138001863180336) (lf 16577781959) (lf 16577781959)) (node (lf 3539277) (lf 9002983986652628320312) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 8707908156658962727000) (lf 1335431)) (node (lf 129754989961386) (lf 138548666662936) (lf 129754989961386) (lf 129754989961386)) (node (lf 130305886871749) (lf 138550545711156) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1130531062167699512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 46731190542357) (lf 13087506460) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424645268) (lf 123155772080156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 138551887888456) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507124990184) (lf 82466593488904) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10330573028832560971784) (lf 12886237248) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 90170355646472) (lf 1728715) (lf 1728715)) (node (lf 9408965512754617893054) (lf 972859988789870606) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 810742502000967812) (lf 9371657641756916432920) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 8855301942174068244526) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 738675561106538518) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 7969822192339821985828) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 130854635823274) (lf 8264916049926136627228) (lf 130854635823274) (lf 130854635823274)) (node (lf 16175079625) (lf 117659958689846) (lf 16175079625) (lf 16175079625)) (node (lf 132507057823917) (lf 1130537660042870852) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283269) (lf 900827139401121836) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 8264925058224903012382) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 963886874261880910) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461525) (lf 1044926379994693640) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269907) (lf 13690830915) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 7896071249239915102252) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 127553751547912) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 6789140490831622602772) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707295297670) (lf 95667712540696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7896161322331974303790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 90170355744804) (lf 15906709733) (lf 15906709733)) (node (lf 3391803) (lf 8781623047872106397734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 108862792450183) (lf 3416479) (lf 108862792450183) (lf 108862792450183)) (node (lf 7717953587) (lf 8855247889082935050268) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 1008911876090347584) (lf 1744981) (lf 1744981)) (node (lf 69826572574799) (lf 1062977065811017832) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84023517438318590189256710) (lf 878300895061114926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737953558553) (lf 7896071241543333707806) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 117661971955796) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310421719) (lf 1044936275599491080) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613777399822) (lf 1135023667417153620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 9371864818334892130348) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 16844718092) (lf 8523604055) (lf 8523604055)) (node (lf 3244303) (lf 7305658333195195957270) (lf 3244303) (lf 3244303))) (node (node (lf 7046733833) (lf 100065759117336) (lf 7046733833) (lf 7046733833)) (node (lf 40136939708425) (lf 139649654702126) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1044926383417786406) (lf 7986864231) (lf 7986864231)) (node (lf 3162439) (lf 1071975465952673840) (lf 3162439) (lf 3162439)))) (node (node (node (lf 43433863536651) (lf 107212584894488) (lf 43433863536651) (lf 43433863536651)) (node (lf 93091568025198314593337364) (lf 8855355975473992138780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510599237829) (lf 139650862661696) (lf 121510599237829) (lf 121510599237829)) (node (lf 1144045712696983726) (lf 3221323784) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7896026205551422750854) (lf 13087703092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516157) (lf 8855392005370522796062) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 9298240000213807661152) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 1098997064119549960) (lf 2072701) (lf 2072701))) (node (node (lf 1843393) (lf 16913031292) (lf 1843393) (lf 1843393)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 1843417) (lf 107762541953038) (lf 1843417) (lf 1843417)) (node (lf 3408159) (lf 9076770944255903072278) (lf 3408159) (lf 3408159))) (node (node (lf 26941055131661) (lf 963853888912998424) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 9298077846437966217268) (lf 15638143177) (lf 15638143177)) (node (lf 7584161865) (lf 138003205521456) (lf 7584161865) (lf 7584161865)) (node (lf 3539279) (lf 7969885260326791331908) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 8707836088069808390212) (lf 155653)) (node (lf 59926403915789) (lf 116558433779736) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 8855392017465150701620) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461640) (lf 130852286480432) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 1008892084881047580) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771093) (lf 116561655005256) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 107756703039496) (lf 7584211049) (lf 7584211049))) (node (node (lf 31337759301641) (lf 1080963973643681827) (lf 31337759301641) (lf 31337759301641)) (node (lf 516139) (lf 9371909846634584522782) (lf 516139) (lf 516139)) (node (lf 680011) (lf 9372081028500401651824) (lf 680011) (lf 680011)) (node (lf 1139548161054703804) (lf 972859988789870604) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 12953575609) (lf 810743595673223214) (lf 12953575609) (lf 12953575609)) (node (lf 843811) (lf 1130494775867523092) (lf 843811) (lf 843811)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3408225) (lf 8781713156148537688168) (lf 1597587)) (node (lf 26941189316623) (lf 6641539521041959993372) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232104501263) (lf 105565330604086) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722466349) (lf 1107986673805738040) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 83418980840614172431630340) (lf 783713199668355102) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93694038668630720082395158) (lf 139648446742556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426781003799) (lf 8265096220299510841420) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443662515) (lf 90163174998024) (lf 16443662515) (lf 16443662515))) (node (node (lf 119309428007063) (lf 954873085252239432) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 810742496161595436) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 10402267144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523751489) (lf 1044926379994693646) (lf 8523751489) (lf 8523751489))) (node (node (lf 1368103) (lf 7895981166252251250712) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 8855337970971087274030) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 1130511268676403222) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 8781695104366632828964) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3277173) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688749) (lf 7084333436405832597532) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 131953610063926) (lf 1728595) (lf 1728595)) (node (lf 139104127590573) (lf 1130531063107223622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 107213927071788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7010591510958326464662) (lf 8855247890182446678046) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1008923970718318670) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 107756703318024) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10478020865789331144716) (lf 117653516173379) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980123837) (lf 7527172396562072010796) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 138004682096648) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))) (node (node (lf 3825606695) (lf 8264952076524132401176) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821735768159698950) (lf 8265105211006091182126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1044925283906158628) (lf 15906676933) (lf 15906676933)) (node (lf 3408193) (lf 891820483057057840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 16308953267) (lf 7822284264148849655836) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 116561118134336) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192090799) (lf 1130537662458789992) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782161559) (lf 11678277678) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543129) (lf 7896107270340352737310) (lf 4362543129) (lf 4362543129)) (node (lf 12691792317210438565912) (lf 9298239993616737894484) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1144050111280365782) (lf 1044942872669356040) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12953313437) (lf 1135024764781297750) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 7896161321232462676012) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 129752774836236) (lf 17114603743) (lf 17114603743)) (node (lf 3162391) (lf 1044917583901753366) (lf 3162391) (lf 3162391))) (node (node (lf 10920940896786848202788) (lf 8265006119719660945432) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166948361) (lf 7527136372163099492404) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463)) (node (lf 3342663) (lf 1071986461069115440) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3539287) (lf 8560262136579375169606) (lf 1106053)) (node (lf 90673421238059478307651596) (lf 8855401009271242670104) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 117659824472116) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 135250333057072) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 878300893853155356) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 116558702215196) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002018649834406084) (lf 117661166649416) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 675621309442588680) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 48929945329673) (lf 1135007172595253302) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564861) (lf 9298239963929923944478) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 16844423176) (lf 1810635) (lf 1810635)) (node (lf 2089087) (lf 91262686642188) (lf 2089087) (lf 2089087))) (node (node (lf 1466531) (lf 8264843990133075312664) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 819750794927980590) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 891802890870849572) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 91276186993368266130636814) (lf 7895918118056491204636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879339945998) (lf 112162400469046) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110016824881924623227781164) (lf 972885282054144068) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 117108525670547) (lf 13087522846) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 7895981169550786134046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 8855446073854818779212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044925280483049480) (lf 2007157) (lf 2007157))) (node (node (lf 14564139161) (lf 1135017070347386952) (lf 14564139161) (lf 14564139161)) (node (lf 4362575917) (lf 98967589650476) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 138001057775624) (lf 8389402717) (lf 8389402717)) (node (lf 8389402689) (lf 1044953867785797646) (lf 8389402689) (lf 8389402689))) (node (node (lf 127005875364007) (lf 9371720692151699734552) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111478853765) (lf 7822338317239982850094) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 972859991139221526) (lf 7852597349) (lf 7852597349)) (node (lf 3424565) (lf 972868784883105830) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 4362477613) (lf 8264925057125391384604) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 109964048269376) (lf 14430150867) (lf 14430150867)) (node (lf 9298240007368016167084) (lf 1130538759688732742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 17044108140551) (lf 11543273516) (lf 17044108140551) (lf 17044108140551)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 15033172046) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 129749620228104) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 85837127663780156267462668) (lf 1597518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12684992669) (lf 918828887218683948) (lf 12684992669) (lf 12684992669)) (node (lf 9298167940976408625308) (lf 138005219033096) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3227913) (lf 9002983966861419020308) (lf 3227913) (lf 3227913))) (node (node (lf 7046897703) (lf 7084369463003828371480) (lf 7046897703) (lf 7046897703)) (node (lf 963880284776317062) (lf 8855446057362144362542) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 137999849750566) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 972886377069330480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42333143932939) (lf 878296495538143256) (lf 42333143932939) (lf 42333143932939)) (node (lf 29140480991253) (lf 105563585773596) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 117660629778496) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140203773485231) (lf 1130534364192292972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118208171532423) (lf 1135014320159031342) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288703129) (lf 8855355976573503766558) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622509781) (lf 123159664394326) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050110474928310) (lf 1044943972181000200) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1843359) (lf 16107462768) (lf 1843359) (lf 1843359)) (node (lf 12953575583) (lf 8265105209906579554348) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 85222217662478) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 7969822184643240591382) (lf 3375389) (lf 3375389))) (node (node (lf 11611234443) (lf 9371810764144247308312) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 8855301945472603127860) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577847527) (lf 101165472088112) (lf 16577847527) (lf 16577847527)) (node (lf 3440973) (lf 8560172056890246201400) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3293529) (lf 8707908146763358076998) (lf 1597573)) (node (lf 103365704237220) (lf 9298167903037351002136) (lf 103365704237220) (lf 103365704237220)) (node (lf 12249052438445024641036) (lf 9298167918430513791028) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726059) (lf 1130512370469748792) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465171) (lf 10469269532) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759956) (lf 117658213859356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002017000365523092) (lf 9298167929425630068808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194349) (lf 972858889278226440) (lf 16175194349) (lf 16175194349))) (node (node (lf 10330573011789929414664) (lf 963875879145463872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056381) (lf 6715398563727063498796) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 137998641561608) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678910) (lf 1062958370958917644) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 99517413499013) (lf 711652309242986520) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1130531059751780372) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 1071946878650023972) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 104465350082726) (lf 6420241642551826022428) (lf 104465350082726) (lf 104465350082726)) (node (lf 16175079629) (lf 8265096208204882935862) (lf 16175079629) (lf 16175079629)) (node (lf 139104127639725) (lf 1130533261996294212) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516339626117) (lf 878297596391964716) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 9297933719155262193694) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415303) (lf 131955086458956) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664576213) (lf 882796790993436680) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253979) (lf 1080976068271767619) (lf 253979) (lf 253979)) (node (lf 4094074909) (lf 8264961094718503436332) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 138001997414408) (lf 6241820701) (lf 6241820701)) (node (lf 3195139) (lf 6789077440436839301140) (lf 3195139) (lf 3195139))) (node (node (lf 1035927981531652258) (lf 7822203197156533583896) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7822338331541218279556) (lf 963865983540903982) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1130538756467507222) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8560118003799113007142) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678124) (lf 7084360458003596869660) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430134419) (lf 112163071557696) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007367613317292) (lf 1130534362850115672) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 30238650327059) (lf 1144008871808360492) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 8264961087021922041886) (lf 3825655861) (lf 3825655861)) (node (lf 53332287348761) (lf 1135039055815114830) (lf 53332287348761) (lf 53332287348761)) (node (lf 13798732086116386390102) (lf 882806686598234120) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10551816850382935736334) (lf 14228414548) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592311) (lf 8855355984270085161004) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 90170355646476) (lf 8523620447) (lf 8523620447)) (node (lf 3244301) (lf 6789140491931134230550) (lf 3244301) (lf 3244301))) (node (node (lf 7046832165) (lf 7896026202248525037592) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 131953073193006) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1130511269750145062) (lf 7986815079) (lf 7986815079)) (node (lf 3260741) (lf 1107994367903711280) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9887797112474035109892) (lf 900827138058944536) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 64324987297813) (lf 109961632350236) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470319301) (lf 131954281152576) (lf 134704470319301) (lf 134704470319301)) (node (lf 1080995317913796782) (lf 1130537662861443182) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7896026205551489900690) (lf 1008905279020367907) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717040857240) (lf 10603839518) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905638600) (lf 139652339056726) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2089211) (lf 1044953867785797640) (lf 2089211) (lf 2089211))) (node (node (lf 1843357) (lf 1144046259834699888) (lf 1843357) (lf 1843357)) (node (lf 17114325175) (lf 8855446056262632734764) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 10402267150) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 8560262110191096102934) (lf 3490077) (lf 3490077))) (node (node (lf 8633859947400709554314) (lf 7822338305145354944536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270277) (lf 8265060178308352278580) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 108862053597232) (lf 16577781927) (lf 16577781927)) (node (lf 3359055) (lf 9076770962947600744504) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 8781695132953935151192) (lf 1597575)) (node (lf 129754989961380) (lf 139648178307096) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906480325) (lf 139650057355316) (lf 15906480325) (lf 15906480325)) (node (lf 1941613) (lf 1062950677531951160) (lf 1941613) (lf 1941613))) (node (node (lf 29138736029701) (lf 1135014318951071772) (lf 29138736029701) (lf 29138736029701)) (node (lf 1499191) (lf 9371954881531346681884) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 139651399532616) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 828744798566531080) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 12885450816) (lf 10268893333) (lf 10268893333)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 137999715434504) (lf 2056403) (lf 2056403)) (node (lf 8523849841) (lf 747687700647411726) (lf 8523849841) (lf 8523849841))) (node (node (lf 1026919682631049378) (lf 6641602569237720039448) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734412161093) (lf 105564793733166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 747682760361295894) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 8560118002699601379364) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3309933) (lf 13221798021) (lf 13221798021)) (node (lf 130854635823270) (lf 8855211860285916020764) (lf 130854635823270) (lf 130854635823270)) (node (lf 1843401) (lf 9371909859828724056118) (lf 1843401) (lf 1843401)) (node (lf 139104396091597) (lf 1130538759554515012) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6641530511650192507012) (lf 918828887084204067) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968418967) (lf 95668115193886) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 1008922871206674510) (lf 135804653068487) (lf 135804653068487)) (node (lf 139104664461493) (lf 1062940778772611080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1269899) (lf 13691805772) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 8265006130714777223212) (lf 8389107741) (lf 8389107741)) (node (lf 15101305045) (lf 138004279394312) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 7969741118750436147220) (lf 3318163) (lf 3318163))) (node (node (lf 3288653861) (lf 9371729699350954491928) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 8265096203806836424750) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 137999715532836) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 9076861025044543668262) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677795335) (lf 3506557) (lf 1677795335) (lf 1677795335)) (node (lf 12282405043) (lf 98966515908636) (lf 12282405043) (lf 12282405043)) (node (lf 48933972369477) (lf 1080969471202017344) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826572574767) (lf 1130533264412213352) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546404981246148614) (lf 819750800632234030) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825655833) (lf 8265006123018195828766) (lf 3825655833) (lf 3825655833)) (node (lf 48933972287513) (lf 123159530176596) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204310421687) (lf 1062950674377408520) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 86441664369572064459407374) (lf 1144030862041055299) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 963864884029276204) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 101165472088076) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 7969741119849947774998) (lf 3293455) (lf 3293455))) (node (node (lf 3825606665) (lf 7527136356769936703512) (lf 3825606665) (lf 3825606665)) (node (lf 57730333745223) (lf 7527091336166825705524) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927751) (lf 1130531060959739942) (lf 7449927751) (lf 7449927751)) (node (lf 3211591) (lf 1062977062656868400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 43433863536647) (lf 954852741401444376) (lf 43433863536647) (lf 43433863536647)) (node (lf 93091568025198314593222676) (lf 112160655638556) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134705007239381) (lf 7822338331533634011208) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 127550328242184) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 1135006073083625524) (lf 1253401) (lf 1253401)) (node (lf 499763) (lf 116558836432926) (lf 499763) (lf 499763)) (node (lf 1008925627771322520) (lf 138553498501216) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8389566573) (lf 1062977062656868360) (lf 8389566573) (lf 8389566573))) (node (node (lf 1008911880251736216) (lf 17046986878) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 9371810785588483047582) (lf 131952938975276) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 127553751547918) (lf 843877) (lf 843877)) (node (lf 3440927) (lf 8781695096670051434518) (lf 3440927) (lf 3440927))) (node (node (lf 24741897609229) (lf 1008889885857792024) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 1008905279020580916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282160193960349040712) (lf 127553751547952) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342675) (lf 8560181070686570725444) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 286725) (lf 3359063) (lf 9002983993249698086980) (lf 286725)) (node (lf 90671650296583557193433100) (lf 9298113859841822457880) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 116560312827956) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 138004682096688) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 774708756574732316) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 10469621788) (lf 103916265447589) (lf 103916265447589)) (node (lf 134705007206597) (lf 9298113886230101524552) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129856913457) (lf 108856348885000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 12215148598) (lf 48929945346057) (lf 48929945346057)) (node (lf 1007679) (lf 123155906297886) (lf 1007679) (lf 1007679)) (node (lf 104576584825608356753915930) (lf 139654889193596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1139548161054572732) (lf 90163174998028) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1351843) (lf 7084252369413516525592) (lf 1351843) (lf 1351843)) (node (lf 12953559225) (lf 8264952088618760306734) (lf 12953559225) (lf 12953559225)) (node (lf 942115) (lf 85222083657748) (lf 942115) (lf 942115)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 9076861061328427384936) (lf 7158066364012550996100)) (node (lf 61026184060967) (lf 6715326497336932417564) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 7896107283534492270646) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 1130538758749208632) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516071190675) (lf 107212987547678) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 8855392030659290234956) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 828752495148040200) (lf 16577880275) (lf 16577880275))) (node (node (lf 12416393365) (lf 963880284506996808) (lf 12416393365) (lf 12416393365)) (node (lf 2056363) (lf 7896017206044386557996) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 8254783496) (lf 1810525) (lf 1810525)) (node (lf 8523620417) (lf 118753161773070) (lf 8523620417) (lf 8523620417))) (node (node (lf 3691372583) (lf 8264916047727113371672) (lf 3691372583) (lf 3691372583)) (node (lf 97926681115943859833552900) (lf 109962840309806) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 891797948437413910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 9076861023945032040484) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 4362477615) (lf 783712102304301084) (lf 4362477615) (lf 4362477615)) (node (lf 5839167571) (lf 138550679928886) (lf 5839167571) (lf 5839167571)) (node (lf 130307497500845) (lf 1130533262130511942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309060) (lf 1080958476085649452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 98966650126366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1080981565829988430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1135041812513849524) (lf 108856349163528) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164980977407000588) (lf 117660831105102) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685058221) (lf 7896107278036934131756) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 134150821412872) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 8560117993903508357140) (lf 3547567) (lf 3547567))) (node (node (lf 3288653833) (lf 8855247886883911794712) (lf 3288653833) (lf 3288653833)) (node (lf 127008023060679) (lf 8855401021365870575662) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 1062939682415673380) (lf 15906676901) (lf 15906676901)) (node (lf 3473729) (lf 972885277557686320) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 16308920467) (lf 7896071240443822080028) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400632900) (lf 9298113881832055013440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140203907735783) (lf 1108013062084804712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615985488019) (lf 11677491246) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288719541) (lf 109961766567966) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691760790363645214744) (lf 9372026969911710318676) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1144050111280365750) (lf 1062957271447273480) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302681) (lf 15033720928) (lf 1302681) (lf 1302681)) (node (lf 8523341855) (lf 8855392013067104190508) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 130852286480396) (lf 17114587351) (lf 17114587351)) (node (lf 3277079) (lf 1071939182068629526) (lf 3277079) (lf 3277079))) (node (node (lf 1400875) (lf 8855301930079440338968) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 864790089736650804) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 1098969578946330662) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 1108015258624950320) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3178841) (lf 8707836089169320017990) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 117657945423896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59929625468997) (lf 9371909858729212428340) (lf 59929625468997) (lf 59929625468997)) (node (lf 7315742795) (lf 138005219033136) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 900827138327379996) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 9371900838335818137628) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 9298122893429356281928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584194609) (lf 747678904554258440) (lf 7584194609) (lf 7584194609))) (node (node (lf 48932092846101) (lf 1144014371850010678) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548467) (lf 138549069316126) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 10401988616) (lf 2056413) (lf 2056413)) (node (lf 8523800687) (lf 101158828245004) (lf 8523800687) (lf 8523800687))) (node (node (lf 1351717) (lf 85772107743256) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 7822239238048180518958) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1130512368053829652) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 972867685371478052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 91277957943850287122169894) (lf 8264852999531353325596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101173961) (lf 963870381587415094) (lf 15101173961) (lf 15101173961)) (node (lf 139104396091627) (lf 1130522266879852612) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516071190661) (lf 1134996726899245086) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 8264916051025648255006) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215052822) (lf 123158993305676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329169461) (lf 1062939679260966920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878684850667668) (lf 1144024269602144328) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575901) (lf 9371756731943835041836) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 107762541953032) (lf 6510321693) (lf 6510321693)) (node (lf 7584096321) (lf 1071975465952673806) (lf 7584096321) (lf 7584096321))) (node (node (lf 127005338427527) (lf 6715398552731947221016) (lf 127005338427527) (lf 127005338427527)) (node (lf 125908377247941) (lf 8265060175009817395246) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1044920335768289302) (lf 7047258181) (lf 7047258181)) (node (lf 3473717) (lf 1044926379994775590) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617434119) (lf 3309943) (lf 2617434119) (lf 2617434119)) (node (lf 7583703085) (lf 8855220867485170778140) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 7822338327135587500096) (lf 16309199059) (lf 16309199059)) (node (lf 8855504637150434525356) (lf 1044953871208480856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 30238650343447) (lf 13087637548) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 819741998834958366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 1135030259721961550) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 130849266073608) (lf 2023543) (lf 2023543))) (node (node (lf 990895282651873428) (lf 138549404860494) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091053) (lf 7822338316140471222316) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 10401988620) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8781695095570539806740) (lf 3326217) (lf 3326217))) (node (node (lf 7046750217) (lf 7527091320773662916632) (lf 7046750217) (lf 7046750217)) (node (lf 1035937878814244998) (lf 123156980039726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003074085041038983332) (lf 828753601303609382) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178821) (lf 1044943972181000240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 42333143932933) (lf 783715955561054232) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 8855446067257749012544) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203773452463) (lf 1130537662727225452) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118209782210711) (lf 1144009973803499566) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 112160789856286) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311441764553) (lf 131955757547606) (lf 119311441764553) (lf 119311441764553)) (node (lf 1024123) (lf 1062958370958917640) (lf 1024123) (lf 1024123))) (node (node (lf 1286297) (lf 16107044931) (lf 1286297) (lf 1286297)) (node (lf 17114341567) (lf 8855401020266358947884) (lf 17114341567) (lf 17114341567)) (node (lf 6510338137) (lf 90170355646478) (lf 6510338137) (lf 6510338137)) (node (lf 3391773) (lf 8560117995003019984918) (lf 3391773) (lf 3391773))) (node (node (lf 15772000427) (lf 7822320290746845429784) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 105565196386356) (lf 14564270279) (lf 14564270279)) (node (lf 16040911047) (lf 138001057775664) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 8560181064089500958776) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3342681) (lf 8781695123058330501190) (lf 1138823)) (node (lf 1062952877763674276) (lf 9371954879332323426328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 9371954894725486215220) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 1130522266074546232) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 10940022812) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002839869819446395028) (lf 9371909845535072895004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834291348) (lf 131954818023496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175194345) (lf 738672804676943880) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573028832560988180) (lf 1008911880586788928) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564851) (lf 7527055302971760164908) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 85222217662472) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 1108015258624950284) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 125906229502117) (lf 8264852997332330070040) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 9371765740242601426990) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1130534358286712852) (lf 1990887) (lf 1990887)) (node (lf 3506477) (lf 1098968476816900132) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 7527046286976412385308) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843405) (lf 116560447045686) (lf 1843405) (lf 1843405)) (node (lf 130307900154029) (lf 1071964473856475204) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108525670533) (lf 810742501865848876) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 783713201815928862) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 138552156323916) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664576181) (lf 891803990382395400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1286299) (lf 1080976073842098252) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 100067101294636) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 118757658394632) (lf 8389369933) (lf 8389369933)) (node (lf 3219847) (lf 7969669061156398088212) (lf 3219847) (lf 3219847))) (node (node (lf 1035923583015338118) (lf 7895990173451506008088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412634141899923931268) (lf 1008901980485697582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 7969876236634862157862) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 810733700068573212) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 9298077853035035983936) (lf 16309182611) (lf 16309182611)) (node (lf 1957999) (lf 1130537661385048152) (lf 1957999) (lf 1957999))) (node (node (lf 47830836371475) (lf 1144021519279570988) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772813337) (lf 100066161770526) (lf 31339772813337) (lf 31339772813337)) (node (lf 48934106505241) (lf 16912449614) (lf 48934106505241) (lf 48934106505241)) (node (lf 13798700558169410289718) (lf 891813885987192840) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10551960965571011592206) (lf 14227767363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 91269867290636) (lf 6510338079) (lf 6510338079)) (node (lf 3162383) (lf 7969732112650693017622) (lf 3162383) (lf 3162383))) (node (node (lf 3825508361) (lf 8264961083723387158552) (lf 3825508361) (lf 3825508361)) (node (lf 48933166964805) (lf 9298239972726016966702) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 891803996086911014) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 1044953867785797680) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9887797121270128132100) (lf 918841536568459288) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93089501971846011145191444) (lf 7822338307344378200092) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 117112149942421) (lf 9372026958916594040896) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144046262788374702) (lf 1130538762373087342) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 7896026202252887867526) (lf 12080930868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105565532897432) (lf 7896161313535881281566) (lf 105565532897432) (lf 105565532897432)) (node (lf 8265118743802991411352) (lf 9372081014206750490710) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 2056435) (lf 1062968266563715080) (lf 2056435) (lf 2056435))) (node (node (lf 1581209) (lf 16912769148) (lf 1581209) (lf 1581209)) (node (lf 12819226783) (lf 123156845821996) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 16844718094) (lf 15101305049) (lf 15101305049)) (node (lf 3522845) (lf 8781623039076013375510) (lf 3522845) (lf 3522845))) (node (node (lf 1417261) (lf 7896125281440327368728) (lf 1417261) (lf 1417261)) (node (lf 15638012101) (lf 8855355988668131672116) (lf 15638012101) (lf 15638012101)) (node (lf 15503777959) (lf 138001997414448) (lf 15503777959) (lf 15503777959)) (node (lf 3408207) (lf 8707908139066776682552) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 9003056061838852423768) (lf 1204363)) (node (lf 1433647) (lf 9372080980121890029592) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9372080995515052818484) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792478797) (lf 1062950675384467512) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 46732801155093) (lf 1144021518205829148) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772796967) (lf 131951865233436) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106488855) (lf 1008918473160114252) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 891795194289242120) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094462613) (lf 13087801408) (lf 101715094462613) (lf 101715094462613)) (node (lf 1466539) (lf 95669054717996) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 91269867290632) (lf 1728667) (lf 1728667)) (node (lf 8523849825) (lf 90163174998030) (lf 8523849825) (lf 8523849825))) (node (node (lf 1026915284114751620) (lf 7084324427007554584600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681115943860034904130) (lf 900815588220796974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 1130494776001740822) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 8707691955289546227748) (lf 3506479) (lf 3506479)))) (node (node (node (lf 107763146588293) (lf 3285391) (lf 107763146588293) (lf 107763146588293)) (node (lf 1071961176664260774) (lf 94568469331996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1974473) (lf 8855446061760190873654) (lf 1974473) (lf 1974473)) (node (lf 139104396091565) (lf 972886381565771846) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822122132367603810436) (lf 918828892922937388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 7084360459103108497438) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 1080980466318344270) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664330421) (lf 1071947978161569800) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 8855301941074556616748) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 129752774836232) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 828743699055116308) (lf 3326211) (lf 3326211))) (node (node (lf 3825524773) (lf 7527082313574408159256) (lf 3825524773) (lf 3825524773)) (node (lf 47834058006599) (lf 8855392014166615818286) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 828752501791981604) (lf 15638241477) (lf 15638241477)) (node (lf 3522875) (lf 972878680487821360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4899151881) (lf 3539325) (lf 4899151881) (lf 4899151881)) (node (lf 12148170899) (lf 9371756723147742019612) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 12885540928) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856700463) (lf 1071984265065775208) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615582834835) (lf 918841538044854318) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362543157) (lf 8855301933377975222302) (lf 4362543157) (lf 4362543157)) (node (lf 53332287234073) (lf 9298167936022699835476) (lf 53332287234073) (lf 53332287234073)) (node (lf 140204310323415) (lf 1071957873766367240) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579351) (lf 14362632278) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 1008900880974069804) (lf 4228309023) (lf 4228309023)) (node (lf 6375989279) (lf 107762541953036) (lf 6375989279) (lf 6375989279)) (node (lf 3178773) (lf 9076545764274534137878) (lf 3178773) (lf 3178773))) (node (node (lf 7046897713) (lf 864774696573861912) (lf 7046897713) (lf 7046897713)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 1062940781927301158) (lf 7986798663) (lf 7986798663)) (node (lf 3227975) (lf 1071984262045827120) (lf 3227975) (lf 3227975)))) (node (node (node (lf 43433863667727) (lf 954870333587488792) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 9298077833243826683932) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 8265060189303468556360) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 90162369511432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 1144013272338382900) (lf 13745439023113) (lf 13745439023113)) (node (lf 499755) (lf 8265105202209998159902) (lf 499755) (lf 499755)) (node (lf 778333) (lf 139653010145376) (lf 778333) (lf 778333)) (node (lf 114852565098911132447113276) (lf 1071984262045827080) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 17046683715) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 138550008840236) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 130852286480398) (lf 876645) (lf 876645)) (node (lf 3473695) (lf 9076861016248450646038) (lf 3473695) (lf 3473695))) (node (node (lf 26941055082509) (lf 10201186328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1080962874132250676) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 138004279394352) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375445) (lf 8707755023276515573828) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155655) (lf 3408215) (lf 8707908145663846449220) (lf 155655)) (node (lf 90673421238059478307651620) (lf 9371900836136794882072) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1053954476615417994) (lf 9371900851529957670964) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131957033582792) (lf 134150821412912) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 10134659219) (lf 783712100156727324) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 8265096193911231774748) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584210993) (lf 118753161494536) (lf 7584210993) (lf 7584210993))) (node (node (lf 48932092846103) (lf 12214362166) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 9371954882630858309662) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 10402881544) (lf 1827037) (lf 1827037)) (node (lf 1139548160517701820) (lf 828752495148040204) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1368227) (lf 7526974227183351070744) (lf 1368227) (lf 1368227)) (node (lf 106115624304824) (lf 98967723868206) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 137998641790996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 828752495148138532) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3473761) (lf 9076870070726705397868) (lf 1089541)) (node (lf 61026184060943) (lf 7084261378811794538524) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920488879339946054) (lf 109963377180726) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110016382146554406048989228) (lf 891820488761327684) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235091) (lf 10940039198) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855638) (lf 7527046288075924013086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 116561923440716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880243) (lf 891802890870751240) (lf 16577880243) (lf 16577880243))) (node (node (lf 14563877013) (lf 13422362691) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150015983770) (lf 8264952087519248678956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321749) (lf 16844718088) (lf 6510321749) (lf 6510321749)) (node (lf 8389533793) (lf 972886377069330446) (lf 8389533793) (lf 8389533793))) (node (node (lf 88859811120685952352403462) (lf 8855211858086892765208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747322053) (lf 9298059828740921819182) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 972859988789911574) (lf 1876069) (lf 1876069)) (node (lf 3375413) (lf 828753594659766310) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764803079) (lf 3211639) (lf 4764803079) (lf 4764803079)) (node (lf 7583703087) (lf 7822203199355556839452) (lf 7583703087) (lf 7583703087)) (node (lf 5704933395) (lf 139650191573046) (lf 5704933395) (lf 5704933395)) (node (lf 139104127393965) (lf 1130534361642156102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1237015) (lf 1080971124496269356) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 14362001486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1103514964915290292) (lf 118753161773064) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164998020038606868) (lf 131948912164931) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058205) (lf 8265042159511796252716) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 138005084798984) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 9076626827968315326484) (lf 3178761) (lf 3178761))) (node (node (lf 7046832167) (lf 98966247473176) (lf 7046832167) (lf 7046832167)) (node (lf 127008023044231) (lf 117659421818926) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 1044942872669356080) (lf 3506497) (lf 3506497)))) (node (node (node (lf 111062084173963) (lf 3539327) (lf 111062084173963) (lf 111062084173963)) (node (lf 8929043885775664726162) (lf 8265006121918684200988) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 8265105220901695832128) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192058031) (lf 1130538761970434152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118208171532435) (lf 13087653934) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107974297) (lf 918821190637289502) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691792317210438467608) (lf 138552693194836) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1144050111280234678) (lf 1098986069003108360) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 12953313433) (lf 15033172035) (lf 12953313433) (lf 12953313433)) (node (lf 12953575607) (lf 116559775957036) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 138004682096652) (lf 14967038111) (lf 14967038111)) (node (lf 3408153) (lf 1098960780235505686) (lf 3408153) (lf 3408153))) (node (node (lf 3154485291) (lf 105563317338136) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 7896071253637961613364) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257863) (lf 1130537658029604902) (lf 15638257863) (lf 15638257863)) (node (lf 3375437) (lf 7305793459875714990136) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 8781623065464292442182) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 8855446045267516456984) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 8855446060660679245876) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 918841536836894748) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 8265105201110486532124) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 9371909869724328706120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584161841) (lf 81367081844744) (lf 7584161841) (lf 7584161841))) (node (node (lf 48932092846089) (lf 918841539252813888) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548459) (lf 139648580960286) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 16844439560) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 108856349163532) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3557138469) (lf 9371648634557661675544) (lf 3557138469) (lf 3557138469)) (node (lf 680003) (lf 7896026214343152943150) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 972858891627593748) (lf 1876163) (lf 1876163)) (node (lf 3457321) (lf 1044925280483147812) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122169870) (lf 8855148809891132719132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16174915785) (lf 1008906378532208694) (lf 16174915785) (lf 16174915785)) (node (lf 132507057873069) (lf 1044942876092203076) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108257235077) (lf 783720896249823267) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 8855211861385427648542) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038389123694614) (lf 9298167931624653324364) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13724936101522781798484) (lf 91262686642184) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269787) (lf 954875282128011340) (lf 1269787) (lf 1269787)) (node (lf 8389140541) (lf 7084369473998944649260) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 138001863180296) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 1108015258624950286) (lf 3162371) (lf 3162371))) (node (node (lf 127005875298439) (lf 7084333434206809341976) (lf 127005875298439) (lf 127005875298439)) (node (lf 125908377182341) (lf 8855355985369596788782) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 1130531059885998102) (lf 7047258149) (lf 7047258149)) (node (lf 3506485) (lf 1062940778772693030) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446957) (lf 95667980976156) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7896125303430559924288) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368015970476) (lf 1130531064315183192) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 47830836387863) (lf 1135014320024813612) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 7822239229252087496734) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 1144037459110920270) (lf 48934106603545) (lf 48934106603545)) (node (lf 69826975162423) (lf 134148203610120) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1302559) (lf 139651063988302) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 7896125292435443646508) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 16844439564) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 9076861015148939018260) (lf 3178765) (lf 3178765))) (node (node (lf 3825606693) (lf 819738700300075032) (lf 3825606693) (lf 3825606693)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1130504672680280102) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 1062958370958917680) (lf 3195205) (lf 3195205)))) (node (node (node (lf 42334217805837) (lf 878297595049787416) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 7527172387765978988572) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 123158187999296) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144046262788374758) (lf 1108015261108060268) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 6715326495144419672198) (lf 900827139937992756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105565532897460) (lf 9298077834343338311710) (lf 105565532897460) (lf 105565532897460)) (node (lf 119311441764505) (lf 9298239994716249522262) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040507) (lf 1071965570347876360) (lf 1040507) (lf 1040507))) (node (node (lf 12953297049) (lf 16107724912) (lf 12953297049) (lf 12953297049)) (node (lf 12819292335) (lf 117659287601196) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348696) (lf 91269867290638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 7969885235038023893014) (lf 3440925) (lf 3440925))) (node (node (lf 11745452171) (lf 109961363914776) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 109963242962996) (lf 15638012103) (lf 15638012103)) (node (lf 16040911015) (lf 107762541953072) (lf 16040911015) (lf 16040911015)) (node (lf 3490125) (lf 8560262128882793775160) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 9076861042636729712710) (lf 1204359)) (node (lf 129753983303844) (lf 131951596797976) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758980293) (lf 131953475846196) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 1044936279022436408) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 10469531676) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 8855446047466539712540) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367)) (node (lf 16175177961) (lf 747680004065902600) (lf 16175177961) (lf 16175177961))) (node (node (lf 10330573028832560988168) (lf 12885426211) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564843) (lf 783720898397323308) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 137998775795720) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 747680004065902606) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 125906229436549) (lf 86871619387416) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 8265006131814288850990) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 1130538756333289492) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 1107975676205858852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 130853629149350) (lf 7895981168451274506268) (lf 130853629149350) (lf 130853629149350)) (node (lf 1974477) (lf 8265105215404137693238) (lf 1974477) (lf 1974477)) (node (lf 139104396091621) (lf 1130534361507938372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136348821) (lf 878300894926897196) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 7895990176750040891422) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 139651667968076) (lf 135804250415255) (lf 135804250415255)) (node (lf 134706483601589) (lf 972868784883023880) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302683) (lf 13691543628) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 7822284272944942678060) (lf 4094009373) (lf 4094009373)) (node (lf 6241755165) (lf 138003205521416) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 738671705970737172) (lf 3260675) (lf 3260675))) (node (node (lf 1035927981061849222) (lf 8264925054926368129048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412670170696942895236) (lf 11677581358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130494776941264932) (lf 6778560549) (lf 6778560549)) (node (lf 3359035) (lf 8560262118987189125158) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 963875879145553984) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856929871) (lf 1130538760896692312) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 864777995108745246) (lf 4362543159) (lf 4362543159)) (node (lf 53332287332425) (lf 17046683726) (lf 53332287332425) (lf 53332287332425)) (node (lf 113039213249465437307715638) (lf 972878680487821320) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10551960982613777399830) (lf 14228676692) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 9298077842039919706156) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 10402267148) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 747680004737122326) (lf 3211535) (lf 3211535))) (node (node (lf 7046897701) (lf 8855256894083166552088) (lf 7046897701) (lf 7046897701)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1130512369261789222) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 1062968266563715120) (lf 3342661) (lf 3342661)))) (node (node (node (lf 43432789794827) (lf 83568118751256) (lf 43432789794827) (lf 43432789794827)) (node (lf 93091568025198314593337380) (lf 8265060165114212745244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319253) (lf 138551351017536) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144046262788341934) (lf 1130538762775740532) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7896026205551489900678) (lf 12080144436) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105565532881048) (lf 8265096195010743402526) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627905638552) (lf 131956428636256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2056427) (lf 1071975465952673800) (lf 2056427) (lf 2056427))) (node (node (lf 1843353) (lf 16912449603) (lf 1843353) (lf 1843353)) (node (lf 17114325167) (lf 9298167914032467279916) (lf 17114325167) (lf 17114325167)) (node (lf 1843421) (lf 101165472088078) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 9002983967960930648086) (lf 3359007) (lf 3359007))) (node (node (lf 26941055131685) (lf 112160387203096) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 112162266251316) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 118757658394672) (lf 1908841) (lf 1908841)) (node (lf 3457359) (lf 9076861034940148318264) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 8781713147352444665944) (lf 1335435)) (node (lf 26941189349415) (lf 6346391615862070296604) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464516) (lf 864791189248278582) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727060930637) (lf 1130533261190987832) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 9298239962830412316700) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254295) (lf 13690847308) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896691) (lf 972859988789870600) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393367) (lf 1144019866924638272) (lf 12416393367) (lf 12416393367)) (node (lf 1466523) (lf 6715425585324827770924) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 137999849668616) (lf 2056395) (lf 2056395)) (node (lf 8523849793) (lf 1044925280483049486) (lf 8523849793) (lf 8523849793))) (node (node (lf 1026919682161262724) (lf 7527046284777389129752) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926090784102505085681668) (lf 7822320302841473335342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 85222217875478) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 8707755005684329529380) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 3288719405) (lf 6641611578635998052380) (lf 3288719405) (lf 3288719405)) (node (lf 1974497) (lf 123157516910646) (lf 1974497) (lf 1974497)) (node (lf 132507057627309) (lf 1130522267014070342) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957885309074) (lf 918841537910636588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505322663) (lf 810734799580200990) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 14227767374) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 1098969576328445960) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 33537050976269) (lf 1144026463994478659) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953559213) (lf 105564659515436) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 138004547862536) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 972858889278455828) (lf 3449251) (lf 3449251))) (node (node (lf 2617548809) (lf 810731501045317656) (lf 2617548809) (lf 2617548809)) (node (lf 98531217785703672605851654) (lf 116559910174766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 1044936275599491120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3359103) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 8264961085922410414108) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 7896161332227578953792) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438094895) (lf 1130534363923857512) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 100615582834823) (lf 954858784151855150) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 105563719991326) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210438565960) (lf 9371954912317672259668) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204310323383) (lf 891820483057057800) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 999903581552459926) (lf 14362001475) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341879) (lf 1080958476085739564) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 127553751547916) (lf 8523603999) (lf 8523603999)) (node (lf 3195157) (lf 828744798566744086) (lf 3195157) (lf 3195157))) (node (node (lf 7046832137) (lf 7822284261949826400280) (lf 7046832137) (lf 7046832137)) (node (lf 57729259986953) (lf 8855256909476329340980) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130533259983028262) (lf 7986798631) (lf 7986798631)) (node (lf 3260743) (lf 1099005860212703280) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9961448981879698046982) (lf 10939990040) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 99517816152213) (lf 9371864809538799108124) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 112163608428616) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211053) (lf 91262015356936) (lf 7584211053) (lf 7584211053))) (node (node (lf 31337759301653) (lf 864791188510081078) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007677) (lf 8855401012569777553438) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 138554572243056) (lf 1007709) (lf 1007709)) (node (lf 139104664527037) (lf 1108015258624950280) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 319523) (lf 17047249022) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 139649520484396) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 138004682096654) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 747687701318516772) (lf 3490079) (lf 3490079))) (node (node (lf 59926672416805) (lf 1143997876692172824) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 12080234548) (lf 5302231115) (lf 5302231115)) (node (lf 1080992019110461640) (lf 129752774836272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391829) (lf 9002902928456405270596) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p30062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19f42fd50dd806643728a8c5ed0799453e3078648a0670dbc81947738ee60c2441487baa29b1a142fd478d8f7e1e328a5c2ad064d41ae0c382c120d545263a4805ea28f042c02f47d98fb221443a380fd00bd45160c382b30be606ca8a1c7d910a21d1c02f50ff830e43fa86cc5f121b11ffe42c87fea1bb0e242d690dca07740ec1c0514187164502869c5f3056612d2046d0b50a46023422b4487890e434a1d1c389074506e60298187058206e289ec1872279450624e83c0a27f11fc27d5057830e0acc82b513d8562415a876d0ed0ffd43fe2f990fea27718442915081872617d4840513980ae418a89bc70d1a0144d6041810101b5442e25d910a88e311c429144bd8726015425e83cea267187435751318a7e123a897c4d7140520e64298838a1d716d423186b08eab21443aa4627840216c42078626890316f424090ea8f6f21843db8308a203179c880512d8106040422f803301452d5e37d8b56a257109488f9126a25316e430786910c99449e2ed8425077d44962cd86728f17061c82b44958f160202248c4910a1212522bfc57f0da9448e19f8212876f0e441db5121877e447e040911d8eb21f7288dc58b0ce544662f28600a22f146428984bea22b0c7411951138c0216940f886630471444618782328ec721443b1510f823e0ad417a47cf8f9e117c429880f09d1189e3058626a21b165c2cc8024a20316f4880510b8972148a884c04721d120be3518326857f0ae415f83268fab214c41785868daf17741c582cb094a1f8436b881f109906de0c381b68e771cec3ea51078bce0fac2de8604a20b0a2c36351038c1e1932880c3eb0bfd43fe15981b6a1fb0e2401683a2a1f7183c339508b823a422a87cc6910bc619ca875c39121d543de3b68778a1eb07c419350f3805a131a875c03921d543c62f49096a1df141440c90ed90b2208c2b750eb87ee0eda874c38b0bba126c1e050e78016005c09384810179439682c87da898f0e242da845d074513162628511098d41b602b906ca1c713bc870c44b0985437e34f85c70b49437622f83a28f0f0e443c342cb8bba12941e0415d82ba4332164c2c9062a0b2a424c5bb0c091e2e3c5875990921d6286dc00f001603ba3b2c00b01e10f261c983c8853320f43b2429585320c3414a505780ae415a86cc4b307911b4e2c386d3105e214c42346cb87ea16f42ff40f78a1a141c1b9871481e703dc00b80f28d8b021c05d46538d961634362464f8ca6162c3274793907e1e4a86bc1e7045d43562e581a0a1a711d429150d18d3e1b0a867c36f0585433604380f0a093170c8244867810e0302375c69f0d8d1b9e37385950dd506e62f981b88f7b219c18487cb0f791ece42787b2a1971134354484190a62102864c18903d60092863c5e1077f0e2c1df50c5871601441e04843907a210a861c25b064d430601c80bca17f061c2f785a48f4721243d150bd83d208ca400c84f100142ee2f1860087430e241d050b990a21f6285bc5e30bfd42d637a86a10a4542ce35e8704a163021c05e50af87fe14a420947178ad20de438b50ad8de615943708714a1571c4c159823aa15304cc1ae80cd02ad429e099836100fa0562852c6b90d661692851c6f306da1c5a255c4ab0e7f1cfc3bd50a18e3633f2383c5450e0d031637887050e0e1a7c2e085a4817f02fc00780c48e6b00e41d9473380121cd4399509f8c2a101a3b4c84f0ed142761bb8718a13716f41d850998b7e180a84bc187056206da84ac3730e25424e24184f6890b11cc2428522a123098c193508f87260fbc2f383cea11b096c1624811803a03c239cc73910221392845c08701e91c66379871887970e4c1e5504f8722061401d80249aff112c291484587d6420a003c1e9042500060038001209d1d7e429875e8e771cec4224d7d9afe35f429150898b9600ec1da5087903e1f52827c0a3209e139225ac69f0dd10f2e25a83ed079542161f790838bce0f32840c4b507da0f3a4f6c45f13d9019e09d8066a0ff20f4408507d87260f2a1e6c393079941b61c9906ca0f715542ae8b5c8eef0da41c340af815e1dda83cc42920ef1d043be50758aca41ce3798716a0e3183c337506f8de606e42f785f30e3141b62fa83cca0d717cc0db40b5810e03ba057c861104102ae05a80ab0049029e05380af004941a60f48238a0cf14fc2465065859e0e1a1e8c39307a1418e1c985f507a141862258492a0bf1f443a9c8490ea51fce43087f28ec320f43b0505d8d3e1b02827d04f0ebd416e3788706a0b3214c3e750578bea06da404c821100b218440247f78eda208a3a0c7410fed1e4642c87908e7f1cfc40450558a8a107a829c33f207941463e7904f90a6203a826c7ab109e1dba389c6f30e25412e3e7885310694126307864aa08f07a411a46098bca17fa303c6070b121822822c5890b1619ba821c74310b54106166831d047940fe0c4818b064d40f60f48218a0771f0c3b6c8590ed91ea642c87a8a0730e541cb8522a06f1114255503584fa20b2819c25b105b07a41a283268f9304c429c81468f0f171c1db467790a21e1a33ac6750b2619da3a2c7450f911e7e3a2879e8e631cc441685868f3720fc3cd479790c21e5a818c44b091d215e42c8856a05f1f04816c8610eed1dfe414877e90bf218442f502b868a0852814c5510aaa2bca3a1c7430ee5) (ReplayFast.packedGroup 6 0x478631c91df8c5e16928e8c53d069a158c1b9905b0e2a41cc31991d0a3af0d348eb51dd83d20ddc11c51db8b860eda8ecc7b30ef5475e29e91bea3ab171c1da51d38bde06ca8e8c5eb0189473e0df8faca39b06a411951cb8eea200a0adc55d00fa056a8e4c2130b8a067a8e3c44b098147160d282a4a3870ffc21551c18f361ed28dfc63d20b541de31f821890cb41dc21547bd8dde1b4412b87bc8ff317c41e444a380fa1574377865f08561fd43fc87410f721e04432815b09461c3a8dec097028d46ee18b8214a373325426d8ce0953f189454f47bd8f7a1c3a8dbc369047111be2378522a36b09b410651b3866214bc037809f029546c62f481b28f3f1e7c3fc51af8fda1dc28d6c5c9033546ae2038522a3531fb420a47678eda1d9a8d3d04d04f53d6601b81989d3b16fc0cd4e9780aa41f2026cf59009a01440278e96809b3d6475a804d1d393d660218045008e3d628d2c08904cd465e8cb8326a3470de42b48714a333158c38a51938d2a180a8c6c463159144961fb8604a04b166c3634fe58b2a44927d2c02b07c645e277fc5cb23191b2e34a86ca9cdf3bfc7378fe52332464c81281d123463e92819c0372065468e2df90baa343002c0cf519f8d46099a84bc053212d467601b85c9051a067a403c807094d0ee62e5803b0771466e1f683cca3333f9473791990d2a40928ccc1df1dfd465e30b81f2a32b166c2c586c6a31f021c14380c0a31b00ec1db51438af213d2244c0390911423e2de9196a06716fc810c287033d211602b8844a02f01548414ff787ea180a7a7c4030c3139c612d82c69cdf39bc8c990251ce23d3a7ddc5e91efb16fc3024f4fa3264094013800b1dfe3f940e281db03a23eec7fb8fa50bd243c401b85bf036e3df47a7829b008603f4041805f0e8e1d8c06d8497211e405c24e902107f21812813c3f90c0d3c562f383f10c0939be8138eff1e2a39bc8ca8e719ce23e942df83d31dfe3f940e28fbb1e5f17a43024e71a31a3bfa737ceff1e5e464c812918f1dfe39c473785bf033e46647be914300a640ca8ccceff020603f47fb82871e9d3cbe77f8f2f202e465477f918f1dfe39c47378fe5038a3eec02b9032a32f0fac1da5193a3263bfa8c8c5f503693cbe77f91911e5d4656812919383be3f928c8c029224f0104893518f9f4a46360e88fe4a2873eec0e28fe4a24f450c893518b881211028c4c4970785461e2e4819ea30b17a4424518384b60dbc16351818b120f328bfc345207945f60589030a2f716fc0ce517988be0e8a819c5e90b7e06dc0da819f206606728bbc5cb033d45d618b82188e73172c0ce447d8e721f7a238c47d08e145060279140a2e7053c0bd5171881219228b7c367070d45b63dc8822a23f012c8938227223d45ae12d828ea2d317cc0da516784c6432a8b2c1f10b49458e24f86d4a2c3164c324504ba09617ea82fc5b100c200c4100807520be0e828afca1709a633b28aec14f22b715ac0bd511d8bc616e43488600a1cb16e430050df88be040427250dd8b764462859c373064d42ae83f87dea08343a424d9040a0df14f438050418fbe41fc2734f858516122a612c7bb0ed51f3e3e787ca95c714ec2464ac98b6a0e8a430c86115c60334612486181a2033c56448599f1a127c7cb44958bc2088c24a4853810244741e148518bca1812427cf81038e3e1a2bdc57b07411e1e87283c0891312243c3484b8ad2057a202c40500cd20fe1b79040907b024439948318baa0efa414c5c30769207e7c781c31f09125624a81a6903b1d8400443cf8bea0f3a40dc5e7079d023681c808c90330dcc85546d7809e1b5a313c18720dd057634086268237046c0ae48178722437a165c38b05951fbe37890b2828f04c40a341538266054a0acc13302b11bf637686fc832305f40c84149826205220a5c1310295050e0988142828b04c40a2439d87120e721cfc389073d0e961c483a482b704cc0ad41578266055a0aac13302a9069e0bf81a687830e2c1e0470f8dde1c3a1e1c38b07851f2e1f090dc8f031f2c3c047758f961dd23dfc8290fdd1cf63df873c8e9b1efc3a64813903e204a3f0c81f0fc11d6e40f875a8fdb20fc3f6478f907e1e3a3d5c84f0f551ee642c87b88e6f216439b47e990b21fa23ddc8610f751ec643087b08ff720f4425475190a61d42200c85108011cbe428872e8b0f20c42c34505903a14123f2c81b0a091eee40b85048f73206428244498ff61122200c7e508010c263dd83088e6f1ee418440098e6e0022397c72f00111cf639e8008a2b3166c32551578bda0f22893c04b224d44261ee9108a1ab061486a50cb8dea432a863c051218d427e1ca909e8e0f1bc438350a78aba429a39ac3910e690f2e02a83caa1370e4484d50998bd24262354c6f50d5107ce0c481f28e231bcc38847158de61c520dac187036906ce0c381b2880f0e54203414d826a05320d0c1850341067e0c2819e833706140cd419d830a06720d8c18703610ece1c883b287730e441dc46198dee1862382c6f10e091c0e37887028e031bc438043cf87260f3a133c18b04cd115e1cb8456833306140cc415f826e057a384c6f10e110ed61c883b487630e441d8506b80a641aa25ec5f1097943c602990f0a15b0dcc85647178de61c5a844c3912111455618e83170589086e15a84b4842f085c187821aa2a7)) (q (ReplayFast.packedGroup 6 0x16ce0e98d388803228418883230432230c684409391420c441918219113e22cc68384cb1a1208040138521025e04d4287813701260e641c485b1081e107c45d8a35154e15e45a88d0d0aaa14b42b780611aee208403a83d30e9e1d4c8a887d11a620e942d9872f088e1eec30684210801024e18883230432227c45988a11a1208040138b591a5a06340be803907e6344404a83f322a234c41c585b31a1a018404945b3809634320c8c1d31a721a5481340958b66063410081911b6a074c13985ef1a7221246a240939a220c4418f87830f0a1cbc3a9808300e2345404a8091012604844d0899b08fe0a5a5a6c48d08be2d325a9c5bb0bfd228645088b303be357c2f18d5f113e004400983110646086418c81c503a2076c6aa8d531ab606d42df8d98914322cc44f8311064608646b288a116a6077c6bd4b5383be2d4c717803b1af307446e14b5387b235da450c8a103be3902450c5210a1e17b41e683d307d2107c45082011af235ec207868b087a2d4a450cd77114135b6048872e9acb07446b246cb8bc61b2a6b2cd651b6a080444f83110646086429081390a1e147409d904f006e16fc20f81db1ada48cc24981c51ba236046f2840f1b7b118c5a64d6d838a37326b2c1db1166178c100889f0022004c188832304320c640da8d6d0b7e35946ccc59b222535de207905e9adb0c4419182190a2e14746de90f121fe36646e38695204e3704261849f16dd35962f18013027204ec82785bf217e358c6bb8e0f081e417c1e986049ac70c7c28e90ff1ac5356e18f851d1aa6357c6ad85bf0bd243fc6b2483b9076421c1d04d658b4a358e91986a896b334b401d8d1891670c8c18c823911652d2e15890da916722cc5a58d191b6a077c0da85e91b852d2e4598db503a2074c0da85e91a7122ce18883230432148409c850f0276413c20f88b31c6a359420788c384022d5245ec5e9036922ce2878521027604e4827841f06220c8c10c88b31a1207146aa81b50bd2077c6af48b3840222cc2078b1511ba2c5428b8319036a17cc38c8b590cbe2d2a459cd2d038a37440da85e91143077c717489f86220c8c10c88c1113e0c441918219063222f446182391a9a04e409d88b3114239a41128ddd030e00942cb81b4914322cc09c813b11ba061c0128391114135366a690e91ac5230e45e889f06220c8c10c852102720c64287813b083e0e440128187046a23744598d4d1186358a6a6c1fd0402371246ec8dd044e088c6f048dd8a42145c287851d1ade08946be48bd913e0c4419182190a4204e418c850f027637fc6ab8e031b7222f4101841f072200940c382351b9222cc1148d72913f0c4419182190a4204e4287813b113e37fc6ab88dd1b7222f420f8391004a061c6e485990b2207046fd86951fed22f66dc8203027204ec45e840f1bde0e4401281871b9223ae0df8d2291bb0c4419182191181230e6aa8d4d1aa6088c0ff88b2918304e409d88c0913f48d41888323043236fc09c813b113e07fc1008d53030a0094100813b027207fc6a9904f0a1e148420f8d5506460c641198d4d1186088c31288dc9187355419183110632143c1198d4d0446416c47548c1833a06142c78024913f0c4419182191b7e48d46b6850f0a42107c44f48bd827204ec45e88bf0049227e1918139063204ec09b82331166228401288c1113e48a445e48a1826e230c45f88a1245301f46bc840f1a9935b61888323043236fc09c813b209e48a46b64db59b6a06ec0e88d1c9b6b36d40e28d18a4530fd491481d3038e36d2914cdc3037637626b6c3110646086409d8139072200946df8d6d0b3216440e981bb232637626b6c13b0272413c6da813b02720e44012904f063248a46b68223116548d61888323043236fc09c813b1bba48d40128185246d48d61888323043236fc6ee9235246f06ec6e252358b1e06726dfc1390276061c012858f1b7e48d40ce8dc4a46b074469e4dbf8a1e14841c8841f1b7e07fc45f9237246a074c6af523583fe48d291bc1ff0722103c0e98e2f246b1a5434688c69b7f163c1c89235040222fc207819d1b7d22e645c843d118d48d60ce8d52916704e409d88b311620092874c1ff1aa5055606781548fdf15041a487ee88fb126c23e90e8a4670a240cd523180de0522917c39707261302910c52900de05248d79220a45b170c2e0848aa4571bdc30ac6150a4548a60c481870465489e29691bc81cf039c0758024a44b154c37781310a5a1ee2911c1ef0471488629491e6a43f18dc31685a4a43b1ad435d85a4a43716542c486c6a43318ec20f420f89120532104c20f05fa0822570c5530aaa2b82881c693220518463088406a42f0d3c3825215888a133c23451eb8a9247aa908c32b0482484211dc5650e2908de11d8317046d484e11f921183ce082a907c61b20b54836334920aa3ff1b848ff520b86ee41ca904c5f30365481e3568278a40b0d0c82d520380de082a900c1e700fa08ba8ffc0e3058d47f62b290a2a3f717140ce479f80fa08bc3cf842aa04b1704812864ca3f30ac402980b4a3ef410c11751f580a606c28f6c5c50335410e3bf879c829747b4821814aa3e709340c78207060e09da8f8c5c90b8a1c228f7c1e70486082a8f6c6250a6a1bf28f5c34f20b547a618381f704ed479e1ff8414a3cb170488150cf8352433a8f1c6db0dbe) (ReplayFast.packedGroup 6 0x1d643a6866f00fe017c38580c90dae161439949a1838a076c6ec90ff1c2d267e34990fa9337178c02d869306220c8c10985c50c0124962e9805b0d260c4419182130b8a42ec69c48b3827604e482783d322a21f6485b8d388fb30f4c3ec83d9216e39023ecc3d3216e38ba2e9c05b064604e4188813b0ba61f64459904f04261f2a459c3d322a221ec1f383e507be22ca43dcd3107ae34b23ecc02703be1f6443d80268fb3174c013832302720c6409d904f0fb234b41eb8d310472071c8c88d1c8ba7009c0ef85d2916738ac2008e268f97170c3e5487d88fe0ec22e9c5d3004e0c8c28b83191a6a21f46a088b307260fb4686823920e6089c5d4870d21b23522459c02710fa35046848d311a1a22860308425223d227e025912090fb016c30780270d26145c18c81c703ba347469485ef21fe1c5433745d3804e04e409d85d30fb234b4827887b83a634623ecc1df004d1f2e20d91028ba7174c013460d808e0f022e9c1df03ba16b46848d290062074c0e38d191a3a174c3e584c71a2246746a245d3a1fe35242e984cb0a2e14743e69059217220d42fd86851a8217bc84b8d15098645041e88d308127183c85f4027812637ec0138deb03c2348a2d7c39107260fea013c87b012637ec013805b0fb216bc306811f1b3e132c09c813b114200941c883931be60fec24e892490f7024c6fd80270fb216bc08f84cb0272145c09d922f113e00922d7c7d90996024c6fd85170a3a22cc6e490ff1c1621ec6cf84c30b5e0f4c1ed83cf1be516be24f8d230b5e04e409d81d91b72413c01b8def1b0a3e9482890de90f7132c09c85170a3a04dc15880f9227a12fa013c0931bf604e409b802701de0ac44cd40278fb204e409d8d9f004e21ec1c8899f004a061c6e4487b899604e4287851d027637bc4d08d85091a117c080887d10f600924d0c139026a143c28e80bd1f0a02ea4cfc0931bf604e409d904f038236e2306c3d307c237bc2e1860c804f1f640498dfb004e266e6e488b3839a348a013c0271be617d426585170a3a43fc26183d0804f009c6cf8dfb0baa0f6c8a0804f0fc61d34691810500bd1f660498dfb1bee22cc4cd8df31a4607640f083df039a36e46f58dc9006e43fc6c28e0b0256011c01381371696367c3ec82ca933737dc0498dfb1a4607346e485f5233516be2d685af1bde00ec6dc4921808e01140218df31b9244f46cf48c383c207646f590211b7122ce0498dfb027604e44598025072637cc69183c50a2e14740f081cd1bd6372487f90971c16367c26484a512c122ee09c8135024e02f2459c093114337ec44fc1851b72061c0e08dc8903707646dc47858b860fcc306c41b0769024e04983c50b66016a1e2c13902764432049c05b0b72355c1918311004e024c6f78d23075637dc1f18697078a16cc2c985e90bce17943268dc91be6382c1098045221200dc3f18d850e9a451a2d9c69721c90f1634b85b9078a13c6218860287ef08a46e443c58bc617a42f38e031b9237cc0228d7300c208a489543ab80b61a5c81341978b261942071c5b90d2e0fe42ff409380b616e401d80391b72348c0498d84812b1a5c30140938a2e14740ea81bf1bd6372487f90f10bd206dc7058d9f0536010c8928df70986127c89a82990fbe44246f983eb1035016e19183110432227c0498dff1aae016c6f7803b1b72348c04a81d9037e37ec6e485bd07ee3cba04acd23007236146fb810b007636e410181350a2e14740ec81d5037e02546fd8deb1b9243fc87885e91c16130c6cf81b7093e28dc4d18b63013e0b9c59240959a4600ec6dc80390a1e14741d5848f03b206fc6fd91851b91016e0498d571bfe227c013831106460864290850f0a3a0e642d8840f083e02541018db9006e348c6c2805b1bee12341f1810b1f4a117c4f987d718f61d3402f8047008a010c6f98dc91b3e418c1e280e3036d016e01b8d851a460e6401381350a1e147402d819707421f5c3a6819b0b92381c249846317e229d404b860c832f0f4c1f283d90b6637ea02dcd23032e016c1f283d91bf63c546f9405b806e36146918389004e04d41d087cd0fae1d3430684f1124229bc02d80691ad9183602f8047008a010c6f98dc92102367a278c0371b0a348c09c8135026e03ec07e81091b3e37ac86d80f105ca13c40bd40958a1e14841cc841f0126355c6ff840f0b62227c01383110646086404a80371a46361430687851bd604240f081c91bf637242f488a116860e843eb874d11660fc46f9804700bd22ce6c283990a1e14745a68df691430f4c42447858c1a1724919460d9b0a0e64287851d1c0e124c6de40958a1e14841cc841f0126355c6ff840f113e0c4419182191b72348c01e860d012a0a2c3848b571c0d18366918db903aa37aa2d9d0831be50256092840f026e2a9c09a899f017e01740df8b431b9247e46cf80cf020a2d3c2768df68127024c69e809306220c8c10c889f0026004404a81df1cb110061f69150812b07446e285bf063207140ed8ddd1c3617a40da8d632225024e44f88b311423424049840f16b234b436585b281272284459889f06220c8c10c8d09012610048a88d311a6a0804013860d16b234b401c8d11012a1e143a98d0d0f07018403a460d8a42143c1cc83d5083e2d0a200c89f11423424290850f0c1a0e64207841f080118365ac8d2d07ea))) (q (q (ReplayFast.packedGroup 6 0x1ce0c88d188007009c6918d090776127c69a805900a6345403881a906460c6411c803f000606b400c800b003601fc218807280ff0eec0488d2d0af2018422083d307f235dc69c8d3d0b5a183c03f87cd03a6021468c84590b8a22ec324819f1a2248748c68d4480ff17541c590b90eaa1cbc1e0807f01ae1a3c48140919a5a1a4c34a8d3d1a7221ec6bb40739a5a009c6918d090776127c69a805900a6345403881a906460c6411c803f00060e2c030800b0a42143c2048437083e024406987830e9e1cbc2c0817d074201cc68c40d383ea180a048c7cd0fa21cbc3a9817d00ea34640fa91fa800715e4030803f001604d409b80030106344445d90e7024e120c22c8d2d02f635141be85b5010a1f343e887550ea61e8c03f80910192034c06a89d713a60934276918b0f0501ce84c887b1a7101c6013805900a6345424f8d35071634240308d07007e04bc2bc807101f604ac0938d291a22020c017813f0e5e0024399874f05321d5c0408423084210946a0814101b614b4294807281b715bc06d88208283348c0ba837f172d036e2f787bb0942036c14d81b2827f04bc09a81370302060c44388e1114604fc0a085550ade05443db882080e3127c69a8579004e01640298d151a12018401f8135026e05ec1be807101021d643ee82531a82176c4d88ab5019e0f0a129c027007e342403080810eb61e9402c8d230bde024487d8d231a120c8c18882191a7a080458b4071893e34d42bc8137026a05ec1be802700b20eec1c58d0900c2348c01f83230622108c21084251a8217bc1298d11092a1a4c04882191a7a1e8410088af00e112566848d2306460c4487d82191a7a080458d868b204e34e2129c579001604d445d90e7090611646968d45006216d404287d10ea61e8c04890fb1a7a08042078782812319ec3498253040234f2042cd2d07460e941e9887b081234e434a844080b3127c69a83bb071634240308d23004e00fc0058323026a0c6409b8d1d046601640bf85e10446031c0908579092a108c21084251a82174c33a887d01e60a6c0d3878920b220f41de80711a2222ec873848308b234b46a28031159101c63a88d07025e00bc399808500e201cc0fa820103fa102469e8d190b8a440a042c085028202443dd89b7133720842b7483d949226d45e1852d0ade20943b48113005e20f243ec517063212dc38a45d38d2a15ee0e38d38892b088c2f0849501020a6c3ac80f30fba462224fc02710fa34740298d15093a132c28b851d077613046848d2306460c4409b849f043a089c6a0857b043234f41008aab00fa2d6a2bdc5ef133d127e013887d1a3a014c68a84cb0a2e14741dd84c106460c642e981a90472127c24e8d091a460c8c1888137043234f41008b31155603344d18175167209445b68695087a34e41ed8b44893f0c8c18c8239004e014c6848d23007e002c24f857b0c0707f48fd8d188af71f2c69683d51a2a127426585170a3a0eec2608b450af644a41fd449f86460c6411c86930c1e009c0d680531a2a1274684803f0032002c00d83110a1e07d410985c5033e15ec24f86488af7102420d8d2d00620f543c1874f0ea642e43e8857b0781174e01380531a2a127426585170a3a0eec26085d31a8210945d945d3804e014c68a849d0996145c28e83bb0982348c2f785d31a720f6c5d0843d178a43ec3458d3c8ba717bc01380531a2a127426585170a3a0eec2608d091a46180c2e98ba090fb132c1dd838b1a1201846918027007e002c1918311026a0c64287851d02fe068c111823300b236d40e381c31a7234a48bd85bf023e40cc10c819f1a220a240178d45091e11844d98a4701221ccc34b87570102109485d8d408c070f6c1ea8d390d9634b22e9c3f50d2a34b487d8d771a7913c62c7859100490f162ce858f087a10c4326405b8c1e43e2020c0fb02f5009e1e285d300b634e4013804106460c6411c81c5232237621e2c5d300b60f1472043f383b6385a1e2c5d300b634e40208e5d1abe009c1f98e2f07b20f121f9c027027204ec8278d78878b22846bd43ab87e621f202dc041004e016c19183110b721a5c2788213075618046a0813b0272413c19183190bd2179c2f283c51a3a08d401b8225204e34446a48d311a5a145c287851d1a6a12fc246845f09362ee21d5c3ab004e010430185e90bce266a301c3ab004e0c8c02083190472016c34b85b90c0606d44cdc1c5124b35546f08dd5114235ba301c3ef0c050eae09d813906220c8c2788213209e016c34b85b907a60eac3a385e70c052306014802d1ab913c6278805b086222ce34b860689e3016c34b85b90c9a164c30044018b7219342c985fe8083016c349804109e210023a3c74707ba0f6471547479c4e0f8c71e44f18b72440c2f184f08803016c02085d3004e100469c449fa43a1c12200c60f038a07440ed8dd91b86385c0c385ef0b8a23046b180130b49010602d86930ba6009c1918139062204ec10985c5209e22cc492899b1abe38bc01484011c9a07140ed89a11bb2385c73285ef036e425c6bd829b1b5a0104082849f00be1d243a390590ec6131c89a8e61233a3642200c13b0272413c71784010bde07146ec4585a172125c306440188023904023838900521a4c30789a11cca07140ed8dd91c2e06d40db90971af6087414d8dad00c20b2c3ed87dd0fc6) (ReplayFast.packedGroup 6 0xd541ab8ab884ff0d1418e827f042524862c4911a8c4f189c029815e910f0c741878323110d240e50480d7132923ae4ea8c37019e2b4a470c25f0d51125624a85b291bf0a4414980370339230e3108b50918314d429c8a7684bb097401248bb868a20b481f825f0b4922be853836123ed1e2636f878891470d1c09a825b113f0ddc37986df0db6221e81f9165064d21f61ab835315a521ee06b8152909716342c486e8907b0c9c81f81ed0b491efe1a287be903b065410b481ba05e0e023ecc01d01e91a9635285a48fa307a41a28003206a084a3e7c193042d1efe10a87a584fa0c9a3d1c72919ed1e862b483790e3102de05b814c8f2b19b42d247898db616923c1c44d09151d6e3358f4e8eaf1f041c0475586e20c9a3a9c1ed0c311d463c083f28e9f035c2ad81568ccf1efc3ca46638cc6199c2d240d387ce034a03ac3e300e91d2e19b92208e930cc48f445d187c21f3a107c5c7041d02162e880848e770dcc8ff41558ab6055239cc54524311b5e19991bc806700cc8bc4449871e1122301c3370a610efe19d83be8ba70f8c87945b38066463208ec11d23f116a61c990d88597013c1654089850602222c1c03b0e7116062a49216879f015c1e7457b80764352298c537246112ae29b903b246111868448212883b14c404c833b028d083e1d88547041d10663348716812312ac0ab402f80c200bc04843f78ab6033c0ab43f387fe14bc28243bf8a72052218fc6470e0d0aae1bb86690e250aa62ae87150e220d4432a886502b10a761bc884a83230c1c1a9819107010a661a9824103ce0e041848191853a08aa071c419083a148a06dc5c101250356155830105510226044919e81a716b482590f2810b16a48a9407f819e034456a4075821627b2014c3e908364222001c3c300fe000c042802700ae01fc00180e30b8a009c005819d03ea034c0cf8289050e0214029803f0646145c18c851d01aa077c7208d911abe36b46bd802b01fa01d4014857b047239742648e65044e118203ac0611c821714188850f084a397430786930e0a1924204841b00ea1f643a8914881ab01fc001808501c6009c2e2800b033a07d4069819f05120a1c029803f0622143c06a8df31ae6036c6c28d571b3e0184212802b01fa380c02f860f0d261d243a8870522e201d2071c0e3103637ea071c1df1af100a6307807f063e147404285ef01a6425c06d81df03a239046bd8dad1b860e2c02385c5004e357c00d800b0052018485f819f033a0a1c14481f51b221aa407e8083228a087404087570eb21d4439987dd0e961e0c2c1829900be102471783d32111036e03f80d301aa367c6f98dfb124207642ea8db9077e17143f180271aae1d34005802900be230c07e8d8481a7034c0f081df1bd5034e1f98dfa80ff01fc2dc8697223101fe03f8581004e002c8bd85b9033e006c0018185063e14740698e0b03b607147118de9051217a435480e280ff000c013805300aa01fc88e80db0b6601741fb81911be607146ea43f79ae607146b74191804e0c640298323046610940c888dd07ed16ce06d8027007e16cc0e28d571ae608a4030912b1be516ce4928dc881c716e42e940d38006009c0698d9f1aa207146cd911d0bd2015c6d880e31b4a35ac6d483dd1141034e2dc8581004e002c0cf80030622145c18c850f063e14742d985e70bd21324166807f0512034c09582f50e0a05e430184f881a7143c28e8581000616cc2f4807f206616e4013800b033e0a24247831f06320b3428b85e30e32036c2f384c90b260c4409b87050e1a034c175860323b61d1c43089f08c07164c2dc85fd0c05034e001807f0b72034c30386038862192203fc60300fe3722301c1c5039237aa2e9d1df0c01160627885e90b6515ee191831904724512278cdb51b9223ac6dc44a189361c34679449f8d06338224ac73b21d5120e212889e827704e409d84f088c312945d944238bd619ca1e1cd3d08460f0c72c442383be37fa1e1c02700160c8c1888dff043207448bd8dc48757171c1d5429987b20efa129c053056206c20c8c11f136105462af8158828335341018db8827f145c097c31920e5036e70181c51bc103566fd83df1be5034e013800b06461a4c18c82390d2e04d4287851d026e10dc21e843f000605ec07d812b024a20a424688c101a637ec6bd8e5d1c5e3644726822708be0f8c5cf40d386460c6411c80d303be35ca069c0d501a6021206ac74701aa077c70140d5a24e077c6f940d380ae4642042c0851b92077c6ec4085838a07346fd407f83b63732001cd0d1a46009c0018d3100ae34742bd8d23004e000c698805700aa0c6419182331a3a088c06a817f1a2a3424030803f00160c4404285b900fe084c069819e81ab34740e18d2881a709a4287851d1e2a40cc1448d351a22123c6a284610106040401788df0123207405140859a46009c0018d3100ae0c8c0058311043201fe8bd8db480e7422402cc41b0431000e6918003044e350424f8d3500b201ca038c40b0f75016602c8d230006089c6a0821d23a601c469c829b0bde009c0298d15093e34d41dd8d09003601fc696887b012235dc69e860f0b8a19c485f870b0d361b6c36b8d4880e3009c0058323062245ec88e821880070c8c18c80710472127c69a8d0900fe34b4018800280ff348c013800b06460c443c282190e72)) (q (ReplayFast.packedGroup 6 0x7340e48fbea25744ac635517789b21374641517187720a5a8b2c5bf10a1454e095848ca07f4224144849098ab14ac2948c5484bb40fc12e83269f73089c1118fb89fb308a47ec51498b2a16243605147932e136457d514598c6135c62542a586a60a928a0c9e709b2318a895c4cd18c5449e50684d113dd449688e8ec702123cfa059cd99016544867b08ec701fa3cfa88fc4d309b2336288ecfbd1d82042c79e44a78a9e129a88dc4d318d51f6600a87d8a23316842cb86e8a227385c886d0f70e9d43fe2d0858f0d8d099e1bc8266841301bc31182090c0543e61ac8357160d14c603786230a6143d60b88a56a1e70d841fb50e7847e439a045c1370116057a875c58123ca47aa874c5c10c99439e0f3822ca103063c1268f36a09f143c726ce4d0005382e2a090a50e09380e04f8e0b1c2d218e12b8333012e2d6470182748f330bec6ae465b8cb6157c099825706be1bbc121905f03ce218c3bc879895931dac36b47998f321c3c840822c81bf037c0d482c8855b0c9c1568232920704d456448eb920623aa78acf15209d2b262a48ac8a0c70d748314afd8b921b0a045c08b064d240e57e890284c3007413091969b530de409a86f3069e36a215dc2b505e1022e15d808a8d4b40e435285228dd71bac38a4da585ba31ba133c1370de640fc6d2408b81161a9c13350e584ae381e1ae8e06a1bf04c40998a2c9c5f033471750d98d561c0286ac14d216f46741094a87812e2a1a858c56721c137468d691ed0af63d646e85087a35a47b438141118222055a6f9c2571be54206150815699f31de40478cf8a0cf3b1c76483db1d89087e10f82a2a0c71dec3d98b6298830d741b28c40a0bf079c198873696c7095c16a8b628a0314048544cf98f5209e2655c2d504f109b63c8873704da081a461c8c3195e2ddc3118cf8918732ac30f88c2995732ac5b94f0d88963c32827c6a30f2940de168881aa06b0d341934df3866637cc70b4ff78c66190c3c44d5586f21bcc09b903f1aaa416a7ebc2d5054d35563198d549f4b1b5c1ad82570ee53e1619980971c161b5a70dc3331c2e413470d4e6198de398461f4f2f84c60b1222ac4550d5137b66f68c3e9e2b168401182669e1b13bc2474e698eda385a543c09d150d0c7e1a6831e9be7027c6f94e6584c20b1a730c2d11821397606781149cb31a7c3724e4d8c364812720c3430e0935ee2f385a493db0dc46bd4531a3de27b42984e3da05e1d3a71ad0a716b938be1ae87b1054638ae0d182329b37366c3b74e2783ee0c22711c5bf042d386e04f920684ef1ea413b4e17866614cc04f81468e9f0d743a74e0f807645da705c76f0f5609d2703c0d70ab60a9c8ec81569c071eac3bd4dff83ca1eda6f9d04d04f1217629c833b10ba0efa6f7ccfd1bdb1b446754deb96b237a687b86028f2b19ac3ca4de58bde19ba6f0c72319f9377600580bc85230d2414887089bb342c40ce4dd58abe0d940ab415186ca05426e8c53f083e14642494b5b94222d6c648499f933e308416d89e29b9b1a2469f4cab8c4a32aa57ec0d1019a2bf26e3c59b0b261ba2276c4ed08960e9c8334dc5a4161c4c2b28dc38be61ba26e0c053046d36fe0d48236851f3f047c382031e1906761478d99033936f637b90f481d3112c276853f074e122a072c0e901ca00926dac33d0eed36c611c82331b5b17bc0db4b4f969e31ba6bfc53f1afd36466c88cfa9b5340fc2a4813523d6355430787169b4b151438386311aa936466c88cfc9b3f1dec6cdc7690229366614785c90525364638f8c6e8eab096c3aa48df83ce35ca148c2910b8a237a088c77b0ed20442281c4db073611942818410841727b41054d858ace057a6c0cd6518dd35ee2b380ed02bd35e61ad8363188135ce32e88ae90bb1dd442e4d6f86da0e1a0ebceb11d42075c75c4d6d83ce1dca6b5c51b0a1a1232104c7710f2608226b2cb4519f9358e2b49038812311142ad80908ecf1d9c08c4d5d8a6635726a6cd4d1f1e473c7644d4d9a9a07340ec8f7e9abf14cc1968d5d8132051a6adc31d05030a0410a4d558de2468c38b85690bd62b225a6cb4d18dd354e1a2828d029935468dd838684fb1bc41a287bf042a143c144870884230d1413e82109a9b3a8c0e08eae9a93165c2ce866e97732ee461f4d45868a1aec32187029a8318f434c4d3d83b6077c0e28fb28f930cec3e44d398aca482a694c60f0f7d347612d82c29a331da408b4d158d9a08ea688d02d16b1217642e86fc842308441934d0d9a0e34ac0ee8d3a9a13033474d4d079a4e37b40f08dfc98f7180485d85e50e252fc63d8876a97730b6c5084bb3834a0b6c7584ba1a3a64824389467d9fb23f5433e8fd691770ddc45d4b9f899e40da5b1c0cd054d2d6e26d8cda816f150c05b4b598abe42a25abc76d0c512d3e3d18cfa8c4f15a41bc8626969b0b8c5084b4b869229ba315c32d065628e2314c533028d15f6315857d0c512d163918cf685fb0bf41c040b181620a525a1c61b0e0522ee336866b11752cc631f8216964b18f48f54ac9a0720312537c63b0e0d29260d5904694131bdc0f683268f2f40bc0ab422b8f621e5c0d282d7045527c690889ed8f261dc24ebc2d7187d08ae8e283070455275634e849493a7014c0da49b5899e336a059c6c1052502a605480b3004926862ae90a8933f30fc16c8a10924b) (ReplayFast.packedGroup 6 0x378a241c4b31b9635d40308229090512ce45081c51ae10a7e2df829f1efa1a5c2188d270b7e00a4192831b0de21bcc2c390991a86347c11a822517522e8c38d8ba6853f34fc2df83bb0a2a143428d8d2f053e12cc6a386070c020fe42f2848b1a6e12fc6a585d788ba126c66c44b38b7e1bd4378919d204e0f2e6b586c0853f34bc2d880290d2a349c6a180311a1500a6189831b06420f4c01483cb0b7e12cc84488512496161c70885e91c7e175c6a18f7d1a7e343c6a38afd058a0a7c6954f7d8dee1bc434b86489a1f1c347be45d787a612cc8448d0f079600a42df858710a2492c37b86f107b238dc38685d71c72464c3249180a3271a5c8c0cf7d1c65175e1e984b32112343c57e85d69efb1bc437986fb1a0938461e98f7d0795343e1e984b3211200a41e585bf10a2492c37b86f50de21bcc0c285871c8e1c3468785e90b4a212404a89831c921bec7224d0f87a612cc84480291a6638fc0e28df48baf0f646f881db1c21161e2f1919289670f2c1e986070a3e143425985830d2e107a259c325062641da1e5c3cb005248fc69d8e4307ba00ec92643cb80520f4c1928313079638b4039858287970f2c1ef83d7007634ba1e5c0291a660f94714803b8076160a014c4b3079649442c380291c61161e1e583d303be07342c3906d1ba5161e0c285cb0c3a372a259c3cb1a5e00a6014858287970f2c1f281850966187468f81c71a4d12ce1e583e107ca0f4c2e485c50b5a0e248c0803f00aa015c68b8d1f1a6e34fc6a38d0f0bae1e146a1860b0452161c2598d4a8b0f05fc34e82a10b0e1e363c681a6879749441e58d3aa4a306142df8d7a87970f8c1e98e4f079649443c592539bb607146fe525189660c6c190906d059947be19283130431187637b86f5072647ba002c61d000a1f528c7c037231d12ce37a86f30965493e1eb85b2896717c425986e2810316b41f290fc807700ec192831301012bf637a86f105122bf23c2c6f7064a0c6c37985ed046619e2040c785043100a6192831300520862022c045084a0202613cc2705b2312a14fc387053d35ee37b86f5072635ea926ce4f07be34da14fc29f0de21bcc6118c450e3e311a925cd4b1c960f6471d4e3f9a3e375c1ec8dd29c5b492c69b8e3f07b238b2925d24b1a5e0f74714524b87aa0f8c699524988b213d2923c6831c0949165bd8bd3048231ca921ce1300a2373a920c6f70dea06141c885cb0b4948fe7218e3107b234ea2d5c5ad0b5638e291ec015080d48ee2e390308fe31fc43ba86028d6311742da86b0a47302646cd8d5c91bf01f446f48bb8de622ea862c0cd21520b546cf483b868a20b45048672897712ec3fc408180c208a404044e5820a1274272415d8bc24312018c40f006220ec0ae5237a0da08ca104c18f041148d676183d51d893ad675a83d51d6532960c782e11f0d2d965b28625194948ce0ed81d51f2148c629f848a9bbb005c6ee4d51867e3542917c36d067a0e1a914c145244f1fdc2b7521586861c0a876c5270a9e43b490a50318a7613ac818513ba45a192437b913aa4431f2487b8156a4331b5c87b83f6a42f0d0c537521186ee1c4a903c5e707913d3e3188f4ea3e7190435c8708a34301f44324d7380fa35ca897c333028d3f660d981b10b1246825a2c1990336002c2c481b691831c945a2487b86ba21ea3adc1f10eb51ef629588c088ab0ccc913426584ca11523cec3230006186c188821885331e7414c435f86be1ef2251c36509453ee619891f289570cdc2554d3d9f0634f2796c9a909a62dba792c4dd225d3c867dc8f211e5a08947924fb99f723f647d551ff816e05ea8fdc337029147e62a985550a9e2c0a8fbc35707ed0dee1bd8326a3df17d42d251e99436479626e8c9a9dab41ac25f4ed39da60f5c76a4feb9fd60f647f64fb783c207247db51c59ff23ba67708ee91de53ade8e28ef3038e3ada8cbd1970925477e28c850b091d402e1a487089f5b06148ef4d0d839a372a683cd0d1a0d02de1a380b68eab04dc3aa4d0d9a1a076c0ef8e1883bb07747d64ff99ff240041ec900aa3bf062410a51db9ff23b84774c3d71dd13fe61ef83e51ff14766294852718992eae29485271755473e84483b10e6a171c14a51c5838a077c7db4c658b7a0eda62fc52b0a4e31924efd1c513be134c62f51c589b213344f051bd8132045253ac52d0a52149c53a4b9586c22e526adc3451ab546ee19b824b0955467e67984cd19d1466e1a4921d0e1134f67c68fab037e3b1a0eecd3d2336071c0ee8eb0a33734f475c81c31db13e0e7c18eb703763aa27c1c1d1038a3e0a8cbd089052946461da80110b490b0e12d8373058546362c8859f0ca1065e2c4819688f7422423d503f850e40fa8c5c52b0a5a14a453e5189862a432a893d12709a61374645447b891a0a34245446f88f611ba41ec345107946166298b3f0c0629aa859c76d0c053ece1228d4c9f37170c1d84f2f862a0c2c14b484f86e61b6c79747a5815e055a142c2850f49207e379825b2165075e425905c837b06f440f884f038207640eb481f837a07840e581d6837b207c7cd81bd03aa075a7cdcfb3037e3b6240fc81f1f353e867d091850382076475b51859d5207347c14fa19f423bcc0df8fb6a2f3447c50684cd14053efe18e830f052d3eb67df8fa71f5a07847574fbf9f7e3b240e58ec09f7f)))) (q (q (q (ReplayFast.packedGroup 6 0x61492880811cb6171430e82ca81a741b43c24081830a120c30e85c5024501d60e381df1a3d00ce37d8958800b00142658033077600a437a86f107f602047188d3b008e034c2e4919d1ad6364c36480750216117c144812d08fa386473381c920d6376a069c033010238c469d80050052398c22e85d30f9a1f4c85c907f221213947338daf20d6494a040c0811a5e077c6f840818066001426586f50de2341c04085c9233a0a246b586c8810300cc00284cb07760fec2ea8d070b5a00a437a850d0a36122c04085c50942034c6a38d271a2611740e385b31246347c82c8093106a45346a140d38de21bcc0ef8e0908ba034c642871b190d020600284cb0a361434245803307760fec01480811a8e077c70440818102048e69f81df1c010206378845d0df63212000c10d0936000423e4051901215ba027cddb039234ea002c005098d01366e781cd1a550016002803315fa01347318e7707960202026c51f15fa00140198029009a399c71d85d50b56352c02885fb106a416492790fd1b2e1164094918f009d01463478e0c809f00cc73385d51b66352c71d8afd0a1a1bc4379851b0af2013c6cb849308c603f45038a050e3a2802027cafd0b5600a425082871eb217140fa8e6f0d1239bc37d85fb106a20e4259857c809b147c57e80330052013c0918051009a364a028ce310796376c02885e10a1a1bcc28d808f08c616cc24987cd0cee42e41ce815d218e17ac24b8e5f0dce0a6c0d3865f19d1048e1e5867b15fa00a42ea85ab0246374c02684f51b050f2e37a86f30be60acc37241238cf62bf42d585d5005201340e38d871be2412c927404f8a3e2bf401980290dee1bd428686f30a36013424981230baa127c37186e5092e12dc14d82b3009e01441e5815d0ce21f8c10e878c809f374c6c18d9d0b66013c3c3449f805200cc28f804d0a1a146c57e8493024617cc2f584a51ba6360c6f18463093d12962f5851f15fa00a4019804d0a1a146c24981230b56175437983cb05361b9c24b815d0fc220dc25243cb95fa132402885ab0baa00a41e581c710621f8441b92470bf513262d585d5005219dc41984a58bf6071c92343cb80a22bf42d585d50052069c0e681c7079617ec41a90591a2616cc69743cb8cba3812091c6f31c62364c2d984630f9a19dc85c839d0b9e17cc2f58ddb1cbe01440ae90c7092e048c373439d8dea1bcc37186e5092e0acc0ae8dda809b00cc01484a1050e04a42d385890b8a0bcc15a82b3009a0b2e9298d3a809b175437986f50dc6125c1dd804d07821f8441b85fb1b9a07343448dde82470a6c0d3865f0cba3392002c3cb087a131c1e5867b0bba00cc014850d0a36147c57e80051c6238e42d585fb0d3a20d4419884121720b2c6d18d2f0c1a048c22c84930d5e12842e286fb1c65048e24b81232285001657e867b0bba00cc01484a5024613242d6800508b2463c2c28d470b0e20cc85c839c8b0f19ec01485fa873b17741ce458588b216b433d85dd08c617ec41990b91a260e7630684972285001626485ad006619ec252812315fa17741c580290a1a146c00284a109260e746a38d1309eb412c2d9439da1fa13d42c287cc800b00a42c485c5212e0014040cd47039a379a002c5ad0d3a17ec41a9059108202041d1839d0d5e001469f44c9806619ec252812315fa1774014850d0a36398c69d85b50d3a13243e687d32172210c30684970b0e13d424984a10b8a396c37d86ae89eb10fc27a458788b2118c8c78d92899316d401485b321fa364c22c918e894b1b341dd80290a2a1bc4379851b0992161c6d784a50af23234647871d1911161e28a80290d9a146c1dd84c90bba16b42fd88351066416485c82cb1a2e15e409592490101147e0198e4f1a6e077c6fc44c78066341a1e5c3cb0066131c72f8dfd00661bdc379851f1bca376a28fc033038a34ea263c3cb098e350c0ef8e04898f1bdc379866f0bde120e24181c7039a349a241cd1f03be372a1e5c3cb0d06120a250c0372041125670f81e11a7d0f2e01984950b1200a437b86f10de61c342508e630796396c3248dfd0d0e10c464b43cb8e1a19fc1e544a18e1a2bf470c831306361bcc6fe83870d0e0dfc63a44958066128424a8afd1a0d12560c286f50dee1694009819f0066125468386f304d20a1c26380290d0a361c6f889d51c11131e3868972892b004c0cf8269005238c4731869d092a364c1438d0689431714241867f00661a0c72d44838de644da1e5c6f10de61bec681429f87fe45b2019c5bf090610c47be843d07f20a7c1dd85150de6146c1e590bb0c02179425f84c70066147c2c384a11ced161e24183f90b7e0f2c21e860108623df42f284c7053e42ec019851f0a36143424585871c7619fc22e8ce08b0f120c1fc85bf079610f430084311efa1794263829f2176343c019451f8bca395c6878e54898f146c286848b0a2a0eec25f8e6d1c6639442eb8e6e87971bd4378919d079500ce0148e371ca639ac73a802d0b6244243ed9059098e00cc739919d1b2912ce71d8e6f081e35a2241c5bf0b0e0c6c19282390052120c6ac8d671a9e089c2128b9c890716fc2c3831b064a08e414f80290dee147c37a83130a2a143428d8185096608648bd80130016169445e85cf090638146be8e371aee39aa259c5bf0b0e00a434b80952132173c2418e05038a) (ReplayFast.packedGroup 6 0xc4e859882285970c4c009847d11320b2c0b285fb086e0ddc334920d129624ec8ee85070a3e233418785cfa41e1d2a165c0130a5a11f4379856b072a0e443bc902d0eda208439c893b0c0623340b2863d0d9210f42b782cb12510c4e009847d00260df42b5817b026e173c29285411296220c44c89570aa20cb426c856f0fee3572009c6f30ad6006c21e891d002605d40138929010a13ec27c85410aca40e2009c6e30aaa0c4c21b891d02e217d421e856b003605d401380130aca177427c808510e61b0c44640138dc6053c1898437123a05c42fa86f30ad6428c90690390caa004c2a546e3923a05a44554313923a0cf46b782eb02d21b2421b81710bea10f42b586e3205a20842b7831312511b8e48e860b0dc619a40b485fa8d8719dc47745fb929622ac85388e68b4323c445b86031115008e854890880271b242c78023002616841c880bb0d861244265856f1042208c816876d115617ec3c690a906c2429c48083f7215a25123c6c88908aa23623c3c741104e15ba3c2c529086e243a3a8c0af214d1d1e1878d6e8e6314ac294893c8dc70db485187130aca4462364c5510aaa2292357c09d218919de2b787f708a902be057856e8ce314fc249466f86c24862323c0d12471187616d818f0c1b095c7c2460b85ca48ba215c3ff00fa10aa2fdc55510ea21bc43c85f9a14e0ffc8d045f58a5a14a444745dd9106134c4b045d78d2e16ba2e7c6f31ac5172e31d91ea8b7f0d3431e87028b6b0d348df45b386aa0e022d5c18f04963e1a234ce17239611a2264c4c91fd63b622c3d1f7019e367a2c2c1e700fa22ba2bec5410a8f18f4902451f8cd208e228dc55d026611143a891f68a2b151c0a6450d869e053227ac2e522dd13961a4829289933b4c1ef83e51fcd131e1c883970d7a12ce2a08492894b0e541c8864720a912862a0848c893f1bc409a854920711256498809910e9120e312874a88fb1cac4bc4463813248a21c9c3b908720e4a216c77507e50fb64bf871f12f10f461ab921887270e4c2cb858f087617fa1c9c39307220fec1dc43cb8036009a1dcc08512510e761ce89350c4a231a1cec61f0c4222fa190c56109810c4e4b484dd11050a1e7e78f8b04063c3a0d3c369217902161c88393010a04a41e9858f0b2e18120bfcfc507b23f2a094cff907ba0f9c1f18ffa810b04a40428391072638b414381a702fe1a5c165c395072e25a426884d712c2255c2a0905b240a0c4448e85230e4a15944bf41a787a6165c2c78605034d05fe1c9839102fe0abe1ea83db1dc50a1e042896907260e4409483d30b2e163c00d8605034e13444b089790e561c7448e897f215a15940db890921463ad433481a511cd072e19f87768393141c85141a787260e44774412987220e4c1e985970b1e04a48ed85ff1de504a62c7859707a60e4c09483d507c217fc775412d80c2214a094c39107a6163c2cb8ee107263b7c1ed85ff1dc502161c883931c5a04a409683d507ba34b4042417f9dbe05761f08eea825b0e441c98e2d025a34c4042412d87220e4c7168747010904a61c883931c5a04a4042c395072e0212094c39307221d1c69a40858aee15cc29140818fda104203ac76f1002119a039c6f30ac640e202cc2af2295015e30786130471013e2c485930c99013634a90ba80773bcc75481d31d8d00ce24691d5091d00a667b85f91921001682d91eb0a7a05ea000c00500760fa401d804f009a00cc0028e0f00ae4674920802900e609a422c81e10396344c6998d1f000217cc6a5404f809a00147078057051249042e5818500b201d4928861d009d01d669980751c8501660028583064a0c4c0408059077102060268033000a383c02b919d248209a4014845900760fd46c98d3b00020202026c033000a383c02b8289233a49040148d8b1a5601340858e1924a217942f483f500ea38949218eff08b211f2026c0051c1e015c14485cb030a34ac0268e130c3a07346e7404d80ae46740028e0f0512362c69580330216172c1c880290dee1bd4023804d1c4a442423e87e108b220dc1dc81cd0836373c24a90bf010a3882026c057000a383c144804d2481020673385f30392376a019c005006600a40408129085a106c2198e510c0e393c3448c948253015c01980051c1e0a240968e148103015c0028e0f010200cc1448e15005204a4096d08907ea34dc0f08e4e82531bc437983a71922048e64d871d193102060028e0f00ae0a248ce86f506261bc419080b280af00cc00285cb0a1a146c02b84a1091e3bfc039c431077101362f9804c80af001401d83f51a0d00ee00283130b060c94039403380760012018c13d02f500160028057006234ec9288d328063015c040800500521bdc37a850d0de2146c0c280311c52390c1c485b10b7e048c8198afd1b1a124c72485b308c61f3409480330b4904a62e785e30bca17a47238e4b1bae182c34e817f0e61048e0028e13000a076c6fa40759c2617a40e48dd68063494402b80751cbe38c404085b1005237f40188d6080eb1bdc37985ed01a610f43374057824617dc68381291a4e015c03a4129800a34ca091c0050252048c02b81df1a19015e28a851b0bea1e2c02b913d05660f341e883ed0985048e2fb8d06810300140408e451a66048c721812983be37d2091cdf50b8a3df434b8d33038a375c21890988103)) (q (ReplayFast.packedGroup 6 0x22fc45d8964917f070c378897491771c744bd41c3838622ea45ecf0b1cf206fc78248bb830e06240c5818509e20c9a1a0c975117623d20edcf9d1f8207f478841c3867a23d41c28341067a061c0c281750386076c2eb88699d8206fc7d341db85c221fa0e1c187030a21a42eb81c303b63a82434c021002202ec0c3818f037607444348e8c91771ab44a948b98da2381a323c4cf0c8d22d612b8e1a910b0b7c2c34869916a21a404b8884916f158c90648af8aaa157c2ae8cce91572464452c72b12e9228e12b8fd691430b4487245138c5a228483985070a26416c187861891430c2c18b905b0a16186244fc7892129227636e887891370b446f946bd8d7a45f20a0c0030c36050244cc239012608ca448c2af1dbd223e12d82e705252236435876a911707c47a745038a5e140a444c5bb20b9221e41e871491071b7436c85a087db07a48348233207a0fb410948798aca1c4243ac35710e7367c0ab486f877a3dba435d02d214d214e2b1853d0e2a20f4839484fa342429a234c533013e11a241ec5eb20b6183c062402f8f9200bc1df4839888a153c25447a58aaa1e942b748378b8e1c22009c013232120d6009883c9067004c8cd425d80260972418c0131c1502a600980a89013004c7fb40e5802603923cac0130f291fae00988ba8fc7004c443478980261e223c6c01323c51d96009889e8e63004c45140938026024a06dc01301b51b2600991e08cc7004c33140e78026039a053c013014d192e009921e8bf7004c90e40ab802602aa2fac01323a1177600990c88b5f004c85f45a580264292062c0130189168600985a4804b004c012459da10a002c847458f96222c8c03e8aa48aeb45a416381b08ae3011c1ee9040898f417c3e144a58376074468f44958002372c6dd81bf1a4d11be22584eb0915051604c814482970cec037814a810b277c04243ed8026171404943c3801e1d921c9ccb70e4a314a097c013109e1e52042cc6118ce133c4f1407385ce460a00dc8010fd5004e00d85af12d2004c1e1401b80360fb404283930aea15c40978072810b004c042896887db16bc32543c586ea08e21dcc5630e210e563f784f6810b0f0c3c6402386e641ca009c169002605e44b4801b072a129404290a3115624ec0b886c90aca05d429488990bba008c441408582f225a404285f4873b15a485141c986da1f82042c17502f225a41ca801302f218f490285410bf610f4494401382e205e44b4837d0392004c21b859d087a11bc1dc839d010a132c2b788230eda0fb438e858e87730f140bc89690392004c237837d086e167433d817102ea0ee42b788230eda125443588b90cee22dc3f785fa8773072421e84cb0771125619b8603028e21d40478495012e131c2d043c582e222620e4c17912d207241ca83430a8217d482d8731078a0ee2398c34302ea05e400d905b21460f1441941c982e222640e4817502f213ec1dc41c982f225a4398801b08620f143f188c70e4e233c1a181c920b51f8e4b7817912d2252c3e6893a8f0b0cdc6ae473182f2192e2fa8968839f073c7c88f9d03b63ab20e7c1cf1db607447e041cfa466073c76544b386ca0fda1cac395096517d64b7872112fd13d61b6871288df154c27a43ed913a250430188d4873b0e744b441b783a206ec0e98eb88037006c0db88368037247423783ed036e25a41c985710aea006c37880272071175e7c08f87038a3a92237c1b712d211bc1c945af8af20e4a011c56f0cee208447c902d0722008a2cec5f502e21e121e1c0130785165e060814c89eb15444a74391867a13d20dbc391002606dc1e1446389b2118a1e1c91d0e4a25fa0dbc391002616742cb867907860e4434992050a820d0c90a86950eee15ac2cb801b21fe0b941758289036e17ec21e892309f621cc26c8fa087870e4421e839100260e7404284cb0d260f0c2ce85970cf205c4829858f0e3a253c4a0889d090623522c7c731127a260c44d88cf0aa60f2e9138602878710dc1c8439d92561c7449643978aa619da1cac01312fe1c744bc4391872e20c46a485af072a0e4429e88090622416a1cac3950fc50e5e418859d0b1e192c30d8d49072e25a40018808872f1e341cac3cb02f225a4259839702f225a42d7883102e2175c0b484cb0a8a1b242b788230eda24ec466860311310e4637985630aea16742c7864b072a0e4481c841f07860e744b888cf0c4624f21cbc8351a921bcc2d78839072e15047264839879614ec2598968906f05e44b443cb906a352437983cb207120d60ba8d490ac625a42838831106a16742c7864d240a12ca41acd490ac616bc2b2843109f120ce2b284f8896720cc259897090671c9c4b748318b3a165c33981e91a920ddc418896912de0f2c379801b09660d3441987e1055a36c2419c7e3106315e42d748098a7a01ca3f1c78d12d112ce393897888df158c379801b004e15d481c4397872a0e441cb847108de12ca298c3370a611f861a183868b5f0ee42cb858f0c0216ba3e6c6230e951e3648e872d12dd04260848f348ecf14b433b4739a44e385a371c35d0d87035c04845d78a5a149c448429f888a0a7a24fc37d02f511f66ae80990ecd0b2e26980af23ed004e1658013093e15941a785810a9205b48f5814d0ad6424c04285d71251004e23e80128bf70f4c2fd451f86ee147a2fdc4fb0109) (ReplayFast.packedGroup 6 0xe3400d4807871e0e2c403401b8a5e104c00d846690170d8440548d5a15a23fa040c1790102246a468c7c90a723092275c56109d502060408435127123261e4907d0b12002c1da48c7876a11ba040c081087e25b2403c84d100d220e1d88f9b0b8e1c02040c173010114ce2ad88830e7e47da040c53308121ca449c872312fa225c4bb8177118e020447b8349113e2392040c357110214dc1c4838d0dae22ec3b8868d0101231e1ab880b129122ee19682df20761b5a405c07d1015227e1bb85a48a6705ac45440ed81da1b8485840758a66026403a8d5e8e77096c173873a910f1ff4232480b87160e342ae907902b112a61c7838b01ae12a440587810e9d220e1c7838b019e12a2436cd9110da21fe39587251a0921b66c88c770e3a31e2251c3ff0945139612d84e490a71b5c5f888a2909b0e341c787b8907b0d2c81e483390660b5416c8bec9067271c16889e69063322c26b8cd8905f304466d86ad19f5205e34b86089027106c7cd401186da0d0c2a28010901307bc033479586ee411a3c6c81310991e2634e91628023004444346ff80222352364c01111ad1a9600888d88cc7004446d464b8022227a2fdc011110517d6008883c8b4b0044429412f802204ba2d0c0111af5166600888328b230044352435f802220c2054c01101510ab600882ac8683004440440e58022039218cc0110f290976008878883ab00443c641c380221b220ddc0110cc5039e00880e6814f004405341898022192a0c3c0110bf502ae00880aa830b00442fa40f98022205a077c0110b49031600880c481c700442d040258022009200fc82f0e09006618686ff0d51004600c801f06fa004407785990b22061c0c481850c0206f417b82f510da0d24278881e803f243448c401982ea00440bb80e28027197c2c2401181f203bc45d8319002206ec171887e802303bc45d88c9002203bc37888bb002603e417b8349031200640c3818509e2007c12e835105ea207c3f782cf063219ec12581d502e60d7a07cc5990b2206140c380f91a9a10f430240f982ee03bc45d801303aa0d0407c40ef81de004c19f8fad0c36000c46881c3118d24761c0902f21512456080810b1d31070e0bc81c281df03bc0e1c1c31231243e04b8f3c921b06240c291230025242e0c7827a92130d2436348bf865222fa071c0e31231075648c81d512c922ae16e91ba81c7038c4b2486980de27c430145d7868a207a275c44b09d6130a077c8ab01de24520ddc187030a175c0dd88688277121c1d7813a920b1e2c76a42bda3a6482438842b7857a0adc193490387d61222480c53507fe141247ec5bb0b721c0247dc289230d03d6007800b01e923e6392871d13d10fb61a686f106de07a43ce909107d903f67a180fd1dad23d61b7831d04c62262115c35b045520e626688388d7b13bc35e41458a6605120a5c53702950abe1ee82ae91bf090c46f446f8a7611ba478c54523e51f8e18b87e291df00046db47c78002346a17dc0011b7509b6198826c85331f1c14c42ad8de2240a130c36f0559064617d8190827304e4130418b83163c52476c34b21a923a61bb8dc48457091411544a38266128a431c2d510c508460008210850b000414248e786ba2d8a471c34d1aa91f8e19287e291b7159484e888b110523662b288830e29235e2b288d586860db4443c887214522ee1a688ba91a306240c586f306da0c9a467c6f1206923361bb832683a30d2c10941bb830e06142eb81bb03a23ac245fc357206e1d3a45dc63d1f590d060c38189068122c616884aa915b04948a9489585160bc21afc89510fe0d7c46448a788ae46aa452c693046d21b64bd872312d5196e1968537028d0d061bb8340838710fc0e145a3888a11a22cfc37d22e514362aa90a886d709041c0435f865a12ac1c087c30eda357c4a88a6f125d0d0633482348633004c48c41d58e4a25ea0e1c9750e5225aa077c8a512c9038e396896a80431524286401383860d9c071801306d20dac00c802103aa0bac07780f9030e229c471887f034a03347ab41d58386038c1b48319030e061447181a51efe3e9c0ea8eae8633070c1b480f991c608fc46440e383860d9c482401383860dac45381c306d20d9c1b6801311fa234448688ed030e061411f81a5031e3dfa009c01303860da407188b102ea0d9c1b488db11ae1bbc099836b00320084077886d019a03e43bc8dd481f30d9c1b488db05aa095c19883510f521cdc3a483831ebd038e0e1836701c624141a888f50dde04cc12b905f1191038e0e1877906ce24145ac817510fd004e464801303860db41b3836906d60d4447a897b114e241447183310dde04cc12b81e70f6e1dac0b888950c06196c49b921712d5004e0e188c9002646344ba801306da0d9c1b4836b114e04cc48286ed0682168c2cc86e50d560d440c38019004223d44bd88e304ae417c3bc88bb12ca038c07c895d01ae1b4443d8f5d04463da2071c53f06360c64225846f0ac2038a009c36d002625ac4ba871b12f5004e1b5836d06ce0da40098975086625941b688ba8027233c46683410d56167c2cc85910b46004c45f896508de23544c088fb115a242c4748963066204cc2af81e706be197c4a648d58b46166437289370c4a39bc4bd89050da22572467c3410a76231a466c439118f259445fc8bb12e9070e0bc81c30de6))) (q (q (ReplayFast.packedGroup 6 0x1d5a0a9c355019a064411781528fcf14dc45d422f8efa40b4366879b0f8208bc38847e58c8618cc07147d58cca070a15fc2bf0d4e370a235c46b19e91e1e19981488e7b16348ac44138736104a399c5550aa22bc2117c655045d06461ab82d9019a054c3be877b205a1e6c3d987c1032100be37a90908037006c017400980360022397c01b0e791b4e00d872e8c33006c3ea461580361cca2fec01b0da516965e390a7198d15b61ae80cd0132488217ec5390dad08be17e822e8a271c74679450ba1ee1152282c55d198512a63938cec894f03343d2446b8e3a33c210fc7790ef61cdc3d9821e871f15741c74465869a1692217c1a505ae09147d344118c4a21a21cec4d90ced0e3e32e85f8871b154c1c5c3ff214e01f432f88648713418c854416f8bd61bc4211883b04b6371a0b3ce69104503e60dd823881031594185831120e648ac35240518aca112c2a086f10e02416c35c830b06221a9430a9072803705bc040852d071a0e3c00d897d0aa604c437787bb0ffa129c3ba8051071611ac90b89390712180c46585470b7e150435589550a0a119200dc05106da0e741c5801b0102059c4548555125e16542cd82a70d4a255449b895f01f212a4720890704ba03da0b3c051073a19541c5816f010214b42b486ff02ce24344a4416780a202040b388d4873b006c02884110a1611ac1b6839d09ea1a9432586cd1152257c21789068a170e2c028808102de485c28590a30a0e151c902861b127225243a588ca8a1705bc040852d02620e3c1c6897d0dde154c25387bb0eea1ff4028838b242e24e4208816f010214b41c4838f0c06232c2a385bf1a821504355895501f2119426b85fd124d10461c58051010205bc208846b214613d428385651b8e48141a0861b0c62142c49c89490f9a232a285c08102de24cc4a3874b118911ae4be8935010110462c9859b0716014404092170312144c90a92050d56142c2a0861903da15b4208855308d515b602880810a0b05d446a446b82de0204296813107120e3c1c684110dde1eec4438954882305bc040852d07120e3c49f895b11a611948e5860287171044040878712921544028816f0a5a04c41c58661214613d42b286cd12ee1bb44af880709a605d4440438b871610464bb80810e3a25f21c5c0811292154400d805106fa05bc2968131071e0e2c1c6836d0d4a25dc37687e50a0a257c3a087810fce109c45486550e9e192c48342a786860d7a00dc0810b161624028816f0a5a0e241c6801b06860d7c4aa80f9242a186c32186411196104449c40f982de020429686ab030e11ac47b401b8102006c2b684cb0b161624028816f0a5a04c41c7838b071a25dc4a486ed0e3a225c3f2897d011e1d042138655214613d428885070aca24dc24680f9091d006e0b780810a5a04c41c7838d003625242a889770dda43ba00dc01b0b1616240288343054e0d7c0c387f112a9006e2c5858900a21e1c1a1835f12aa006c90a81870fe3200447b401b8b161e1c2c4805106860d7c4aa816f0c86171432085c1119624e4037801b011e026404f888111ee0bac14a4787810225dc393896c854f18dc90a405192361fc404087870e561c944bb897d1292014415386650cd21984472880b11522134352863711a2059446a48d18a8203bc380484d8cc2199404089370a8203bc3498700854f020402887f10f0e1c944be90730aca257c268843d124d014604087f10e4a25f44a4855102de14b4153865520e61c4c2b286cd00a2257a3f8c08112361c944be837906ee24b445444a782de02042968131071e0e3437785530a0910463f8841080a305bc040852d071e0e2c02884a68fcf05bc09880810a5a21343fa87170caa468c366880711fe1f9c0b38910885f02042a7838f071610ba400c08102de385c04f876f100224c2458c2e51b69225e0b78131071e0e344684877848222c241fd0d91135098e41f82cd04c60c62401c5410e0a1c0418686410c62097432590cb063111ae23588030eea385a438c45111c11cfe33085128a6719741b0920088d705bc1c4838f013e11aa0b7c16f0101022e04591a2895f07b40f591aa82df05bc44b442f81ae1d3c39f84ae82df14cc0b7842e8fcf250c26988768ce717ec352887906ee17b4339442f82da23520b7c87112ee14cc438891302de220426e89270aa61bbc1c4838f071a10bc49c85290e4a47ac48d861b02c6104445488db0fcd10be217896d0e4623620b7c16f1231244e0b6888109a625dc4be892b12bd235644084d912a921c60b6871d0a6621c445481630e56246a438c72b0aaa1bb42958133109a1de40b88871123e134c85488d5122524de4af84cd12a924d6390896c8a67225c0b8853292630e241c7852708cd14ce299808112331c9448d45338102225c48c853312ee25f42a486c90aca246c49889550a4e36a445485550e5a25b48f5862d0c6e17ec38889490caa0a9a498c92b112d24be18c892d91ca202c4a4492b8a861b243c38929a3d6160431680ef1247199444e45338a66257a48cc0810e562362040c08112cd24362a882a691ff0e2c1c68551084d14ce299889691b704cc3dd453382da14ca3c3c91b0e5a25b2299c53311010a9e1c5838d0f0e109a0c8c191054d14ce299889702c222a237fc5410dfd14ce299889711b305c448d48d7834a035200dc389071e) (ReplayFast.packedGroup 6 0x208c415876d0e8a357c5188b2515620cac1b5401d803a315403689e70ad62b7c4368c5306c242b43b08c23019a1e948a08c5d0aaa15ac43690ad184642a43bd87b30aca24dc36688e7016e2fb200ec833003a31e41c9838d18b91b3e26c87a4803b314c2b2883306c21bc403689e70a521b3c09a85490b0247ac2e0883b122e31cc39f893f1252007485a80c1080d245e1c78c5c907742b405b91410f4a033461146cfa15a15543679141184629ac3f790a90a162fb2367c529215a0d842aa87a50ade0334410902d0d9d20ce0368ade8ec301b48ad40098ec20022413cd450bf51fde51386d715791b3e56390a7183d19162a8855515ad185e294852713e5183612089a684771cb45e940798a5201e20cac6030dae2c82036c06d04761cac5eb823b0ad621b403683550e5a1cac11d90ad23461c5c50c88d9188a33fc65a86610bf606545be8241095605845504195996a14a40b08645042e2a840c681950c1a306211dc06d04761c945ec823b072601b411d81610e4a0e74294835514362a8c5bf824100de22ec49987ef18350e763968725073a118e2a88cd6873b14a450d8aa31a0216d42a088c519d20a062b787f71abd08ee0368da904761cb485691a313fa2edc64f8a851862334436e86d90a5204c419682d9127e06240288981017e32fc1788d5f0132185c07687431b120a645b0423b9b5201b42a8823b0e5a468c4fb8a7b19661b7436c852d127e06240288981194e0e745fb423b9b5201b439691a30db21b74294855101da08ec4dc8bd3149e2c740c4806f00a2118c5df423b8e2e19548d186d90dba42b4294855106aa08ec140893f0312260402888db05e2185c4b187f50e821db4413856f09b2301436b8a8a8c2f1b34313829d018e12dc4a784d91f62088c7de4281a48a2a746218b7b05b212aa11dc355215a26344d48a17048224fc0c484ab1302236a076d1a30db21b7438b8379026e0d3407688e30fca1c0c11d85410c2e46541408a0881db0de439f897d0b7e1724352406d82c23174629806d01da29ac63b8483167d159e2b78823088f1db48c240ed80da15ac436806d18aa279c498897d031a159c265914101da29ac6118447106618345f6456793ce01b462a89310aa215bc411876d088e29ac62a86d717d9111e1a2864506f225f410c819500f707b4352406d82c201b4629407980de118a036cb9b124e279c2b3897f18ba31e403689ed184501b61b186ef14d604c403691410a821fbc2da8bed167e461419982571ad901b629483630cbe1bbc1ff85510262245c24b856b0ade19dc410882317da217c3f987bb0eda1fbc3878963084e110c63186cd0d9e01e403d83bb097e051422384fb00da18541e9883a92ff24bc493c9e712fe249c62e498186921aec381492786f21cfc352863723461b7446891410a5215442b788230eda29ac8c286d7124e2fb24bfc9e723461c5c36e90fb00a231748a085290aa215bc4128769053a031c8568a6b18464504631809905b604524bec645042d25ee11280d492f308944b140a9815200820d0c1a1006e00824bbc0a91b3125d626c84a68423084414487029223038c3f2891092cb1bc48f5854912c925ce50d8721142d2576330895c92e3286438e8a1a891b14fc1d6848c836706cc8e985e90d3125be19f863d0b7e086410b831711f60e1a4b6cb090e422c3a4b5cbd90e3a2f5a4b4c1c323dd24ce66b8aa3126633a24b3cc1b1f0a2a8a4b2c01f0fc9258e2a891c2872f2a8460c83971a09258664a872719311efe8f7833f0f7e0e1a4afc33f0cea1bcc1b6838704760bcc0f68d2892bb0db4352495b89b2329a4acc4dd0245255e462871d14321364673423b8cea108c11d495597ae1c9c5e94597942e1c9c50c44c5898a12fc86d844b0b2d254e82d87030a82486a4a8cce70e4e33824a7ca8b186a30145df835b10a525361428212929714a42938ca68943112c25047098b72388a244c82909121c224a4c1b90981251e892911d021e043474746498b12458202bc36903d20cfc829894500ae19224a2c2190b8a084a033c0670049250e8548b8a9283223470b493f8e7e17ec071866510f10cd619a833314d924f629684d70e7124ee12b8097195524e626e87a4926f0ffc03e82a8926324c449ac72d0e5633fa499c55108c524c6639872718ed24be63c872118e51af62a086bc925b1594906492b8aca18cc32187eb0bf64272493c5bf0e7e248c0c3491f889612fc02a90e08b3315142cc491b8aa20ffc21449198632198a295c52b0a5a29b2261c52d0a4e298a070c4c3097e03848a84913983633a470b8aa291a73bfc10b4451869a1424228870511a6416a45ac2d1116924460f68218919b1bcc0f488cc920f42242de81bc91b7236c483490d9412101a483c833184523fe211907291b720cc46d48f78aaa2b9a472cc5d214e2e6a46dc9d905be2f8246ccc4505b22862322c3790c5e18e435246358c8a18d407145978a12114c2cb48d5875a48c2354c4510d51007600e84532355030600680c10041234e32186c6919718f481e48c59436136467448a9997e13644fe4897834a0a8a443cb0d11031c9c5844865961e213638e8b0c90771f6c1e0480b941a1154605480780b200bc0dd82349003097415547fd802e002c06047f18d9a0e223abcced0e4233ca117d17919d50646816832905be)) (q (ReplayFast.packedGroup 6 0x356426801d0246035410289e913ee0d6c41389d50039209e2b286ff019a256c3d24205909a32dc06ac01d024603543648549104e08140b48a30840b209c06a801d024608144bc853112be29124bcc1691611209e00e80d50aca048c3648549215a1bfc1b0882712eb298454589751319209e00e80d5040a048c36485490aca1bfc4c787bf12f20d84856883b0a6225ec253c4a716691efe2b2836d0e2a1b7436c86c90a1e209c3f281ed0f7d263e3648549215a159437f895f12f20d842aa883b0a6225ec3b38b2a92bf1594364850f214642b44af40d5803a213406a8169161d03561028123109a007455e836112e603543f78391118a129c62340d581aa25ca102c123003a08144c1c565214642b40e4866510660bca102c01d02d22134587801d024605a4426820515fa260c4c789aa930715540b4857d118a02bc4c14afd8ed640b44c14205803a21341028abd82e22a8a102c555003a213455e8205072228a66238a2916fd081660d86d70ee21e4c1998b7f031e079c11f806f04092af61b0801d024621342be88c5157a129c1c88c4695cf301c56bc09910e52af660d85550ecd29fe3938cb28247048c426801d196e15941b68171215a1c540b489f70d9a29ec64f8c2b15da429c1ad80cd10a61dec5fb87b3067a2af41c3420b8c0601bc105485d86721894376860300de1dac3b8885d0f6e1e4c8da498f8c0605c44c74123803a048c53f8ac782d2221a55fcb7d0e4e2dea53fc01d109a048c2fc856506da1c5436690ad0b2e2acc55f833d0aaa29fc6224abf867a15543938c4314ff42a4066877b14fe0e1a55ec2cf11ad2ace2aa89b118320e2462249b18aaa1c9c6218389182d17e668087271a09048e00e81230bf205c40b48b0d0c4a2bcc3a58a308bf3048c00e89b10aca428c4ae85f902d2207455845f98bf211c4522c169156126c60b488648bf305a485688648247007409189710aca428c32a89fd085715542fc4123803a21340918a45085605c419e8a550aca0db438a8d6f13621b3416787790ef61db43d9860314c2033446b4a558aaa311c5518a299bd242a2215ca45145215542b2836d02e2428c38a86550d9a26c43bc877d0eda1d043018a61071210ac52a49b18aaa053c4d84123803a2134522812312e21594851895d135229b640e8470824700744268a4514da048c19e8555166a2dfc85480cd0aca0db438a8d6f0ef61b3453fc2cf0f66235a091c1230aca428c40e895c9363429c4d8412386c2311c0668939087a048a536ca4514da28a60b88a2894db15542b2836d0e2a11c43668b3507122caa522d0ad072205c44b88a299546035660d86d701aa1daa357c4d90d5d289e522801c909b213400e8a2702d22bb44fb8553148a329c26c856f14522082522c16915da27dc3f78bf702e229ec22a876b145340b48538c9e944f1c7465a884d909a1c8400e816916120e346684a0789b21d9a502d0f716b125be16d88d6909b21340b8801c909b00744268169132e0e344fe486b831e3cda1cbc3970f4a0e440668c44909b00740b4886b0b9f154c4268a3115e6173c8a38afb0ece01e45628ab10c7a085c0c9896e8b9f0d0c2be85410b9e2ac24ffc61b0e9521ae1b185530e3a00741c68cd5150a27fc454876710d60e445ff49ff86861fbc2be854117fe2d8482d8455066601bc30d87710f26484a4f9c52d0a4a462c3648a7e93e3186c4c049e9996e42b461549d582d22bb24d8ccd715e627f485490ad1861264e4d484d916cd250e4a189b0921b2afc51484551325207631c881c88e30cfc1798d6e84ff1e7413f890d08e126ee30f86231565269e5208603162525264a484be930727fc4dd90a7133125fe5228603162d25f68bb8f2513dd25ee26c8bbf15162d9c2988ce092f3263450b85311351253e26e8c7e891300e424440678bba019a49dc15318b91146225845092031bb44804933866624ea40bc5b9102d24a64988b4e866b0ca419a48cb869a232a14cc32b0531249e26990ec8597156c16542ad869e0ab2473c72d196523861aa8357157523661a98c4290671cfc1a4806d030e14243818637031217ec47047618e5632d20a9c72b19a9020604b922080db0d240c38704803b0074040872b17ae0204392801d17b242b4040872d003a01b44dc8abb17622f4c5c983570a5203345db87a509b22efc2a08051125216d430d8a4f0e962c72040cb9b003b01b400e808102a615ac436415381021cac50c8b0d215a15943958cb5188a236466a855521521dec3d9877d0e82033403e893702a6258c366897a81031cb43928081161e0d5439687250726286c68087610a821fbc2da8c1b16fe0b7c1948241070203543e047618a521c942aa88c50ade208406ad02d214e335a040c76110660354225854100a21fbc473873f0c6e020449f859506bd239e2aa90ad0aca32cc6218c1707121b3449b8cd081ab1d8441990ad0aca0d544a5886b09b222a46538c35214e01f449b82d9019a1df43bd81530d9a1d043d9897901a921ae2aa87a50ade0334410886b186120ee621897519c120ce2b289f7142e1cfc4fe90a7126e1de436e86d90bf61db40c4805123d62604501898d1c2e271a3b0c99716122bb429490290ec2451c2a0892900a216d4518861b10d22ac23b0d0ad15aa0b642b7876115f624a43f78677946219dc562476186aa) (ReplayFast.packedGroup 6 0x27b447a81e91b6101de1568077132d0ab64c7801d12f20ddc2b280770a1234e438a85970cd619b435782ad0d9e285a284c01d0aca15542948597215a34e40b886af0d921bfc32a850913061dac3b6902d0fe6208c2b784cb11520ffc21383bb0982031c0ab835d13b1263e00e892d12f301dc50d807712e61c9403b801d12f2279c294855502e2263c377813312e226a44c6898300de1dac3b887ed13fa0ffc3a590af0f7615bc30d845b240a1504501498f90461db44c1c9a90c0626324bcc8cb12e125665bf88f58e4a2cfa426cb7f0e422dea2fcc84d0bf120ee5bf871d16f91fa6557862516151cbe1b790c28a071fbc15381ab05e501de00e856b00ee1cbc281856506ee24b469c8715125219ac33682ac8a0701dc1d4850300ee09642aa87e90e4a14a42b7843d23c91fa62aa85290ade13740a8450380ee0ea4397807704b22084816801d0aaa42a44ac872510461ffc3f481350ad621b462386f1069e16048f5836f0d56186c31b88f5064e00840f7883b19d2140c4bac43d19352566410902d0aaa42a4611801d0ad621b48f58693104240b463c836f23d618b431b834f0a923754063823711ea06ac46082f7018a0b1a0d6c1ad046d11261a58448925f0dbc09a834b03d240f44a2802f038606ec524492b8a9247ac027806c91831bc409a834f06de096c19381ef035202a2449c36f046e488c0d480aa907702ac35c86b303521dde0dd82368e5f01dc8ad46cf8e5a317459f87cd14d51abe1bb856524161c5436c866d03d20d343f28218875315ac49788c10e5a34021cbc79d125645fa12ccb0f0e4a2b7a0a8c43d1895046629481190fde054455192270c062d046af8b6882a31c9459f8a6b00f2318a08cc52902322a8c913883a82331c9453580d58ece2fb203bc17100ed032e2aa86ae81932084411902d0eda42a436b8603163d026e3b6897a80ef007403b809b110e032458785650dfe451c5848a3120522bcc3e6876715621efc56240c98e1625b204dc92d0b9e2c3a03bc3a90a52007406a807712ba2a8c2b290ad12ba2a8c5508a610dfe0d744ba4077925a2a8455183430eee232c2aa83690a5228f403b8a6116b240b4410809b0fde2a2c26c856e81370d9453080cd16b21dec3d9877f0dde0b3c0998a5b0662095c18482a303ca38aa03bc8cb147a0d0c3bb86f1092e0e4452d904f066201dc21e84dd14e501de44983650dde0b3c2aa81330a5215bc3d288211046209406580c9087a40b43b48a8514e609840a883ff00ee01740f287b902321edc04e809b04b103561d4801d072e035439789590d9d24e6410902d2152310a367c555003a0da42948979127228a436785650dfe428c38a866b0bf6260430d89830ade264c3a588a893072084411902d0eda42a43018b3492f342b41c88d0118362dfc104c24d041125664ac801c92cf03341ae8ad692b31cbc2aa852907da24e44c186cf21521efc3f7902d118a266a49cc55508aa1dac81690a9188e159437f8a0718691b3e2948c1b17c2159437f80cd06ba1b3c602472f86d20d0c1c382cf0a521c843978c4307220fb460b87d116f60ccc04b87710ede01bc0c787930f56263a397cb59019a1de43bd876d0ed21b5c60b87ef19c213648de40d58aaa0da406a85f90aca482c85687150cd61b342fd8ab30e5e2afc301876b205a42a4622472f867a11260f48944872f1554294892d072e11241a188cb0eee0b3c253c34314522dfc49c8391066e01bc3b8876f18361e4c3d58097031e25e44b34449925a34121cbc3970686232c224872f0fde129a485d0a91861129e1b285550a52129c30180790ed6344461a44a79326129a397c5550a521f443b5902d21522cd42aa902d215201e461a854120b627fc618444991960d0c3bb82cf0aaa14a41c887d10ed61dc43b7876d205a1e4c3d588231baa15bc26e84d90202112419b806f12b21d2c30d9215240a1aac2a0890b18091126465843d1691096639782590891256619b89ab17fd1f4636b860316550e5e1b2892d0a5225641cb427d84fa186c3e84983988e1efc5f0497b8dae180c5524939872220ea440c391183920ee36b860316591246066835d01010ea637c801d06d214a44bd89830aca1c9c440920b215a1c5454e85550cd6310c36685fb019a0d744d88939107648843d289610d7e023c26583a90921260e4bd86f90e3a17e24bdc01d125a1be438e8aa310ca1c7437c8529100e256621e8958900f15542b787671042306c81683912152311a000c1e9000e1e744a28001100d257e1ad81a521cd1e7e12181e706c20ffc32e879e92bb1c8454e484d8e3a03563908cfe803b03545d880d5003a21344c189b912ba1b242a485650dfe42b44af897b134e05a455d49a78a5215544d3856e9307257442689830039257600e884d01aa25540b8895d17ae2edc52784831639269e4108823205a1db485489a692bb42b42b290a314da2572426c0d5176214a406a884d12d72f4c3908bd8909b035400e816902e225ac1a18bd91372293c55d884d163a01bc30183370ed61dc43b7902d0f261eac5ac8b9306ce0e441c38b87059e26ae0c78097131f09d44bcc27b060e1aac5a1820c909b0d942a989b90afa2efc26c87a50ece03345c3839117250816294852d14f5035600e8171040a03542948a2714e9081606a801d02e2462a091c623153d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c3a38acd156a0344400c1a51eb51fde057801d0fee134c1b680f30ad62e844008abb15aa069406888531eb520062698529019e1e941b0835d17251d1e06784d30a9e14a42b787a510420d848168942815f0cf46b7836d003a15ac3a387ef22f213dc0578733a41a19a415585071c82144e8698236815f0b3c5d080af14562b4455b8af5034a02647d58f3b1d6e40cc7c140af8e6614a440080af0a2520065408c2d12ce32e23a3c01d0e66331c58087470fef0a5c33482ab1b8e212c3288699087a21423a3c5290a2640b4410856f0c8b10f48934513a14e224a04dc467019215ac0bd809b08170bcc0e4409b803a102c269854f0a52144c2b788211046026c816876d14c21d3c44b440b8a26102a233c0c9003a15ac23384a7872205ea233c529094e119c322911b0b1e1d1c38ec73f0cd2483440085070c6e23f434c458f94ca1d9c5f3446786861c743fb8865210e134c2a781c9059e14a42b5856f1042208c816876d121a0ffc4bf846712f62882233c4d30a52153c2b788230eda20848168133019e0fdc0aa82f9060a1eec2228467147e180c2c744678ece28cc523818f0a820966233825892ff429c4bd8a23143e063c11f88531f192436411876d104240b44bf90f31219219639f85470c7a16fc41dc0f7131e09723fbc2770e3b0d0c90685071355129e253871c8e8f15bc4108823205a1db43fb83f706c2290c36b8b808e3b19145f6911b0b9f1d9c53544a78a52144c20584a7090719a428f88190e8d102e2948733198e102c3b688230ade3cb467884831525144e294829704ee129e269854f0ade2084411902d0eda129c44b90a709672e1c36b8a4e894f134c2a78a85121a1d9c1fb8361170509de580840b21ee169208cc1e7047e081a064c0c902c2032408c817118f109662b787a510460c0413b4119803a0324294817104b2446c4f98c6a8193032400e85cf0a2627a42a784d302d20462064c56b019205ea17fd0f72309032600e85cf0a261c7406491f90a262a8c2948343161e28a4253836720c9032600e84d323f2144c2b5883b0fde0e4427b894f00fe1b9c0648f7909661b4417f87789077134c294856f1042208c816876d0966225a38ecc6b19e614a45b78b011526180c037876b0ee21dbc81687930f562d6461c8367066e0d0c1c8838718160b3c0c780971f0a09ec18386ab041a186c90a4513910220ec23591f9136221942b5886d0a261c741c88a548e3b1c742598de91541144e26985290a262a8c3b38c1a8a271c741b28aa124323062235c51308d5173e00e85cf13d222042da85410b7e1aac31e91eb02d229ac63189278132249a4f4c16918d522062b5880782d221b22e7c8070c7a47ac00e856b13d205ec2da8541003a45e42e78b0f003a47e429489ff119602bc44049ff819e16d42a0863d23d60d341f6836707220e1c16789ff151a294452e8361013a21ca4ffc0cf13fe0be41b09239178127fe067921915cd173e31e91eb0b9e14a44f9c0cf06ca1e924f4cc6b0c7a47ac2da854122f247e429488cb13d22a545818bc906c21e943b380cd181a0e4461d49e996022f1c1c68cc6900f007440349d5819e0d843d24881a1522e541fb4807900e220455089b18ad605c4436488190ca201c23580cf09a615ac43691f90a521e943b3836506ba2204624480790ca144c38e84d30ad621b42948807157926ae39f88010c6e416a4d3cdc72421266e3f78aa8932728bc0388af8931f172410b497986fa456a4adc1f30fb20a724a7c33d01e60f0c12d82e51bb123de5b28ce2828b239c0a242db86b60b6a2f5c5bf0e7e468c38b85eb030d23d60f4851e914701c456746bf8b7e151c39f81870a0e199485146b788aa228c1ad8a42852f07a419f836d0de619a43ca813f0e260afc46641458de60d143aa81eb06e6096c09b8a09028a0a5c35b86bf106a097433287a0828b02e40a248e78de60d143aa81eb03260516072829c80e304c42228d5d028a026403848d988aa29aa44bca310dae2b12233c6ab1c81102e4058a9285ff29842058c3485b70b6c44b407188ce0bfc038440b8ffe1db42698529088a02640a292250816119a454c4d31cb9224e5c790a9156d0326587807f15aa1b447bc409b9046032404d4853887a13e2413c55111ed01de16f8076855b0c3c2a18893029901de16c8bda803b0ab403b801d0726159490686ff91ce314a367c18f049a18847c842ad855a01dc4fb42ad82d205c4367807715da01dc4f982ad14fe27a41ae8cb7104e32d2367c2ad00ee1c8465942ad80ee27dc00e892d00ee05a465b8171040a154c38e8cb515da0d941568c2b215203343bc87a50eda256c3f780ea855b05c453d855307222fdc3b3843d129d03ae53d86d717ed01de0758077055a14264f384638e5a285a03bc077003a0ab407583751b0a031c0b089ed0a5215ac1d4892923461c5c35786d906321b3c5bd84631302186c668874b1539118e1d491a30d9a31cc46c8c43153a214c60b439d8a8248b402842ad82d201da075c077003a24b40758a1b003a01dc07581690e4a279a075c16102d224b407582ad08c624b4551892d0a52180c3b688230ade10f48f442ad8e4a29ac2a985290c061db4411856f09ba1c940a840eb82c205a449680eb055a2564496856b073a21b2156c92d0ad62d04465886c81d70dd46c280eb02d2) (ReplayFast.packedGroup 6 0x1e40388171072501e603c807102d20e4a03cc07900e208145768cb709a627ca04dd21917ed01e600e8ca900e3026c0b0801d00e201e43968ced0e5a14a41658b08813701c403c872d0a52026c13b81f2850303445cf427789a6153c396837d0ad624a454e87ef050233820f9c4d30a9e07ca12cd239180507ce54e8767182d026e00e807100f21cb4676408985be0ca41c04079803a01c4044809b00f2096426991eb0c6e16046d4873f0ad607cc3f78395030e199432580f300fe36ac6d384d30a9e14a4165856f15e60a7c57d41f384b2134c2a78da9164a14a42b582cb0ade2ac4562882b05be1d1408a8abb0e3a03cc03f81f284b336a42948b0106ae19142aa87a50ade03344108c39205a1c742d2407981360224038801d0e7e25e438b91a30832199403c854f09a606e412c8349030e1c0c31b818904ba119a12cc5290ade208c415876d0e8a1f442598a3d04b2296a03cc7170cca1cfc5498cc7037215445b7874b00f2186c4688cd8813709dc0b0809a84ef022403887250a5200745518cf30a9e134c2b787671046306c3b687ef1abe33a212cc2df0229026e00e80710e4a14a467982cb161d02260448161003a01c4395809a832b40bc08ac32b06aa0daa04dc52919e20b2c586408980e21cac00e887f12f233c4269854f0e2e1954395837d0a5224ec1ff856f10421fcc21383bd087a3262038c07102c2015a038c089003a045413b809b14d614a412c854f09a615bc41088230eda1ffc0ca860300e21fbc59b409b84ee022404d8529003a29a46348b3d0a9e134c1e54277822a022402b809b003a29ac29483a911c615044ef8c6b0a9e15bc41088230eda1ffc0388c62822b022404d893081932574551408982d2015e02b817115be026c0648057022a05c48f585810b820d3c09a86f30a52007413b864d0c26183c63584d3019e1e941a883610e260c9c0108089057208f45cd42778192015c08a81710a5200748f586330b0217041a78135223631ac06787a506a20d841ae8b9b184607a4325866d12c909ce1e18866822b015c04d856b02e224a202bc0c9013615ac02b811502f5096659c87cd18ad045600e8277022a0964518852904e6153c269856f1042208c3b687ff12f6180c038899a84e72aac3e68af084b312b457f4115803a09dc29485550b1e134c06782590ade1e94411882506060be41ae876d0f221ea43b4859114c228f431181c9072209341678a5b040e04541398fb88b2314a430187d11aba164212cc01d04ee09642c74567859e072212cc0cf09a6155409985290ade1e94410893905f20c142b38a3b150a0ffc3dd8445151207241c88541059e29640c782588acf14a42b788230eda159c6ae86030b231fbc5b3458f803a09dc2c78b6f15261f34663458f8aaa14a45488b6d22be0f2a13bc52904ee2c042a784d30ade2084411876d0ffe163c3f78a3100e22bea2c7c4d30a52153c33b44ad945e134c2a785290ade1d9c410882315861db43ff87ef132509de0e482cf0a52155413b84d3019e15bc3d2882305f20d841ae876d095a163c3f78a61247230d22c7ca610ece2f82256c2e507da12ca13bc5290aaa2a4c13b8c390a1a0d7406687790f4a1db488f87ef101509de54981c905ca302c3b3911f0a82390490282770d721acc1a0831909e9015e04d915b00ae007425681128acf14a42b788230eda1d9c3018b28895b2afc44380cf09a6153c294856f0f4a208c1ae876d0c0629841c884ad0a971c9c5504057803a015c08944ad8eda2a7436b8c1680af221c06784d30a521e941b0805712a9044e2548cf08193026c06481710751032600e809b022647e406487570a5212b42b788230eda2a8c301884c895b14a44f9896c8193007404d85f90226032213fc0971b35044e269875681931d5c4b68529019e1e941b0836506ba311c1f6896a8137044c064809b03720074064809b02d2446c0898da923461c5c33286610a5212b43748467069209fc2a7856f10461db40ca88d914a512b688d85290db609740c4898104fe153c2b3427f98ae15442c741b98e2e199433091a30c7a16fc2f588d10d3e263c36341138192026c0b4801d23461b3438b86650cc210642b48379026e1bcc294856b223624ec2a8856f1042208c41287b10eda1da414e80c7037205848c284ad0fb2212c3748c23080e1a7c35386b70b222fb42a58345221e0a4c047827f022604540268fb6895b1c5c33091a304ba207446c8bec88cf1c5c330841923460de409b86f30d3e1a9c2df895b064d04e619f8d6e815f0d743d2409b803a032404d813908ce05c405786690556134c1a381350de614a456f80cf0f4a0d74611872f04b61cc40f788191b7e25da057c01d013602bc233c17118d504e600e80c9013605c463581390a9e02bc15586cd17da308c1c48ade83e716040b888db05e23dac8498020815f05c4057413982e231ac269854f0a5215ac057866905561c74366893b15be033c2b78821205a20140aa84ad084a08dc16088531ee90306325866502720d7c0c4802f018207ca057c4d30a522e6c4ea8ade813703242b58467013605ec00e80f30ad60db419e8d6f059e02bc3fb87ef09ee1ccc269854f0a522e843a3856f1042208c412902d0eda1ffc3b48893112e03447b08f5b038a045a44bc8a31449224e3a790a711522e3404c8a408e8f)) (q (ReplayFast.packedGroup 6 0x295c3148c0090a7063c13a483b8a8a209e82d88258c62190412e481989fa156c0a38a8e83232dd46b2819110a51c665c888df185d064642f883b0656093c0c88867027a0a0c38c881918211c661bb8565104a209c38c486782c221f407d837d133e0e043e0902d0a01217e0b0819110fa093c195883b032a2ba461482d907021f0481690a90aba32720c8c19110a705845824191a15a0642193c32704620b32141cbcd11be332a0c8c34f10a6145441d8373032247ac2c08c110c62190435a82830516097432580930589214e0ca8cac907705b450848278cda19ac2cc81870c8221c448c4825869e152436c86dd0bea246444587bb8c8216623cfc9b711be27ea298c4cf247102b629880ac8a030fdc280419599ee065458281610f3e2a620caccf706fa10243d880fb032a267c1ab8b75199630fc195824f0aba24720cacd65032a0dcc67b840918221e7c3dd834904b62a6409a8dbd12551fae07d9172832b35941be84090f6203ec0a780310fd60df420487b1032a33dc40cc37703222a642b28d390a920d3c263c5f50e29065616f82690f762dcc5e58195098d140661b89a11985131e0998c430a02131a3f5cd6506fa10243d890ad19ee06461ab8b7519d6093c0c883f68f6f445416641a1869e15248f881a08ec31eec67b4731837203dc56041838f62104c0c18bcd0ec218f439f85b50b7e141c60881870cca1cc23b0c8af19fa0e2c6654749987e226c66d470f911a30ba0c1c7b108260d443b08165160a16d42a081828b232f342c88cda830709a45e681830cb61dac81690a7199519362da854104d216fc8ca863d107518de18a825f863a097c44c441396ea0d443d886370e1e19341a8876100de180c3b887ed18221fbc66d843d1996104c648464d96ea09a473087611032059458283590dde04c419482690c0612ac3b5876f0f5630fc12b864d0fd61edc675808f0306209c3a448198ec209a473082ef10662064134892d104a0aaa419c357115520ae39f82ab241a141c06248258496063c425819b1f0d1c3e1a887b10c6e1d84412882b16ea1c740b290f906de46ec1678c11160a0d2412d855f0c061dac816885f1baa031c0398d1d219e1b340d5870f0caa08e491181f1014a061c447482b96ea1d8438e816521f222aa413c6ab0a823c32412c71d19f920660b28b068b2309142c846378c6e0d42405c01315051fde3b5902d1c691d1639f87448e631cc43884745873a24fc35285fb0d66462231bc16d16ea2f340b287f683131cfc46880ef0c6e1d140c447f78fee2c123ffc58f17f51fde54c858f19950ae60ca90a684ef248c41940f78e7e0ae407b86df04ed1ec63d88cac898f2f2c5b98c0f098e30f23f9cb97071e31622c8c32d0b211fae29b806f23f61dbc3d5874305a2095c13a8e2709551f661a6903c8fa3470446b40ad949628e435b8a82814b029405680248f6324a463783510ec2360467b83510f621f360b28b048f630d5c3d8832d0f760fb435789d719d630fc3a7902d0f8209441c047bb99960e3c5e647b18f3e33da1cec4ef08960e72298c7b10a620de45da47b196ba0e3c58c479f96ea1e461bc8cca8ec305b454c47578bf621c23a3d10d0c051d1612e91668307304404f8cda830306040c187b68a5f1b444ec44138a5e0ffc209460d8e8a18344f247458492090c4ce473381e63d5a398c5e50d311cbe09891b3085b111421646b78aba1e7a353c53b091d08ae11587c105af0d5412282d68c0b212c30246778f02240216bc2d707010f3e1e783c88c9b095c45c45919c2e0b7481d4351942210fc1a84297925a0a5a263c35505a2095c26381148b1f223430143798a6e188c0378603235e479a0b7c3790e2e468c09b8d450fd603b40b74351942205e41a885910b1d183e12088be8b1f285c326858f133a276c4d7853102e626122c7c9f713521934307858f1371183e127864d0c1e36a44dc81e713fa35cc4cb464d8c1e27dc44f834f1352260c4c689fd0c461dc429b806f07fe46a22c8ca170b2227da2f6d1c5025222421e7c5ed079e08da2c8c5910c1f279c3918a1a8bd7195444e459186a214f4471834d113e26e44cb838f13f90d46508817906a1163e298898c86a328644f38729142d006e041801a85f303ac03c8071003a0a7c2b38da9104e030465484d305f230ac1a88c52818347ac31b8b250a921cfc1a781350de60dcc15c89ab0181159e03884b3053f05c4075c07101361bfc0388a7b00f201c400e85670e2e19942c780eb053e0d24233429f8a5a32a42698c2b01a20e545fb40eb8b1e00742b380790a5a01c414f8ca901d6153c26992268b1f026c03884b28acf026c8ad44b38ec2314a256c4d304ff033c13f4467a346119c374409b803a05a40388a7b0a5a32a42698aed019e026c0578c2a813700740388ca900f2026c0b48aed09a629ec29684ad07222fda256c0cf0ace09fa04dc16901350dae170827e8137026c00e80711952462c1c88c2b07220be426980af15d9026e00e80711952026c1b5439585aa09fa04dd18b14f62bb41ae809a86d70074038807906d632a213fc27f0dad0dae5768c2b14f6462c5fb8cb50cde29fc2418bb086a30b64010808f10ea2bb217cc0d1019e2b2a15cc73f00da08162c48204853f1cfc38b91a30cca09de36d825d03122602102c6650c9507ce87b878480f3) (ReplayFast.packedGroup 6 0x32b208cc03103f60d0c0b4921706a2421c0b88119164e2c645568b51147214dc3fb86d6823305c490b816902322e1452b8ac10ffe2fca08cc34306ce0e1c1678171242e0cc40c782070a82062490287050c361aac104809704f61eb43d787930e86180c08c8bac841305a45258a9b145a08fc4054207817e081c11f8bcc83f731bc0fd8b74840f2a1c43541fb98220bdc5a681fb040e092c2d58a991eb2243a103c031086e0d420fdc1a1169a0bdc0fd41898e7e08140c441fb8b5630420f9c55f0715078e21b8cac832b0904009c013199500c60188cf6815b0b5461f4031806205a40ca4031806205d40ca407389de112c0f185650cc6246436c86b303f500c65ba8b05032a01cc056803102e2284461f8a9916b21de43b687850fde336a018c03119f901ce0568195006233f45088c1102e231041988c3f15320b545ac8863012e1de43b680730805050e1b487e0815b06541c880ac81bf1e143018ca2815b065401880df0506304467e8a110686421c05687070c62050c1af81ab199609340c786591f26178c6a64143817e2a1c84040df82e20652039c1fd028500c65ba8b05032a05c40188565002202b2018c03100e6065450887ef02e20d2410385450e0e39043208a990d6a037c18c812f91d208da06fc0df03e604ba103c19502e202b66568791153101ce018819505ca0722018cb75015a01cc0188c1118de2c142a28e410d561b240b88a99142230fc2cf87790f5224ca018cc11015a1514198820900620d0c9028e410c361aac8438235132a025c12682e1031e09ec3d687af0f261d0c103878503ce2bdc03b8ab8846b151472086ab240a186c364813d1422025c11a8077017e420211ac09706620c7412682e1031e09ec3d387ad205a1e4c1fb8303040d08260ca81a382e22a620cac07318dd02b65ba80ad032a2fcc1bc8bfa832b082465640ad86a201cc0d18235032a09545338a7714be0db40568a830aba0e2436684f50e2a19ac283920521d2390212ac35100e6068c0ca823502e2314461090eb18b21adc2ae8b970712093e3669210846b43d45f441a395b605c4516419580e6065454c90ad06e61bc409a834f21d647ac2c09211009e170481286b30eca1f8c15f8234832b1c640b887f318a106461a9832b0702068c3e1407784aa200c31886410d660c64325407399ee2dd46b2829104da01cc12781910c56065403b827915320b041a98c3e858303ec1be899f049e107a0d1c131034501de3158a77185204c41a982d900ee0b041c0441f87021f0c201c131187e068c60842c18f861db46af87ef194509b61488195195a09b46f0829d06e2099c8d1830f058208ca166c4d5192109b66b28291032a06440398cad0c5609b413cc34904cd09b654c826d06aa2f32136c26d0ad2151409b824f0de20e043e1876d1abe468c38b8cdb104a108c3808403090a107a0d1c09704ae068a03bca7717e601dc61480970112095c13c429180e603ec0c8849e84f3068c3e1426d85be3042131c3490bea416c049908c814f1514173825b05220d241bb86bb014d09563ad880311a21ae4336864a80e728440b28b0500e635920fdc0e901c101ce039837d0f62064414181fb047b08f43188641123217ec35a8870847b1514805875b0b321aec336866283f718ac8568357029e093c1be8e6107021f043e1902d0eda2a640bd823d0aca13bc2258255011e051c27e8157018e07ea12ac44b0a8a123c24686b3123108f61ab824f06fa39841c087c30eda209c60841fba1c61b6448c81e38d7223520d1c7a90eda051c0a1827504f213fc10181fb04d9067603e865d10f6410c86b40a78d6a20ec18c908d111606ac0c34073832218ac03989d7049e0d5c3144073814e0df43d881910c560dcc0d1834904b601cc16784e51b321ad414183191076222c16281ab01c501ce1a48357049e0e043e0902d033a078c0ab80c71422223c03986bb107506763e0902d06ae1e7c173819d018e078c0ab419d84b60d241b9819d1a3a002c2ba41a383460df412a41a383c60d5c12781910c560e040d1879683c7156c28241a386ae0a0c12781910c560e043e2878f0f861db41318c11018e0df43d8824f061e0c341b98a991c2e063c66d881903c6068c166823d10061b7c33580ee84c730440638357049e064431583810f8a1e3c3e1876d06fa1ec414183731532385c0c78cdb11e220640f181a304c620ee2a285f51116097240cc43100511c6652588df1505017e1e9805e814f0644315808f014e2a6438c87ef0b3e336c5ab87788e330df40538e61014e06441ab824f0c5618a61c087c1205a167e61f874f19d5037e18e874f0e31029e1ab837d049e064431580df0692029c12a8380814f0a0c0c8862b011e0df43d880df06921f0c3b687c1205a0d5c40c8157061e167c063830d024a023c31590cf014e18a454c88279c2e336a053c405014d04be5dd88df1975037e0c8837d0f620dcc1ab8545049e18ac06f8381059e416c3188641104a192c38a8517050604bc18c8231005d037e0c8837d0f62023c1ab862b0f821f0c816876d1032055c06380df14220dcc2a282e7104e39c218ecbc311be330a06fc19106fa1ec414180df04ab369460840df829e0df40bd87c1205a0d5c315808f0f861db440c8157018e04943d4837310760b1c06f8255063a101405388530c53))) (q (q (ReplayFast.packedGroup 6 0x2e6a15fc2f913710a464e2807117e909e63938c18832b05a413c819517d90a0e60d8721182d09e60b281a3834606540b489e702c203ac0b4856b050609e4494428382c20a0621b80ea817302e48b5427d89a6279a0d1c165034509d6210883884db31ac2688c4a84cf133454541a3832a22041a48169034601e44f3425186920c7c537884c832b05940ca82510e56099c0e889c684cf2fe403889c884a306543968437182d08d63928bd884231cac5eb41cd8c06268a0cac1cd02ca08440b08195046a03ac231423584220df41a481a28423084449a421586fa24a2108c1650e5610dc2b38a18840f153c2a88cc6839b21fc0b2837d0e5a1c941d4834914de07320fdc4cd177d046631e81190e0507e63958c18839b07340e8c0eb1b5201e20e6ca17032a286a0d1c26714de0ea20cfc52d0a4e2a2a0c1c72b154105be099835d0dda1d3c3bc876d0e6e07e41df415b883221b20a7c36102b504de33482ab125a1a644258dc7086e1942073c3011f0903960e68f1a81bb0374732403180720ed2009c013063e00c2045c2cd19d5010604390c0806301040b48030806f448448a8f31020a3a3a018c013008200dc01880fb069a1bc45a687ef011618f40dc85bf0b6a356c28387cf01ca0bd40a79175026e233c0af81eb01cd053e0a78c3e81cb1f3c3aa81eb06e2141c072815e829f03ec3738def09ee03b47f9408b806e004c020816f1b01010601b80130de2010404581e91b6a0da413e408b806e022c020814f0fde05c40188c3f160a22bc06690a90ef21dec3b687b3179a2a6466d879905b5053e00987ef1a8a00c407d834d03920db43df86bf015a2e8463d821109ee3e84076c0fb040d010600980ed03d201042a488ed0b0103b601880fb01da05ea03dc31700f503b601880fb01160bd44cf80130a9216d40a78b051b02004c0458581006e47ac2a48d530c66351401880fb01da07447af83170d4a03ca076c0130c7a022c01880cd01d9022e01b801307da0e44045414f830609441228bca811700c407d808b029e05ea0c1cb97048e31b20a7c013164a3602056c50f0a2e131c09f408b806e03dc0c14037806e05a46088031029e02b401b808b06d2004c0f48171153230fc12b8cad160a14dc7178ac8829f022c1f6801281db2e440768ad2811700dc045819f1822004c01880fb08e202b45e681a31af200c4009816919fa1bbc2a385250c7a0d340fd8257029d07ee2928ad30e1e1b5a07ac0f50d89022e0098037069a022c0cf863d0afa16fc4a991950cf216fc6a0843d1091067e01b81690305037e00580ba8117004c01b816910ca060a01bc01301be232c6c0803701be0ddc00981e9069a1bc40208569011500de06f8013004207a40e880370892067a0a7c097066604c47c28147031a1dac6ff821481bf31bc06f8c1081db30f4614838f185d037e06f801301da2c942df85b50d5615043a48a9881db037c01880fb05e20b7c00981fb029e359458288e30a8200c407d8013017e2a1c0bd80ed01f613dc7a18207936a08ba0a7c14f03f705840c1c1831609037e63780df03f6081c6088359002616d454c85410b21081e10380df002608d43988c14846b037c67e864d0025053e0a78041808200c2103c0df00621fac0fdcb250025037e637818301be00c20c1c7611959037e67b8cad18222f345828355049205843f38a988063004c18f835102ea004c06f88cb18de0d4401887cc81bf004c18f80de8233085c10c85c9062e1baa06fc35102ea1ec2018c1831959004e0188119069229bc5ba811900261fbc0b4817507220d440b880df160a07ec61f40df823200c406f827719f9037e08c801302e205d41a8839102d21fbc5828a9901be43dc2cf4013802631ba0cac0f70469004e009811900620cac3f7819501f6081c1ac826d133e32b466d81611532037c255876b048220145e6837504ea36140639239087a2d6a13acc3f1bda33ac2ac828084db081c0098161195a2a6430189ed0eea04643f78cdb02621bbc6758559088a0fcc6654207832a03ec08c80130062081c67e823586921c5c13b866508cd081e08c803101ee33f20cac01302ca0d42097c2071055004e6378235023200c41a88195002604bc61f87ef04d907ee0fd8a98825f21f43f78b0519fa09dc54c850121ee037a009c195133e0d44009812f160a21f41958c3f16b2092c40d412f823200c45e685810d761ad40dd812f19f9004e009899f023200c42c086bb0d6a33f449f887d022a1f048168501160906560bd8195023200c42c086bb0d6a2f344608776832b00c408c80f70329046608c817518de04640188437046b03ec11a4195960a065467e420b866e082a12ac7c30229004e1208013160908d62098cac823304645ba41fb940a037a08cc255006207ec90b8351068605a408c817104ea150438286ab081608d452b8ac117e637ac60a423586a208d454c89330f4e1ebc816874316b2180c574423586a22a6c11a904d126509d60b8921702d2102c67e835104db2a6406f876b205a2d645824255823230fa11aca9b0c0632c2104c66910560aac103c5f3046d046601881fb242e0d4408c8b7518220d0c1b38387040e150490287050b8218b435985030eed081e0c7833106860d9c1c382cf02e2485c5438a9901be1dc43b787930f5609d413d83070d56485430d820d00de) (ReplayFast.packedGroup 6 0x9a4010806d046a0aac3348349025d0b064cc8725132108d603680a905f200740d1897104a21fbc11a839113cd08d6506856b09ee45e44cb86e701e608d416089d88597279c3958a18839b280c50686e313b106b6425885082bb255c4969178815310dc036c06d0152159c2cb40a980da09a40108349022e02a412d88b106ee02b46de8509125603aa054c06d022e00743f79179034609a401080a9125643ac4d3411780f225ca054c0eb02ba265c2aa856f1042208c816876d01521d3c4ec40e986ae0d744e540a9803a0b940e6898880db09a4010806d0ad602a44948597067a0da41c384d309b213744a8896101d2044a054c7ef22f208f4209406d834609a4010856b086201b444389290b2e0cf41b4838707220b3c18e80cd0a1a1dec3b4811700ba2582036c26900420d2438385450c6201b4165830302e20ea4054866d03590c0e134802106921c1c318854500da10c42b587ef09f61c1435a81a302f622c43038369070e0a241c5828b0606253c1bf438b92e619b44748fa086ff00dc20d83cf025221847b981d31ea90c0e3f781a304d2008411e896d12e6213406485550a5a0c0c2b7431d98861c9c62243039042208c816876d0a1a1e1461a42cb83de1012157c5890b161eea074c0e9051613b2131c8f913d61cac50e415d8a5a14a44c34129a38a17b409482af02b9068e13481a284a31c9450d42358a5e286a111c98313ed051e19b852d028d053e33e814f0d021a1480c414fa03e1a2c80d407f8cee053a010c021032a08ec115807f092e088c4b889730df21fbc8bc899706c20e4450189d9046a0c0a111c49706da0e445d080f3132e27644fe80d700fa069478b410982123a7a03fc22b0476065401082230ace10dc03f80cf09a605c41b084030a5a1e92111c195045608ec010807f0fde05c40cf84d313a901fe1c8822300fe10dc443407f84461fbc90b807f12d9088e0388aec80ff0db424b856b09ee03cc2698ba100fe3c647ad822304a10086115823b032a008413182cb06aa1cac3928303892e265c50c8a1b069229bc07b87ef129627648bc82cc8597279c131c021045608ec0ca856b060647fc13182f916961cac673852705950c0e181826306c20be45a584d3019e317c3d24263863a0be2010c9310a12008418f83be804324c41d481950ad605ec1a4822b0476065409a8549045e16048f586bb0d6a0dfc1b9881f0c260084325828b04c50dfe24b87ef0b020d2407984970ad613dc8bc836107160dfc1dfc0710dfd0dfe28a808f051a0dfa1c5c60d1ec2035c621872d13950dfe24b856b09ee45e42a780cf10e609447818f5506fe07f459f42518ad645e427b8f60845f2c243968ade845708ac0ba8251045e10dc17c8a0c845f08ec0ca822b04a208bc0ba83bf07160efc3938cf0877f2c041be83bf0812015c505838f13f10efe0b8831f05cb03ac4fa422f845605d40ca823b04560944580822f07161c9c1728b70871712a467742e591be1c9c664422f8fde05c41728b6f0a5a15ac117838b06e233121c5c8df198d0b965488a3711be2a02128c25102ea08aa128c22b05ca0dd411d801d02e20e2c4b98251077e104e4b984d9118a1c84670425184a20efe3f785f884a315542fc80c904a214b41df92270f090efe1df88df19c10efe65e872119810e2e00e81710aaa159400890ad0b2e0e2c816882108060efc26e843112c1100e2a58a9c877f14b42b7438b8aaa429c485423f847e1612172c22b02ea08ac0ca82e506eb10dc00e42e5910e00742a286c912d908ae115837505ca08ec0ca838b077e100c580872b0e4a33c4679816d01ee2a4c61c832d0b4a102e81782d6880701c450643bf845631aa1c5c22b06ea32a2115c375003a0b9411d856b0716100c39583bf07ee102c43681830e760cb4622893b0aca08aa205c5290e4a155413b86bd19ae429c8168821087a0d9c2b7440387160dd400e82e5047615ac1df840b02da1af44368a6b0aca100c3bc876d0c062cfc49d842b126e195436e86d920ea070c18b8699205610f48b244038d7a100a205d1d9077e102c49d8555214e40b4410856f087a4512205c27718ba0e3463c4403a14e24ea1fbc16d00390efe259827707250e2e172819507161c941828277161d0e2e0ca8ade86eb10dc1724371a14e40b441085550add0d9e67484d719350c765a5830595be1cac58643038ad647fa172c23b032a0b9467683018e5a31aa172c56b12521fbc1d48565215a0b94584836118e633846218301153a0c0c37f832d07523344115c07d126e1b3411543038ad624a41a483a90a8a0c7c383863119a22dec922806d0bd61612180c555069205b400e8a170a2a136406682d9011e21ca172c56b12521cb4140cadf0502245c37f4281863e2cfc46f8c5c84eb1334166423b83f62e1a11ac6d10d8501261ae82cc8037012400d814683f709d40ba823b0502084411a87ef03f62f1a140c23b032a0a0455d82110fde2d2c5d58b9b178e0d5c3928bd901ee0b6e5c982cd81ae1e92140c23b042208d613b8235173509d61408b8682ab111406784d90a4e1554099856f0f4a20844118305205a20143dc827502a90afe90b829e85030afc4dc82cd02e20a02166c95512d61fbc0b88a4f01d615143648e410d562efc4938bc68583035c7bc42bf857e08ee11d8b9a857f0afc5a582118422)) (q (ReplayFast.packedGroup 6 0x1aac8958c6314d611140c34167825e015c02484972256318c2228a6b02ce25642df86ab030f11a45f641678092015c5358c63092e44ac1c984c30a9e2fb491391b2825f15ac02b886c81ef025c04e8a62812707e45f6405780ae024c024915c8127015c02480930832016c4cb409381ee012402b8093004204bc0c48541086e236c2da80eb044626a44dc876d04a904be0248057012610dc05f849722f215ac27b812f0a9e03ac4cb89f71406271c0dc809f13fa26a46c7872e825f28c44c6843703a1024e02b80490a9e060c165830509a6024a07bc057009210dc07589e681271d9c0ca408581a20e5202dc43701d5015e024805b010a024c0c380f7086e0c0c2a085b50fde06242a78167025e068402b819e83432e4c3a38b1c80af0ffc853807d0b1e1df459a8b2b0e82015c450412f831214b40978bb7033f15042da87ef031230c45b0860f17fd059e5d88c2b16aa183c5fb412f86ae153c03682da81ef016c0428093060603dc21e812e81ef10dc0248187033e03dc0b38ca71762327c4a08bf682cf14b42a78167197e1ce45ff41678a5a01b42b78bbf02ce08ea0cfc049030e14b41ab82cd09b9061e0c381890a821fbc53085b514b628f445088bf0d9a09041558a4e830f0d5c24b819f039a2a2c54281a1149e1c740c382aa8343153c3a841878d9a1b0c5304093810a016c0248437092e314c0c3912b18c6024c5cd871d0556308c2478326830f06242a08c230b6a097a049c54f092e44ac0368c5c810b10dc024805b010a024c0b28aed030e13440cec43d15c9061e296854f030e483428385b50ade0c4c558418791c22aec0c38afb031215043f78ad50b6a2b1443b8ab0830f2aec2a7856b088a03a455885bf087a1aac0c3846904cd03a629683ca81270594518408582ca2b7a02dc4370092462c259805b0e56024c334808523ba2df2042c0490306153c301876d104602142b7409380b612cc1088165060a054c2a7806d010b134421e84c680b712cc0248183010a19a449d805b0e96189463b40858092060c09884b304220594182893b0a9e01b403e90a70efa1e0463b87411202126448d405ba3ba2cfa02bc49b085101260b880490ad6104c2548da900ae05b4010804923d616042e0834f092e15ac042831f0a2a18c40d08509045e424c26980cf096a192c7f2805b01263e82060c49f018227745f290c5183d0306853877d0f36030407490c51642237c5f540e99886237c59740c18c1a2794299899c810b05b4024811a80f3090c0ce404982e212a42e5804900f205b412884a900ae05b404285cb009201e44f589af13b6277429484a2810b12a42e5804900f205b40b082c0809312a42a485b50b96015c6d4804903121fbc0b682f9132e279c4e389a91372183c4ec40498952172c02b854f02da030401082f909ca03a4024821f010a27044df84d91379087e18889ad04ea26ca042c329026636a424b80c101e6172c17c808501ae0b4412b88bf0e9e087c1788da0810b153c4e689cf09b22742024c2f9092e0c442b580850092272a272c4a90b9636a40b682f9132d13762a78c2b172630c461a84d9899a01b2263cc4b0e56326224fc23b171243144d743278d9a1b0a036c5290ea1015e24b817102c2127c254834f041205b402b872d064e0c7c28a806d0a1208bc8af808f110a305a193c16d041205c408dc6ff00e2142202bc49f095205b410491eb0b0217041a783770de605840b88135092e15ac02b831f0a2a18c40368509045e09f484980cf096a01dc12e864b0d8e1ff438a86a302360c9a25ac0f311b60bc47b5405782da08240b081710dfe015c2844209869e0822254c171126205c40b682cb086e0be224fc4a9093e05b412844a9893e05c40b689e6893f05c42b5886d00f205c42b585cb0825116e83e818b8c0e04a2056c45b215d007e1f68377069a07a4056905b0e0a233400f8643031623a43ca448f86ba0d5c611418781ee061a133c1651589061e31e873f0b7e099c0c381b30cca3c82245c541091e1224245447182ca2c3a233c6f306ee1f6430d86430c6e000c41644638666380a0adc15b1251060e0c18a6a8893157442742bf81f60afa211c7272141074607d81d081db447c07644218b1a1d5a14fc0fb053d026e07d809a80af102402b441f92fa2d6a209c3a91b010c4630b835083f709a40fd40ad862202b2102c59304090be607d82f8880b08ec5c241a381f6068a010c269004102a613480a8845709a4115407981f601e2038c40900e103ae07d80ea843f0d6c10f401f8dea007a1dfc35d17c10e2e2a7855515b10dfe2668ce085ff0bfc6764147828e2cdc70b8b20828f180c0a38c4d013e2f8a181c51f061e082217fc4d119290b961688a6084cf1fbc13b84f284c744f487883fa84bf0bfc3a7418184d205d4054401b90aa216c816874302ae40b4376813302b2060400d42358e9e308a0e6c267152504be26884cd190502a601080a9034604bc28488f51196098a0d1c1a301520d14134802103d215ac0e6831f20ee24a20e6c2f9077d068e0548269025e00820aec377068a05743ce88cc82bb0d140f48219128a097a097c34503d20da46da879d129902a6134802100da08d415586cd241a141c288866901520be400e81a3025e0b2c4cb860b1b8e212c32886990bca214425a83f507f2122c0ae81cc825f) (ReplayFast.packedGroup 6 0x24ec2b2842b126e429c32a86dd0db21de483a844706160c5c0e1821880430064010405b812631ac02bc92d0455012607480ad07e500860b6801f803a27840388c4e803315ac02480570042006420980c90bf20da42968343070e05a40ba82cf015225b44b984ad0505006601080570092006400f816902ea016c0548a5b138e2b145ff852d09a603ac0aa80cf180a1e9403b83be80b7165c0d1816e803f007c396801917da02a400f872d004215ac02b892900322fb42338b3f092e1fbc895804914d614b462e854f02ca08bc1bc856f0dfe2084053902d0469007e00c802100ae012424b801f02d205d40548a59138a0a44561816f019e0c7c0e48b29059e0cdc02d915f0a5a01dc0578bde80b70dfc12c401f8032015c2b58929182e02a43f7805719c20dfc010856b1252006460b846716f60d240248a9d0a9e059411780e90dfe0abc2a280a70e0a310c35a835d01ae0c6412780908033008424b801902d2016c00f8175010a015c2cb84d300f1007e02d852d003e008400c816904d2012424b856b02ea45e405f84f700f207240d082cf04fe280c06a809f07da3cfc12689a881ab04bc8898a0280b7008400c816900ae01242a7840314622a141a18175131a03ac0aa87070c622a2c15380770cda29843f884f4803f008400c816900ae125c00f805b02ea457c03c8085868607242a0870520b6170435983190a2613d203cc52d00ae165c0cf888680b7007c296801902d209a402b804906fe05d405f805b03920b3c584827f142d016e24b856b09ee0dfc13485970ca6254404b8f4b0d5a33fa00fc05700922a7200cc02100ae01242a7801f0a12134c00c872d0b9d00662b5892902360c7c2848a9d16f6021462180770031007e2b58057125209a401080490a9e125c0b2822f00b61cb462e8a6b0a5a01e42a0801f167e0de437f8077091e308c06b87a5086209b203cc52d18c644ac39c405b80ae00840b2822f0ad624a40248a9d00b6310c1f68b7b003201dc37f883318e500662b5892906ee153c1bf80e90dfe151467085a30d561c043828641104a425438a83190a22006202dc04900ae2a74199852d0ad624a4134802106ee31cc3a788a100b61de436685410eda484438a801f029219ac336851116f601bc1af88d10dfe190400c831880b7444c670402180ae012402d80d5004201e40648973050614b40b38721026e2f620b3c07900ae012406480d512e60084141805b0a5a2f4c09bc66f02d225b203cc0d50042016c02b804900f204dc1a1816902ce08ec4e380eb063e1c1c41284f50caa061c5958bff11be2b120c3cac3165208fc5fe41678092015c02d80d5026e05a40b3852d0342061c269819e830f012402b805b01aa04dc0b481670312061c0d0c54f132e134c3b341898092015c02d80d5026e125c0b481670a5a457c5848189033f033c1b5418980ae035450b413780b6035401080570092165c201895502de14b43378ac680f303540108057009204dc11d819502de271c075831f182e2f845628b2b17fe0d7403c416f84f2305a09bc0d500b6015c024813702d205bc2968189010a2b543378b928313265c50b8187937227f41c788df13ee0c7c4d4416f826e059e527898d01d60c7c5428a31153a237c51e41378b2e0c740428402825f14b42a789d1099a1ce2042c52d010903560ba805b809204dc02d872d14d6008402b854f0a1209f406a405b826e016c02b8049025e2a740a1c52d0042142408d8bd3182e0c7c1aa9245117502162698084826f04dc02b83a8826f04dc396805719a204dc02b872d0286310c0b28b0900922a742968bd300b6125c853902d1042059c670854102de10c437f858f08562dec32a834d212a0d0482d416f85fe0dc20b3c52d0a9e13342b7414380ae04dc3968cd100ae04dc3968049153a2f4c0b28b090e9e1dec3d9877d0e82035c1aa805b00fa050c67087ef182e22fc1688257248a0a8c18f822512c61bfa0a1c0d70a5a13343d24137825e016c02b8b9b02ca0a02097c05718e5016e49880578092015c02d921701d605d405489c70092015c02d921701d6059c0ba898d02d2232c0978143066603ac4fb80a906861bc424b89a9044601bc3b8904f031e1e4c13081e503e2083430d921512a623443558188825f03ac097405b82ce015c024805b067e0a5c0f4907702ea03ac4b8405b8092016c0b38057026e05d42418970826f015c0c3804900ae059c24b813708320aac36685e50dd21a7c0ba80f3131a265c4d4816f0152271a0b7c54f13b20ccc12b835d01ae381c50c922102de09bc7b34189a2f226342d18a0282cf012402b843701d6059a0c3c17512e1059e0b4854f092e05d432289b913fa265c03689f6825f27644cb910d0445015e0248057025e059c5a580eb030e09444f3418780ae04bc0b38b4b07261fbc0248a750a9e125c0c487251546467c0c38959119605940fd8b0f00da335a0c4c057025e059c5a583930fde012453a854f092e44ac535818712b2232c0b281fb18ba01b456f418796960f2c1c94167886e015c09781870a8216d44ac816700921c94551852d0a9e0e4c301876d104610f42b784d11935061e0b3804900ae1c94551852d0a9e125c8cf92271225059e21e812f02ce15042da805712b20124535854f092e09b407484370725059e0978049092e059c2a2863b0e02)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd467e892900221f34008807911ea2f3203cc011199610dc21e8cad1922156c85383ff077a01f483c407782ee33aa039c70b00e205dc4364071802205dc009406d80222f3202dc0111609015e02b805b0e521c7c680405b98e61c6c63c405799fe34143918c768093004463740218022304200fd1a506f50076099807e80330ca416e85b28023006400f818100ae00740b7828302e205d44e380eb00221594605401d803e016c00e802100da045c4b98171063e0b84064884d009214b430e807680db007403981c9003d007602d8073003e17e4038807906da159418e871504ae0b4c36e86d90042165c00e8171080614b47c2861d031a2afc31a8d5080b7007c00c817500b6485c15f801d1419016e00f81750032016c1ba846a80b7007c0b8816902ea006402d90ad00da2a4c8568cf1141a0bf43b5902d0906169202dc01f00e604e40b8816902ea02141ba852d0032016c61c861d1419021600f836d00322a14530898d152628c42a88d15071101ce13482cf00ae00841798049803e01e41a18049022e25cc0b8831f0a8a032442687050666115404b818f0d56469a024c079003e42b40b88073010a026c22a8097063e15143b7805b1c821eac3558048810b006450640798bf242b40384077988e1c84621407380322a4a038c0190225015e02b802106e9015e010843700ad01b600c8b0080b700645b74057803e006414f8a0c80930cc40c782e104f500860ba801f8ad6015c2098437003e1c9402b801919e615ac4368413072600741fb8aa30042059435e8541161e306c2da835711562562010c057003e1c9400c8cf3003a01242b5886d07260fdc55184130042306c11588cb12b203a421e8366809315542384021803e1c9402b856b003233cc1fb8aa319d2104c49e8974803f015c2b58413086e015c00c801f0ad621b40108bed02da29ac1158413119625641c9816515c21fbc6318c790dde317419b852900de05243b887ed0eea04c4024402180ae0e4c2b5886d082631e40108a6b00b62b7c03685410b6a256462e838d0e962e6c30d905b0e020c2c18786b90d6603e2036c05718f2154c0108a6b0ad6104c631893d02a1016e00c8165003d015e00c856b00ae24a402d872d19da01b40388085182d01c602d80570e5a15ac494806d063e2dec195801919da42b462183530aca09a412b82d100e22a74098852d00e614241788143032211547c283770e8607fc0fb8715061201e470e407380b61cb402b8071153a0064676806d02ca08bc39690ad18860b442b58929063e2dec2a2856519a20ae45e9837700e61c546708079107d01c602b805b0e5a006467690ad18860b4412b856b125201b418f8b7b065605841a7858102da08bc28a86ab0a12155467c90a880db015c02d872d003233b42b2856b12521bfc08d816d153a01b460b822b072e34e41bb866b19a22dec38a85fb13e21d2a036c05b0e5a015c2b58929023605b454e832d003233b40b2822f0dfe42b462183530aca095c1688cd100e22f4c69c83770d5e19ac38a8b7b0bf61d2c255839d03fe118c670405b8ad6015c494801900b601dc0368bed010b08f411540778032015c02d90ad00ee021411780910a1215546118a6b0a1642a2048c07714d615ac02b892900da0c7c59f8c73010a08bc2aa801900b6317446f8b9b00e6318c49e84311895021603b856b00ae24a403682690032016c85691a302ca142417888db00f2014405f914101ee3d0c25b829c80f3190431885fa80ef01b42b5805712520c7c134801900b642b42b28161069e47ac0b6822f0a2a19043188555011e19cc2fd86a5098a0ddc26580c080db015c2b58929023605b400c805b02ca08bc37f8c7314d631741c7837917361abc59f405b860231a202bc01900b61cac03b8057086e01e44968277003a065411d8ac517ee2ffc3a2902900da301426b843d17dd01e617c8c0b19522834115841911961fbc0b6902916de2a4c074843d1061015e049805719e101de02d801900ee10dc03c892d0aca42b400e816d02ca1d1481480850122293c5df893d087a2e92048c091197e30c4542889b05a2385c355876d0b7e1f0c08a8b6081230ca485387790eda024470b8ca7186a095c168807081230ca41728a7b14c2095c0384085a05228c457d893d033901e617c8ca9141a05945808cc7040e05b4549807906062f1a03cc58f00da2dbc21e85b50a8220c203bc05b00321cac6788329215a311412b82d1086e016c395801919e242b4622892d04221594259801d02ca0c140a9807186aa429c1ff842b00fa1dec81682a90f661f043668381044a0a9202dc01900e2016c03b827717d901de5f3822b0832232c5a587ef04120e2c59c8c4f225603a45324071803201c421b8c6b0aca24b400f81650e8a09a40b68adf14d601dc3b5902d11c901de0a3834d023101c6134801918d624b485682111846095c1ad807100ee14ac19a8183026201e446d82cb1f0a11540c6874316622cfc0f383090dda31da03cc077030614ac038801918d624b41088165060a0064635856504d224ec85387790eda385c8978c63011e112c2778431091a44c486880e110f101de038801918d642b4611892d04221594379813502c20c142aa816d0596032c1c48c630d9a35fc43c893b07fa19542244071803231ac4968211003e12cc0b283050042) (ReplayFast.packedGroup 6 0xba40b3816911620204010842301520bf43b5902d00b6032c1b28dd5018e0d9c0758029059e02a429c88b1004204c40178143063a03067c2830710ba016621b8256805f06ac1b781e9067e1e74017896900b10206054802905d202040b380afa15a05a429c82cf1162008402d81e3063a039c90c40a982f205c4099408183d20cfc3ce80290de60982014c02906de0e1c18791b680530dbc0b888b104620dc40ba81cb070e05a40bc830d06860b1c0638029055203c43348147010202a436280f70042063c79c8097026502a6458836f02e2072c0b48179070e0d0c18682c702ea08c41b88029055203c40a38693039e031c1548669010202a4170818d0c4a0682054c695015102060a98a3d02a2068c060907b06ca020203fc07f051d02a6154843d22a2036c3558183007a132404780e1015204dc0a580ae83070eac01c894700fe0dd451e81a3012e3ce206dc0db037617341d782a70339051e2bd91ed1d3a10f48a880f703be132407080a90c4a02ba07bc2e1004103c60ba817902d203c40cc819b078642b482240f18c9e0a640e7402986de0e1c18682c50356072c1188371116210dc01440db8d5209940784029870e0c3416382c5068605e40b4817502e2036c8d68e9d1ba210c401440db81b643348569071030d036e0a390ad0e2a44e4288802102ce0b8406d8153147a05440fc8539012e09fc7a3849b1e81036e17080f7031e329439e904901b63ce412686710669051e8388183028e03dc0c68c170e36062207bc2e1031e32940e78f390d1a03da0c1c19f02de09dc3678182830f073c0a3837b06d6061c0c1437b831a188460b414782a6051c38d80c086d70b841b540f7812e03da1bac1ff03a628f40d180971e890dc61b791cc83bf3f047fa81df1db508c6118915480530a9c27d841f005240721b5c07f19490d9e1b787b686a71bc41a94363918e11bc01c9030866b305c04b833486bf0ec47cd883686b70d6c1af8f53020a3a921afc107021e3a521adcf551f32040c75442dd85ba03e41b180d685bb0d641aa80c8833b13ec20f8ff0813302640ce42bd85ba067a0ecc04902e629aa0e0c2e318e503960728e891e4606fc78f40e581ca39fc0e08e7c81cb0764072402380460af21a9c6f300ad0d463918aa286530ca464a434f85ea175c17b40b9868a064c05c427d84fa03e41b081cc86930c8c25742b7856e47d210ac21514d10d062b1831703d207b447f9198842b0d040098214868305cc54e4335982e0274544429d853a12f402a91510f410cce009867b02d224a20c3c16f0e36061a0bfc17f246a3b1a0bfc17f07c60f747e14331a0ce0cc47e583e71f990cc61ee83df1fa90cae3948c9886531c8c64d43279f36234a16fc4cf05bd0c7e29b836524310b7e16f809d0b0d0c760a1818f00410c4e1898b1b0c4a2eba189c6210c3e2c52086c57902130c4c084810f021a3a2a189ce9b1ed6042c7994311946a188453e430993762a9c3108aee860b1fa457541239476048c53c41418282355a181c0e903a201f4202430183b601f411e42d582f20c040b382d504550c061678d6f067a05e4010420b8026082c47a886c84170a040b681330026097c0a1824b10da10dc12b851f0c4a079410542ff81f60a02172c71702ca05a417a82e485f3097c099841d04110b9633486270d2a0772045c1e309f2022c43780ac85b70124115842f00d90b363e482cc85a703e40d2822e848f03ac123806c85a3096438f80d4859b196c12c42cb82ea01ca160c06d214e038a15fc87907910abe0bc8c728023004449242ab80222a1a045c0110115004e0088012855300441a842a7802220ba152c0110ae100a6008802885470044475429f8022437a14cc01111850a46008899e850700445dc428180222d3213ec01110f909ee00889d684f300442e842778022269213ac011163109b60088ab884cf00445e7425f802233ea12cc011195d095e0088cac84ab004427042518022138a127c01109cd090e00884de847f0044274423d80222e4211dc01117b908d60088c28845f0044610422b802230fa111c0111401087e0088c3284230044630420d80222eea104c01119b5081e0088cdc83f7004466f41f980222daa0fbc01118cd078e0088cea83b7004456941d180222b020e6c01115b5072600889e28387004462841b9802223ca0d1c011164d06860088bf2833f00444e1419d802230020cac011181106460088be8831b00446094189802230520c3c0111429060e0088a0e830300444c5416f8022284a0b3c011142105560088b3282a700445bb415180222ab20a4c0111675051e0088b72828700445ba4137802229c209ac01114ad04ce0088a98825f0044666411b802232ea08cc011185d045e0088c58822b00445e1411380222ed207cc011172d03de0088a9681d7004467b40e980222fea071c011199503860088c9281af004463840d5802232c2065c01119f903260088bd0818300445bc40af802231f2056c011192102a60088b46814f16e48a7409b8dea1bdc0714093865a40ec6af409186ee4662042c30b22e901fe0ed81ff04023c1a03cc01100e231ba03bc07d053101c6008807102ee004c54c8cfb0f4600443e6801100e6004c67d8c1103c600441ab81310c4a217443481e50a3e2f32039c011002621b2038c01100ee0044039807102ee)) (q (ReplayFast.packedGroup 6 0x4847a8808302563e1c2bc802b1e0a011c84d83ab08b211e423691971f2a05b413781b9026a0684051806b0011091e2bc808b07e2179c34a8f931e3a16a48368f97057e3dfc11b870d04520322081c12901263e3c0818f888487247c1e6422d87fe189429a822d0cce01ba00ec0cf003908fe1808118846303fc02e847c845b0cdc90140c186e6096c06042158572038a109c04900da08ac16b805b1c7a078a100c16d050107fe12b91bb028501be0378625082907f60429068806714ec01940f1862e0c2c07841f987a609520fac3d3049d07961e983a283bf0f4c1cf41cf87a60e820e5c3d3048507161e9823e837b0f4c1e0409387c6024a0ddc3e5012506ae1f08092834f1354049419f87be024a0c9c3dd0125062e1ed8092830b0f64049418187ae024a0bfc3d5012504a61f38092803b157400e4023a416008a038c37d00e100661228018821b15040cf410987de0a72053c691014d041e2cd8420803714e400d409b813620d2081c5bd0061037e00b80de8203024c0bf909b066103ae125824504e902be05780ea81ff136c04940fda0b62424380408b811603aa077c5210ea50236184830480cf0d2c10c403d9eda3fbc0828ed8803f055c009843502e6475c033808d02d605dc3f782a9003e03cc0c28100803f004c0b9843b007a019c0838177011a1fbc21a82a901fe0d34017870520b618cc07786b30c861e740b5857302ae024c8eb86f101fa122423b8129069218242f485e3046e0b24388801e81ff41f474b8017001602ec07e408d802615cc017834d0e0a00bc009843b069a10d41af810700ce00f4049817323ae1bc482d861b0c6605ac0bb80030552023407e8ddd08b502360468407002a204207ec0fd01fe0432033c0130af2004c2b0843b086a00bc1a686f100ce112c245834908c242dc2504067805e0d34009905b0c8618cc3ce8705087610d41af85610126475c0338015080e42d448883c70315019e0098435005e1584378834d20b61e7421d835f007a024c8eb81030a46114403381930c0e04a483681bc8207040c836908303b9040e0499117102e04a201ec02f069a1c140098573005e004c1a68435007a1bc41a4879d0a46416c31984070426003447d403d805e0d3482d851d02ae004c8eb8177007a0d041a7403d802610d4017810702ee05ac35087e50c8618cc0ab817323ae0d34378803d0fde112c08082a8807b10d4288817705521a8428e843b0126204c363828b051200f410981e90cea042403383c7025217a40818f2117362f643918bd28207136c0818ce08213024c0c0818a820f15e40094103820e318a080c101042a32cc6398d01161233b460b853706b24862080c10302021c8c6798cb7161e306c29b83d08203314c6358adf18f20c7c5f640fd821203f408081051d21067e359878283373d34080901a82af05e400941078e4633a2081c35103b103fe07f810702063a4a033c51908a6019a070c4171afd00a6070868f005103867b286831ec502be199817a811719ec00989290026097c04580ae818f0ef4049408b811605c4199802100b604cc29c80c7000242b40ba806d03c619bc0b340c78666016c04580e30aba00840b88133045612440ba816681170db433d8333067a0e440ba838700b6059c115835d019a022c0ae824700da2e840d28dc91eae03cc8fe85650caa1c54366896f0f6a1e6c11681e51299022e33d833306da016c0ba8167072208ac066835d02e204cc19d85390286038412680c701c615741bc8157244215b412b8779011e082442b853f0dfa1aac04591fd20c219ac1d686a48117038c02d8167045603340798431079e022a063c05b02ce08ac066828306da01b45d081a5018e1cca0ccc09706ba03344579220815f19ec057418f8a4a14e429b854704b10636143818d1e1207fc789418d83fa08047cf4187883e13ec32980bf054e02647a5405d80ba024a04fc09f057a07220adc16b002605a40ad41838252024a0a5c39b012502b6225913a8127024c64d80ad0306312a056c1790159024e0c380ad012610fc64a4093815a05e4625832b15ca0d5c1be818d18fe02b429e814b169205cc2da8465030a29cc64a83770a6e2e94124817713de309c45d809317de1fbc641414b95ca063463f80ad0296325445b8173174a29cc2c78c80829702b40a5818d18fe0de4640418d886a02b20c3c16b0159060e056870b087e0ca2068c0d105b214c20c0d07d002a005c453409f85c60b840c84099813206040cf809f0445026615580990269052e0b98a72829341bc009414787fe112209bc3b524760eca07bc16b066603ac37082e481e3472404240e79f221bec7ca40db865e0ce40a440cb83d222940428232818f0db42b291fd0e2a195436687d112bd01a603486d2818315d416140298d0e3dea000c17902d205c4063802901b602a4458817501ce0004099829f0a72050c065805b063a059c1b280c0800300040e540e791620082063c029015f02a421180ea8053036c458817502e200a40e5848302ce04cc0108143063a03ac04b824d018e3e1a014c0290566069c0b881750152059c057813281c3050c31080ea81b722c40ba802105c2059a063c1f523da3a747ac81df1e02080479e40a98026097a040c8ef05f607143e3402982f2004c014825e80030e141b48000805f14f400940298052) (ReplayFast.packedGroup 6 0x1252021c30b222101062bc80ff02963b8201fc19302523ca201ace8303023a12016c71f019100ae0159207092e00ac01685e7001205f41e69017001600fc0208c6500863b0c6928d211d963a0474c80350b6e0114747803708be020c128880f101a41643af86150ec60e9489680a100c2018c89a80d9081a09ac138878706ba1dca022c0430bce0f340058c651d8616dc01a906d1d5e405c74c8ecb002e05f4022804d1da2011c767828b018647ac329404d9d5e3a0430486951d9a08dc114806d177e10cc0a58bb0808b010c2f383cd0016319476185bb1d9e1174022404788ba0a842ef869d0f12211c82c88410c3244cc1d240459d961c2473c820316cd010e2f383cd001631948368044808300ac8369017005a010402184eb042e22f40a18009040606fc7d74043805600b4020906d001212ec02285bd0b3a44042d082170866010c0a08142808b024c0df8fa88083179c83690171a46349c76580410976010c022804713da04240af8e590dca0e0c237810d10d9011e7408d271a46179c1e6801520da011c885853b0a82038c02d825704be01f4312806d0882032c0a140479d5e3a0484f84071d9a08dc2c582290c1210fc036404588962124918404381c21672020ceaf1d323a048588ed109d60a84071805b045601f41b3806c805b00ac2dc85e7012900ae015819302fe3b0c2de802d0d2e106c20085ff0073007c324402d8056064c0048ecb042e064c73c8203005a181a015cec501263f0c2de802b102e182410b818d005b10fc0a1402b9166024c7e18217031a3f4c36581431fa20ee43868b7e80133a8c0158f87001207847c740099d4600247c6802d00123e3475180411ea204141f780451f1500ae0048ea31f1a00ac0948f8f005b024c7c48047220e3e2a015c0411ea200b479b8ea30056011c7c5804300123e34082803907d63e2422f804d038900e6751802d1e6e011c7c580411ea200247c681051f1e09e41f48f88805b011c7c58ea300823d440048f8d020a00e47c7812907d23e2401685ad00a621640fa880f20b2017c0e740538072011c0588f8a8073011c7c580091f1a3a8c0208f51020a0bec6dc80530126040c7c485bd120600e420b8f95108a0edc7bf8459090e12ec7cb88590d3a177c15082510f1a1b52029c0471f163a8c0208f5100123e3408283eb1f1200b40908f950b76014c22c813500bf102409282a880a70a2c75180411ea2010c0048f8d020a1b1c34f885903ea013602f8814808f3a8c0208f5100123e340828193008b028c02240419d4600247c680470216043c79b80411f0d011e751816f1f16028c0048f8d00a63e24049804588620aa2020c041008e0112020cea302de3e2c05180531f1201047c780091f1a125c24d8f970bca086c7ca85d30fa6210c07380f30dd21a6c358826901ea058c15d404782de3e2c0208f8f21e23dfc2f08ea3008e028c0048f8d00a63e2404981bd0fb61f7c82c907f0ba6072c7ca845905161ff2022c0091f1a3a8c0b78f8b00823e3c8788f7f0bc2011c0298f8901263c1408f840f1f2216e40ab908b092e3c740de87dd0eb201140268f9282af05bc7c580411f1e43c47bf85e11d46011c0048f8d00a63e24049829b01ce0ad40de8f970fb61f7c82c907f0ff6174c0e586d51f2a116434d9104823f047c0b78f8b00823e3c8788f7f0bc23a8c02380531f1200b40048f8d01260a6c07382b5037a3e5c3ed87df20b21fec2bf81ce823f00247c68ea300a63e24049816f1f16028c016908b092e047c22c845d1f2a0a2c44a81570ca505be0048f8d1d46014c7c4809300820fbc7c7405380823e3c75180091f1a014c02083f51f1d014e0c990171f15010675180091f1a17dc094805302de35340f0906b00823e1c7cb913d054a3e2a020c3a71d4600247c680fb0216043c79b8f870082058408e405380a605be75180091f1a04a42fb8d4d03c2098c7c340539d4600247c6812900a60fa47c540539d4600247c685f701460aa4085810f1e6e3e1c01c80871a9a014c1588253023a36b401281ef0789047e08f81ca826b071408fd05103bd039e0048f8d093612740738f968163415c6a640a380123e340c980a31f120fd47c780b103c23e1a058c0091f1a02c424e811f1ea102c60518f89008e03ec1fa80091f1a3e3c2ea81f5215606f2051c0fb00123e3405880a3087203ec00483bb07320fec7c690dd1f2a048622e85d30fa641fc0e240a3805a011c07d80a30fae017e3a6805e81cf0ad47a840b1854a3e5a051c00907760e641fd8f8d0ba63e5401680fb01461a5c7c885b103ca11641528f9700262222051c5bb00123e3430090dd0b2a3e5c24d91090fbe41fc0fc845900261b02004c00900d710ec21e808a80d308240a58256801300246a680091f1e3a8c0cf906d1f15002675183f900ba15e41238f8b07f206147c48009227e00242bc82471f160fe40c28f890552106c00980e702dd00262bc82471f160fe40c28f8909023cdc0958f87001201a40358f95052a09bc0b6813480d70fe423f80a280d3091c7c583f9030a3e24004841b042e3e442408f3702423d44041812b0af200ac782804700d201ac051c013229210dc5a9406b9f0e3cdc7ca829504de068c009843706f501a67c3845908fe3e54058826f0372028c0d180690eb900261238f8b07f206147c484811e6e))) (q (q (ReplayFast.packedGroup 6 0x25c14180b501623ac205ac43d00ba10dc21f81a5046a04641ff816903b60c0422482251d0102c621e843700560aa402e8eaf016a10fc03c80a91cfe089c75e86931d76085c37d80b0816b025c21f843d086e004c065802b00f20224154805d047606940b483031cfd02c61448ebe812f10fc065802b087a10dc154805d00f2004c0448291012e091417a8ec0812f0a4421e82a900ba0b4c17a8eb08113018c02c84a70103018c0d080e9060607441ff83610aba0564224877d0cbe1d040c48429215a031c0ca405980c604cc1548059031e1b5c3b5902d01c6429c02d405980c604cc154801905ba01640384079887e032c036402b819610fc036843f02ea012421f817502da00ac00c8076805710fc0b6813300f205940ba80cb086e10f403b8081003a0cb41aa824504f60e043e0902d214e076c217812b048a40fc7d9802b1a79020617782da80f310fc0714077887e0b2a010c021015101c607c80d7022e070c0f981cc804304cc02d8021033208aa034c43d087e10dc00e8069002601c40a5871f040d01c600e8069002602d2034c1fb02960352023c01302e2014c023814b05a1011e023820680c705a403181610031018e009880680b3025c166876d0f86022403182450059011e38f81fa803b10dc00e82a900ee030421e84f3008e01c412d860b0032016402e80691dc101c621b801d055201dc060843d09e602e415180f300ba3a7a00ec07100ee10f42798437008e007405482e705d6012403c810101d619a4058837703061a5c04040b18b060ec439a85c71e5e3efc11c407980e2011c17582e700ee10f41e7807880e301dc21e84f3086e011c00e80a9017248bc8e780c3017e02c40c183cf00e102c6061804700ee10f427980a9245e02fc21b8049016200748e78695240e0204080837701d5030e023843d086e473c917807709e60a0406080691fd102c6023843d086e473c03b84f3003a02a437c8697032e0f240c14081887a1be4903871303ae020437d80b080f300740548077017201c606d8212808f011c0b680a9008e05c403b80b90df20a9c32984f70182059c03881cd042207dc0c880cf013a3ddc1398f4a80e3082402d81e305be0082023c0a90df201dc0388175008d01c60998077017200640bd807100f1011e15384f70182011a03cc22f039a08440fb91130321007605c801d00ee01e407982a3015213dc06080c3052e0db40b8816705aa04cc19d9239041a087c5d08800818701dc05c801d00f20a8c27b80c101e60a0417a8f6a818303b40b3407982da05d400e80a900ee02e403c815d02ea04cc19d8212803b00740ba80bf82da006200ec0a90df201dc27b801d0032182c0b382a701da011a00ec0bf018202a403b80b902e20d2c4978515039a08440fb81c9022e03e412b8445003902fe06180190c1602fa061c0c1027a05c40ec40c186fa00640b680a900ee02e421b825705521bb402d80e303c6146c104407b9f8a23247e54077815202e406080c300ee04cc49680c900f6080402d806d042a050a03dc32f103a01ec30d862f0c7e17ec12b853501a21bf43558879020e1f52068c855205a0b0402d407b903a0d1c03d40c98186012203bc0c3018202e402d8049027a006419d822b01c601dc0a1815d00da102c85340778aca01dc853920d00d901de09886ed0aca1dfc906807700d9030e060856501720db490690ad067a0e1c16782eb02e204cc21e841f01862bec111820d02360174853877b043e033468c40c3867608c40b340c18df203040b88175087a061a060d0ad018101ee03d8218818303040b3816d026600840248209116a08aa060c6f9054e194c17f80fb215a0bc421e819c8173468c0b4816102ca03dc099801902ce02a419d828101720844117864703ed02e60f1822b01a2082205ac71f04b102ce62d807d15b902c605880b31dce05fc77840b38326024c7ff40b1a00a40440c28ef8815f158425c81790aee0d4c29140a58772024449040a3889615841b1846f0b12018400a83cd098212fc37080b48143060c4148099813202840c5819f1de9028677681292019026e2b0878b120a0c8204ccefb2032064c8094095812a3bd477281ab1df5025604a90030252401a04ac1bb01264062041ccb319a618945af408181023bb477a817f1dc90206040900303263ff2040c093030a4032037c2e3046101862c583ad080d017e0918a3d0c460c4202cc347041e1cd48b840538422052c0e1401980320124029801302ca0164037816500260dcc099808b00da016c856820500e2096c173834501c6429c3bc876d059a023c6cc805f00c24232037c13304ae01b402d81430822163c0974063848a099a02fc2e706e6018c36f81af01ba017a031c37313a639c4030c1d50db6096c1b9825d01361984077405f868a0b9c12d86f3018206d43ce82b70b2a07ac2ee80a5017202ca02cc0490116082c02c4053886e022a00cc053003101660ad8133011619a421b804900b60d5c8ee81fe80a7056c0bd4019850202a402481670266014c17e876d00da1f0c00c4053804202bc0298049028604cc02f806d0266104402c405f8026054c133824106aa12ac21b825880a702a48b986ed002604cc09890ad02ce016c07181e311ce05142ab8b3105f208242168256809b14dc30191af00dd011e3298099017e3d2a022c081094a) (ReplayFast.packedGroup 6 0x84003804f00d64224008807b00360f241e6803b20da08dc0008035177a46e4790403b810201a414680de800f000402c803500560074008807b005a013c659806b000e006c023906d079208dc022806d00ba13c400f82170082027c5de40078002016401a8049003a004403d802d009e01ac003803b0142017475481d31de500ee01d8237043a01ac000804f005a01ec008801d0092001c02c80350056069c009803f0096062c0e98ea68097025c7758e7b1d12012c2ed8425025900fe0878193021604140948fed1e9204747b84013807e064c009403f9d8a062c764403b80d60004027802d00f6004400e8049000e016401a802b00ee00ec03781a700f2040402a8519129201f401f8e8080f301e4094818b1dde089c7424079812e089c01f8e8880df02840378079033e3cac113901a80fb331403e8afe80f33a1c1138ef680df403c1138f26807701ac000804f005a01ec00e8059006a0044024800700ee00845cc8a4d065a017403789d300762ef48e381a7178901de02e8d4d1a7a06dc753818b1d5501167d980b301c9001e83683c9079a08dc00a800b076a0ecc414807900c2015410b806d11ba0114003406d9732092c58d4011803a000402780390b26162403d802d00d6004483685f300920134036801b07620ed4006800b080e009c02b86f1090a1c02008c00100f6028c02c8035009e00e42c98589005a01ac024802b0042013479080ff034e01dc00d80470be223740368011014a33b404090e1010e02ec3f78056814b006c006800b080e41f422580450a45004602780011966004465e4077876200c41da9089001a002c10b8407004e029403b8045090902961e18b6d18d2090401b40a3846e00045e9407b800201ac30340118022339202ac05b00f637f46fd8ec91faa064c02a8fcc80f7016c1cc807b1a4e3b1c691818b1d8a01561e688c900aa018c88590e080f7016c094819f1bee37e403d8fcb00c6442c12140a19faa3b1c0cf8fca808f011c7e38fd501263b2204fc063013d02062258080813f016c056409d86262f5204dc099029e1a2c3408097a02a064c77e401981460062048c0af0031022e04d80188113029400c404180820062019c03300310206571801880ff1a9c00c4079826e006203bc363003101ce157801880e3024400c406d87720062034c46f0031019e818801880c7158400c405b8a76006202cc1770031014e2b18018809f10d400c404d8aee0062024c5730031011e0238fc503763b1a023c12903563b0a01cc039009d00d600c8435055100b60bc8018805705ac00c4023846608e482285ae804305cc00c401d8af2006200dc3fb03050066000808a802704a47e640118cbe051c57d40078e6a0ed403084868003006421f8013000e21b40a1800100da0044099804901c605b40b082810572016a008c43f002200640038143086e079c024825701c6090411640198032004421f84370036095c1ff80e2803705c4099804d04ad006621f80070285004621f80a8800319a41bb843f003a001c0098437087a147c11b81f120da000432886970b82170c83a9073030614442838493024e13e2000c51f0cd208dc21f8007086e10f43348011000247f427a81ad0d31004618783770cd2488c00e815b00220aa40bd80b70a860ab404f82ed168a053403f80ab02a205546e0805d1a110046334837702da006434c90750e2617a4302400780360084003866903f9001e21f80210036001c008802302da00640d94023887a004483684370036085c8448023030610fc010801d000e00ac31391ff1fb100ae21e90ad09f1008600d821700220084011c43d1f75008621f8007003601dc01180210021008e0ad883d02f5008634c81b30bde19e403181ed00ce05ea00dc639086e10f4008843f20da001c30d86930d2e18bc039801d23ba1c5c325802308b22e8405481b104fa1444283854d062a0c2c18b800b08c202840788269016e04cc0bd87bd067603ec456812705261aac37e801b00b5001e0038437087a10fc0b8816902ea0aa401582f302720082015c17102ea004c000806d00b20202003c43f087a004421b816907221e740038175055241b4071805b00ba00aa003c33f03d236d41b48285000d00ae8d881b100da06cc005807d105200d4744401180f205c403c8161069610f421b802b05520174065843f0026011c133811304da03e42ae82e30022101405b801d00590046136801100a60444047809d029a150c106405384da033c0668115047a42b4016404780f210f421b802b0552017421f8089008e3abc1228191016e0c9c0298eb2808f022403c8161087a10dc01582a900ba032c21f8097008e0c0c05b801d064e01c40348ec2808f10fc21e843700560aa403c808900ba02c405b801d064e011a04bc245022e025c0e64047808e3a0a058c161087a10dc154805d087e03a40e880971d01022621e843700560aa402e826905c20bdc0444097848a070c1ff8225089102260ee8ec11d621a541128edc80f310f421b802b05520174065843f002601e4044809704d20b8405882ed17663b04122822e816310fc21e84370026032c015807901120aa405a843700560aa421f8133012e10f400980cb00f20224054833b0f7a1bb4098805d1d5e05a473f82211f4a08fa04bc43f087a10dc00980cb005601e404482a900ba)) (q (ReplayFast.packedGroup 5 0x247ee9023102617147d1803f00d641b40db40098b12169c3438fe11fb6176438688130b8a17047e380091fbe05f434e80110cae17f424b80c707923f32008cca102963302007c67f0d1a1a247ee400d8002001c8228005009e01ac0068011102600740074011801a01ac0008607007d003603580010c0e001c8228589000a16a41e684bd0042005c0058059017a00d401b86870d1e066c01440078b1616240008053000e0224839830b001a00bc062400d8002001c044813f00a641cc18b830b128a00440358607000a013c327801d001900462c58589009e000403587f9079a48f4048400fa136003604d8100800f01340358001124200340278015213e02241bb86f3000e41b48ab82330646442a006c06b22a2001e00e80070002006a003c0530de6013c03583b3001a002c84f802722a2001c0268522800f01ac02783b3001e16340008457000e12c4044400780d6013c84d8813000a04043468098800b013c000806b000e004401d80050732422410b801d00920164010804d006a006484d83b10766220c2c49045001a002c1e686f3213e009c04c852300be23dc22180ff00e900660268049000a001c027800100d600642e38473076a0034005909f004e121491590b50de60c6c19280230ce9006601d814900560074027806b000a422410b80070caa00b40008cb30d960064033807f1192113404c8083011a015c1ff8449004a0c6404e4025800200ec0a4802d003a01ac0038005009e0064033805700fe113c22691df00b242242c48921075e022440486e9004a0dc40d48fbf05ee241a00cc00100d600b41a9804d009200740028007009e00c423a904512420ddc04480190a4604ec191823306e2022c4254019800e0004035804f000a00c4490904501120ddc3658059006a00ac00e9089005a006403080651096005411990cd0566070402e835b007a074c7604005803a0004002801b80d6181c00d4005807600440038655009e000403583bb22ae034c8a88063002a01640158021009a427c01a80050cea3f944908607012a010c020879d010a442c38a404380a203f2002c001000e016401a804f00d60084015915720da0eec01d80110caa00b40218005207a01043038094808332cc02f8083011a0ffc2ae84270fea1db46af865b11ee023c040403b800e013c000806b007243ec838837700e200ec894864f0f9600bc2fa830f003a48dc00d403b80d6013c0008007007243ec8388377003e029c8a785c3007600fe00e801a807741b485e4011800201ca003c07b009e0004659806b003a016401a80072112006c023906d002203fc0a59001038e3ed2008c01d00b2) (q (ReplayFast.packedGroup 3 0x4035800f0012000c01c83cd0792005404f844b0c221bc42914009801a003c004400780f6001a008c0010c0d001e00e8006801b00640078fda800f01ac027800707620044006806b009e001c1d8800500d61a3404a4019801e1a1c811400d80d6013c00383b1001a0046035801d008d00360038017009e003403583b1000a00743438efd2036024c804400d80d6013c00383b1000a004430d800d002f013c000914f003e440a008c06b0022007404a40118d120012004c68f0d063f8a003c0050002001c822807b001e01ac004800d8d1e1a0c7f188131f9206ec7664009800a0004003904500f6003c006804f00d6) (ReplayFast.packedGroup 2 0x358011003a00140358001007e001c346868f0d0e026400180972035001e00980a08007170c00b400180420164024801d000e016c027806b20da00048ab80d322a2112c00a800b0066427c06f852308f613c2000c049003a001c02d8005009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30062 : (runProg 6 (evenMask 217) (s30062,get4 s30062 0) p30062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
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
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h60 h64 h72 h80 h88 h103 h104 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,Z7748,(R u1 Z3 1)⟩,⟨Z1111,Z5037,Z1111,Z1111⟩,⟨Z1894,Z5633,Z1894,Z1894⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6476 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4111 u60 60) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1342,(R Z5166 u103 103),Z1342,Z1342⟩,⟨Z2177,(R (R (R Z5765 u60 60) u103 103) u124 124),Z2177,Z2177⟩,⟨Z2844,(R (R (R Z6736 u68 68) u71 71) u88 88),Z2844,Z2844⟩⟩,⟨⟨Z569,(R Z4484 u103 103),Z569,Z569⟩,⟨(R u29 Z1473 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2304 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3205 u128 128),(R Z6906 u70 70),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1627 u16 16),Z5510,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2494 49),Z6182,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3467,Z7490,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,Z7825,(R u65 Z31 65)⟩,⟨Z1151,Z5059,Z1151,Z1151⟩,⟨Z1990,Z5658,Z1990,Z1990⟩,⟨Z2749,Z6520,Z2749,Z2749⟩⟩,⟨⟨Z481,Z4196,Z481,Z481⟩,⟨Z1380,(R (R Z5190 u60 60) u124 124),Z1380,Z1380⟩,⟨Z2204,(R Z5795 u103 103),Z2204,Z2204⟩,⟨(R u113 Z2927 113),(R Z6793 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z598 80),Z4553,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R (R Z5981 u68 68) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3272 64),(R Z7100 u71 71),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z934,Z4959,Z934,Z934⟩,⟨Z1735,Z5545,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6251,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z7546,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1203,Z5103,Z1203,Z1203⟩,⟨(R u104 (R Z2077 u103 103) 104),Z5701,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z2777,Z6578,Z2777,Z2777⟩⟩,⟨⟨Z509,(R Z4338 u103 103),Z509,Z509⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨Z2237,(R Z5822 u103 103),Z2237,Z2237⟩,⟨(R Z2993 u124 124),(R (R Z6818 u68 68) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z689,Z4620,Z689,Z689⟩,⟨(R u93 Z1529 93),Z5463,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R Z6014 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3335,Z7239,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z993 20),Z4984,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1789,Z5571,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6374,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3614,(R Z7638 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2152,Z5733,Z2152,Z2152⟩,⟨Z2815,Z6662,Z2815,Z2815⟩⟩,⟨⟨Z547,Z4401,Z547,Z547⟩,⟨(R u20 Z1427 20),Z5267,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2264,(R (R Z5847 u60 60) u124 124),Z2264,Z2264⟩,⟨Z3044,(R Z6841 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4684 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2409 109),(R Z6080 u70 70),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,(R Z7336 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u20 Z1009 20),Z5006,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,(R (R Z5595 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u49 Z2591 49),Z6434,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3649,(R Z7676 u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,Z7755,(R u1 Z18 1)⟩,⟨Z1118,Z5042,Z1118,Z1118⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6484 u88 88),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,Z5174,Z1348,Z1348⟩,⟨Z2182,Z5774,Z2182,Z2182⟩,⟨(R u64 Z2851 64),(R (R Z6742 u68 68) u71 71),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z579,(R (R Z4504 u60 60) u124 124),Z579,Z579⟩,⟨(R u29 Z1483 29),(R (R Z5307 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),(R (R Z5954 u68 68) u70 70),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z6950 u70 70),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4915,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5521,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6191,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R Z7502 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1167,(R Z5065 u103 103),Z1167,Z1167⟩,⟨(R Z1999 u40 40),Z5675,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2758,Z6536,Z2758,Z2758⟩⟩,⟨⟨Z491,(R (R Z4243 u60 60) u124 124),Z491,Z491⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨Z2211,(R (R Z5804 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2942,(R Z6799 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z607,(R (R Z4580 u60 60) u124 124),Z607,Z607⟩,⟨(R u29 Z1501 29),Z5439,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R Z5986 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3279 64),(R Z7139 u71 71),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z979,(R (R Z4963 u60 60) u124 124),Z979,Z979⟩,⟨Z1752,Z5550,Z1752,Z1752⟩,⟨(R u49 Z2523 49),Z6266,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3564,(R Z7568 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1210,Z5109,Z1210,Z1210⟩,⟨Z2107,Z5707,Z2107,Z2107⟩,⟨Z2781,Z6592,Z2781,Z2781⟩⟩,⟨⟨Z513,(R (R Z4358 u60 60) u124 124),Z513,Z513⟩,⟨Z1410,Z5248,Z1410,Z1410⟩,⟨Z2241,(R Z5826 u103 103),Z2241,Z2241⟩,⟨Z2997,(R (R Z6823 u68 68) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1533 93),(R (R Z5470 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),(R Z6022 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3352,Z7259,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z997 20),Z4989,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),Z5576,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),(R Z6402 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3619,(R Z7648 u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z255,Z4062,Z255,Z255⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨Z2159,Z5739,Z2159,Z2159⟩,⟨Z2822,Z6674,Z2822,Z2822⟩⟩,⟨⟨Z555,Z4414,Z555,Z555⟩,⟨Z1445,Z5280,Z1445,Z1445⟩,⟨(R Z2268 u60 60),(R (R Z5851 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R Z3049 u124 124),(R Z6849 u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4700 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1581 93),Z5493,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R Z6096 u70 70),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3434,(R Z7341 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1070 93),Z5010,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1845 104),Z5603,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2605 113),Z6442,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3672,Z7690,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,Z7779,(R u65 Z22 65)⟩,⟨Z1128,(R (R Z5048 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1945 u40 40),(R (R Z5644 u60 60) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2713 113),Z6496,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,⟨Z1355,Z5179,Z1355,Z1355⟩,⟨Z2186,(R (R Z5780 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2867,(R Z6753 u68 68),Z2867,Z2867⟩⟩,⟨⟨(R Z586 u16 16),(R Z4523 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R Z5962 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),(R Z6987 u70 70),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z908,Z4926,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5527,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6210,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3528,(R Z7507 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3774,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,(R (R Z5070 u60 60) u124 124),Z1187,Z1187⟩,⟨(R u104 (R u72 Z2069 72) 104),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,⟨Z2768,Z6548,Z2768,Z2768⟩⟩,⟨⟨Z501,Z4314,Z501,Z501⟩,⟨Z1394,(R (R Z5219 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2218,Z5810,Z2218,Z2218⟩,⟨(R Z2970 u60 60),(R Z6807 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4596,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5448,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),(R Z5994 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7176 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z983 u84 84),(R Z4971 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1759,(R (R Z5556 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6278,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3572,Z7581,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1219 20),Z5114,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2121 109),Z5720,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2785,Z6636,Z2785,Z2785⟩⟩,⟨⟨Z522,Z4366,Z522,Z522⟩,⟨Z1414,Z5252,Z1414,Z1414⟩,⟨Z2247,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2247,Z2247⟩,⟨Z3018,(R (R Z6827 u68 68) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z741,Z4658,Z741,Z741⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u45 Z2384 45),(R Z6038 u70 70),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3373,(R Z7308 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1001 20),Z4995,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1817 u103 103),Z5580,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),Z6410,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3635,(R Z7656 u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4079,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1324,Z5152,Z1324,Z1324⟩,⟨Z2166,Z5746,Z2166,Z2166⟩,⟨Z2835,Z6684,Z2835,Z2835⟩⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R Z1462 u124 124),(R Z5286 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2273,(R (R Z5860 u60 60) u124 124),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6853 u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4716,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1591 93),Z5497,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),(R Z6120 u71 71),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3455,Z7364,Z3455,Z3455⟩⟩,⟨⟨(R u93 Z1083 93),Z5020,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1852,Z5618,Z1852,Z1852⟩,⟨(R u113 Z2615 113),(R Z6456 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3679,Z7715,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,Z7818,(R u65 Z26 65)⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5054 u60 60) u124 124),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1956,(R (R Z5650 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2731,Z6512,Z2731,Z2731⟩⟩,⟨⟨Z472,(R (R Z4180 u60 60) u124 124),Z472,Z472⟩,⟨Z1359,(R (R Z5184 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2191,(R (R Z5786 u60 60) u124 124),Z2191,Z2191⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z6767 u68 68) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4542 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z5974 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3263,(R Z7061 u71 71),Z3263,Z3263⟩⟩,⟨⟨(R Z930 u84 84),Z4936,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1712,Z5538,Z1712,Z1712⟩,⟨(R u113 Z2514 113),Z6238,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3538,Z7515,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1198 u71 71) u88 88),Z5097,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u104 Z2073 104),(R (R Z5695 u60 60) u124 124),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2773,Z6560,Z2773,Z2773⟩⟩,⟨⟨Z505,Z4332,Z505,Z505⟩,⟨Z1401,Z5230,Z1401,Z1401⟩,⟨Z2229,(R Z5817 u103 103),Z2229,Z2229⟩,⟨Z2989,(R Z6812 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),Z5458,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2339 45),(R Z6006 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3324,Z7204,Z3324,Z3324⟩⟩,⟨⟨Z988,(R (R Z4976 u60 60) u124 124),Z988,Z988⟩,⟨Z1763,Z5566,Z1763,Z1763⟩,⟨(R u113 Z2549 113),(R Z6354 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3591,Z7614,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3875,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1261 29),Z5123,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,(R Z5727 u103 103),Z2136,Z2136⟩,⟨Z2795,Z6654,Z2795,Z2795⟩⟩,⟨⟨Z534,Z4372,Z534,Z534⟩,⟨Z1419,Z5262,Z1419,Z1419⟩,⟨Z2255,(R (R Z5840 u60 60) u124 124),Z2255,Z2255⟩,⟨Z3037,(R Z6833 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R Z748 u16 16),Z4668,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),Z5480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),(R (R Z6056 u70 70) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3385,Z7323,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4999 u60 60) u124 124),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1822,(R (R Z5585 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6426,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3642,(R Z7669 u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z316,(R Z4092 u103 103),Z316,Z316⟩,⟨Z1330,Z5161,Z1330,Z1330⟩,⟨Z2173,(R (R Z5751 u60 60) u124 124),Z2173,Z2173⟩,⟨(R Z2839 u103 103),(R (R (R Z6719 u68 68) u70 70) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z564,(R (R Z4460 u60 60) u124 124),Z564,Z564⟩,⟨(R u29 Z1468 29),Z5294,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),Z5864,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3158,(R Z6866 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4724 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1595 93),Z5502,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R Z6130 u71 71),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3462,Z7381,Z3462,Z3462⟩⟩,⟨⟨Z1098,(R Z5030 u103 103),Z1098,Z1098⟩,⟨(R u104 Z1861 104),Z5623,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u20 Z2647 20),(R Z6468 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3688,Z7734,Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7749,(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5039 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u109 Z1905 109),Z5634,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u84 84),(R Z6478 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4112 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,(R Z5167 u103 103),Z1343,Z1343⟩,⟨Z2178,(R (R Z5771 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u64 Z2845 64),(R (R Z6738 u68 68) u71 71),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z573,Z4497,Z573,Z573⟩,⟨(R u29 Z1474 29),Z5302,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),Z5871,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3206 u128 128),(R Z6925 u70 70),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),(R Z5513 u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2498 49),Z6184,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3488,Z7494,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,Z7833,(R u65 Z32 65)⟩,⟨Z1154,Z5060,Z1154,Z1154⟩,⟨Z1995,(R (R Z5660 u60 60) u124 124),Z1995,Z1995⟩,⟨Z2750,Z6526,Z2750,Z2750⟩⟩,⟨⟨Z483,Z4197,Z483,Z483⟩,⟨Z1381,(R (R Z5191 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R (R Z6794 u68 68) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z601,Z4564,Z601,Z601⟩,⟨(R u93 Z1496 93),(R Z5435 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R (R Z5982 u68 68) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3273 64),(R Z7101 u71 71),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z936,Z4960,Z936,Z936⟩,⟨Z1736,Z5547,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6256,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,Z7553,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3847,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1205,Z5104,Z1205,Z1205⟩,⟨Z2083,(R (R Z5702 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2778,Z6580,Z2778,Z2778⟩⟩,⟨⟨Z510,(R Z4340 u103 103),Z510,Z510⟩,⟨Z1407,Z5243,Z1407,Z1407⟩,⟨Z2238,(R Z5823 u103 103),Z2238,Z2238⟩,⟨(R Z2994 u124 124),(R (R Z6819 u68 68) u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4627 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1530 93),Z5464,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),(R Z6016 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3337,Z7241,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z994 20),Z4986,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1791,Z5572,Z1791,Z1791⟩,⟨(R u113 Z2554 113),Z6378,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3615,(R Z7643 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1293 93),Z5141,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,(R (R Z5735 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2817,Z6664,Z2817,Z2817⟩⟩,⟨⟨Z548,(R (R Z4410 u60 60) u124 124),Z548,Z548⟩,⟨(R u20 Z1430 20),Z5271,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2265 u60 60),Z5848,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3046 u124 124),(R Z6842 u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4686,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),Z5488,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2411 109),(R Z6082 u70 70),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3422,(R Z7337 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z1011 20),Z5007,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3651,(R Z7678 u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3724,Z7776,(R u65 Z19 65)⟩,⟨Z1119,Z5043,Z1119,Z1119⟩,⟨Z1931,(R (R Z5640 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R Z6486 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4140,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5175 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2183,(R (R Z5776 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2853,(R Z6748 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z580,Z4506,Z580,Z580⟩,⟨(R u93 Z1484 93),Z5308,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R (R Z5956 u68 68) u70 70),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3211,(R (R Z6959 u70 70) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4916,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7503 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1169,Z5067,Z1169,Z1169⟩,⟨(R Z2001 u40 40),(R (R Z5677 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2760,Z6542,Z2760,Z2760⟩⟩,⟨⟨Z492,(R (R Z4244 u60 60) u124 124),Z492,Z492⟩,⟨Z1385,Z5216,Z1385,Z1385⟩,⟨Z2212,Z5807,Z2212,Z2212⟩,⟨Z2946,(R Z6800 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z610 80),Z4584,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u29 Z1502 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),(R Z5988 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3280 64),(R Z7152 u71 71),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z980,Z4965,Z980,Z980⟩,⟨Z1753,Z5552,Z1753,Z1753⟩,⟨(R u49 Z2524 49),Z6267,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,(R Z7571 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1212 20),Z5110,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2110 109),(R (R Z5714 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2782,Z6596,Z2782,Z2782⟩⟩,⟨⟨Z517,(R (R Z4359 u60 60) u124 124),Z517,Z517⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨Z2242,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2242,Z2242⟩,⟨(R Z2998 u124 124),(R (R Z6824 u68 68) u88 88),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z696,(R (R (R Z4640 u60 60) u103 103) u124 124),Z696,Z696⟩,⟨(R u93 Z1534 93),(R Z5473 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2381,(R Z6024 u68 68),Z2381,Z2381⟩,⟨Z3353,Z7275,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z998 20),Z4991,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1813 u103 103),Z5577,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6404 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3620,(R Z7653 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z256,Z4064,Z256,Z256⟩,⟨Z1315,(R (R Z5145 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2161,(R (R Z5740 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2828,Z6676,Z2828,Z2828⟩⟩,⟨⟨Z556,Z4416,Z556,Z556⟩,⟨Z1451,Z5281,Z1451,Z1451⟩,⟨Z2269,(R (R Z5854 u60 60) u124 124),Z2269,Z2269⟩,⟨(R Z3050 u124 124),(R Z6850 u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4710 u60 60) u124 124),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1582 93),Z5494,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z6106 u71 71),Z2435,Z2435⟩,⟨Z3451,Z7346,Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1076 93),Z5011,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,Z5604,Z1847,Z1847⟩,⟨(R u113 Z2612 113),(R Z6450 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3674,Z7691,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3730,Z7782,(R u65 Z23 65)⟩,⟨(R (R Z1142 u70 70) u88 88),Z5049,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R Z1946 u40 40),Z5645,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2714 113),Z6500,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z465,(R (R Z4177 u60 60) u124 124),Z465,Z465⟩,⟨Z1356,(R (R Z5180 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2187,Z5781,Z2187,Z2187⟩,⟨(R u104 Z2869 104),(R Z6757 u68 68),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R Z587 u16 16),Z4531,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1488 93),Z5419,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R Z5964 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3259 u128 128),(R Z7004 u70 70),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z926,(R Z4929 u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5529 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6212,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3531,(R Z7508 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1195 u71 71) u88 88),Z5088,(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u104 Z2070 104),Z5688,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2769,Z6552,Z2769,Z2769⟩⟩,⟨⟨Z502,Z4316,Z502,Z502⟩,⟨Z1395,Z5220,Z1395,Z1395⟩,⟨Z2223,(R (R Z5811 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2978,(R Z6808 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4607,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),Z5449,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),(R Z5996 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3319,Z7177,Z3319,Z3319⟩⟩,⟨⟨(R Z984 u84 84),Z4972,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1760,(R Z5560 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z6288,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1225 u8 8),Z5116,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 Z2122 109),(R (R Z5722 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2786,Z6640,Z2786,Z2786⟩⟩,⟨⟨Z524,Z4367,Z524,Z524⟩,⟨(R u20 Z1415 20),Z5253,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2249,(R Z5833 u103 103),Z2249,Z2249⟩,⟨(R Z3020 u60 60),(R Z6829 u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4662 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1554 29),Z5477,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),(R Z6046 u70 70),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3375,Z7309,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1002 20),Z4996,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,(R (R Z5581 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6412,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3637,(R Z7658 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4084,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1327,(R (R Z5154 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2170,(R (R Z5747 u60 60) u124 124),Z2170,Z2170⟩,⟨(R Z2836 u103 103),Z6692,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z561,Z4449,Z561,Z561⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R (R Z5289 u60 60) u103 103) u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2289 u124 124),(R (R Z5861 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6863 u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4720,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1592 93),Z5499,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6122 u71 71) u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3456,Z7377,Z3456,Z3456⟩⟩,⟨⟨Z1091,Z5022,Z1091,Z1091⟩,⟨(R u104 Z1855 104),Z5620,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2616 113),(R Z6458 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3680,Z7716,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7819,(R u65 Z27 65)⟩,⟨(R (R Z1147 u70 70) u88 88),(R (R Z5055 u60 60) u124 124),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u104 Z1962 104),(R (R Z5651 u60 60) u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2734,Z6514,Z2734,Z2734⟩⟩,⟨⟨Z473,Z4184,Z473,Z473⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨Z2197,(R (R Z5787 u60 60) u124 124),Z2197,Z2197⟩,⟨Z2893,(R Z6768 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4543 u60 60) u124 124),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z5976 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3266 64),(R Z7082 u71 71),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z931 u84 84),Z4953,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1723,(R (R Z5539 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6242,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3540,Z7516,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3816,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5098,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u104 (R u72 Z2074 72) 104),Z5697,(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,⟨Z2774,Z6564,Z2774,Z2774⟩⟩,⟨⟨Z506,Z4333,Z506,Z506⟩,⟨Z1402,(R (R Z5232 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2232,(R Z5818 u103 103),Z2232,Z2232⟩,⟨Z2990,(R Z6813 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4612 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5459,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2356 109),(R Z6008 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z990 20),Z4978,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R Z6356 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3878,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u93 Z1281 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2138,(R Z5728 u103 103),Z2138,Z2138⟩,⟨Z2796,Z6656,Z2796,Z2796⟩⟩,⟨⟨Z536,Z4374,Z536,Z536⟩,⟨(R u20 Z1421 20),Z5263,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2257,(R (R Z5844 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3038,(R Z6834 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z750,Z4671,Z750,Z750⟩,⟨(R u29 Z1564 29),(R Z5482 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),(R Z6058 u70 70),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3388,Z7325,Z3388,Z3388⟩⟩,⟨⟨(R u20 Z1006 20),Z5003,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1826,Z5589,Z1826,Z1826⟩,⟨(R u49 Z2587 49),Z6428,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3644,(R Z7673 u88 88),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z319,Z4094,Z319,Z319⟩,⟨Z1333,(R (R Z5162 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2174,Z5754,Z2174,Z2174⟩,⟨Z2840,(R (R Z6725 u68 68) u70 70),Z2840,Z2840⟩⟩,⟨⟨Z565,Z4462,Z565,Z565⟩,⟨(R u29 Z1469 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2294 u124 124),(R (R Z5866 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u64 Z3169 64),(R Z6869 u68 68),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4726 u60 60) u124 124),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1604,(R (R Z5503 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2490 49),(R Z6146 u71 71),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3463,Z7384,Z3463,Z3463⟩⟩,⟨⟨Z1101,(R Z5031 u103 103),Z1101,Z1101⟩,⟨(R Z1868 u68 68),(R Z5627 u103 103),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2649 u60 60),(R Z6470 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3706,Z7735,Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,Z7751,(R u1 Z6 1)⟩,⟨Z1116,Z5040,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R (R Z5635 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6480 u88 88),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4130,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1344,Z1344⟩,⟨Z2179,Z5772,Z2179,Z2179⟩,⟨Z2847,(R (R Z6739 u68 68) u71 71),Z2847,Z2847⟩⟩,⟨⟨Z574,(R (R Z4502 u60 60) u124 124),Z574,Z574⟩,⟨(R u29 Z1476 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2312 45),(R (R Z5872 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3207 u128 128),(R (R Z6947 u70 70) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4910,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),Z5516,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2503 49),(R Z6186 u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7835,(R u65 Z34 65)⟩,⟨Z1155,Z5061,Z1155,Z1155⟩,⟨Z1996,Z5666,Z1996,Z1996⟩,⟨Z2754,Z6528,Z2754,Z2754⟩⟩,⟨⟨Z488,(R Z4224 u103 103),Z488,Z488⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨Z2209,Z5798,Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R Z6795 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z603 80),Z4568,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u93 Z1497 93),Z5437,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R (R Z5983 u68 68) u88 88),Z2329,Z2329⟩,⟨(R u64 Z3274 64),(R (R Z7111 u71 71) u88 88),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u20 Z941 20),Z4961,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1737,(R (R Z5548 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z6258,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,Z7559,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z1206 20),(R Z5107 u103 103),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2084 45),(R (R Z5705 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2779,Z6584,Z2779,Z2779⟩⟩,⟨⟨Z511,Z4355,Z511,Z511⟩,⟨Z1408,(R (R Z5244 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2239,(R Z5824 u103 103),Z2239,Z2239⟩,⟨(R Z2995 u124 124),(R (R Z6820 u68 68) u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4628 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1531 93),Z5467,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R Z6018 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3339,Z7242,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z995 20),Z4987,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1799,Z5573,Z1799,Z1799⟩,⟨(R u113 Z2555 113),Z6382,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3617,(R Z7645 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1299 93),Z5142,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2157,Z5736,Z2157,Z2157⟩,⟨Z2818,Z6666,Z2818,Z2818⟩⟩,⟨⟨Z550,(R (R Z4411 u60 60) u124 124),Z550,Z550⟩,⟨Z1440,(R (R Z5274 u60 60) u124 124),Z1440,Z1440⟩,⟨(R Z2266 u60 60),Z5849,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3047 u124 124),(R Z6843 u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z4698 u60 60) u124 124),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u29 Z1569 29),Z5490,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),(R Z6086 u70 70),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3427,(R Z7339 u88 88),Z3427,Z3427⟩⟩,⟨⟨Z1042,Z5008,Z1042,Z1042⟩,⟨Z1834,(R Z5600 u103 103),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3661,(R Z7680 u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3725,Z7777,(R u65 Z20 65)⟩,⟨Z1120,(R (R Z5044 u60 60) u124 124),Z1120,Z1120⟩,⟨Z1941,Z5642,Z1941,Z1941⟩,⟨(R u49 Z2687 49),(R Z6488 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1353,Z5177,Z1353,Z1353⟩,⟨Z2184,Z5777,Z2184,Z2184⟩,⟨(R u64 Z2855 64),(R Z6751 u68 68),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z581,Z4510,Z581,Z581⟩,⟨(R u93 Z1485 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R (R Z5958 u68 68) u71 71),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3216 64),(R (R Z6971 u70 70) u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z883,(R (R Z4918 u60 60) u124 124),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5525,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6200,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R Z7505 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1170,Z5068,Z1170,Z1170⟩,⟨(R u104 Z2067 104),(R Z5681 u103 103),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2762,Z6544,Z2762,Z2762⟩⟩,⟨⟨Z499,Z4246,Z499,Z499⟩,⟨Z1388,Z5217,Z1388,Z1388⟩,⟨Z2214,(R (R Z5808 u60 60) u124 124),Z2214,Z2214⟩,⟨Z2965,(R Z6801 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R Z615 u68 68),Z4588,(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u29 Z1503 29),Z5442,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R Z5990 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3284 64),(R Z7154 u71 71),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z981,Z4967,Z981,Z981⟩,⟨Z1755,Z5554,Z1755,Z1755⟩,⟨(R u49 Z2525 49),Z6270,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3568,(R Z7572 u88 88),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1214 20),Z5111,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2115 109),Z5718,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2783,Z6630,Z2783,Z2783⟩⟩,⟨⟨Z518,(R (R Z4360 u60 60) u124 124),Z518,Z518⟩,⟨Z1412,(R Z5250 u103 103),Z1412,Z1412⟩,⟨Z2243,(R Z5830 u103 103),Z2243,Z2243⟩,⟨Z2999,(R (R Z6825 u68 68) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R Z722 u70 70),(R Z4642 u103 103),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u93 Z1535 93),Z5474,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R (R Z6030 u70 70) u71 71),Z2382,Z2382⟩,⟨Z3359,Z7279,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z999 20),Z4993,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),(R (R Z5578 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2574,Z6406,Z2574,Z2574⟩,⟨Z3632,(R Z7654 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z265,Z4066,Z265,Z265⟩,⟨Z1316,Z5146,Z1316,Z1316⟩,⟨Z2164,Z5743,Z2164,Z2164⟩,⟨Z2831,Z6680,Z2831,Z2831⟩⟩,⟨⟨Z557,Z4418,Z557,Z557⟩,⟨(R Z1460 u84 84),(R (R Z5282 u60 60) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2270,(R (R Z5857 u60 60) u124 124),Z2270,Z2270⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6851 u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R (R Z4711 u60 60) u124 124),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u93 Z1583 93),Z5495,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2441 64),(R Z6114 u71 71),(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3452,Z7347,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1077 93),Z5014,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1849 104),(R (R Z5605 u60 60) u124 124),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2613 113),(R Z6452 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,Z7699,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3732,Z7783,(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z5050,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),Z5646,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2719 113),Z6508,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,(R (R Z4178 u60 60) u124 124),Z466,Z466⟩,⟨Z1357,Z5182,Z1357,Z1357⟩,⟨Z2188,(R (R Z5783 u60 60) u124 124),Z2188,Z2188⟩,⟨(R u104 Z2872 104),(R Z6765 u68 68),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z588 u16 16),Z4534,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1489 93),Z5422,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R Z5966 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),(R Z7029 u70 70),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z927,Z4932,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6220,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3533,(R Z7509 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),Z5093,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u104 (R u72 Z2071 72) 104),(R (R Z5690 u60 60) u124 124),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,⟨Z2770,Z6554,Z2770,Z2770⟩⟩,⟨⟨Z503,Z4318,Z503,Z503⟩,⟨Z1396,(R Z5227 u103 103),Z1396,Z1396⟩,⟨Z2224,(R (R Z5814 u60 60) u124 124),Z2224,Z2224⟩,⟨Z2979,(R Z6809 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4608,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),(R (R Z5451 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2337 45),(R Z6002 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3320,Z7181,Z3320,Z3320⟩⟩,⟨⟨(R Z985 u84 84),Z4973,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1761,(R Z5561 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3577,Z7590,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1254,(R Z5119 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5723,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2787,Z6644,Z2787,Z2787⟩⟩,⟨⟨Z525,Z4368,Z525,Z525⟩,⟨Z1416,(R (R Z5255 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2251,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2251,Z2251⟩,⟨(R Z3023 u60 60),(R Z6830 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4663 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R Z6050 u70 70),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3382,Z7313,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z1003 20),Z4997,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1820,Z5582,Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6414,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3639,(R Z7667 u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4088,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1328,Z5158,Z1328,Z1328⟩,⟨Z2171,Z5749,Z2171,Z2171⟩,⟨(R Z2837 u103 103),Z6696,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z562,(R (R Z4458 u60 60) u124 124),Z562,Z562⟩,⟨(R (R Z1464 u84 84) u124 124),Z5292,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2290,Z5862,Z2290,Z2290⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6864 u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4722 u60 60) u124 124),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u93 Z1593 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),(R (R Z6124 u71 71) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3458,Z7379,Z3458,Z3458⟩⟩,⟨⟨Z1095,Z5023,Z1095,Z1095⟩,⟨(R u104 Z1856 104),Z5621,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2617 113),(R Z6460 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3682,Z7718,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,Z7820,(R u65 Z28 65)⟩,⟨Z1148,Z5056,Z1148,Z1148⟩,⟨Z1967,Z5652,Z1967,Z1967⟩,⟨Z2742,Z6515,Z2742,Z2742⟩⟩,⟨⟨Z475,Z4188,Z475,Z475⟩,⟨Z1362,(R (R Z5187 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2198,(R Z5791 u103 103),Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R Z6770 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z594,(R (R Z4544 u60 60) u124 124),Z594,Z594⟩,⟨(R u93 Z1493 93),(R (R Z5428 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z5978 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3267 64),(R (R Z7083 u71 71) u88 88),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4955,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1733,(R Z5543 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3542,Z7517,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3823,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨(R Z1200 u71 71),(R (R Z5099 u60 60) u124 124),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u104 (R u72 Z2075 72) 104),Z5698,(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,⟨Z2775,Z6574,Z2775,Z2775⟩⟩,⟨⟨Z507,Z4334,Z507,Z507⟩,⟨Z1403,Z5236,Z1403,Z1403⟩,⟨Z2235,(R Z5819 u103 103),Z2235,Z2235⟩,⟨Z2991,(R Z6814 u68 68),Z2991,Z2991⟩⟩,⟨⟨Z671,Z4616,Z671,Z671⟩,⟨(R u93 Z1527 93),Z5460,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R Z6010 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,(R Z7227 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u20 Z991 20),Z4982,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6358,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3596,(R Z7636 u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3879,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u93 Z1286 93),Z5126,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,(R (R (R Z5729 u60 60) u103 103) u124 124),Z2150,Z2150⟩,⟨Z2797,Z6658,Z2797,Z2797⟩⟩,⟨⟨Z541,Z4388,Z541,Z541⟩,⟨(R u20 Z1424 20),Z5264,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2260,Z5845,Z2260,Z2260⟩,⟨Z3042,(R Z6835 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4682 u60 60) u124 124),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1565 29),(R Z5483 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2397 45),(R Z6062 u70 70),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3412,Z7330,Z3412,Z3412⟩⟩,⟨⟨(R u20 Z1007 20),(R Z5004 u103 103),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨(R u49 Z2589 49),Z6430,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3645,(R Z7674 u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z320,Z4096,Z320,Z320⟩,⟨Z1335,Z5163,Z1335,Z1335⟩,⟨Z2175,Z5756,Z2175,Z2175⟩,⟨Z2841,(R (R Z6734 u68 68) u71 71),Z2841,Z2841⟩⟩,⟨⟨Z567,Z4466,Z567,Z567⟩,⟨(R u29 Z1470 29),Z5298,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3183,(R Z6870 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4727 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z5506 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2491 49),(R Z6154 u71 71),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3464,Z7390,Z3464,Z3464⟩⟩,⟨⟨Z1107,(R (R (R Z5033 u60 60) u103 103) u124 124),Z1107,Z1107⟩,⟨Z1871,(R Z5628 u103 103),Z1871,Z1871⟩,⟨Z2660,(R Z6472 u88 88),Z2660,Z2660⟩,⟨Z3707,Z7736,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7754,(R u1 Z9 1)⟩,⟨Z1117,Z5041,Z1117,Z1117⟩,⟨(R Z1920 u103 103),Z5637,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6482 u88 88),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4133,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5173,Z1347,Z1347⟩,⟨Z2180,Z5773,Z2180,Z2180⟩,⟨(R u64 Z2849 64),(R (R Z6741 u68 68) u71 71),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z575,(R (R Z4503 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1477 29),Z5306,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z5875 u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3208 u128 128),(R Z6948 u70 70),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4912,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5518 u60 60) u124 124),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2505 49),(R Z6188 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7501 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3761,Z7844,Z35⟩,⟨Z1158,Z5062,Z1158,Z1158⟩,⟨(R Z1998 u40 40),(R (R Z5669 u60 60) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2757,Z6534,Z2757,Z2757⟩⟩,⟨⟨Z489,(R (R Z4242 u60 60) u124 124),Z489,Z489⟩,⟨Z1383,Z5213,Z1383,Z1383⟩,⟨Z2210,(R (R Z5799 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u113 Z2934 113),(R Z6797 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4579 u60 60) u124 124),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u93 Z1499 93),Z5438,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2330 45),(R (R Z5984 u68 68) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3278 64),(R Z7138 u71 71),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z962,Z4962,Z962,Z962⟩,⟨Z1749,Z5549,Z1749,Z1749⟩,⟨Z2522,Z6265,Z2522,Z2522⟩,⟨Z3563,(R Z7567 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3852,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1208 20),Z5108,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2090 45),(R (R Z5706 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2780,Z6588,Z2780,Z2780⟩⟩,⟨⟨Z512,Z4356,Z512,Z512⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨Z2240,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2240,Z2240⟩,⟨(R Z2996 u124 124),(R (R Z6822 u68 68) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4635 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1532 93),Z5468,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R Z6020 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4988 u60 60) u124 124),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1811,(R (R Z5574 u60 60) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3618,(R Z7646 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z3886,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1304,Z5143,Z1304,Z1304⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨Z2820,Z6668,Z2820,Z2820⟩⟩,⟨⟨Z551,(R (R Z4412 u60 60) u124 124),Z551,Z551⟩,⟨Z1442,(R Z5277 u103 103),Z1442,Z1442⟩,⟨(R Z2267 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3048 u124 124),(R Z6845 u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4699 u60 60) u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u93 Z1580 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z6088 u70 70),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3433,(R Z7340 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5009 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z5602,Z1838,Z1838⟩,⟨(R u113 Z2604 113),Z6440,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3671,Z7688,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,Z7778,(R u65 Z21 65)⟩,⟨Z1121,Z5047,Z1121,Z1121⟩,⟨Z1943,Z5643,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,⟨Z1354,Z5178,Z1354,Z1354⟩,⟨Z2185,Z5778,Z2185,Z2185⟩,⟨(R u64 Z2858 64),(R (R Z6752 u68 68) u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z585,Z4520,Z585,Z585⟩,⟨(R u93 Z1486 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R (R Z5960 u68 68) u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R Z6973 u70 70) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u20 Z894 20),Z4920,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5526,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z6207,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3512,(R Z7506 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1172,Z5069,Z1172,Z1172⟩,⟨(R u104 Z2068 104),(R Z5682 u103 103),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2764,Z6546,Z2764,Z2764⟩⟩,⟨⟨Z500,Z4313,Z500,Z500⟩,⟨Z1391,Z5218,Z1391,Z1391⟩,⟨Z2215,Z5809,Z2215,Z2215⟩,⟨(R Z2967 u60 60),(R (R Z6806 u68 68) u88 88),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R u29 Z1504 29),Z5443,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2334 45),(R Z5992 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7165 u71 71),Z3317,Z3317⟩⟩,⟨⟨Z982,Z4968,Z982,Z982⟩,⟨Z1758,Z5555,Z1758,Z1758⟩,⟨(R u49 Z2526 49),Z6272,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3569,(R Z7573 u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1216,(R (R Z5112 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u109 Z2116 109),Z5719,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2784,Z6632,Z2784,Z2784⟩⟩,⟨⟨Z519,Z4364,Z519,Z519⟩,⟨Z1413,Z5251,Z1413,Z1413⟩,⟨Z2246,(R Z5831 u103 103),Z2246,Z2246⟩,⟨Z3017,(R (R Z6826 u68 68) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z724,(R Z4648 u103 103),Z724,Z724⟩,⟨(R u93 Z1536 93),Z5475,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R (R Z6032 u70 70) u71 71),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,Z7285,Z3372,Z3372⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4994 u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1815,Z5579,Z1815,Z1815⟩,⟨Z2575,Z6408,Z2575,Z2575⟩,⟨Z3633,(R Z7655 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z267,Z4068,Z267,Z267⟩,⟨Z1323,Z5148,Z1323,Z1323⟩,⟨Z2165,(R (R Z5744 u60 60) u124 124),Z2165,Z2165⟩,⟨(R Z2834 u103 103),Z6682,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z559,Z4432,Z559,Z559⟩,⟨(R (R Z1461 u84 84) u124 124),Z5283,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2272,Z5858,Z2272,Z2272⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6852 u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z815 80),(R (R Z4712 u60 60) u124 124),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u93 Z1590 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6118 u71 71),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3454,Z7363,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1850 104),(R (R Z5614 u60 60) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2614 113),(R Z6454 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3677,Z7712,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7789,(R u65 Z25 65)⟩,⟨(R (R Z1144 u70 70) u88 88),(R (R Z5051 u60 60) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u104 Z1951 104),(R (R Z5647 u60 60) u124 124),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2720 113),Z6510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,(R (R Z4179 u60 60) u124 124),Z471,Z471⟩,⟨Z1358,Z5183,Z1358,Z1358⟩,⟨Z2189,Z5785,Z2189,Z2189⟩,⟨(R u104 Z2878 104),(R Z6766 u68 68),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4541 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5423 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),(R Z5968 u68 68),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),(R Z7055 u71 71),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z929,(R (R Z4934 u60 60) u124 124),Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5537,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6228,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R Z7510 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1197 u71 71) u88 88),Z5096,(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u104 (R u72 Z2072 72) 104),Z5693,(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,⟨Z2771,Z6556,Z2771,Z2771⟩⟩,⟨⟨Z504,Z4320,Z504,Z504⟩,⟨Z1400,Z5229,Z1400,Z1400⟩,⟨Z2225,(R (R Z5815 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2982,(R Z6811 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4610 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5457,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2338 45),(R Z6004 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3323,(R Z7203 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R Z986 u84 84),Z4974,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1762,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3589,Z7612,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,(R Z5726 u103 103),Z2133,Z2133⟩,⟨Z2790,Z6648,Z2790,Z2790⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨(R u20 Z1418 20),(R Z5260 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2253,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2253,Z2253⟩,⟨Z3025,(R Z6832 u68 68),Z3025,Z3025⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4664 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),Z5479,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),(R (R Z6054 u70 70) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3384,(R Z7320 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u20 Z1004 20),Z4998,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1821,(R (R Z5584 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6416,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3641,(R Z7668 u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z315,(R Z4091 u103 103),Z315,Z315⟩,⟨Z1329,Z5160,Z1329,Z1329⟩,⟨Z2172,(R (R Z5750 u60 60) u124 124),Z2172,Z2172⟩,⟨(R Z2838 u103 103),Z6704,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z563,(R (R Z4459 u60 60) u124 124),Z563,Z563⟩,⟨(R (R Z1465 u84 84) u124 124),Z5293,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2291 u124 124),(R (R Z5863 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6865 u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z4723 u60 60) u124 124),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u93 Z1594 93),Z5501,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),(R Z6126 u71 71),(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3460,Z7380,Z3460,Z3460⟩⟩,⟨⟨Z1096,(R (R Z5026 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1858,(R (R Z5622 u60 60) u124 124),Z1858,Z1858⟩,⟨Z2628,(R Z6466 u88 88),Z2628,Z2628⟩,⟨Z3684,Z7725,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,Z7823,(R u65 Z29 65)⟩,⟨Z1149,Z5058,Z1149,Z1149⟩,⟨(R Z1975 u70 70),(R Z5655 u103 103),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2748,Z6516,Z2748,Z2748⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨Z1369,Z5188,Z1369,Z1369⟩,⟨Z2199,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2199,Z2199⟩,⟨(R u113 Z2921 113),(R Z6772 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z597 80),Z4551,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u93 Z1494 93),Z5431,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z5980 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3268 64),(R Z7089 u71 71),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z933 u84 84),Z4957,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1734,Z5544,Z1734,Z1734⟩,⟨(R u113 Z2517 113),(R Z6246 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3543,Z7534,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u20 Z1202 20),Z5102,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u104 (R u72 Z2076 72) 104),(R (R Z5699 u60 60) u124 124),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,⟨Z2776,Z6576,Z2776,Z2776⟩⟩,⟨⟨Z508,Z4336,Z508,Z508⟩,⟨Z1404,(R Z5239 u103 103),Z1404,Z1404⟩,⟨Z2236,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2236,Z2236⟩,⟨Z2992,(R Z6815 u68 68),Z2992,Z2992⟩⟩,⟨⟨Z688,Z4619,Z688,Z688⟩,⟨(R u93 Z1528 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z6012 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3333,(R Z7231 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u20 Z992 20),(R Z4983 u103 103),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1788,(R (R Z5569 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,(R Z7637 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3880,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1287 93),Z5133,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z5732,Z2151,Z2151⟩,⟨Z2807,Z6660,Z2807,Z2807⟩⟩,⟨⟨Z546,Z4395,Z546,Z546⟩,⟨Z1425,(R (R Z5265 u60 60) u124 124),Z1425,Z1425⟩,⟨(R Z2263 u60 60),Z5846,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3043,(R Z6839 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4683 u60 60) u124 124),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u29 Z1566 29),(R Z5484 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2398 45),(R Z6078 u70 70),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3413,(R Z7332 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u20 Z1008 20),Z5005,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1828,Z5594,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z6432,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3647,(R Z7675 u88 88),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R (R Z4110 u60 60) u124 124),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨Z2176,(R (R Z5758 u60 60) u124 124),Z2176,Z2176⟩,⟨(R u64 Z2842 64),(R (R Z6735 u68 68) u71 71),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z568,Z4471,Z568,Z568⟩,⟨(R u29 Z1472 29),Z5299,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3202,(R Z6876 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4728 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1624 64),(R (R Z5507 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2492 49),(R Z6156 u71 71),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,(R Z7489 u88 88),Z3465,Z3465⟩⟩,⟨⟨Z1108,(R Z5035 u103 103),Z1108,Z1108⟩,⟨(R u45 Z1873 45),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2675 u124 124),(R Z6474 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3708,Z7738,Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30062 ok30062)
