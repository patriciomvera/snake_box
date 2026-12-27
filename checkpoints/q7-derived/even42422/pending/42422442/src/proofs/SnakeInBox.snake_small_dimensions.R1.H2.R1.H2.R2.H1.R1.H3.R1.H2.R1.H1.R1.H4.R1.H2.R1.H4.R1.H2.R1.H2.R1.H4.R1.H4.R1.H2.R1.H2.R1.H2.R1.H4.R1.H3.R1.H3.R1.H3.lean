import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s30648 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 8486322024707295297670) (lf 7379472327789397770256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15302557896) (lf 8265042151815214858270) (lf 15302557896) (lf 15302557896)) (node (lf 1892581) (lf 8707800041680603316260) (lf 1892581) (lf 1892581))) (node (node (lf 94567664820362) (lf 3424567) (lf 94567664820362) (lf 94567664820362)) (node (lf 7010555477762724118670) (lf 954846689523630104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071978771065159878) (lf 9371909854331165917228) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 7449976939)) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 9371909843336049639448) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (lf 132507192074449)) (node (node (lf 1946329101) (lf 131952670957680) (lf 1946329101) (lf 1946329101)) (node (lf 1548459) (lf 1080969471201902620) (lf 1548459) (lf 1548459)) (node (lf 1007691) (lf 1044953871208480856) (lf 1007691) (lf 1007691)) (lf 16577667257))) (node (node (node (lf 2617368583) (lf 3260687) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 9371729694952907980816) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 864785697729937452) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906709733) (lf 9445669811227397324848) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938927759) (lf 3473729) (lf 96217938927759) (lf 96217938927759)) (node (lf 62126769446929) (lf 8855148807692109463576) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192721) (lf 8855446057362144362542) (lf 62128917192721) (lf 62128917192721)) (lf 132507057823917)) (node (node (lf 84023517546404981246148614) (lf 3416479) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 1144001175226662940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804653068487) (lf 738675560569667598) (lf 135804653068487) (lf 135804653068487)) (lf 16443662547)) (node (node (lf 4362330137) (lf 6715299469142098378768) (lf 4362330137) (lf 4362330137)) (node (lf 12953559213) (lf 1144031961552699420) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 7305703363693911605260) (lf 6510321741) (lf 6510321741)) (lf 1153055660596461752))) (node (node (node (lf 11342585991) (lf 3522845) (lf 11342585991) (lf 11342585991)) (node (lf 90673421238059478307651620) (lf 9371765723749927010320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 1008911880922333248) (lf 15638077641) (lf 15638077641)) (node (lf 7449927751) (lf 9445777919608686968920) (lf 7449927751) (lf 7449927751))) (node (node (lf 44533509398543) (lf 3342673) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318390276241) (lf 6641611576436974796824) (lf 97318390276241) (lf 97318390276241)) (node (lf 123709085556881) (lf 7527136373262611120182) (lf 123709085556881) (lf 123709085556881)) (lf 16175194343)) (node (node (lf 6715326495144419672198) (lf 783715955024183312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 954857684640038940) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106505241) (lf 747687708499165220) (lf 48934106505241) (lf 48934106505241)) (lf 16443547829)) (node (node (lf 303139) (lf 918813493921284112) (lf 303139) (lf 303139)) (node (lf 12953575599) (lf 7895981169550786134046) (lf 12953575599) (lf 12953575599)) (node (lf 6376054815) (lf 9445669792535699652622) (lf 6376054815) (lf 6376054815)) (lf 141304358953199))) (node (node (node (lf 1006739467) (lf 3375405) (lf 1006739467) (lf 1006739467)) (node (lf 61026184060943) (lf 8265096187314162008080) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906513101) (lf 7084360466799689891884) (lf 15906513101) (lf 15906513101)) (lf 1908841)) (node (node (lf 1204243) (lf 3318163) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 7379562404179991855128) (lf 12282405043) (lf 12282405043)) (node (lf 12544200349672429731860) (lf 7896161332227578953792) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 70926084202601)) (node (node (lf 5973155865) (lf 95668450738204) (lf 5973155865) (lf 5973155865)) (node (lf 12416639129) (lf 954862082686615580) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 972874286937866288) (lf 14564384921) (lf 14564384921)) (lf 17114783927)) (node (node (lf 1026919682631049378) (lf 8264852992934283558928) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197744817) (lf 7084369466302363254814) (lf 141300197744817) (lf 141300197744817)) (node (lf 8657838169) (lf 7674584207470803320854) (lf 8657838169) (lf 8657838169)) (lf 17249067201)))) (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 128104984289447) (lf 8264916043329066860560) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027664485213765386246) (lf 8265060166213724373022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 9445669804630327558180) (lf 1925351) (lf 1925351))) (node (node (lf 112161729937549) (lf 3211577) (lf 112161729937549) (lf 112161729937549)) (node (lf 8781505959783715618958) (lf 1143997876691763224) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978771065127054) (lf 7084360467899201519662) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16040943819)) (node (node (lf 116558434312338) (lf 3482023) (lf 116558434312338) (lf 116558434312338)) (node (lf 9002857885867424759956) (lf 92369580179484) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 792718755963994124) (lf 65426780905495) (lf 65426780905495)) (lf 141303419347177)) (node (node (lf 86441664369572064459407374) (lf 918828892922937388) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564827) (lf 1144024264971190300) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 1099005862830047336) (lf 1810643) (lf 1810643)) (lf 16443580633))) (node (node (node (lf 4765048839) (lf 3195157) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 7527082309176361648144) (lf 15772016811) (lf 15772016811)) (node (lf 1646791) (lf 864786797241565230) (lf 1646791) (lf 1646791)) (node (lf 16443613413) (lf 9445624779629170049080) (lf 16443613413) (lf 16443613413))) (node (node (lf 10671480971) (lf 3162439) (lf 10671480971) (lf 10671480971)) (node (lf 11216124835161333661712) (lf 819747501359153176) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 101553901350691461164236816) (lf 7527136372163099492404) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 15906676941)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107859607) (lf 100066832859164) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571270) (lf 936833944174329870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2007157)) (node (node (lf 6510092319) (lf 7895891089861657165840) (lf 6510092319) (lf 6510092319)) (node (lf 1548461) (lf 774711505488019486) (lf 1548461) (lf 1548461)) (node (lf 6241755165) (lf 9445525676248111906828) (lf 6241755165) (lf 6241755165)) (lf 140753864851676))) (node (node (node (lf 13490266247) (lf 3277089) (lf 13490266247) (lf 13490266247)) (node (lf 97318390243469) (lf 7896071233846752313360) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1080973873006903368) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 9076870070726705397868) (lf 6912794663) (lf 6912794663))) (node (node (lf 5436219409) (lf 3490133) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 7895990173451506008088) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 8855301946572114755638) (lf 132506252353681) (lf 132506252353681)) (lf 16175194287)) (node (node (lf 7896026205551489900678) (lf 1008895936393117712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405158271937331252) (lf 1144008871808172060) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287234073) (lf 1044925283906158628) (lf 53332287234073) (lf 53332287234073)) (lf 16443416757)) (node (node (lf 1400995) (lf 1080943082922541072) (lf 1400995) (lf 1400995)) (node (lf 12819292319) (lf 7084333437505344225310) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 7674593213570546450452) (lf 17114603743) (lf 17114603743)) (lf 1153061708313116862))) (node (node (node (lf 1155085) (lf 3359023) (lf 1155085) (lf 1155085)) (node (lf 91276186993368266130636814) (lf 8855446040869469945872) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14832738445) (lf 7379562415175108132908) (lf 14832738445) (lf 14832738445)) (lf 1621353597059760200)) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 8265006119719660945432) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262711230484) (lf 8265105220901695832128) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 70926084186217)) (node (node (lf 12416393367) (lf 92369916772382) (lf 12416393367) (lf 12416393367)) (node (lf 101716973658265) (lf 1144013269854748700) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272265) (lf 1098975076504469552) (lf 15101272265) (lf 15101272265)) (lf 140204310421719)) (node (node (lf 10847144907794593103878) (lf 783718703803252752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933595545776) (lf 8264961087021922041886) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191888) (lf 9445561710542689075222) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 2105569)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 6715398548333900709904) (lf 12416524453) (lf 12416524453)) (node (lf 14430052551) (lf 8855392005370522796062) (lf 14430052551) (lf 14430052551)) (node (lf 1925283) (lf 9076590809066900946982) (lf 1925283) (lf 1925283))) (node (node (lf 9961376916589078724614) (lf 3391803) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189365777) (lf 6641539518842936737816) (lf 26941189365777) (lf 26941189365777)) (node (lf 62127843418185) (lf 7527136368864564609070) (lf 62127843418185) (lf 62127843418185)) (lf 62129722466349)) (node (node (lf 1237015) (lf 3211639) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 819741997224149020) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 936825696562053132) (lf 119311441748167) (lf 119311441748167)) (lf 9445818464107210014928)) (node (node (lf 999903581552459926) (lf 1008911880586788928) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855787295240175770) (lf 1080976068271767580) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827019) (lf 1108015258624950299) (lf 1827019) (lf 1827019)) (lf 17248886969))) (node (node (node (lf 1630343) (lf 3277079) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 9371756716550672252944) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638012103) (lf 900818892795478068) (lf 15638012103) (lf 15638012103)) (node (lf 16443547813) (lf 9445795916415010439224) (lf 16443547813) (lf 16443547813))) (node (node (lf 11745353871) (lf 3293511) (lf 11745353871) (lf 11745353871)) (node (lf 132503030849709) (lf 1008898685709058072) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 8855301945472603127860) (lf 14027432081) (lf 14027432081)) (lf 1957999)) (node (node (lf 118207768879239) (lf 109962102112323) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 123156577386524) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 792718756500865044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2007283)) (node (node (lf 4362313745) (lf 711647907975233552) (lf 4362313745) (lf 4362313745)) (node (lf 8523358271) (lf 864783498035593246) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 9445669791436188024844) (lf 14832804045) (lf 14832804045)) (lf 134156258083004))) (node (node (node (lf 13490266265) (lf 3260709) (lf 13490266265) (lf 13490266265)) (node (lf 8707655931444491223180) (lf 7527172381168909221904) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162573) (lf 1008923975550238806) (lf 59928820162573) (lf 59928820162573)) (lf 15638257831)) (node (node (lf 11879456911) (lf 3490135) (lf 11879456911) (lf 11879456911)) (node (lf 132504104607889) (lf 7379508360984463310872) (lf 132504104607889) (lf 132504104607889)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (lf 17114718439)) (node (node (lf 31337759301653) (lf 774708756306296856) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719541) (lf 918829986595848220) (lf 106115288719541) (lf 106115288719541)) (node (lf 12691792317210304249880) (lf 936839992360697894) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 13798732086116386258998)) (node (node (lf 10773348923200854310916) (lf 6420178585559972954128) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325151) (lf 8264925058224903012382) (lf 17114325151) (lf 17114325151)) (node (lf 14967038111) (lf 9076590799171296296980) (lf 14967038111) (lf 14967038111)) (lf 70927023611969))) (node (node (node (lf 42334217707533) (lf 3178801) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510351) (lf 92369177509912) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 8265006130714777223212) (lf 14027382927) (lf 14027382927)) (lf 132506789404873)) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 8265042148516679974936) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832836821) (lf 9371954901322555981888) (lf 14832836821) (lf 14832836821)) (lf 70926084153393)) (node (node (lf 14563877013) (lf 900809546275553310) (lf 14563877013) (lf 14563877013)) (node (lf 12953526441) (lf 1008906378532012060) (lf 12953526441) (lf 12953526441)) (node (lf 778333) (lf 936857584546742342) (lf 778333) (lf 778333)) (lf 16577896681)) (node (node (lf 96218610196615) (lf 963862688898400272) (lf 96218610196615) (lf 96218610196615)) (node (lf 1153027620096901296) (lf 7822284265248361283614) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1153045214564909264) (lf 7674638258362913259556) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 17248821441)))) (node (node (node (node (lf 2483134469) (lf 3293453) (lf 2483134469) (lf 2483134469)) (node (lf 15637881001) (lf 7822203192758487072784) (lf 15637881001) (lf 15637881001)) (node (lf 1035945575462789254) (lf 8855446048566051340318) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7852597349) (lf 7674674293757002055728) (lf 7852597349) (lf 7852597349))) (node (node (lf 96216999387275) (lf 3522875) (lf 96216999387275) (lf 96216999387275)) (node (lf 62125695688721) (lf 7526983234382605828120) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843418129) (lf 8855301942174068244526) (lf 62127843418129) (lf 62127843418129)) (lf 132507057873069)) (node (node (lf 47832447000599) (lf 3342711) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424767508519) (lf 954849988058529820) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 1062934733606715404) (lf 135804250415303) (lf 135804250415303)) (lf 9445818464106941382832)) (node (node (lf 2080612369) (lf 756688309945827344) (lf 2080612369) (lf 2080612369)) (node (lf 4094074925) (lf 1080980466318344220) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 7674512144379207122956) (lf 1663131) (lf 1663131)) (lf 1153056760913526968))) (node (node (node (lf 11208417415) (lf 3391773) (lf 11208417415) (lf 11208417415)) (node (lf 33538393350157) (lf 7822239221555506102288) (lf 33538393350157) (lf 33538393350157)) (node (lf 15638143177) (lf 1144014372185554998) (lf 15638143177) (lf 15638143177)) (node (lf 7986815079) (lf 9076861042636729712710) (lf 7986815079) (lf 7986815079))) (node (node (lf 26939175854093) (lf 3490125) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751783057) (lf 7379472332187444281368) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079633) (lf 8855337974269622157364) (lf 16175079633) (lf 16175079633)) (lf 140203907735787)) (node (node (lf 118209782145171) (lf 89619861569552) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 810742494416699420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 792718756635082774) (lf 48934106603593) (lf 48934106603593)) (lf 16443662517)) (node (node (lf 6509764625) (lf 810727101253779472) (lf 6509764625) (lf 6509764625)) (node (lf 4228243487) (lf 1144006674933071902) (lf 4228243487) (lf 4228243487)) (node (lf 6510338135) (lf 7674512145478718750734) (lf 6510338135) (lf 6510338135)) (lf 115457138711704186634747966))) (node (node (node (lf 109962438312070) (lf 3227943) (lf 109962438312070) (lf 109962438312070)) (node (lf 1433647) (lf 8855337954478412857360) (lf 1433647) (lf 1433647)) (node (lf 14027432139) (lf 1144037461929738336) (lf 14027432139) (lf 14027432139)) (lf 16577781959)) (node (node (lf 14026940557) (lf 3277145) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 7084369463003828371480) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1089988771796639890) (lf 7896125303430559924288) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9372026984762366017710)) (node (node (lf 48932092846103) (lf 1008895936929988632) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719529) (lf 1080959575597105180) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101272279) (lf 828759098861748272) (lf 15101272279) (lf 15101272279)) (lf 16577880279)) (node (node (lf 125906229502117) (lf 7379409277394614468624) (lf 125906229502117) (lf 125906229502117)) (node (lf 70922862534705) (lf 7896017198347805163550) (lf 70922862534705) (lf 70922862534705)) (node (lf 1843297) (lf 9445669795834234535956) (lf 1843297) (lf 1843297)) (lf 17249067233))) (node (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 819738698689249304) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040845511) (lf 8265042159511796252716) (lf 16040845511) (lf 16040845511)) (lf 16175145161)) (node (node (lf 46732801187861) (lf 3195245) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 8855355973274968883224) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443482325) (lf 8855446073854818779212) (lf 16443482325) (lf 16443482325)) (lf 132507192107241)) (node (node (lf 253979) (lf 95668787241006) (lf 253979) (lf 253979)) (node (lf 417835) (lf 918839882200645660) (lf 417835) (lf 417835)) (node (lf 778315) (lf 1153030366660919366) (lf 778315) (lf 778315)) (lf 17249001689)) (node (node (lf 127005875364007) (lf 6420241635954756255760) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674953) (lf 9371810767442782191646) (lf 15369674953) (lf 15369674953)) (node (lf 942181) (lf 7674737337554715590692) (lf 942181) (lf 942181)) (lf 3162371))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 7527046280379342618640) (lf 11342766245) (lf 11342766245)) (node (lf 15302557900) (lf 8855337962174994251806) (lf 15302557900) (lf 15302557900)) (node (lf 1925349) (lf 8781587017975575740452) (lf 1925349) (lf 1925349))) (node (node (lf 112159850864778) (lf 3506487) (lf 112159850864778) (lf 112159850864778)) (node (lf 8781505959783715651750) (lf 963853888912588824) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 999913480043151502) (lf 8855446056262632734764) (lf 999913480043151502) (lf 999913480043151502)) (lf 16040960235)) (node (node (lf 117108257235091) (lf 3375473) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 8855446045267516456984) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 698136016963354636) (lf 65426915254343) (lf 65426915254343)) (lf 132507192074417)) (node (node (lf 85837127663780156267462668) (lf 783720904101576748) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 1144019866924613660) (lf 1548443) (lf 1548443)) (node (lf 614427) (lf 1062968269717995608) (lf 614427) (lf 614427)) (lf 17248985321))) (node (node (node (lf 4764852231) (lf 3293455) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 6715425569931664982032) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 900814494748966956) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 9076770958549554233392) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671497359) (lf 3506497) (lf 10671497359) (lf 10671497359)) (node (lf 11215908654132681342992) (lf 9371657641756916432920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632368042000) (lf 9371954891426951331886) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 16175177933)) (node (node (lf 84023517546408279848181766) (lf 3359103) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104730989123407855638) (lf 94569274638364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 747682759824424974) (lf 122609976533143) (lf 122609976533143)) (lf 16577880243)) (node (node (lf 6509813785) (lf 7084234350616960499728) (lf 6509813785) (lf 6509813785)) (node (lf 1581245) (lf 1080987063388209180) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 7674638245168773726220) (lf 6510321693) (lf 6510321693)) (lf 1040507))) (node (node (node (lf 13490069639) (lf 3408159) (lf 13490069639) (lf 13490069639)) (node (lf 90673421238059478307651596) (lf 7379562399781945344016) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 954873083440300104) (lf 15638143177) (lf 15638143177)) (node (lf 7449927719) (lf 9076861052532334362712) (lf 7449927719) (lf 7449927719))) (node (node (lf 3288473613) (lf 3375445) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 6715398552731947221016) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178579089) (lf 7822284278442500816950) (lf 132505178579089) (lf 132505178579089)) (lf 132507192058031)) (node (node (lf 7895918115861830975622) (lf 864780748316999696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 963864884028997660) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287332425) (lf 792723704772952100) (lf 53332287332425) (lf 53332287332425)) (lf 16443416757)) (node (node (lf 319523) (lf 954842291477118992) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 8264916051025648255006) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 9076861011850404134926) (lf 8523603999) (lf 8523603999)) (lf 1153061708850118878))) (node (node (node (lf 9597722763) (lf 3391789) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 8855391997673941401616) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432077) (lf 8264952087519248678956) (lf 14027432077) (lf 14027432077)) (lf 13282160193960349040712)) (node (node (lf 1543675923) (lf 3375457) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 7527136356769936703512) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 8265096213702441074752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856913489)) (node (node (lf 10268893333) (lf 105564055535644) (lf 10268893333) (lf 10268893333)) (node (lf 106115288703145) (lf 963869282075574300) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272277) (lf 1044931880975925296) (lf 15101272277) (lf 15101272277)) (lf 16577781975)) (node (node (lf 1368103) (lf 8855148803294062952464) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 7379517371482252951582) (lf 141300197728433) (lf 141300197728433)) (node (lf 8657838161) (lf 6494001593950499291158) (lf 8657838161) (lf 8657838161)) (lf 141304358904001)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524455) (lf 8855211853688846254096) (lf 12416524455) (lf 12416524455)) (node (lf 12027736542807803314182) (lf 8855355976573503766558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 9445705833427346587684) (lf 1990887) (lf 1990887))) (node (node (lf 1171471) (lf 3277113) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 756691609017630744) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770662473870) (lf 7084369475098456277038) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16040943787)) (node (node (lf 954862087250813074) (lf 3195253) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9002839869819446395028) (lf 774706000279355420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 828739301008433164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507057856689)) (node (node (lf 122606218043535) (lf 1080958479508570156) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 954875276826345500) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 1153049058358591592) (lf 1810635) (lf 1810635)) (lf 16443580601))) (node (node (node (lf 1171591) (lf 3277077) (lf 1171591) (lf 1171591)) (node (lf 8633859947400709554314) (lf 7822230214356251344912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027399367) (lf 900815594260594734) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 9445669815625443835960) (lf 1941733) (lf 1941733))) (node (node (lf 96217938911367) (lf 3211591) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524526761) (lf 864783497632940056) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432137) (lf 7822284277342989189172) (lf 14027432137) (lf 14027432137)) (lf 15906676909)) (node (node (lf 87421443301511) (lf 3473791) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669479) (lf 105564391079964) (lf 135802102669479) (lf 135802102669479)) (node (lf 8191327264458147414166) (lf 1044920335231418382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1675403390463279188)) (node (node (lf 1946361873) (lf 8264825971336519286800) (lf 1946361873) (lf 1946361873)) (node (lf 1564735) (lf 783718704742776862) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 9076626823570268815372) (lf 15101305045) (lf 15101305045)) (lf 140753864851644))) (node (node (node (lf 11342651537) (lf 3178789) (lf 11342651537) (lf 11342651537)) (node (lf 130304007577765) (lf 8265006115321614434320) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 1008918477992099916) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 9076897092324469669996) (lf 16040927463) (lf 16040927463))) (node (node (lf 10035389090457605750796) (lf 3539285) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 8264925054926368129048) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609772716176) (lf 9371810780636921724982) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 17114718443)) (node (node (lf 7896026205551422750854) (lf 1080953530431176720) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1405154423445291032) (lf 810743593928343580) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12691792317210438565912) (lf 1062939682415673380) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 2023543)) (node (node (lf 1466531) (lf 1143993478645252112) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 7379481342685233922078) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 6789194534027151147028) (lf 15101321375) (lf 15101321375)) (lf 2105473))) (node (node (node (lf 24740957888523) (lf 3408175) (lf 24740957888523) (lf 24740957888523)) (node (lf 91277957943850287122169894) (lf 9371954874934276915216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15906480269) (lf 7527136367765052981292) (lf 15906480269) (lf 15906480269)) (lf 1621357445551800392)) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 8855301930079440338968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564368595) (lf 8855401031261475225664) (lf 14564368595) (lf 14564368595)) (lf 62129722695729)) (node (node (lf 14563877015) (lf 774708756708950046) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 864791188308672540) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 1107982275759226928) (lf 15101272217) (lf 15101272217)) (lf 140204310323415)) (node (node (lf 10847144912192639614982) (lf 810740301567524880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1153027620231151800) (lf 8855256897381701435422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1013431976714764496) (lf 9076861016248450646038) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 2105537)))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 7084333429808762830864) (lf 15637749925) (lf 15637749925)) (node (lf 15503794375) (lf 8265105202209998159902) (lf 15503794375) (lf 15503794375)) (node (lf 1089999768121016482) (lf 9445561719338782097446) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 9961448974183116652550) (lf 3440955) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 62125695688749) (lf 6715326495137909162008) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535388905489) (lf 7822284274044454305838) (lf 44535388905489) (lf 44535388905489)) (lf 13429734148749317144652)) (node (node (lf 17044108140563) (lf 3252619) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339772796967) (lf 864777994168942620) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 972862741059141644) (lf 119311441748119) (lf 119311441748119)) (lf 9445818464107210014896)) (node (node (lf 999903581552459918) (lf 1008923975214694486) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575925) (lf 1144026463994478620) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 1108015261108060268) (lf 1826971) (lf 1826971)) (lf 17248755897))) (node (node (node (lf 10134610055) (lf 3293463) (lf 10134610055) (lf 10134610055)) (node (lf 59926403964941) (lf 7084369458605781860368) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564335817) (lf 1008905283852566580) (lf 14564335817) (lf 14564335817)) (node (lf 1876133) (lf 9445804923614265196600) (lf 1876133) (lf 1876133))) (node (node (lf 6420178585566483398790) (lf 3342663) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 106114751783081) (lf 1144006674530418712) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101206729) (lf 9371810779537410097204) (lf 15101206729) (lf 15101206729)) (lf 69826572574767)) (node (node (lf 118209782161559) (lf 684626310546522128) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 131952670539804) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798001593970114710) (lf 1044920335634071572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443662549)) (node (node (lf 6509797393) (lf 92368640638992) (lf 6509797393) (lf 6509797393)) (node (lf 4228309039) (lf 900812295054622750) (lf 4228309039) (lf 4228309039)) (node (lf 1810645) (lf 9002983962463372509196) (lf 1810645) (lf 1810645)) (lf 2089087))) (node (node (node (lf 92369178460294) (lf 3309861) (lf 92369178460294) (lf 92369178460294)) (node (lf 8707709976289488486540) (lf 7822320286348798918672) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 1080981569588297814) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16577847527)) (node (node (lf 14026940559) (lf 3539287) (lf 14026940559) (lf 14026940559)) (node (lf 7084346957107568115856) (lf 7822230218754297856024) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14295916691) (lf 7822320312737077985344) (lf 14295916691) (lf 14295916691)) (lf 140203773452463)) (node (node (lf 48929945346069) (lf 783715955561054232) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107974313) (lf 954858784151683100) (lf 101717107974313) (lf 101717107974313)) (node (lf 123709622509781) (lf 1044926383417786406) (lf 123709622509781) (lf 123709622509781)) (lf 13798700558169410289718)) (node (node (lf 10773348927598900822020) (lf 6641539514444890226704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 8855220868584682405918) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 7674674278363839266836) (lf 2089183) (lf 2089183)) (lf 70926084087873))) (node (node (node (lf 42334217805837) (lf 3244337) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 774702701744455704) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040730767) (lf 8855301941074556616748) (lf 16040730767) (lf 16040730767)) (lf 15638257833)) (node (node (lf 29139004497941) (lf 3260777) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 8855337958876459368472) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449557) (lf 9372026958916594040896) (lf 16443449557) (lf 16443449557)) (lf 62129454063665)) (node (node (lf 14564139161) (lf 900806791725080606) (lf 14564139161) (lf 14564139161)) (node (lf 12953526425) (lf 1080963973643681820) (lf 12953526425) (lf 12953526425)) (node (lf 761939) (lf 972886381565771846) (lf 761939) (lf 761939)) (lf 16577896665)) (node (node (lf 127005338443943) (lf 1008898685172187152) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 7896071241543333707806) (lf 581699) (lf 581699)) (node (lf 1153045214430691536) (lf 9002803831672416895012) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 17248952545)))) (node (node (node (node (lf 2483200005) (lf 3326221) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 7895990169053459496976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 9371954882630858309662) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 9002839867066505691184) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731956875) (lf 3350935) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 7822131139562495524888) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192777) (lf 9371810776238875213870) (lf 62128917192777) (lf 62128917192777)) (lf 15906726093)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 963857187447488540) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1071941932861472780) (lf 119311441649815) (lf 119311441649815)) (lf 9445818463007429755056)) (node (node (lf 4362330141) (lf 6346364587667236257808) (lf 4362330141) (lf 4362330141)) (node (lf 4094074909) (lf 1144030862041055260) (lf 4094074909) (lf 4094074909)) (node (lf 999920077649821850) (lf 7674584201973245181964) (lf 999920077649821850) (lf 999920077649821850)) (lf 1153056760913395896))) (node (node (node (lf 13355901063) (lf 3440925) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 7896026197850478526480) (lf 59926672416781) (lf 59926672416781)) (node (lf 1777865) (lf 900825489865244736) (lf 1777865) (lf 1777865)) (node (lf 7047274567) (lf 9445705857616602398800) (lf 7047274567) (lf 7047274567))) (node (node (lf 44531361898509) (lf 3178833) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607919) (lf 7895981166252251250712) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 8265060178308352278580) (lf 15101206673) (lf 15101206673)) (lf 16175194347)) (node (node (lf 100615985488007) (lf 734173610343907344) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 819749693805658140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603545) (lf 972862741730230294) (lf 48934106603545) (lf 48934106603545)) (lf 2007269)) (node (node (lf 6510092313) (lf 819734300642738192) (lf 6510092313) (lf 6510092313)) (node (lf 8523341871) (lf 6420241643651337650206) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 9076464695083194810382) (lf 8523620447) (lf 8523620447)) (lf 115457138711704186634616894))) (node (node (node (lf 900812294652559494) (lf 3260711) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 26941189349415) (lf 8265060158517142978576) (lf 26941189349415) (lf 26941189349415)) (node (lf 15906480331) (lf 7084333445201925619756) (lf 15906480331) (lf 15906480331)) (lf 16577781927)) (node (node (lf 114910844559501) (lf 3293529) (lf 114910844559501) (lf 114910844559501)) (node (lf 8855301943827497287824) (lf 7379517368183718068248) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (lf 1974385)) (node (node (lf 3825410069) (lf 89620801110044) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 1144009971319816220) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 828759096714264624) (lf 123709622509721) (lf 123709622509721)) (lf 16577880247)) (node (node (lf 8412526040113757855906) (lf 7526983229984559317008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8657575993) (lf 8264952079822667284510) (lf 8657575993) (lf 8657575993)) (node (lf 6510338137) (lf 9445705824631253565460) (lf 6510338137) (lf 6510338137)) (lf 17249067201))) (node (node (node (lf 95117487743115) (lf 3506485) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 864774695634042904) (lf 131403384971407) (lf 131403384971407)) (node (lf 14966907023) (lf 8855337969871575646252) (lf 14966907023) (lf 14966907023)) (lf 16175145129)) (node (node (lf 83417800140907063963435012) (lf 3244399) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 8265096191712208519192) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832803989) (lf 9371954907919625748556) (lf 14832803989) (lf 14832803989)) (lf 141303419363565)) (node (node (lf 1302683) (lf 105564391891008) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 954868679756480540) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778267) (lf 1062963871671484496) (lf 778267) (lf 778267)) (lf 17249001657)) (node (node (lf 6715398561535624495238) (lf 6641602564839673528336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 125358554317000) (lf 7527172388865490616350) (lf 125358554317000) (lf 125358554317000)) (node (lf 827459) (lf 8707755005684329529380) (lf 827459) (lf 827459)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 128104447402149) (lf 7822194185559232315408) (lf 128104447402149) (lf 128104447402149)) (node (lf 1630279) (lf 9371846796239801221150) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 9002947946860493013028) (lf 1990885) (lf 1990885))) (node (node (lf 918828891648401546) (lf 3522871) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781442908838841073806) (lf 1008889885857382424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071971074081079438) (lf 9371954890327439704108) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 15906726091)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 9371954879332323426328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (lf 141303419363505)) (node (node (lf 1302559) (lf 810742501865848876) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 963880277192015900) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 1153040260453302299) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17248985305))) (node (node (node (lf 2617434119) (lf 3326223) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 7084360451406527102992) (lf 15772000427) (lf 15772000427)) (node (lf 14564270279) (lf 1008900885806055468) (lf 14564270279) (lf 14564270279)) (node (lf 1908965) (lf 9445705840024416354352) (lf 1908965) (lf 1908965))) (node (node (lf 11745239183) (lf 3522881) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795126800) (lf 783718704340123672) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226405969936) (lf 7379517383576880857140) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 16175177901)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730988573316399126) (lf 95668786282524) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068439) (lf 792718756098211854) (lf 135804653068439) (lf 135804653068439)) (lf 16309182643)) (node (node (lf 4362330129) (lf 7379382255796850196496) (lf 4362330129) (lf 4362330129)) (node (lf 12685058221) (lf 1144037459110920220) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 8560081960708442816524) (lf 6241820749) (lf 6241820749)) (lf 17248985325))) (node (node (node (lf 11342651527) (lf 3522847) (lf 11342651527) (lf 11342651527)) (node (lf 90673421238057828838834188) (lf 7527136352371890192400) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679563) (lf 963880282695057480) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 9445804941206451241048) (lf 7986798663) (lf 7986798663))) (node (node (lf 5435957261) (lf 3391829) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 7084333434206809341976) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353737) (lf 7896071254737473241142) (lf 132506252353737) (lf 132506252353737)) (lf 17114734831)) (node (node (lf 7896026205551489900690) (lf 900809545336029200) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 35737953558553) (lf 1008900880973791260) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287332377) (lf 891802896575283236) (lf 53332287332377) (lf 53332287332377)) (lf 16443547861)) (node (node (lf 1351843) (lf 963849490866077712) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 8855211861385427648542) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 6493992585651732906004) (lf 15101321431) (lf 15101321431)) (lf 1153061708850118846))) (node (node (node (lf 11476787339) (lf 3457325) (lf 11476787339) (lf 11476787339)) (node (lf 61026049810471) (lf 9371900831738748370960) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323533) (lf 7084369473998944649260) (lf 130306155323533) (lf 130306155323533)) (lf 1621357445551800420)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 7822284261949826400280) (lf 16308936883) (lf 16308936883)) (node (lf 12544308436063486623764) (lf 8855392024062220468288) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 62129856913457)) (node (node (lf 101715094462613) (lf 109962102112284) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288703129) (lf 1008905279020367900) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564368585) (lf 1062946279485440048) (lf 14564368585) (lf 14564368585)) (lf 16577781943)) (node (node (lf 10846928735012479320070) (lf 9371657637358869921808) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 7527091324072197799966) (lf 141300197695665) (lf 141300197695665)) (node (lf 106390194929471084095537232) (lf 6789194535126662774806) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 141304358772929)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 9371720687753653223440) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 9371864810638310735902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 9076861023945032040484) (lf 1892515) (lf 1892515))) (node (node (lf 25840603766799) (lf 3309881) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 6346391613663047041048) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 8264961095818015064110) (lf 1712209) (lf 1712209)) (lf 1071986469458493610)) (node (node (lf 116560313360530) (lf 3277173) (lf 116560313360530) (lf 116560313360530)) (node (lf 9002857884217955877012) (lf 783713199668314140) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151126) (lf 891797947766325260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303419314353)) (node (node (lf 855771350710796430) (lf 819754099167117364) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 963882476215304220) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 1071986464089030764) (lf 1810587) (lf 1810587)) (lf 16443449529))) (node (node (node (lf 1237127) (lf 3293461) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 8264952072126085890064) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 1008901985317683246) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676901) (lf 9445705844422462865464) (lf 15906676901) (lf 15906676901))) (node (node (lf 10671480967) (lf 3227975) (lf 10671480967) (lf 10671480967)) (node (lf 106114751783085) (lf 900812294651969560) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206733) (lf 7896071253637961613364) (lf 15101206733) (lf 15101206733)) (lf 15906480301)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669463) (lf 109962437656604) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571222) (lf 1062934733740933134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1675403390463279156)) (node (node (lf 4362313753) (lf 8855121781696298680336) (lf 4362313753) (lf 4362313753)) (node (lf 4362592311) (lf 810740302507048990) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 9445561705045130936332) (lf 15101305037) (lf 15101305037)) (lf 140753864720572))) (node (node (node (lf 13490135185) (lf 3195173) (lf 13490135185) (lf 13490135185)) (node (lf 6936768500368374268044) (lf 8855301925681393827856) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663115) (lf 963886879764824148) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 9445840980998586548332) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956877) (lf 3408215) (lf 9731956877) (lf 9731956877)) (node (lf 132504104607913) (lf 8855220865286147522584) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (lf 140203773485231)) (node (node (lf 1253401) (lf 89620398440472) (lf 1253401) (lf 1253401)) (node (lf 1405158271937331224) (lf 819750793317302300) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12691760790363645214744) (lf 1071946881670430756) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 69826975031351)) (node (node (lf 1351717) (lf 756691608480759824) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 7527055295275178770462) (lf 12819226783) (lf 12819226783)) (node (lf 1827031) (lf 7674638249566820237332) (lf 1827031) (lf 1827031)) (lf 70927023743073))) (node (node (node (lf 24740957921293) (lf 3440943) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 9372026932528314974224) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854109071898132620) (lf 7822284272944942678060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1621357445551784008)) (node (node (lf 14161436819) (lf 3178857) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 9371810764144247308312) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 9371909865326282195008) (lf 16443416787) (lf 16443416787)) (lf 62129722499121)) (node (node (lf 119309428007063) (lf 783715955963707422) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416622745) (lf 918834384642424860) (lf 12416622745) (lf 12416622745)) (node (lf 14564270233) (lf 1062950677531951160) (lf 14564270233) (lf 14564270233)) (lf 9372058511608756486326)) (node (node (lf 88859811120685952352403462) (lf 864783497096069136) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1153027620231151792) (lf 7379562407478526738462) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1153045214564942040) (lf 7674593222366639472676) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17248952545)))) (node (node (node (node (lf 89070240874630) (lf 3244301) (lf 89070240874630) (lf 89070240874630)) (node (lf 12416589993) (lf 7379481334988652527632) (lf 12416589993) (lf 12416589993)) (node (lf 15503909063) (lf 8855401012569777553438) (lf 15503909063) (lf 15503909063)) (node (lf 1876069) (lf 9445669805729839185958) (lf 1876069) (lf 1876069))) (node (node (lf 9961448981879765196806) (lf 3473723) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 35737416622097) (lf 7084261376612771282968) (lf 35737416622097) (lf 35737416622097)) (node (lf 62128917192781) (lf 7896071250339426730030) (lf 62128917192781) (lf 62128917192781)) (lf 16175177963)) (node (node (lf 30238650343447) (lf 3277175) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772796951) (lf 900806791724777500) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610110881991) (lf 1044920335097200652) (lf 122610110881991) (lf 122610110881991)) (lf 8892402629997261095088)) (node (node (lf 8191210140077751713934) (lf 684626310076760080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 963886874261880860) (lf 4362575917) (lf 4362575917)) (node (lf 1728715) (lf 1108015258960576620) (lf 1728715) (lf 1728715)) (lf 15638143161))) (node (node (node (lf 11208351879) (lf 3326231) (lf 11208351879) (lf 11208351879)) (node (lf 26941055082509) (lf 7379517363785671557136) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638077641) (lf 900819992307105846) (lf 15638077641) (lf 15638077641)) (node (lf 1892455) (lf 9445831945212029468728) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 3391821) (lf 1187857) (lf 1187857)) (node (lf 97318524493969) (lf 6641602569237720039448) (lf 97318524493969) (lf 97318524493969)) (node (lf 16174948553) (lf 7896107282434980642868) (lf 16174948553) (lf 16174948553)) (lf 13503521126143666995246)) (node (node (lf 100615985488019) (lf 734170311808974864) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 139649252048924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 1062934734143586324) (lf 1777753) (lf 1777753)) (lf 16443662517)) (node (node (lf 6510092317) (lf 774698303697944592) (lf 6510092317) (lf 6510092317)) (node (lf 4228309023) (lf 1008898686111711262) (lf 4228309023) (lf 4228309023)) (node (lf 1810637) (lf 9445705820233207054348) (lf 1810637) (lf 1810637)) (lf 70927023792239))) (node (node (node (lf 109961364504710) (lf 3162407) (lf 109961364504710) (lf 109961364504710)) (node (lf 8707709974640019669132) (lf 7896107262643771342864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1144031964371599446) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040911047)) (node (node (lf 114910844559503) (lf 3178841) (lf 114910844559503) (lf 114910844559503)) (node (lf 8855301943827497320616) (lf 8264952076524132401176) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16309215443) (lf 7896107289032050409536) (lf 16309215443) (lf 16309215443)) (lf 16040911023)) (node (node (lf 3825410071) (lf 864780748853870616) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 963865983540641820) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 1062940781927301158) (lf 14564384981) (lf 14564384981)) (lf 13798732086115580952630)) (node (node (lf 99517413531813) (lf 6715326490739862650896) (lf 99517413531813) (lf 99517413531813)) (node (lf 8657575999) (lf 7084360459103108497438) (lf 8657575999) (lf 8657575999)) (node (lf 1826975) (lf 9445561709443177447444) (lf 1826975) (lf 1826975)) (lf 2105599))) (node (node (node (lf 80999653353768227677749252) (lf 3260721) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 783709901133414424) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040681671) (lf 9371810775139363586092) (lf 16040681671) (lf 16040681671)) (lf 16175145189)) (node (node (lf 46731190542357) (lf 3309929) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 7822338305145354944536) (lf 31339638464533) (lf 31339638464533)) (node (lf 14564368533) (lf 8855355999663247949896) (lf 14564368533) (lf 14564368533)) (lf 70926083956785)) (node (node (lf 972878684850667668) (lf 1008895937332641822) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416524441) (lf 1144014369366392860) (lf 12416524441) (lf 12416524441)) (node (lf 761931) (lf 1044943975603830854) (lf 761931) (lf 761931)) (lf 16577896633)) (node (node (lf 127005875314855) (lf 1080956279210246160) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867593) (lf 8265006123018195828766) (lf 14295867593) (lf 14295867593)) (node (lf 843877) (lf 7674674287159932289060) (lf 843877) (lf 843877)) (lf 17248952513)))) (node (node (node (node (lf 1105927) (lf 3162383) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 8264925050528321617936) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 9372026940224896368670) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 9076626843361478115376) (lf 7315693605) (lf 7315693605))) (node (node (lf 87420906365063) (lf 3375425) (lf 87420906365063) (lf 87420906365063)) (node (lf 62126769446957) (lf 7895918115857467949080) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750363153) (lf 8265060175009817395246) (lf 53331750363153) (lf 53331750363153)) (lf 15906726061)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633258023) (lf 1008893184392282140) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116164807) (lf 1152998479010947084) (lf 135804116164807) (lf 135804116164807)) (lf 7986913395)) (node (node (lf 6509813789) (lf 6420151563962208682000) (lf 6509813789) (lf 6509813789)) (node (lf 4094009373) (lf 1008923970718318620) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 6494001588452941152268) (lf 1810525) (lf 1810525)) (lf 1108019664322756792))) (node (node (node (lf 13356032135) (lf 3473693) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 8264961079325340647440) (lf 59926403915789) (lf 59926403915789)) (node (lf 1908937) (lf 918839888374759488) (lf 1908937) (lf 1908937)) (node (lf 7047274535) (lf 9076861048134287851600) (lf 7047274535) (lf 7047274535))) (node (node (lf 3288473615) (lf 3244369) (lf 3288473615) (lf 3288473615)) (node (lf 132503030849681) (lf 8264916047727113371672) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 8855446060660679245876) (lf 16174948497) (lf 16174948497)) (lf 132507192090799)) (node (node (lf 118208171532423) (lf 774708755769425936) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 864785690750451740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 1062934734277804054) (lf 53332287348809) (lf 53332287348809)) (lf 2007253)) (node (node (lf 6510092305) (lf 864770297587531792) (lf 6510092305) (lf 6510092305)) (node (lf 8523341855) (lf 7084324430306089467934) (lf 8523341855) (lf 8523341855)) (node (lf 6510338079) (lf 7674584203072756809742) (lf 6510338079) (lf 6510338079)) (lf 115457138711704186097745982))) (node (node (node (lf 109962438312080) (lf 3309863) (lf 109962438312080) (lf 109962438312080)) (node (lf 26941189316623) (lf 8855355968876922372112) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980237) (lf 8264925065921484406828) (lf 13758980237) (lf 13758980237)) (lf 15503777959)) (node (node (lf 14027202705) (lf 3342681) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 7896026202248525037592) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 8855355995265201438784) (lf 64327403610133) (lf 64327403610133)) (lf 62129856946281)) (node (node (lf 5972893717) (lf 11275624476) (lf 5972893717) (lf 5972893717)) (node (lf 12953526455) (lf 819754091852234780) (lf 12953526455) (lf 12953526455)) (node (lf 14564384969) (lf 891809493645049904) (lf 14564384969) (lf 14564384969)) (lf 17114783975)) (node (node (lf 1026915284316102818) (lf 7822131135164449013776) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8657575985) (lf 8855247890182446678046) (lf 8657575985) (lf 8657575985)) (node (lf 8657838173) (lf 9076861015148939018260) (lf 8657838173) (lf 8657838173)) (lf 17249067249))) (node (node (node (lf 112709673787531) (lf 3359031) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 900803493189877784) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040648847) (lf 8265060173910305767468) (lf 16040648847) (lf 16040648847)) (lf 15638012073)) (node (node (lf 83418980732527781374738436) (lf 3260783) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337364) (lf 8855392002071987912728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 9371954912317672259668) (lf 16443416725) (lf 16443416725)) (lf 132507192107217)) (node (node (lf 1269907) (lf 109962438402120) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 963875879145439260) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1071971070926241872) (lf 680011) (lf 680011)) (lf 16577798361)) (node (node (lf 8486285992611741450374) (lf 6715389541134645952528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14228750536) (lf 7822320294045380313118) (lf 14228750536) (lf 14228750536)) (node (lf 942183) (lf 7969930278730879074340) (lf 942183) (lf 942183)) (lf 3227907))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 7895981161854204739600) (lf 11879653543) (lf 11879653543)) (node (lf 12027736550504451858498) (lf 7896125284738862252062) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 9076734923155465437220) (lf 1876131) (lf 1876131))) (node (node (lf 112161729912970) (lf 3178809) (lf 112161729912970) (lf 112161729912970)) (node (lf 8781505959783715651726) (lf 1080947480969052184) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 9372026947921477763116) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 15906726059)) (node (node (lf 98966248267922) (lf 3457393) (lf 98966248267922) (lf 98966248267922)) (node (lf 9002857885867424759972) (lf 9372026936926361485336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 747682759690207244) (lf 65426915254295) (lf 65426915254295)) (lf 132507191877809)) (node (node (lf 2080563215) (lf 900814494413422636) (lf 2080563215) (lf 2080563215)) (node (lf 1564843) (lf 1008916274136809500) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 1062977065811017832) (lf 1827037) (lf 1827037)) (lf 17248985273))) (node (node (node (lf 4764917767) (lf 3457297) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 7379508356586416799760) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 810743601713020974) (lf 15638012103) (lf 15638012103)) (node (lf 15638241445) (lf 9076861030542101807152) (lf 15638241445) (lf 15638241445))) (node (node (lf 96217938911371) (lf 3547567) (lf 96217938911371) (lf 96217938911371)) (node (lf 11216124835161333678096) (lf 810740302104395800) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473473078722576) (lf 7379562419573154644020) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507057627309)) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 98967321215004) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (lf 1108019665060905138)) (node (node (lf 6509813777) (lf 7526956208386795044880) (lf 6509813777) (lf 6509813777)) (node (lf 1548469) (lf 1144046255204073500) (lf 1548469) (lf 1548469)) (node (lf 6241820701) (lf 9076590794773249785868) (lf 6241820701) (lf 6241820701)) (lf 16443613405))) (node (node (node (lf 13490135175) (lf 3244321) (lf 13490135175) (lf 13490135175)) (node (lf 130304007577771) (lf 7822284257551779889168) (lf 130304007577771) (lf 130304007577771)) (node (lf 15772262603) (lf 1008916278968844360) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 9076861061328427384936) (lf 7986798631) (lf 7986798631))) (node (node (lf 44533509398541) (lf 3424597) (lf 44533509398541) (lf 44533509398541)) (node (lf 132504104607917) (lf 7379481339386699038744) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178546321) (lf 8265006136212335362102) (lf 132505178546321) (lf 132505178546321)) (lf 140203907735727)) (node (node (lf 7896026202252887867526) (lf 963849490866135056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35737953542169) (lf 1080958476085461020) (lf 35737953542169) (lf 35737953542169)) (node (lf 48933972287513) (lf 936838892849070116) (lf 48933972287513) (lf 48933972287513)) (lf 16443547829)) (node (node (lf 1368227) (lf 1008885487810871312) (lf 1368227) (lf 1368227)) (node (lf 12819292335) (lf 6641611579735509680158) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 7674584206371291693076) (lf 1843423) (lf 1843423)) (lf 1153061708849987774))) (node (node (node (lf 7453250302387237781643) (lf 3506477) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 8265105194513416765456) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 8264961094718503436332) (lf 15906611405) (lf 15906611405)) (lf 13282160193960349040712)) (node (node (lf 12013707411) (lf 3440993) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 7896071238244798824472) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 9371900858127027437632) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 62129856716849)) (node (node (lf 119307280507029) (lf 123156241842204) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953526453) (lf 1080962874132037660) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1071953478740197424) (lf 14564368537) (lf 14564368537)) (lf 16577650871)) (node (node (lf 10847144912193109418018) (lf 774711504548495376) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 869299194305118384) (lf 7896026205547059920926) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 141302345441489) (lf 9076590800270807924758) (lf 141302345441489) (lf 141302345441489)) (lf 2105585)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 11879653541) (lf 6641611572038928285712) (lf 11879653541) (lf 11879653541)) (node (lf 12027736550504384708614) (lf 8265096195010743402526) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990891) (lf 6789194543922755797030) (lf 1990891) (lf 1990891))) (node (node (lf 81604190059559036492267526) (lf 3359035) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 35737416622125) (lf 6420178589958019465240) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750395977) (lf 7379562416274619760686) (lf 53331750395977) (lf 53331750395977)) (lf 1941613)) (node (node (lf 116560313385109) (lf 3162487) (lf 116560313385109) (lf 116560313385109)) (node (lf 9002857885867424645268) (lf 810734797835190300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215052822) (lf 936833944040112140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 132506789224625)) (node (node (lf 999886538786652302) (lf 900819991971561526) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 1008918473160097820) (lf 1400987) (lf 1400987)) (node (lf 1827027) (lf 1099008061853302892) (lf 1827027) (lf 1827027)) (lf 17248887001))) (node (node (node (lf 1368199) (lf 3162391) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 8855247882485865283600) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 864790095776448564) (lf 14564270279) (lf 14564270279)) (node (lf 2007269) (lf 9076861034940148318264) (lf 2007269) (lf 2007269))) (node (node (lf 11745222791) (lf 3260743) (lf 11745222791) (lf 11745222791)) (node (lf 97318524526737) (lf 963862689435271192) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174948557) (lf 8265006135112823734324) (lf 16174948557) (lf 16174948557)) (lf 8855504637150434525356)) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (node (lf 135801968418967) (lf 117659019165724) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076770979996205891734) (lf 1071941932995690510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13724904574675183108148)) (node (node (lf 6509797401) (lf 9371630615761105649680) (lf 6509797401) (lf 6509797401)) (node (lf 4362592303) (lf 819747501761806366) (lf 4362592303) (lf 4362592303)) (node (lf 1843421) (lf 8781587004781436207116) (lf 1843421) (lf 1843421)) (lf 140753327849660))) (node (node (node (lf 13490266257) (lf 3227941) (lf 13490266257) (lf 13490266257)) (node (lf 8707709976289488486564) (lf 9371810759746200797200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1008922876038611028) (lf 1679437) (lf 1679437)) (lf 15638257863)) (node (node (lf 97316511015053) (lf 3424599) (lf 97316511015053) (lf 97316511015053)) (node (lf 132503030800529) (lf 7084360455804573614104) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150867) (lf 8265105215404137693238) (lf 14430150867) (lf 14430150867)) (lf 16040943791)) (node (node (lf 1677910037) (lf 92369916723224) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271937314840) (lf 864786790262095900) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 12691792317210438467608) (lf 792724804284579878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13798732086116386390102)) (node (node (lf 10773132750418740527108) (lf 6346391609265000529936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114325167) (lf 7822203200455068467230) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 9002803822876323872788) (lf 17114587351) (lf 17114587351)) (lf 70927023743041))) (node (node (node (lf 42333143965709) (lf 3457327) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510375) (lf 711652306021744664) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040730823) (lf 7896071249239915102252) (lf 16040730823) (lf 16040730823)) (lf 16175145191)) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 7896107267041817853976) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295916693) (lf 8855446067257749012544) (lf 14295916693) (lf 14295916693)) (lf 70926084153425)) (node (node (lf 12416393365) (lf 900806791724818462) (lf 12416393365) (lf 12416393365)) (node (lf 106115288604825) (lf 954863182198259740) (lf 106115288604825) (lf 106115288604825)) (node (lf 8265118743802991411352) (lf 1153022670079524920) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 17249001717)) (node (node (lf 100617059377319) (lf 900812294115098640) (lf 100617059377319) (lf 100617059377319)) (node (lf 1153027620231119024) (lf 7527136360068471586846) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564942032) (lf 6789194542823244169252) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17248952513)))) (node (node (node (node (lf 1409392645) (lf 3260685) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 7527055287578597376016) (lf 15637815465) (lf 15637815465)) (node (lf 14430036103) (lf 9371909846634584522782) (lf 14430036103) (lf 14430036103)) (node (lf 7315726437) (lf 9076861025044543668262) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 3506491) (lf 87420906365067) (lf 87420906365067)) (node (lf 62126769446959) (lf 7379409281792660979736) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750395921) (lf 8265006131814288850990) (lf 53331750395921) (lf 53331750395921)) (lf 132507057873101)) (node (node (lf 47830836387863) (lf 3309943) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772698647) (lf 918821190502694940) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1062926485121359884) (lf 122610110881943) (lf 122610110881943)) (lf 9445818464107209818288)) (node (node (lf 2080612377) (lf 5829855753602429288464) (lf 2080612377) (lf 2080612377)) (node (lf 4362575901) (lf 1008922871206674460) (lf 4362575901) (lf 4362575901)) (node (lf 1728667) (lf 6789068428839538032652) (lf 1728667) (lf 1728667)) (lf 1153056760913527000))) (node (node (node (lf 13355835527) (lf 3375389) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 7527091316375616405520) (lf 59926672416805) (lf 59926672416805)) (node (lf 1712329) (lf 1008906383364194358) (lf 1712329) (lf 1712329)) (node (lf 7449944167) (lf 9445705852119044259910) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140973581) (lf 3457357) (lf 1140973581) (lf 1140973581)) (node (lf 132503030849705) (lf 7084324427007554584600) (lf 132503030849705) (lf 132503030849705)) (node (lf 14027399313) (lf 8265042163909842763828) (lf 14027399313) (lf 14027399313)) (lf 13503584177088541540398)) (node (node (lf 118208171532435) (lf 684626312694005776) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 783720896249823260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 747682760361295894) (lf 53332287348821) (lf 53332287348821)) (lf 16443662549)) (node (node (lf 4362280977) (lf 783705503086903312) (lf 4362280977) (lf 4362280977)) (node (lf 8523341879) (lf 1080956280149770270) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 9076861010750892507148) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747998))) (node (node (node (lf 109962438246534) (lf 3211559) (lf 109962438246534) (lf 109962438246534)) (node (lf 8707709976289488437388) (lf 8265042144118633463824) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285802504204) (lf 1080987067146436704) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16040911015)) (node (node (lf 11879456909) (lf 3227993) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 8855247886883911794712) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 8265042170506912530496) (lf 14430134419) (lf 14430134419)) (lf 17114718383)) (node (node (lf 5972893719) (lf 900809545872900120) (lf 5972893719) (lf 5972893719)) (node (lf 12416639157) (lf 1008901980485435420) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 1071947981182058534) (lf 119311441764505) (lf 119311441764505)) (lf 17114783987)) (node (node (lf 125906229469349) (lf 7084261372214724771856) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362543153) (lf 7379508364282998194206) (lf 4362543153) (lf 4362543153)) (node (lf 17114587295) (lf 7969930269934786052116) (lf 17114587295) (lf 17114587295)) (lf 17249067249))) (node (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221927) (lf 810731499300290584) (lf 131403519221927) (lf 131403519221927)) (node (lf 13624729743) (lf 7896107278036934131756) (lf 13624729743) (lf 13624729743)) (lf 15638241449)) (node (node (lf 46732801155093) (lf 3342697) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 8265060162915189489688) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 8265096218100487585864) (lf 134704738771093) (lf 134704738771093)) (lf 111225898279995991998988336)) (node (node (lf 237595) (lf 94569275613228) (lf 237595) (lf 237595)) (node (lf 7084382990303170461848) (lf 900825483422728220) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1007709) (lf 1062958374113345606) (lf 1007709) (lf 1007709)) (lf 17249001705)) (node (node (lf 100617059360903) (lf 1144006673993547792) (lf 100617059360903) (lf 100617059360903)) (node (lf 15369609417) (lf 8855301933377975222302) (lf 15369609417) (lf 15369609417)) (node (lf 876645) (lf 9445561718239270469668) (lf 876645) (lf 876645)) (lf 17248821441)))) (node (node (node (node (lf 1543626759) (lf 3244303) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 8855220860888101011472) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 783720904437121068) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 9445561724836340236336) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731956871) (lf 3408193) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672337) (lf 8264852997332330070040) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843385361) (lf 7896161322331974303790) (lf 62127843385361) (lf 62127843385361)) (lf 16175177957)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424633159703) (lf 1080950779503951900) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 698140415144149006) (lf 118211661586583) (lf 118211661586583)) (lf 16577896691)) (node (node (lf 2080579601) (lf 6641512492847125954576) (lf 2080579601) (lf 2080579601)) (node (lf 12953559221) (lf 1080981565829988380) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 6789194529629104635916) (lf 6510321749) (lf 6510321749)) (lf 1153056760108089528))) (node (node (node (lf 10268844167) (lf 3490077) (lf 10268844167) (lf 10268844167)) (node (lf 90671650296583557193433100) (lf 8855256889685120040976) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335817) (lf 954868685393788992) (lf 14564335817) (lf 14564335817)) (node (lf 7986864231) (lf 9445831958406169002064) (lf 7986864231) (lf 7986864231))) (node (node (lf 5435957263) (lf 3293521) (lf 5435957263) (lf 5435957263)) (node (lf 106114751766697) (lf 8855211858086892765208) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353741) (lf 9371954894725486215220) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735783)) (node (node (lf 118209782210711) (lf 774698305241579536) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 918828887084204060) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 1153003976569085974) (lf 53332287348761) (lf 53332287348761)) (lf 2007221)) (node (node (lf 10625756967207180632080) (lf 900799095143366672) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 12953575607) (lf 7379472335485979164702) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 9445561706144642564110) (lf 8523604055) (lf 8523604055)) (lf 115457101795695841518534718))) (node (node (node (lf 1138699) (lf 3326247) (lf 1138699) (lf 1138699)) (node (lf 61026184060967) (lf 9371864802941729341456) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832771277) (lf 8855220876281263800364) (lf 14832771277) (lf 14832771277)) (lf 9076870068535266164902)) (node (node (lf 936845489248256140) (lf 3359067) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3691421747) (lf 8264961083723387158552) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711230546) (lf 9371864829330008408128) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 62129856946225)) (node (node (lf 48932092846101) (lf 94568939094044) (lf 48932092846101) (lf 48932092846101)) (node (lf 12416639145) (lf 864790088797028380) (lf 12416639145) (lf 12416639145)) (node (lf 119311441666201) (lf 936845489918836784) (lf 119311441666201) (lf 119311441666201)) (lf 17114783959)) (node (node (lf 1026919682362613922) (lf 7895918111459421437968) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 96718788228421268288241712) (lf 9371756724247253647390) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6510288977) (lf 9445840932620074926100) (lf 6510288977) (lf 6510288977)) (lf 17249067233))) (node (node (node (lf 112711552868493) (lf 3408183) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384938639) (lf 918817891967795224) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845455) (lf 8265105209906579554348) (lf 16040845455) (lf 16040845455)) (lf 8855486620552901755048)) (node (node (lf 83418980840614172431630340) (lf 3285391) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 8265105198911463276568) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 9372026971011221946454) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107185)) (node (node (lf 1269899) (lf 123156577935456) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 1008911876090232860) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 1153035862406725659) (lf 679963) (lf 679963)) (lf 16577798329)) (node (node (lf 8486322021408760414342) (lf 7084324422609508073488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15302492360) (lf 7896107270340352737310) (lf 15302492360) (lf 15302492360)) (node (lf 843843) (lf 8560226089090658467876) (lf 843843) (lf 843843)) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p30648 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x244c1eb88f910e60a9c05e86931b7a1a0423e8e029f633eb47d881209f7f026c06f4fbd805e053402c820b1f7705546fa4fb98c5e13cc78944258c721c743a985010a12141c6fc8dfd007a197421284189f6f0c7c7d24fb5913623dc332472d92161cb27d9c3f3081a047c7d8cf91115d3ebe2828aee9f5b1914284840c9f5705ac0168058867b1964018841886770cec1c2833c9f53007c0c3811e9df3070477c4fa78062195428a84189f4b070c7cb4fa3828a028c02a4fa183860c640f58f190cd53e7e0e1825d03d2023c7cec8591f37244c40f4f998a3610627cbc63d004a07aa0a8c1c301c6054418b81eb1f2b04847c9c85b1f2323fc4184f8f8432110c02e430f89763bea185c30f06fe0c2a7c6c5cd082214a22f5c5ab0b8a17aa740c03d1d013e2e09785d10a593e2625c85c70bdd1b5e2e986c50f8505261e786d6828b052400781449f0f11142414f8581ca041a262c4c50ad21fcc2f84f838fda17ba432c90910c93e0631d86689eff1dbc7044f45843e09b2301cf4500a2180c1d18edc9ebf18cc0f04f5789de166a7a4c0630101180e21d84370be21fdc21d8429086e01443018f429e8b10ec21b8f5f0fd217c2301c5f11e8a172c2c58f570c02180c7a484809efb02a400a4f5980c63d640424f7b87920f341004f79878e0cd27bbc0e502853dd630086030db13d8e0c38aa09ebf01447b182151ebd3dce3e68aa29cbb09b43d18e5c9ebf3d7c7a54f7182c205746e94eaf9d5e0d3a7b7c071171d3d7e76e83c31ede0faa431cf5f10c53dbe3f58edc9edb1fec47641d18382006411e81d09ec701447b18edd1ed70f0c7a54f6986d60c1a7b3c06301653d962e6859a9ec701447a38edc9ec3018c00a4f5f9242249a738c17b1ce2166a7aec1c71eb7196c1004f598b5a3bea7abc5ab0b5a100a7aac37107dd06462ea81909e973b7c7a54f5387020e1c2f9c2bf07d917c62f985870be13d46497889986f6229c44c4f4f86463d364948881923622027a5cf4b150a066454f4f4b833e06ac58e4f498fe61f7c36c8e89879a3a22790cf2111d93d1e1b883e69dbb3b740de81b9036629ea7a2c5cb0bd53d0e7a181b7034a06c45374f439e8629ec0cc8a949e87067c0d58b129e83018c0414f3f82fe020a79ec4d10e4d3cee0e4822300293ce63e086d89e6f0c640f54f3584ba284a799c3c107cd1fee3fd8f3191523cb2797c6491e5b0fcc20542db84f2034416d4f2b87e600a4206490d91fe2432794c1c70cae184a402c85d100a22c42074f2781d6144c26c4f258416195c01781fc9e47016402e802b01bd3c863fd88a9081513ae2758f129e3f23c478ec91310e53c6e33381e91e33229447648bf91c222fa438c91d10e122ee78588ba9e2f26cc0ce89cc918f246c4634f15973230440cc8a629e2710ec2004f11949a27240cd89e29e1f2e8c534819918313c361d783de9e1724744544f0983820742783cb77162a068453e4f05805a0152781c18113653c064cb819b13453bfe0c389cc9dfb26a44d0811b132d3bee2e385ea8e431c842cd4ef985ea186c00d81d29def0d2c77ac855123a221a779c7490f593bc607281089ddf175c1e887c89cc70f247314eed8e8a1cdc3094eeb82f60642774c3c50b921f943e38653074616bc771c7af0d060fc222bc5c91dc5114e229857508ad3b9e2cf85430bc93b962d9873d0f613b8e3f28ee1878a1f2276fc1b90366069c5374edd9dba2a140d88ae89dbb06ac0db8b7e9db716d43d74ed98896174c36587c9070e1a321f8c7ad0f5e1c7c31486128603071431883010422077a1f7c3f106fa0fba76bc02d00b53b5626b84710a553b4e3ab87c70b1e1c9a768ce5711c539fe1568e7e9d9f1b9431b866a905b186c0e840fb90a603ec402882c9d9b0ce429682e11d97133c0864ec98a321062763c4ed1d8b13e42cd4ec38ca207fa104c1c70ca208240fe4ec18c6e1b843354801910e222c3fd8801121e23cc75fc7530bf219a275ec2e907213aee32784189d730b8419b4eb7909a222275ac91d11d93ace40088d90a993ac607281469d5f23cc756c8ff11153aae0e280149d53100c25584009d4f136c2a64ea58c56119c1fd4ea38b62166a750ce9f0cd120a648f88289a5f34bc2cd4e9f909a23ba74ec63307fd213648f884c9d37005474cc17f00cd3a5e47f88d89d2b196c0ff4e93838e0802748c0e502813a3e05882869d1b11240334e8b82060052744c5d502f602c40c946d78ba61b5c3e44e87838e1974100481592262052742c3a307d920ae47f882a9d071f6c3568c709d0319740ff48d19242218a467c8eb11a1202640488ce924723444758882920f0acc1f449038dee248c49289029017202c4834e7f87420f9a73ec36f07cd39ee1b28e529cf307240e583909cef08841294a019402296414d8c7a9ceb0ea435687b09ccb0eb47324839924220e2739c1d5074a0932738c0eb032125164a280149cdf13342714e6d899a1432735c2e104420e941c84a01853a0a845004e698362066c4ec4e679cce06b40db89be9ccf26940d88a7c9ccb0b7c1914e6382f604b40c84e618c5e100272fc84b114b247442a480f925e0f7c40788a49cbb1ef4495886f921221ba434c92510d1396e0bd81929cb3133c27f4e57924a248a72ac3631ca70e7c1f34e519246249444e480d901a20fa727c44b0901) (ReplayFast.packedGroup 6 0x19dc6e38f610ac201727b0c20d1bda009432381508cef05c402a405b813202d46ff805b0432014c6fc8dff0132016c0b48de1004e0534802405b816a19dc02d80b50cfa015202dc43d00b519de6fc843d0ced32de6cd8f611b7919de05a80570cee37840b58dfd02c637d41068ded200e32dc7034cf780523f5c7ee46779bea02d402b8027041a37b40e18649062e3f5c0f540999bfe026432784310832173433b82190f2a1e443bf878b1c0a33dc762c16900b133de7048dfd0a5a162426785e900b205bc6e384dd0bc233da33bc4310cee0164327843108323b1433b8df502663b2c6f68f9918693b2e0e38e809d8b19dc327843100b237846fa84190b9a351c2b08ec500ae3b2c6f6902b1f3240440688dbd031e061c5f14ecb838e07f474083c70ece0ce429682e105ce3b2a762c4190ac205d233bcdf50c9e10c420c8677041a085c6f68f99205e10b46fe90011d8a039402a816112ae404c7df80149d8b147c6fa85cd1a8e371c0af895715a22b6c09c80150a621134762500182c64002817c20d1bda37d42808de1004a40ac51a804b15b605646fe877d0f12381c7028647205b3ac438e87531fda217a815c767067540a619d8ffb82aa2b6a04ccdff1bf2026410c87950efe1e2c6fe8e071c0a140c38e8ffb1bc205a421e80589ff719141f980271f5a22c447089170ea60c4418f8ded038e3b0a04cc43d01313ebe6e38df51c0a0c2c17c899e813337e404c8faf205237b402c8df51f5e3fec6fe8217200e381c3bb81611be237d470483d907de2b82803c029200d40a610680589ff71df47038059041a37b40148eb11faf3f5c42f4faf9bea05340b581631bfa371c7fd8ded1f5e381c3bb8771196e38242f88e05061601342f082f914593ebe32480290a060c647d78fd4996f371c6fe8df50eee1dc470485f11c0a0c2c2f082f9196d40066e38df5042e012c6f883d714860fbc3c18e0506160be45134ffb82d637f40a683f3038e083432881ff06220ccc70386450a06101c7d7c8b11152238448e891711aa1d4c138871d1f5d026621e80989f5f38143c18e08813337e46f080271bea02640a681591bfa1df47038059041a3ff46f640999bc237d46fc80991bda0c5c7fd8adb06761df43b38faf1bf93fee6fa83170c92009c1f98cb51bfa14147fd840c8133083404c805895a3371c6fa8e0506160be456840998ca208340e381ff1bc237e465a8dfd0a0a40a452a8de1196a37f42828651041a071c0ff81fd078e37d40ba902b200202646f8801507ae039c66a83390eee0fba815cde11a8e36f40c6818717fd40a63b3852e9d1b18941ff840102060054113807d01323a3265acdf50efa1e242b081711c0e38141858dc70a120be465a502782ba371a812c15d1bf9408e0ab8dfca03b40744565021829e371a80fc02307e614140c3840d1f6622b4004901d9226207c047501b82b6371a80cc1611bf9185e30b840ca02f16542c88528a02b37d46f883d715c2395453e8f850302371a808cdf51be20f5c61a9011187521c60f482a710e22152809cdf51be20f5c6f689a515c203346de825d158e0f041f38381050140461df833506fe0f9a807c187176520be48e882ea01b0c5c0f5500b88d6100a804c5fb0bf217d42848fad06363fae4588feb0ea5401e7ea86171d6140163bf8e070f2238243ca8dfd1faa140c454891d11aa09c27f0c445090d3ac60e18eb09f330c6418b8fe11c0d06460c88f66885b193c2168f98a007134c2cd500184ea08227ffc60d00293ff61f9831f1f5a3fee7ee86178c2e22c27fcc46b07fd3fde234845d0b353b26326842d1d913fd67018ff38c823cb2138c5e10a9d091e138824700ca08aa7f8c5af061d3fbe3ab86129fdb226c48c4feb91c2245a7f4c1c703fd3f9e3aa86129e6f136c2004427884e19fa758c6471e6d0cae19581fe82cb05947584fe587ae0d327f1c25f1be13f862938de08eab112c34647518eaa17f43a84fdf830e36f27eec1c30c9207aa7edc43908013f6612e81e89faf226c4598f2e9fab0fcc322850308193f4e0b9821500b93f461e885d71dd53f3e7da81e89f9b1c743a94fcb863e3f263bd8e069f6b3ed442f4ef7862e0be477b8fa489ef13d4084430389ee0c0c0854fc78386055418b811d1f2607aa30bc8e110b9183e30786d88a2f185c33445138a2e144c2cd4fc58cd23c2c4764f1f84be07a2652c20d040e37fc6f886e51d9e0f5c78f82a68a6310a4200452f8a5e163c29848f9807a197421484190b9a23e40b8816302de14b426784010c4a1e7247cc03d0cba10a420c8e05038e371c47c816902d604cc740820d0f3923e62e68501029a381c6a38de100ce37d447c8dff0c4a1004529c557099e14b2033c5cd038e05cc105852d00ae165426b84cf014a00541fe822700fa019a47cc6390e3a0be418d8753121e2474443834a8d2707bc01880510cba106419f86931bfa05ac0b885191f7237846e38e071c0a0c2c18d82f919491a4e12c803100a2197420c85cd0a02081c6f8804b067e053433085350d26153446c88d511fe24744798821105e3b3c701847d08ea36f447c8a529f871c7c7e0c62f0c25294e6a381750a4e147c05e859b14a613e43ce48f9829a058c6f08fa9017a007c0c3800901211a4e1038df100a2136c1fe8401089e18543158e010dd619b447788f1123e)) (q (ReplayFast.packedGroup 6 0x23fc4458fe4904b141420648058de219aa3a8c65d0caa37b4701873383863c7a395c65508311c363bc8e088c8f0ca474046238c7a3f62195ce050f0a38220afc6191f01016e32d832a803b37fc02d841b003a057c3118de100760864762462382be37fc3c58e050efe381c38e86230c8e1e546fe81c3004a141c18f8753122a23fc42d81ea8dbf038c0a981208d2f05bc02c442d807610b2340c03b0a4e1062311c6231bd9057e6ff86250c4637b434b8e070c8e37d400e8dff0c9e016c20d803108323e6428081c302be1e0c702871d0ea6245447f885b03d6079c0108dbd08fa380c12f8df1042e1c3433f415f8c4637b434b8e070c8e37d400e8dff0c9e016c20d803108323e640e18e0902be371c340872b03d6079c01280211bc236f40b1847d00aa380c0688fe28d031a046fe81611be9057e70486231bda1a5c70386470d0237f400e805b083637fc3278031083217346fa8f990a02070c0af86df1bc21cac0f581e7004236f423e8e030f86097c3da8df1042e30e40998ab28e571a5c7038df50c4637b400e8dff0c9e016c20d803108323e64280885f10aa226c48e8919110e1d441a687b507b2380c2f48df08dbf00940a846b78b6213fa34bc6811bfa007402d841b1bfe3cdc6fa864f006210642938de102b2188c6f680250eee38247cc850103861a5c3218e0308fa36f42f48df104ba0f640f28ef5069917a610b85e88d2f056401281c303d6217c44d88dd0bc2152a340cdf50c4637b400e8dff0c9e016c20d803108323e642808ec9085a381c6f08647004a1e248168e048c7f10041ff84fb0e11188e6ff801d0c9e016c20d81c7007a1064280820d03fa07fc18887671c0e188c47c80588c4709646ff801d0c9e016c20d87830c46382433f86db0d92380c31f87b50ea21adc48a88ff11f914967f28df089132384446401d9bfe37e41f98489003a00b40178de11bda19242928df50f2a1dfc3c58dfd1c0e3814282831f0d0117a6381867e8a4b37e4244802f1bda19240e1802b1b7a00b46f0801d07e637fc18b85250c9619347018e0704ce14242f44525891200bc6f6802d1bc20c5c6fc8649038600ac6de801d07e6016c20d8dff0d2e37f428285251be2189410b867f0e06380c13385e88d2f12240178ded005a378418b8df90c9200741f98dff0efa1e247038e050a121a0638e875320662452277c8591226207c7f541ed84ba19240e183f309de23ec4808913113622b442c8825081e07b408d80948a4b12240178ded005a37848178df889df1a0436f86b4891337e402d841b1bfe12243ca87910efe37f47048e070a06086402c816906c2378429785f10bc2333c4c9831f1d8637b2244cdf907e6016c20d8dff1bea12246fe862509de085c02b80d11b7a008c292867f0c6a1944325864d1bda380c70381c304ce140c18c85e9900a07b2292c703090913be6ff805b083637d46f884ef0ca219343398ded1c0e016401483191d62053481444ef9be2016c6fe8dff0c4a106c2008df51a8e19146f680290c9213bc703850306323ac442f88551136247448c88870ea61c74702878309fa38246e383d902be0d32277cdf51bfe016c6fe862508360ffc2008df11a8e19146f6902f1bc216c43bb87710bd213bc0b180e51be238241ec8d470d2e0c440a385250e1311142cd469780523f7442a891d110e05841a645e99be237d470483d91c0a37f46e384ff06160be42c785e907de178465746458c4a10041ff85b1038e08340fe81ff00b2015c33f8e8d0c8a1a5c3cd84ff0e121654269846d00fb01f400a46978f061ccc30986bd0d2e1c5a322c33302e912266fa8df900b6106c6ff86451be2085c81a4485890a164424446459bfe1e24702878f1c121df47038645206e37b2322c3d90e3a191401483191d62215c42f8855123e226c48e890b1232221c3a98349069a142417682f9029a37846e380e52002042c26d872aa06f37fc02d841b041a40d63128f130ace0162819c8ff115e103a40ec91d103940c648988fa831740c40c5859aa0633f741888145088a144a7cac31f0a123e547ee4871838621c2817c029062e056404c902990aa24744438fe4a02705c402c50118d6a217c44d8900996b189465a5005816a01527f5c187012900267cf800902393f6e1eb82a6996b13d47ed488f924a223c1bd405b80b600c402d801d1bfe37e465a802d005e37846f686490f2a1dfc3c58dfd1c0e38142828fd50e3a0c7c7f550018c2a13d47894fd983863f627ebc119081932d66fc83f3003a37d4016802f005637846f68dbd062e192465a90011bfa05647eb50019bda37d46f0831708861df48144cb5805e37b43248df5005a378418b802b1b7a0fcc00e814d008e32d46fe8fd78a0a10344578fbf91fe20c47d8c18702453d8631086830df21aba204c3f3081132de284831b1f61263e1e1818c81330c5c7ee405b9bfe026405a805b0862263c10c8056931f10c405a80551bea3d843278431083202d4099812900ae193c2188419041a085c6f68df11f32030c05e898f196d3d862188f61016a015a7b0cdf51bc202d47b08dfd02b2193c21884190a02083410b8ded1be23e646f08ded004a070c05a80c3017a366c6de806308fa380c12f864303d2216c47f88310242048c0708185002a3d9c0e58f79131d3d866fa864f086210642808ec91c0e) (ReplayFast.packedGroup 6 0xb402a82151be200747dc8e050c3205cc0e18dc70f260dc470486f10cca23b448e885503d209746de80cd1b360f740c08a7a986303446de49938386097c3728f1a931f37f4485c74f1bf11ed621d8faa8e9f007431d83f31f723c7a2fcc40b1b8e00746fc863b005e082c02d8e07121637f421085031faa22c445488af11c2247447f88f5122e2354418854d09ba38142fc831106521b7c6f045f9841600bc02d8e07038e00740ff86571c06264c37087b50cc617e43a7490b8816082c01781731216106c02c490b8816371c6fc820b005e016c70381c7003a18ec1f9898f1bc2038c2848fad116222bc47088ff11ea20c4090831103fe195c4858e02931f05cc105802f038e007431d83f3065207ec0ff86571c0623f4280840d1162238447a890b8f1a381430c90330cc523f612c8145030a014c05a80a11b7a3fcc4568f9b0129102e6fc890b11fa37b400e8df51bfa10848038e070c760fcc205840d116222a4470891d11ea23540af854f1e623812205c98f003a37d46fe84211b8e3a9c2058e050616057c17c84dd11e630c447f804d1116236476489ea881700746fe8421200e381c65b8dff081623fc46c8f5a9bff00746fe84211b8e136c29b8dff1b360604598876f0be132de00e8cb71bf93a9e4c7801d1bea37f421090071c0e371c02580511d4e3814185815f05f213744798a2711fe222c46c8ec9869e06f42a84ea7803a18ec6fe84210c5e3b247fc8e011d4e145a764cdfd1b8e366c0c0876f1c1217c42f08b869d4f007465bc4210c763db247ecdf91216263c00e8df51bfa10846e3863b07e6071c01788fd1bc2038c2828cb7081a381c45488af0cb6247447f88d51062153436f84db09ba0c4470281ff0c5e014420048fd9bf2242c017801d1bfa108431d88fd1d1a381c2818fd5154f22c445488e1123a23d446a815f0a2e09c480648fd803a18ec6e38dfd084237d44c781c707e6081c02580511be20f5c8218aa71c0e196c761833311fa23b4479891d11fe22a4445840d069e140417c8e050c5e3f0c78c83ff1ff2111c114868c954f007421085031faa22c445488e1123a23d446a8ea71bfd263e00e8dfd084237d47648ded200e381c4c78aa70ede38242f885e115612a9e6fa8dc71c0a0c2c17c8aa6931f007431d8dc7084237d47648ded200e381c790891d11aa23b4334815f0c2a38144c784db1eb71544798c5e11efd263e4c784009e43007431d8f309d9300746fa84211b8e18ec1f981c7005e3b24703865b1e423784282840d116222bc47088ff11ea20c436f831103fe3d6c10388fd1be13c866e38df51d92381c32d802f038e0074210863b07e63a3476182071be23c8447e4f198e3e3f0c366876c9d93007421085031faa22ac45888a9123e238448e881311ea223446a854d09b61374702862f0802100c22784db005e263c02980b51d9237c406b80d11b3636f400b818100c201da764c3d7069e03e4538498f809e180c6ff8d9b03022652485cdf51b8e00746fc863b131e106c7dc8e0506160be4444816b1bc2038c7628e0712163bdc6f6490b803a37d46fc863b038e00bc32d890b00ae07f478c80d11d913c666fa8df107ae4114617490b803a3ee47028619040e242c6f84ec58e3a0c6c2848eaf82421d4c7f688349113371c6fa801d1f72381417c830b083619844448ded1dee2a9c6f0821b005a015406b8d9b030229da444c01d1bea37e47dc8e050c32106c31d802f00b2081c6f888891c0e242e3bc8e090de20f6475786649113106c00e802f00b2081c6f88df51f72381430c86610e961c743cc83d7159e0d3c3fa888915ae247c375890b1c021cbc31584db1e253a567588ad19e3219a24c7c98f1bc205ac5684e8d838e0ccc74a4ad19f7210ec568498f9bea371c6fc80e3196e381c7628ded005e263c8238df90cb63a3265bc3f3196d3a360e381ff03fa0c4413a8e8d1b7a22bc0c388ff10620472823d04708762ab2823cdf5003a37c41eb90491c0e15b482350498c760c6c28488010699411e6fa8df107ae30ec822c77907dd263e6fc898f20893dee0e38f7b031941166e38df51d8a37b4103843b1bea37c41eb8ad115c21e141f74ec5803a3ff477b8e070ee63812205c01d0c760fcc457840a905f20bc476498f9bea00746fc863b07e6263c1038ded1d8a1a1a4c7c0510096371c6fa801d1bf219846f8821b07ae410c82281111a8e36f405e81871486263c4ec50458096038c0888d471eae411413f8e03003a18ec1f98f211d9d41160e3801d0c763d6c7b38e07030a14247d94f57838e07d40f78f56a087371c6cd90418302030c4df503f8b9a14b281ec093207701846cd50398baa40de222848080b7071c02d50338dc240be3c98e08918b2484462502d8c3240a670387751c0920961f98824a01b380470487a51c09402e07584d89eaf3d9c7bd819089f713ec7ab4ec1803a19a428b86191c0238147e186831c063b047bf4c398c7230e27fac7811c0d3f963c28e049fc7197420c4f99838607aa343c1c30c7a4032123c687048d3c7e70286191deb3c847c04ec984ee1212762c85f113622cc2054ec38072071c1998f5a9d1b09dc7fa4dff803a18ec7c085170c2a402c7004c3991ee246475f4ab390023f92323c1c70c8d264e3c38e0891fb007476786691c0618643678fc31c0923ee76788f991e6))) (q (q (ReplayFast.packedGroup 6 0x37d46f8815f0cba071c0c58dfd1bc205640188051009a3a040fe8311078e1484701827f1b7a37846a38479032a1b7e05e8efe8a4323ec00e442591fe23ca13ec01d1bea062c6fe8de102b209f431c85070636200461c834b11360bb441a86df0242371c070810b09b6153446c88db11fe238447989171d7d09f66fa815f0cba062c6fe8de102b200c4703827108322ab429087671d0e096402a80b5014a09f46528e0284fb36f46f08d4704fa06540c38a9684e310a40af418b9bc2062c0af81651c0e080400e82710c722b447db427182e6057c21780311bda082c02c418b803a057c0b28e070c7210bc1008de1006237d474a8ded038e197420c8515031637c41038e8103fa09dc1398275090e0ce422682e70029062e21780310cba106428081651c0e0c6c00e8639040219a440088ed123a243c2128e05085e0594703831b0f0a38241ec8fbd0699059621785190679057e0af818b1bfa409c1388de1003a057c0a680e502ca186470284fd021105961388de101ca00b400e8df9031637f4210816502be053422d44f18b0e13ae2c5848288b718ec3748eb51f0109c600e8df9031637f4210816502be05643868ffd205a37d20c5c15f029a09c4485841b031637c410a87b500b23784007814f09ee371a0c5c2710f02381c3c98e09003a37e4485841b040205940e1815f029a18ec6a386f10cca23b4478891d122621544398fb703d2378412e802d1b7a015406680b51b360f74154823b1c0218ac275840107fe13c422d818a8e5b18ac7fc470d838618ec1f98f8111da247442a88a91fae07aa30bc3c71cd509c6138815e82cb057c0a6801d1bf237b40178165083610846fe8059041609c66fa901b029a13d4778870c83ff20fc1bd88eb112d05966f6815f04e2371c39681ff005e082c0a680531a8e408c0b28de083ff07fc45888e111ea00746fc863b2002185a396c15f1bea40646e3801d1bf218ec1f990011de91c360aa8de08a13039428442719bda057c00e8df90c7609c40ff88b111c223d48128ded003a080430bc663205e071c00e86f10dc237c470182771e4907fe02d8e07041600bc0e3815f029a00746fc863b07e610347d685011bc20ca40ff81fb0cae23f4701427182be056c6fa4201803a18647dc8e0480b700bc105805a8327226c42f415f84e200746fc863b07e608046fe8421032605bc0b18df51bc2141420688b111c221740af86871bd9057e1388193040237f46fc81631bc2141400e84210c760fcc20688a9123a23542a785e11c1222c447088f502de37d430b815f1be1185e01781c7003a37e431d83f3040237f421082710326058c6f08505081a22bc47f8831040e185c32d81ff03fa0c4413a8fdf0245185e1008dfd003a37e421082710326058c6f085050c760fcc20688a9123a23542a788af11fe20c40b78df51c0e14bc18d8123030e069c0ce8dbd01a227120afc01d08420f5c0af90491c0a1dbc7034193832600746fc82011bfa1084138863b07e6185c3868de10a0a103445888a9115e238448e88ff10ba23d446a88310a9a153c26d872d1be208543a78053001e04223a7c0d11b7a061c2f081231f963822396c01d100a3edc7e48e088c2f064c00e8df9040237f4210863b07e637d43868de10a0a185c343470d9bf208046fe801d0842064c138863b005a0394374891d11da057c3968e048dd3070c1f98855115207ac20683110a02051a0c9cded005e37e41008dfd04e2351c374820b00b6014c703850302ca14bc1058aae82cb071c19480e502ca3a440fd80150ba2025c1e681928dd300bc0e3801d1bf208046fe842104e218ec1f98df50dd23784282840d115e23fc418870d1be2081c02980b501a236f480f818704b2048c18881fa8e1b007431d83f30842141420688b111c223d40e38ecf1f02380c80486571d82381a374c02f1bfa37e400e866101ca1ba445888e111ea1c346f882071d1a1e74396c4fd1de11c3600e84210c763e040af85171d9e18547028e011c0613f4341810b0e6a3ca2374c02f003a108431d83f3081a3f542808e070a130ccc0a3420184e237e40b8874f0836007427a8f130c0e18ac7788de10c023ee470290010c7608046f686e91bea1e047038509063e1c7465b875301c22444085891f05da1cb2374c01d0c761d3c20d84f51f72381478986070c0218ac1008ded02e23bc46f08e0120020c5c343885f10aa226c48e88f7110e19941a586e905da3824085877901c23b1470342019c0240040b8801d005e016402a820b040e02d46fa8df10dd6199447688f111e6247448988ff121e21cc4458ef11bc21e1c12c8201062210941a68e0707b21c323c3c01d0dd63f6a2fcc44908d9102e4568913103e0242138c98f0bf237b42058dc71bf21e1c6f0816904e11e1e00e84210c760fcc282840d115222bc48e88ff11aa20c42a686df09ba0c7c81442719bf2263c29a840b1b8e00b41388e070ef61dd47048e0509ba1e1c6f8821500a6035c2f88d9b0bc206045424787803a108431d880511e623fc46c85e10aa109c600e84210a063f54454891d11aa153426e8e050f0e09c47044dff888a11b24c7cdfd003a37e47dc8e05081617e46f68dc70c76263c3da8de101c63fd465bc71d0a120c7c757498f803a37f46fc898f0836102c2fc8ded1b8e18ec65b8de101c63e547fa4cb782e6) (ReplayFast.packedGroup 6 0xd2c37286e11be2382406886771b8e0be47f2405b803a18f4003802d0042099c758885f10b2226c48988f7103e19943728df100b6015212bc429000e00b420c86550c020cf400e86610a6a14c41ff844504ae121c2ea82710e7a1e72138c02d02d205141af805884af001c01684190c020ffc22285310b62183419e801d0cc2351c23d84f90b3603ac00a809b00aa05a43ce41eb805a05a4138418b9a8e007430c84f91c090546105864680cf1c7c3b6405b816a035c81e40098c7a070c56881ea800f378402d8df502aa016c6fa8de100ce009c6fc8009003e36f432e81651be2054401784190b9a11f47018007003a1b9431b8d4709f2381430c88f90cc9001e6f08067004e37e4004802f02a2007c6de83111d0e029402a801d00b637d46f08067004e37e4004865d005e054420c831b1c0e14646fe851d003e36f40b28df108fa380c37286370b9a001c0008d4703161a4c6e384f904fa381433284dd05f223bc41480fe8317016c6fa8de100ce009c6fc800902a20c6c2908e0682cb00bc0e3820704ea07f20a8cde100ce009c2148df880cf016c6fa8009005e378400e815f0316197420d84190a0217340a880671bfa08040b285111c0e18e418d8fb900b23814103871d1be21d4c1818915084a1992091c18707ae048c1a6848910650946128838104ad019e2a680671b7a351c0af805b0316106c004865d005e10642e6801d09f214d40a88de10cc23dec0c38a930ece1e722a6c067001200bc02d818b0836054400e8059040e37c46a3815f0cba10642e684f91c0a37d46f0866106220c6c7438e070a3a0c0c2a68dc70c7e18ac35a8dbd02a200240af865d005e37846a38f7b1ec5153629a80f109ba0be41858ad315ae13fc36485258b16121a033c009005e016c0c5841b02a2007402c82071be2351c0af865d0832173427c8e050c32015428081c71bc211f4052809b1c063a1c00a86370dca0c4407080670cc905460af80090cba00bc02d818b083610640a885611bf905460af80090cba00bc02d818b083610642808df51bc21ba40a88dbd030e048c418883311fe2384410888d0a9a081c292454d805e071c0fe805704b202d404a44f98c5e14c41ff84f909da1c220a8c6e900b6062c00e8df502be002432e802f083610642e68d4708ee11f470186370a9a371c27d85310c2a18ac70086dd02a2081c33288f91be11a4e00e86610cba00bc20d847d1a8e11dc20c85cd09f614c43158151040e012c7018e010dba147434987671d0d054601781c702a207f2374c05b031600740af80090cba00bc20d84190b9a37d46f086611a8e0c4418d8ecb1d0e381c02582070a3a37c4181854d1b8e18fc31586931b7a3dec0c380bd13c61ad636487148d27106c32e84190b9a18fc315827f08ee02c438a859b09f60ff42d68f0f0a863c522a6c05b0a6a152e078817484fb351c30a827d0e120ffa181cd47003a1bac3728e011c0618ac23a85311d460ffa13ec01d0c2a186429884f91c09016e004820b038e378402d80271bf200bc32e81fd003e36f42148151814a015a02dc0090416057c02d84290605019e417812080b7002410581c702be00bc32e81fd00b6351c2148067083100266f08ded02a200246fe81571bc237b40a8802502be10a413e4507842a0344029447981a202ca13ec0091bfa00940af801d0c7a070c13e847902de371c071854b1be2141c01281c304ba3ea47c981e88a9700246fe847902de371c012815f006208542a58c3100ad152e071802502be09f401881871f5220c447f882100ae02d406b903b012111e6012815f0062007431e81c304e237c423c85079b7a11f470186e504be07a442f889b11ee2404277c6b50bee199223cc01d004a057c018863d0386401412e84ef03d10c0e0af803100b10026012815f0062007431e842f02ca381c18f8009060637c47d2885f113623dc100801d0cca1bc48174303842a1a5c8104009804a057c0b28e07063e05cc217801d0c7a00246de832b1be23e9442f885b113623fc47b8919106211e409080e101c6371c1818fcd1c0911e600e842f040200c431e85010832195470186e50cc90cae0688fd2801300940af81651c0e0c7c0b9842f0062007431e832b1be240147d2885b11fe20c40c38008865705cc0af842f006209c610a805882a337846f6802502be007431e8df503160c5c20d8fa510be215442d889b123a23fc46e8887106209c46fe8159069a0d2c176827d02a2048c0908dc701c206a42a584db021909c66f08ded1bea0c5c00e8fa510aa247444380250316106c0af816506763eec1a6827102e2371c1ed8ef7065509c66f68df5062e0074012815f00621984554821b04e236f415ac0d100a909c618b801d004a057c7d2885b11fe20c401882711c06195420c85011f6109c618b801d004a057c554863d04023e9442f889b11ee199401882670dc22b0c70482b50f0a19dc7028ef71b8d062e0c58dfd1bc2057c00e8df502b209c46f681c30c7a0c5c7cb885f1136237447b86690c2a10a429884db0a9a09f62808507067a381a138c18b02be00c40e3865d04fa081c74081fd04ee09d413884190b9a121c2ca87670a5909f60af865d031637f46f08df502b200740188df104fa11e420c85010a42381c31c831b1565148632e8031083200746fa87671d961a4c743447984fa)) (q (ReplayFast.packedGroup 6 0x112474c48319a8a166a417c5d5031d0ca67cc832910b92086410822a8c470084311482d917e23d2413c0230bbe208e31d86f31e5a208645d84a6903f008412e81e91f3a025240dcf9d03c920663d0871f0f3d205e31583fe8ef303943bc48138b1e16542414807857a19fa3ddc7bb15e520165218a570fee0fba401c5cb1cb511fe0308181002e01dc0df847f102d20060498f9d03d11ffe011822b0c921ff612e87f99166064c0f447bf9df6171c292427784ee1ef632b81fa8f772b843fa83ee8f7317541e88e5a8f6f20ac005478795d22a7c0cd8a848f0b2a1c0da8aea8ef3050c0a383c90baa396a3b7c199170d13ae77d85c709d5048e00f81228ea7058c77844f9885213e20f6c02103d91d460138fb28e9f18f47e3471d80423e7a375c0331f451ba631e8fa08dc31f6474146dd8c7a264a349c17b1ef510e621c90348a0f00ac28345e98c9617a204cc02901311a060e0882c88af3ba422b41cf8382073a0e9c1c103a5060e0bb81828c8f0d04732418982f206220f2c1c303c910361f9840c83d3070c0f441e78386079a31fc7a30f7118e63d187be8c3b1e8c3dd46038f461eda207c3f3081d17de3d187bc8bd7229c4424585914e21122a9c8a71081153647588e88a4f23ac464452391d622e2175c89b05d5148644d881a86532384194451f91c222c228ec8e11045146647088188a2f242445b45099212209a281c91b10f10cce490833289f7248445a437b924a0dea244c92510f911fe47f884888cf244c45e44259226211a203c91f10250cae48e832a86f7237c2c2435391260dea19ec89506f50cce448837a80171ffc00543318ffa002a195c7f900150ca6401800a85d7201c00542b580463fca13ec5530bd509c60b98f8e84af00a47ee4247838a3d7a0e8c61d03a108ae0148f2e84030f0473f40ef82fa03ba0fec1c9045507ee0e381fc83c307140f041df838a077a0edc1c503b507760e281dc83d7071c0fd419583960baa0c7c17b031d06360bd819482bf05ec0c641398392091a033c03d1d0d016e2da8e74803b118c1ff400780ce016c6fc815f005237b40e380231b7a001c0168201003a014c04d80a503f604e400a401d83d6106c02d8df907e6007431d82010a02101c45888e111ea057c0148ded040e37c4138866b0a2e1864378900c840308046fe843b03d508060f5806700b637e40af80291bda008c6de8007005a080474680531c0e028c2818f77028a2abc1948f708403016c6fc815f005237b4003820b1bea081c6f8804f00ce00b40b0860307ae26a44d1850307de381c284876f1f5d07ae12b85cd0a02019c02d8df902be00a46f681c7004636f4003802d003a07ac6fe820104e2015404d801501ca09f410587b484fb371c033805b1bea056c44442718c760fcc7e2840683d71404003805b1bf2057c0118dbd005237b403381eb1be2007431d83f30a6a108420388b111c223d47c08ecf0c2a380c13f84011d86133c294425780ce016c6fc815f004636f4003802d1f46095c6fe8059000e016c6fc815f005237b4033802d004636f47d183291bea0cc40f58271019a028c6cd8f771b8e056c444901484e3001c0338f0484af001c02d8df902be00a46f683331c0e0ca46fa8067003a1084281816115dd07ae10380d11dad062e092801480cf016c6fc815f005237b4003801d02d637f4210814d0c760fcc016806700a23a347038503154e101a033c05b1bf2057c0148ded000e05a46fa81631b8e05340118dbd005a351c0c58df107ae07ac47f888b069e0be4702862f07fe100422285b109da166c2e6806683d7016c6fc815f005237b4003801d02d637f421080231b7a18ec1f988af11e6101c76785031c06381c13f8ec280cf001c0b48df507ae016c6fc815f005237b400e816b1bfa10840b18dc7029a008c6de863b07e6174c23f8e031d9e23b4479891d11fe22a44458407069a0d3c281831105f2381c702865b00cd062e10380d100ad016e12b800700b605446fa8467085e406202dc4291bda016c6fa801d0c7a070c12b814d000e00b40c58dfd0402146c20c827d1f46195419583111c060ad46f8418b84ae062c23d8477029a001c0168d4700aa0164051815d1b8e039474884fb06a6042a0c5c0071b7a07ac28f8523031507ae6de8021003a18f4003802d083207ac13e86551be217dc701825d0dca40443a8405b9bda095c0a68007005a0074330833f04e20cf420c8e070caa380c0b08dfd0402016c2128dbc84af095c2148467800e1974340802d0832148c28d8151003a19846a384f90f390c0e04b801484af37b4214800704ae147c29182711bea12246de847d1c06351c23b859b000e05a4214802d003a198402a8507014a37c4181825f159a1c54315846707fd1226214818b8042001c0b4818b003a18f40e1802d00b208546f8825d06063f3a212c05500b2034410d4271800e146c29185271a8e13e419f801d0cc21e7212bc01d1bda18f40e18429000e00b420c86551c06095c6fe820102d609c46fa827d06563e8c6f88311056b097c3728fb503cd09f6003802d08321954701801d0c7a36f40f580211be21b947da875084e3001c12b8dfd02d60804214802d08321954701833d1c0e00746f6863d03860c6402d8dbd04e2079c12f82b51be109c61008007005a007442f88551136247447b88870cca) (ReplayFast.packedGroup 6 0x1ed402c8e4b1bd605340b98ef71c5d002620d80051bba05946e18217042a083c7238e2f1c1a18f420f861b1df2006c71c884f109a00c4377881511de02d406b8db70cca0604030849100ed00160b28dc3000a390c0b880091c7200c4217867700b2035c10b8207042a083c6db8e471c2e38bc70680210c36006441a84f51c960bdc77881d3108e37aa004c0051c8605946e18023001202d406e80d71c7a36dc28f845b1c2e081c13b8091056a392222dc0051c86002406e8e3d0a3e05946e180d71b6e02d4011845b012208aa28fc41f196a391a048c061115a3e6c0488187094f1ed46f5445b82ca370c00480dd1c7a008c0028e4302e2085c10a820f0082391c7178e0d083e186c43c8deb01ca116a004c0051c8605c42538e17001219dc02e8fd3005a085c1078e2f067637ac7238e0d0132186c42b884d0a3e107c71e883509ea392c1fe82f708c614860e980191b6d147e18b8ffa894f00bc10380528013001421d8e42800b05946e180051bd600b40b180e5001238e401184a700aa014c20d8217040e083c7238e171c1a186c22d44a782ca370c0028deb02c6002471c8023005a02d406e80d71c7a36dc2ef841d00c2147c70b82771c920ad44568f9b08ce024c25382590dc60824723451f80c2107401180e502c600b4324822b115a22cc7cd8193012206140a083111f31002601681651b86147c06e80d71c7a36dc2148059042e081c10a820f0596391c70b8e2f1c1a108c010863d02c2186c00c88e115c200244778341109a074a28fc42900a90f8629a8111080a14bc2828e171c5e0cec0ac831715b90016088853502ca370c0c383e11c7a03740028e390a5e141428f8e47042e1104439805d1c2e05bc717833b062e20bc5f3451f800a38e42828535022214bc1f08e3d02ca370c0c38421086e20bc5ff400587c238f406e81651b86061c00f80310856015c10b8207042a083c7238e171c5e3834343874f0c36215c002884d03a6102617b88351c950f860b28dc307c2391c10b84090696102e71c80310862015a204c1651b8602fc2468187022214d406b8db700c2102471c803108623aec2e6852d0b121654236881a8813007c20e8505081610221f0c5df02ca370c05f818702ae007c29a84230a3e035c6db806107c238e431d885487c31484246811102ca00c41f08e1704ee19744428e4903f61b8c15e86970822300a34bc0311fc601343df8b0287c300c421481e302221a5c02c83e11c5d14860888207042a012c0278e17067638bc18b8ada8a3f108c2ef81651b8602fc0c38157022214840b78e2f069638e428f820700a20f8470b451f806213ae21480568697177c05f848d030e044429a840509d50b6e2ea8eea82cb147c10b8e4702ca081c70b82db083610a471c88a711c10b6e28f820f1c1a085c723834b1b6e006430d82151c5e081c70b80d10056015416d8ddd106a058c7258deb05ee00940e988479cbe1a1a16dc51f042a38bc10b8e47005603441038e170dde390c1078e0d02ca3be442688ef11c2108c21082db1c791bbe02a814d1f7219dc0b586ee8a3f0344015851f0876015a07dc05d1fa605340b58e2f1bd60bd40c080e301f6074a28fc0d10056147c723854f887a015a28fc34b1b6e390c28f8ddd01a200ac02b84371c7a0314781451f81a200ac02b8053083605340b18deb086e10a421e8e3d1c72153c72341658c6a18f40b28e1687c30cec423434b81a20f8471e81910a3e081c10a820f1c2e3834717802b0696106c21180551c8605340b581711f721bbe6f58ddd1dee392a1a5c61b0c7a38bc015866711de23b4479884d11363ab477c8e391bba10a441a80551c9605340b182f706960c5c6f5451f87c238f40c8806301a200ac02b841b0a3e383430d843b0852390c71c863b0cce23b4785889b104a385c6f581c704ea23740f5451f8056034402b8063049202141fb81dc87c303442318f4085b711c471c41918de6389c01586e31c9209e413b8e1708fa38e420f822b0a3e23d431e80cd1ece1bbc72686db00c6364c470805305b60f841f181911cf2062a470c20f1c1a186c33448df88fa392213fc27f0cae3a4a181c0e506063dda3dec27f0f79237600a813501650d360ac834c904b009c41248db8e62184a331c6f30cc52366432833c91ab196c0fd48c98452184a460c5930b32120a262c04d13ea13144f948bf803e3faa45ec897045520b6379882c9177038c7d444eb905e13ac4f048b982ae14144d448b78b5e1ea2290c9ab1082265a193c327028d128e25180770a42230245ac3c107d522c637988a70cd522a62ef84a6914f23b444dcf0b0455225e78588ed1f0120b6253882d0cd522561eb87ba912720bc54b4891955a311408b8bb2812b061c04a488d94aa046451a481b8c4a0ffa04ac81b0129222e4d0811714752226030880184ba2002442c15f07920f340f5487d8786057a43cc31719ed21ce106802f00ad217e0e3801490ab102c7964849812225bc7cd833084ef081c0178276908f0c5c61a804b146921160c385df1801153e01385050c7610344578e970bbe153a336c36106751916017864484e7063c2c782728cd719b42fa866a9083172c0c7483f8c5637fa41ac4fd1cc120ce0188eba84e7057c0c78385070e16440778e9a84df071c78983fd0c0207ec7f4827304de0ce417380150893)))) (q (q (q (ReplayFast.packedGroup 6 0x23e047811d005601a40028e271c1a094400c823500aa03fc1ba8e2e81ff053470680051c4e03fc41a8e4b07ae0bdc1a78eb7039d03fe19f8e0d1bba038c17a89fb039e0c2c428862f1056100426d80fe823b00ac02b400b801602ee2148e388017390c6f5800b011e1014282852f13e1023e00280c31c4d002e72180051c4e030c028841b1bd60014713800b1c2e023c7178211043238347238019046a186c31e86811096213444d88ef1c72199c21586f31c79023e19f8159062e0cec4d0400b80d200140a98e26801301a46f58e43000a389c03080b90012106c05d8185001604740478051023e385c0a9c20b040638bc706825102b208d44cd411f800a389c38e86490c7a38e42188e46811f023c029411d803e00147138031005e38e470b85050c92097480e840c811f022c0028e27008e05bc442815f1c5e0f5c70b83cd07863cd2005c185000a389c05c80611bd637740718153002e002c028822a8017007c499893700160cc47c88f9b023a047c04783110a0a096412e8e3900ce385a115cddd000a389c05c808b008e22140af81811c2e0f3412e89b6817700246f580bb00a208aa117c6510c4e3fa40fd81df0c2e0772115c0050dbe389a05dc009000a389c05c8deb1c8610a471c852f117101de31981de8013001471380b9011601a47218009017601dc02e8deb02ca08ac4d48efd0a0a38e40188fe306be0cea115c1590a8238bc4ef835f022a222a0b2ca55134a045c4ec40bb80ba37ac7218077017626940ac888d06be38ba05dc0051c4e057c1be8387079a0f0c12980bb0a82281c524828f143502ee4ce89a3051e266a03bc52f00620152004c0051c4e02e404580691bd6390c0048ddd02de38bc1eb818702ca275c1f787cb00ee0e841f3838704a501de0028e27017237ac0c383d713ae02ec706808b1b22365403b8239045e08ac73d824684570eac1e083bf078a27444ea89e504c20c54104cf510c7d05960af818f10820f0c2e88a43149614f452440bb8172022c03481cd046a094403bc9ff10fa273a004c14d000a389c05c80611bd6007c03480e3002e152c0c080091c1a09440e08235127e01d440a8330801337ac0718e4304220c0402b8e4b0062137471c852f01fa0fcc28289470f6d00160048e17005e081c11580050836002470b8207005e38f402b80d700ee390c002841b0012385c103802f02ca10e43da80591c8e05cc20f826f1c72155c7f14077800a106c0048e17040e00bc2118e470412194431288070a9d00160048e1704ee3924103802f02ca370c0028e3900460ad44568f9b08ce01dc6db8061049238f405d809304b208240fd8e470c021b8c252844f07fe10ec05f8e428493002470b802f040e08ae06e80fa837f1c3c33f40fb886e015a03bc0091c2e081c01780d700ae10dc03b40c58c66077205fc0bf115101de00281650012385c13b8484800b002470b8207005e00146db80d709d500160048e17040e00bc00280dd0856015a002c1651b8638f405d80091c2e00146ee801700c200bc03b85df1c8610bc7f1851b105e37ac00f80e3030e25cc4244077800a37740c081651b8638f405d80091c2e005c030802f0946113c21483fd1fc609f45c3400982ca370c00480fb018a02d406e8e3d01ae36dc03b8e43000a37740ae81810bbe005c0df8e3908522cb20dfc061004208ac45588ad1042101c7cd84250db601d404981bf045a09641e982d4818b03ec0628e47049200b42a74249818a391c07d8deb081600146ee80771c86054c071800902ca370c3248505030e1d42107c8250a0a3acc457414f805a05a402940c581f601dc00481651b8600146ee80c51c1a18cc0ee82491b6e377405b8f02818b18f47218021051a36446ca801b0c36053c34081d3045a0e64179866911da22947cc81e907660964133826305ae392444787050e0e218472685f11c7a090c2f080c513e5053e31e8ea081f700240028ddd042e08541078e471c5e383431e8ef91d3e238203bc43b001200146ee80771c5e08540b98aad029e129a03bc0051bba01dc06b8db7030200240ad80fb009629f207dc077000a37740ad80d7001205946e18aad12fa00fc0b58273201e37aa03bc00903c605946e18fd31c5e01dc02e816b1bd60cec0c38317105e2f8a03bcfd31c5e00240028ddd042e083c7238e0d0c7a3be430d8ea08013106c0048e3d01ba01dc7e98e2f03c600146ee81651b8603ec7068e9d041e118c3da8db71bd60cec18b80b7030226ea07dc0051bba106c0048e3d01ba01dc7e98e2f1f72392c17c81651b86008400d861f03a6212c45282eb1c8e085c31280fb081f00746db42eb8dde1a1c0168dea80ef002471e80dd083605946e18021000a377472180771c8e108431e8e390062015c10a820f1c5e383477c884b114a07a4133809188de392203bce43001238f4387821701ba106c0b28dc30042070c0028ddd0c4a153c00e867f006200b46db86351c7237ac030801707e6038c28282eb1166103a004c41b02ca12340048e43084610747238e3900623aec312881b0bd217347f040098836078c0028ddd02ca370c00480771c8e1e3c726809104e20174717816b1bd60cec05f83db030e0c5c519887d13a902463c78e4d000a37740b28dc3016a035c6db85e30f2a38bc0ad83db08fe113c40d40778836107c71c80311f72) (ReplayFast.packedGroup 6 0x391a07dc009016a02ec016812101f6391a090c009016a390c0028e270217108c41640ff82a238ba07dc0091c8600147138d930c4a206c20085b1088a0c3c0648ebb1c7210743ff811f188d03262678f64804f370c00480b51c86044400f80271c7a177c05d80c91c8e189440d84010b6203ec20e8e391066133c81f40fb822220bc18788448193002405a8dc3003e009c71e8e430bbe02ec0c381570222108c449882f00962eca05dc0051c4e106c214843d1c72208c72340998222390c71c852f0a0a107463b40759c7a2ae4211841d1c8e38e4312881b0a62014e2d88dfe804f04446e181cd001202d472180051c4e036421b8db704a208d40ab8187004e3774029804b02de38bc1eb8ba910fa3082029ca8d1572063c42085d1157a14f455d402780c208d400c801f0382038c0c080751022146419588530bf63c22004ce430012009c71c80530176391c706802d000a389c04c841b083a015471e81630c4a377400e8db704a208d40618181136902667218009004e38e402980bb1c8e38340028e270132185430f8e4b087a03ec41a88731bba385c00d80c90216073a064ce43045a08d46db801d1c7a1ffc06485df1b863d6452b40998176391c70680ff0176391c70680051c4e0bb4090814d02c605a46ee8e2f00360f5c04c81d2824300b421e80548217226c42540bf82c605a405f40ff800a389c21e862501f6289c06480c3081e38f207dc02d087a153c02a821902c602fe71782f51bb902ee706863b0842186c05d8e2f0cd223bc476884d1e163be46ee816301ca000417682f7021613f4725400183a6000479640bb82d200b40a780550416385c21080fa80a7009c71c80091c8602ec72380531c5e08440a7405380a602fc1018e16817f108401680bf1bba058c07d8054817f0cfc21080051c4e18cc07d83d7017e38f400e90411b6d03ee0028e27086e22c471e4053805a0014713805700a610dc71e86f30bbe032426240bb801200b4109854e804f002472180271b8610a405d8e17005a0014713805500ae05340b181691bba38bc1eb80fb1c8e084c2388e0d1c7a11f417a80c91c92097c37382a7001621d207dc0051c4e00b402a81691c5e0f5c0a980bf8846177c064880481770014713842908e221cc71e8e4708fa1bcc211871501922962013c009085200b40028e2700aa015c0a6816302d2377471780bd07ae009c723805f0122385c1018e0d05ea3be404cceb7069d0246010825d0c7a21c202fc6f30dca024471e4027800a389c016805502d238bc1eb80bd02c6377402b814d10e6084c70b8e0d0042097417a801b004e3f642fa81d31096213c40e8f1d0126017c047c0611b6d017e151822d0126017c040402790b6002e756834e801300147138deb0016370c00f80271c7200c40048e47086221cc75d805500ae385c280814d04320974717831703ca3efc42d4009804e38e40058dc31c86001471380090c6e39242378e3d0de6108c05d866a8013009c71c8deb0016370c00f808f0132002470b40bb800a389c37988f108ce02fa04cc5010062370c0028e2704ba10a40f4872b10b22294724903111da1b94277408f804e38e40188deb0016370c00f80051c4e023c70b825d03d2216c7c8842900aa053407d814d000a389c0b78e2f062e048a047c0271c72002621480271c7200c40058dc3001236dc6f58e43000a389c7f1805704161734717852d099e026447688f3103a3ab4047831100ce096405e88be8133080c706861b0cd2108c1fe84631c79009e6f5800b1b86007c0048db71c86141401380991c2e00bc43980571c8e080c31d84211c1a103430d88968133141400f80051c4e097432480991c8e1ff405d40fb9176377205dc1211c7a189400e40998c9210843fc840c804f009c21b8e3c804f37ac1a58dc2801700246db8deb1c8600ac005805700a6106c0a680271c2e00942148e390a0a192420688b303260264717816f1bba038c3a881851ece09640f440278056002c02b80bb0056002c3de80571bd6390c20285050a5e009c21e8e46804f392401580051c4e19843728c5301f61c52005c0091b6e37ac721800b1c1a03fc20d81911c2e0834723861b085238e401385050c76225c206419180a2106c05d802503c6002c70680051c4e19241f0889b043223b4723861b0dba199c7248191045711cc71e40ff9c8637ac0048db70016383401580051c4e01540a680ff1c5e082c10c836f02de385c7238ddd004a18f430d80e3045638e429784210a0a295466a81a50ea108ae11586dd11bd08ae211815388e238f2090c505083a103207fc02b00aa37ac0058e0d000a389c07f88871d5a229447981530242391c1068e17004a079412b815984be237c71c4121867e383401580051c4e364c330861b04363d5c13f81211c91054e01580051c4e0c4418b8e1710e609fc7238e490c36048637286370cc903fe047831101fe0c5c723811f841a385a07fc33f029a383401580051c4e198430d821b04fe392437286370cca23bc4268ef91bba0f5c204834e811f001407f8e268017018c0158d930422080c1098e2f1c2e391c0ac80250d0e0c5c42d8f910c663aac07081210a0a38e4214853108ee11ec74e85b1200500266f58e43000a389c0048dc30016047404782110406084c7178e171c8e0094343831710b63ab407fc3d70699)) (q (ReplayFast.packedGroup 6 0xbe4047400b804e391c0028e270002385c004842d1c7200a40058dc31fb2215c42680e281cf110c1098faa81c7009c72380091f7232d43da8e4b1bba084c17c8e0d011f006c0e9400b804e391c00480051c4e3ee465a808f07ae392c6ee885105f2056c00540bf805a00240b58054811f00b4004816b004e391c2218fb9196a1ed402a8e4b1bba084c06682f90a42383202fc025062e3e62013c0051c4e000470b80090c7a009c71c842f00be02ec33288ed114a188c0478dc3004a11f46f58e4902d6146c12f81e706221baa05dc0090c32007a047c63d0c4607a46e1825f11bd009e0008e170c7a0014713800900523ee421d8e4b0c32009c20f8e3d011e1bbc175802b114a370c47686650db61bc472685e70996118c6db806101722002047c0290c7a001471380b501a603646e188891b6d009e0048fb91c96186400088bd1c2d0006004843b001202fc1018e0d00020bdc00fcfb91c9500060008009003e37740b884f5021d007e00480bf040638340028e270176391c7dc8e4b0c360704000802f1b26006c77c884b10a22134756890d11de009c02a80e71c7a1bcc33285fd0bfe18dc31d872f1c9238e426d8fa70e5611f41fe85110a36370c23a8deb003e166c071832b08d2023a073ce0d000a389c06c8db704a208d40ad8ab4817f000401780092026377407380bf00b218042b38f1281cf0be417a8e4b1c1a038631881de817f00bc7f481fb078e00147138001067e00247d5833906fe0f5c1f38c2e817700bc004820d087102667268ead00eb0f641a4400180123ee40004027800a389c0a683d7069d0006176802f067e00240028e271c96009c706830b0c3e01d41068e47002e000471c865d00be3f8c28885150a3600bc004830b0cee02d40b88e4b1c1a187c17680051c4e364c27a83fd088a166c2348db70212006411a80e703a60c1c427837d1e3a0ce415282591d25000601780091c1a00147138075041a391c00b867702e2364c27a8f1307fa1804000841f1c7a036406984c108b2117c6db82511b8615bc28982351bd61a4c0aa81871519000631d8f8111de23b44268f0b000101d600480172025009e01780090406005c02c85670c663c4a00bc43b0013005c21480088047161c2964009800a389c00b8031004e391c02f802300ea002462484bd0e2a195471387150d6a11f40fd8dc3017e385a013c023002e00c40138e0d1b26189c218883303be026402c40758046005c01880271c1a364c20d805900ea391c313883303be02662e68e9d080213e42d88091820a396203ac0271c1a106c0048e43084602ea029c12901dd008e00b80271c1a002405a8e43000a389c10182110426385c7178e4700be008c2118e3d01a6370c1eb80908047001471380170012013c0138e0d0426391c02f8e43042238bc1018e17009619ac47688a50c46370c069847d0e2a05845794017804e38340048e43000a389c71c802300ea08b404c8e470c76108402980170096080c1088e171c5e03846e180d31c7a1bcc0b0889481c300a405a80051c4e3f6412e88591e3a0f5c15140539c8638e404c8e470842002405a80051c4e033406c8dc3104e38f200bc075004e383402981df074a01d40028e7704a636dc7218e390132391c210863b0046009c7068009016a389c0ec80e11c2e02fc6e1802b01a63cec71e86f3002d03861c3838b005e07ac02c83550672049c79d40bf84ba30aa04cc0231c72009c70680091c86026420e80bb9c7a12c474e4099804e383403a82130c4e077c1d280230012001471380991b8600ac066805904a60e1c73d80bb1c5e0f5c61d40bb9b6e008c71c80271c1a390c17f81691bba37ac29781810a0a2e1204ccd93004e383404c8e1700ea084c31381df074a008c00480051c4e097405d8e3d01b239dc61540bb9b26009c70680991c2e084c31380231c72002405a8e43000a389c2ef88210db61b9c33f864b1c910266109802f045d01d60118e39004e38340048e43000a389c03a804b0422084c7178e4702c20f5c2108ab915c21eec3ce82930c622b1c0f083c11ca901d60138e0d03ba014e01386331c19008e71c8009016a390c21b8e3d00a6370c01185df0175014e21e8e470c76001471384371c7a1bcc0138e0d0012013c31981dd03be0e94021841b016a390c0668db704a63cec00bc66b01c2177c47788ed11e220a47858467104a12a46f5844f01ca100c6ee84db02ba060400b80fc804f002472180051c4e073401380d3019a38f46db8251003208d40298e39083a01d421e8e470c361bcc340863b109a23bc33340759c86002401380d31c7a033400281cd04a2389c6db823500a638e420e85df005602644c38c791bd6308c025807502ba3774181827d0ea5014e002842908fa02fc312881b00a6100205fce271c7a39243738e470e2a108c63d4027801202d40028e271b86009c6f580fb1c7a03646db8019046a02fc71c810b1c8e017c340884b109e229478e86230552385c1eb80fe821710dc258881a817f370c00480fb1c7a03646db8061000a389c11a8019086e009c6f5802d016a390c011810b1c8e206c22780791022146445288531e12073c2fa80bf1fb2047c02c410b8c361a04210884d11de3e0207dc0271bd6370c72185df091a002405a8e43000a389c6c980fb0042008c70b8e3902a2197421486450216) (ReplayFast.packedGroup 6 0x16fc3a6851107820fac3c683028a232f2c115863909fb1acc7c48c0289f30c3c5f687eb09ba2a5c1b983ef162a06cc4ec82cb176513be0bb8b1489d70fac1b88bb289cf1cf43d644c587461fac0ef44a7861e2fb43f584a68983087c1498242894f0c3c5f683a3039e2efc253868f0d221ebc60185af18022c540d981af13b22a5c16884c507dd129e0e78bbf061e2fb41d188d109d6129c2628a97098216bc26e8c008983073c5df84eb061e2fb41d184c109ce3002275c0731629139e468830f17da073c5df84a7098a2a5c26ec1af16291306468883907461fc42608b1500e616a40c184a7098a2a5c07980f517ae3bcc5fe44c586de2eca253c3ef07d60a341e084a704850c3e1878e691629130634786910f5e1fb46014475897a1b240528486861f0c3c23a8c00861f16bc18744a7843e2f2a187c4a70ad60c3a253c3d304dd128e3f482498e7e1eb20e7c1cf07a609241374459889a116223fc6a10d32184a23bc3b10c3909260e7824908ee30042b5847f1fe239a223fc249162911ee3f98f8888ef073c1248475836a2c52215c56b0fd20c0a0e7c24917da2c540e78c01035e06cc54b89d9054b0b14102c3730849073e1248205180a2c545f683a10fe210ac2d781cf18061ebc5e5822b0d661ab45fd85a90fe216bc3d687290e7e08bc0f3873d17ae2f8c5ff8bfd0b7e13343a680f90c72249c46284e6840b092458a8bed07420f141528c01040a1f9416283eb13b206ac1b98a96854b09245f683c5162a0e840d989d9058a0a92234c7f5056909c613b86f70af209c4482445f875210aa22dc6b30bed01ee03d801488b3026c74c44478b2211b2156c62b080109261568249055a10e4137444392460c8a21fc249087315ac1ecc7e907b110d608284fe885716bc215442d8ca60fc2077c4d301dd10ae3f68300849309245bb81a9170d0fce1e285c907d61dd43e342ad87e60ab421282c5084f109c0d3819d137d109e3b78a56884b1fac1f742eb83aa0c1a156c37305d5073e1d082ad039d103e163840b8fea10261b983ee880f12ec2f843f385d60f863fb856b07b316bc181435b8b5e079a1a7c5c50ab617b21a6c55b1df50d2e082830886931acc13b433b8ad60c0e2e385ec85d70bac18182c5066326940cc8a7c86070bac181832b95e2067453e430385d60c0a18ac5c7097616bc2f743038fee0fbc1b88aac86031a943d742ff8fea0fb2175c14d032e068c151826f170e0b143fb83ef06e22cb215ac36707dd0a9e1e282a58fc20fb2151c197033e26fa13fc7f70f5d09de48185f684e71fdc1f6427189f61152137cf0704de06b40cd8a9684df2b840cb8bec849306740cd8cd683cb1e8c3a682df03c908be1df822e84730efc1d1822f86ba0faa115c3bb077a2f2a108c3a303bd05761e6815c841701a40c14205878a1f941f6417180e605c20f3c5c50ab217b20f2cf510c71077e15c81cf87820fb20e0c74d0c39064617d824482e70b7c447417182d60544229416b87321694039816181f2060a0adc56302b50576050880282b716ac2f6415986de055616583ee82a7028414341518a2e20f20a7c8cf1259048e31881da82430efc1a88e52823f07bc140410b877e0d6c1f540ff886220ca07ec625084d03ee01a827e81cf09b4437833c81c718f430d8662817f223c4308242817711bc23640998ba2396a04ac61b00bd023e3198402810b1a2c0fe407589ea0ff200ec625086a007200fc205045d005e321873280130bdc30f81d2800b111c346400385c20ce2000c009003e005c71c8031000238bc0b9842f00aa016410c8e47000a389c1058e170c7a02ec0668dc30c463ee472588591f36215c426802104ba084470680b5100222fc0018deb03a6146c17d87791bb9005e00480011c5e05cc00b863b0c92391c70b84430432009e0178058802f007c00480011c5e05cc0028e27002e391c2218271043202d406680591f56370c0178deb030e207c70b4017803e00240008e2f02e6001471380bb002e0034017802b1c2e370c3118857114a213447680751c7a10fc06c805d0422383423183fd010a13d41168ddd00361a0200bc01f001200047178173000a389c00b805900aa082c06c80cd1c2e38f46e1841f0ffd007e01380011c5e082c70b80051c4e007c6f580250432391c31e82111c1a36dc00c82350d02212c4528fd91b8607a412f8e49109a23bc05d847d1c7208ac03ac6f3083e199a013c01f1bd636dc00480011c5e05cc0028e27004e38f421f805d016a034c6e18061030e01d4018802f1c72385c324871c80eb009c71e8009000238bc0b9843f00b1009e002848d00120004717817308763c8a00fcdb700121ed40008e2f000a389c1088219041638347238e170c3608d431e805f1096213c42688a51e3a23bc3118dc3003e38f437980c70cce0a9420f8158803f002421f80d3017d002e0b58f04800300240028e270002385c0138e47001619243218e391c9210b423e8deb08de370c01283171c7a097406080948017007c005405f803208d4784401f8012185402f8e0d0c3e007a02fc0271c8e001471380011c2e002410980e703be37ac176831700be216c3c780988017009c72380051c4e000470b8009001637ac18b805f10ae216c4268ead011e3834109862703be1e3c17680751c99023e0138e4700123ee465a8e4b1bba))) (q (q (ReplayFast.packedGroup 6 0x5fc1268007046a24f400a44338e621eb2206c7310e4d0cb66388b3d033a2ef2194ca011485070e0e181c513fe0a4c52641c5851e0a5c50541c393f2287c14e8a12828716642c9848082831a0c794402588a2358c2198025011a193c08981c5038e350c6a7821b0c3618f44be866911da10342148d5c822705f40bf8014804b10cc2288d631a1202340be817f02f6009432781cf02de0144698818112ba0052012c43308a2358c046817d02f600940a18141065a165c29a817b0c9e3e340e7402582fa05fc0128015038e353a012cd39004a11446b1863d011a10cc3278d09071e05f41c1817f1d5600541268d430032186c089811508521c346ae411592a2253c4a6806d009e24d2089c025038605ec4ab893112ca261c4b8806b02260454194464f8836108c6af862b0d1510ce6b0808d0c9e18ac219868b88c20ffa327c4511ac605fc0be80150c0e357c11e864f0836107c2008d5d0aaa1062327c17b0876073a228c17d02fe0054046843d038e353c0e28d43070618841c4858d071a100439e8d690f5a1e443bb8d59066e0c1c6b582f706322632206c1c71a9e00a4324817d02f622947858825081a34e4280814b0622095a11ec17d02fe3ffa11dc5990b26192c327848081a70e0c2c687890f1e1eb203cc17b039d018603080b900f102ee0bf817b01a502360be817f1d5602341c1838f04a605f41c4817f047a02ec11d885f050508ee11b817d02fe1a2c11d84511b1a097c42f8d5488a31a2c350817d02fe114436f86dd1afa097c42f8d508dbf05f40bf885f0d2d1b760be817f02f602cc25b80150d13181c1ff423b8d1605f40bf8d1b04be217c683423784761a2468c40bb847a02341c1838f04a616640be83890b1a05fc2368015038e0a0c05d86970d1608ec11b8d18847708d411d8d4a8d2f1a5c130825d1aad1a5e2cc85930b1a165c691825f1a5d02ee0bf817b017508f60468383071e094c2cc817d071216340bf817b1aca34246b38d430dba08f42368015038e0a0c6a7868b04ce349405dc4b1016502361c1838f04a616640be858d02fe1a5c6b28d090d6a350c11e86dd08da00540e386071a9e02ec0e88d5d1096192401488a503d205ec4b5847309623494046893c8dbb350c11e817d02fe1a842288d5f002a181c21b83fe8d2f05f40bf8eab07120e0c1c782530d261b74140869702fa05fc11b86df002908de6838d031a0a097411b868a8dbf0e241c1838f04a61a4c36e82810d2e08ec34586df0dca12c4257893d0532262a372c23b12be181c350806f127a12dc1ff46df8dba181c2cc85930176120a36ec69707060e3c12986930b321634239846d08fa11cc0be817f0dba08ec35084511d5635446b88015000e1924014860703a20ffc425841b0ff51b76239817d02fe05ec68786ed0d6a341411b80150c0e25dc4c583ff0d92013c05946b582fa05fc75546a182fa05fc4c480148d2f0e0c1c7825302fa05fc00a8d19038a352c11a897712be181c34b898907fe01bc34cc04f12791a5e68c81c51a9608d42cc858d08da12c4239893d017234b205dc5990b1a10a405d83fe81a7034c059469382fa05fc42f468b82fa05fc4c180148d1308dc6824687843e1e8c12180bf10c2395c4348639063a09aa340c5b3074e3bca307c1bd0c1d19ae344859a839307240e382808ccf06d40dd89948ccb04dc09e80148cc71a7c34a86128cc31ce43a386128cbb0f242e8813f1dd519162dc85bb19d9190e1e4812d02bd18ee2e8812f031d18de2e8812f1dd518d61e4813b02bd18ce2ca85910a59189e2578fe08c3316ec2de8bf88c2f183c30ac9bd033a275a307c1b3034e2c4a151c9630366250a137c0690116037a0e7c2a3039e09ba21fc4cd0a76138a0e7c2a3087e073a1e5c7610796174c3e345ff8b0e162c23a45c9872a0a3c2e445fd8c6207822bec57d09c10a263af85cf0f8d0a161448387050917ee2e681290ac214b22e4c21f048514462d785c90fb217ba23dc5af08f5109e1b7822a8547073c28882a3084d17d61e082d68bcf0dcc2e2c7eb07d516ae20b8f8687e71f941d185af07e61eb2151c3e1054515e61d187ae84ff16bc1d1827e8a971fc42d785ec8a430e7c1b283ea8a3f0a4c10f869100e6090a28dcecb0909146635983bd0b8617da289c3c50fb60faa288c1cf0a221fac28943e787820ae41f3451780d208fa28ac49504ed144e0aa8c47033a2cb2288c2a309fb15ac3fb840689f3182c30744ef843e02fa275c293069113767a6863886570d9c1f5415586e20552151c1cf06561fdc15183ef06e21372198c62d03b50a8e15182cb09b90cae195819703462e1a151c2a30661137655681971659129e3f0814888af11542bc85e4861f219c406818284571fbc16683ee839f073c5df822b073a2c52115c30f17da1fac115430385660fb2115c22b18020c0c1878bed074616d43d6822f0e7e2f8c5eb82df094e30141db84dd08ae2a5c5e583731169129e1e284ea88af073c5df821f04563004181830f17da0e8c76d86a318061e8c2dd87cd0d6617dc49384ef066508ae181830f17da0e8c2da87ad039e2efc4b88457180a129c5e5822b043e13f411781e70e7e2f8c5ff8bd70b7e13bc0f244a797da0e8c1e083ed05662eca181c30f17da0e8c4b88bfb094e249c27c8c0108ae1fc42d78c050f5a08bc0f38be317fe) (ReplayFast.packedGroup 6 0x940188009002200c406e416f82de00c421780d7004905be21d8009022608d4035800882271cb401240c38186357a06ec5990b2600ac24540d78e5a0022057c17f01ad00460088621071e0e2434186f90c96184c33f80dd0db202bc23981f1050103762c98389071a165c3ab87c70f061c9a057c5990b261b64057848281b706d40d48a6e81b3067453d40c18182005206bc46b010503462c98389071a165c39387a50f8d030e6a8825d1a5102ee0998174812705ec3078092811b259c0cc8974806f0334068802480333d0c78089948013002401b84371af500260048019005634b200cc00904be00dc6bd808d0032002405d8187008a00dc6bd823b1a3205ec4d881811a6a030c4cb81571b0502ee00c80410011006604580191aaa00dc6bd838f07060e240bd80bb01ae036406e8d650502094c12e80c5030e08dc5dd40d7822200646aa80371af60e241c6817b0476017468c81871362060469a816f1ada0cd418b89d4817700dc6bd808d816a08ec05b8d1880af20d43d84019805e002606d80d71a32044c6c380371af60e3c0be838302fe3aac12a8015001200646c1805708de35dc210894512ca01b44c340579a5a071c6aa838f0712363414582671282258403689828033035c04680db00ae08546b68055029a05fc0be8015038e35540898d871f7219dc0058d8f1a6a3bdc69e400981ae023406d8057042a35b40898d8702fe05f47558d4b002a071c6aa863d1a32006401b8d7b08e202ec6bb8259005208f40f4842110ae360c4268fb90012363a11ec17f02f602cc12c82751e5a1fe46aa40db81ae023401b80dd1af5035e01b8d7b071e05f41c1817f047a036c75580d6847b00dc6bd823b88c63cfa089c0371af6007401b8d7b011a044c06e854e82270e3c1c1817f0426085c01280d7849e036404040378b32164c24680370906044c68c80371a5a08ec246838f02fa0e0c1c4817f02f603f401884291aaa005411e84190c0e100406b824f1aca0a04154825d12f225844b6827d0096065c0ce8aca81af0aac0898d19085205fc0be8031002a181c200848d006e164c2cc823d090e106406b85e900aa361c2ab84231b050aae214807881fb05f40bf81c7007a005201bc037091a0c346b281131a32033c01585990b2605fc0bd80b304f2120201bc1131a320c346b280cf055205f40bf817b006e02cc00a823d04f20ac41558d8d01fa361c3718980861b08ec0898d19071e0e0c146824f019a0aa60bf8080847705f40bf823b1d55097e0168d3c847700c424682358b32164c0158482822708ec696848d0b321634034846d0b2600ac11a808d04f2044c240423b811612342cc858d00d211b42c98483022700c408984290d1108d60bf817b005611e40464143833a2fba08acc411662031e0cd8bb4812705ec063817b0125038e4f08197138d034e2a081171a75031e06389b10352271a063c1b503362782061c17d09ed025601280951a1202dc0158d24812b030c05e802b1a050096046806b0049024e30b8a4a80d718ac21b868a80c31fac1f640258d260e3c1c4817f02f601840498025050602cc0be817f02f600544b6896112f2012c0cb8952804b01840718383071e1ad41268451004a05fc0bd806b0cd202cc68680950d92031c50580d30de635d2035c061011a009422886b507060e3c12680e3016a034c03540c182f625a44a7819712b902562cc85930b1a165c68682351061024e03080e307060e3c35a824d08a20094046817f02f6096405980b50126034c03080250d6a0e0c1c7824d02f605fc12c80950165024e0bd817f04b202cc0498095818202546a0825f1a99025611a80948183341c12f8d1a812b044c30d804b0c9d024e0bd817f016601ae05a85990b2616342cb847d1a1a20c46ba8235012a1bcc4278f1d05520f746bc81130df6262a030c0e307060e3c35a824d08a2009404683890502030403586970126045400c8235043202544278815018e18ac089893d0c36013c1ff844f00c2349c11e81130852261c3518142843334ac12e8d5282871a0c36c898b0de61bd414b849b0dc2362a08acd4104ba3482049c6830b320e0c2c9858d0c421be432586d909060454298406b88a2009406080c707120e3c14080e307061ad4126808d0b32164c2c681130c0e1834308898312c208d40358d451a8234840108531090e024c28e885d028635043118d48818305f40bf801508a20e241c78281004a341c68180c104ba037c4a041438df21b6408ac73d020f1f543d640e38b32164c2028483080a0e0c1c786b5049a1144012808d01c6031c0a180d3018e05f40bf8015020e01e408a82350d32186a08ac0c702fe05ec6a486f3022a02cc364894a822b05ec026804f022a25740cb8968820f0e0c1c6841b083e10741568d491b0213cc27a82351b1234cc18682fb1309034e0468383071e1ad41268451004a05f42c6838d0b2e05fc310823b0df210f4156801501a619fc10c873d09fe0c1c3d681070fd61fa402583291292126c4a540e39a0e34140718d15087a01e420e80d31a25038e20f88a701c519a61c7838902fe05ec059847d050511466878025018611440be817f1d56343c012838f02fa0e0c0bf824d000e08d430d804b002a193e0bd896b12be065c4a8461b82fa05fc4bb801488a305f40bf8eab1a1e00941c7817d0706)) (q (ReplayFast.packedGroup 6 0x21941bc82ef047d1c1e0e687070f3121461db874d1e9e0702427c2e707212136394879a8ea71b243a94849899e3e2a423c5670f352116326876c849f0aec1e083e881c303841274249874e0922420cc7100da2dfa419c3c1057608f2418c3a706ce1712416c3c108611b361ca824089eb1b3427a482b8bf61eaa3dac3a70e9216cc3d846f38de6310227bc4f718e20a7c677451b8a360a12182c66f0f690776182863103b907ce0f982848dab1d3431c413b8d9e1b543094135827604d400a478f8f1e00e4140478f8f1e0a1a414c5b5020f0e9c39f810681a716d435180d2810b20a45a2806f18f901960328084885b16d476d869b085920a60368f6e904f053c285481f89ae166a2d2c0710d2216941384631860a18c418446e58baa1b923dec03b028d1aee22284af090e1aec3de45998b32207c64b45fb860e18b42fd4823843600bc7494583848602fc43385831043148c22a481d8b6a207240fc295052231c240ec6a30f61206e333824284eb0eec434827484cb0ecc72b848904ca223a3ddc3c50f75205610f823e90231f8438248078aaa3962402cf491bfd20062e8818c8ffb15b433c87a08ff71fbc1f547f987761fce359826c8fdb0f0c72d46278baa189a240c41509011f961d983bb19a11f8e2ea8e628f7f19ec38d47bd895e121c3608fc08f771f8c19047b79d1230623dac65b0f3109c624c829907761acc138479581ea338a3c8c12b105d19c633887148f1f1b547f48280885b08542168eee8f071cfc02d477987860faa3a3c3a50e8e1aac3d5476f97461acc5ab47618cd220ba3a9c4af0e2d1d4626a87590e6a18323a7c47f1fcd1ce62b0852e8e673bac0198e5a8627395c0e041d38626074a397c4110e5b173424045e98b9a17a235ac9270381098e2e9816f01ae1f22104c489106d074e1d9831904c6082201ac12d006a074a0fdc5d51dd61ad472d40358672196c0fd803502bd1c7601681468e1f0efc1f5470d805e3fa2384c2bf07dd1c1e10d802f1eb91c163b082148df716fc21d46ef856208841e686ee8df314ec73646f582223baa379cab1068a30da378c57b0c391bbe3648e8e8ddb0e9c375c7e70d2d1b9e1cb839516891b961c282e30cd2396a31fc6a50fce061a132c2650c7d1b8632c86128dbf173419446dd8e86041418546c78ca61db233ec56d0cf91af63ea81488d6b049433446a78d4e0942057ceef0d7202ba350c2290ea917a62f4852a8d3316d45c7457d8afa196c14143218d8a0c8234bc6a31db505b60b68eea8cfb19f43d0469388221212249c49308a502c609780b0888f161c223468b844a0e420ecc3a503b21d04183427584ea09aa0c5c12b03151a2638b87110cf60b4a077c12501dd19a60568f7c8643174c3e4426586f20994190466790ca20f2328c03903f5193e2eb8e628c7b04b40584623852a0a8465045e787160e041c785e68c370e2c1c083068c2f3bac73881468c2315b43d0460d85ca1c9a2fdc1dd060d17a62ca84808afb0a0c2be82868bcf39e446483908b330a5414d8c5c8aeb0ebc2ba457d806a3fa20bfc7dd02fd15d61d68c8c8a830b941c8451d8026051a289c7cb029107f603281fc89ef0a8414d8c8289eb1b4c30944f38fba0522275c75b08c507e60fc833688f31d6c3b2861288df1aec360861288d7173424344638d7a1b0c309445b877613aa10cc7cf04310126220804888a315d42be443b8776116a21bc3c304bd08d62dc8234806f067c01b40258c3e00920e2c295038910d626b85fa88630e8c2f3442f837a199a175c3a505d50c9e0748326804300847ec41c1876e07020c3c3a7030d05be2e9816e822f16b408b40938bb2024a211c3a30a2510861e1880281631754058438d887a206a194c03d1fc50c361e1863685570e9c154c1050e920c22145c1ef1ef107062df81c081630f34058818c84fb1b1c3ee8eee84eb395c2fb863f0af60c74447425f858a0fb211ec7ef1d0908ee2ea82378146396a11ac5371cd9047e1e3811e84330ec4359829704ed08562eb83d10f8d07c63a1843483a704b41e48334830f1cfc3d5418187460f0c2f3417f8d8a3bba0b7c6d10eba1f0a0b2c38706fa0b0c3538252822f1114256846c82271d7c3cd40ff8ebe1f0a06ec6ad1db5035e365861281a712bc6ff40c38cf61c4a060c75d1fdd02be1e885d71dde1f1c35f8fee812b18a40a0407981fe173421886250a62206c2d884cf0e110126328820d10e6130c33f4043805a03940b18146806f065c0d189c6804b0bec0e940118336336a004c011001200ac01b40098012009402180310b32164c03584828087106c0894025802205bc012807902fa05fc027804d018100961c785930712165c0bd8031008600bc0168041007e0a042958c2b1122030a008c009002202bc0124011802205bc00485930b2e00c40178049008e00ac016852b01a602bc04a40d387120e3c140817b13d226644e689f1022e030e06e8d38802305bc004838f0b260e242cb80d7004a0254018802f005600b4140852b0022034c0b28d631aba34e46b080c30a0a29520b2c16f01ae009404a8389005e0e3c015828101a6004401885930b2e00b4295800902f6086406180dd13de01140b240dd9a6e097468f40c380d6030c20f84231ae5034e01885930b2e00b4295817b142a27a450d89d1008a034c4ce401181ae) (ReplayFast.packedGroup 6 0xa3416282b918ae15dc42d87a312362ed45988c25185a30dc2e1839b043e1acc16f81e511f20d4c628892710d6140c31c826b0e960c641b985610f360e8c27387291112313a2bbcb31176a065c558450987e210b600589f287e3055421685d31dc21b443658149001629a450e8a2d078a1f1c4a489c70be60e6c504821f05260e8c1f885b50b66296c53080730d22206c0b544fb86e2108a216c371085913de60d8197174908de2ea83c3046d10b61f7837100160b2c535842d13c2170c0bc82bf14120acc50e821f077629a43598a2d07321e8c14683a309ee28f416f890511320ccc4478a67125e21ac43b863904d61d2c18c84e714c2271c01b80f913560bf42b0884c89ef0e8c387442d86e221621b1c2df11f10d661ac836303290cbe31681e085f319cc3cf4279810a0e420ebcc3718660d046204085865e075a005c00b0166244476e808507a207ea059c96703622642005c00b010a0f141d083eb07da0afc1b988528027004c00780b284db1aac05bc73b0f55002e05b84fb016a021405b891104f21ee47778edd0bae398c07d83d11dd6049410a817b09ee002c1d38e790cd1002e76e826d016a14b417c821306ea17f43d0867d00150be61ba80b504361dc40b18f49085a37bc6e282f91be510b6284842c8a5b2d940d88cae8a130bdc17a8dce885b386c6e58d9f05f601b45b2427984f20b621b7c17b1cf210b205bc085016a0e8c1e289031e96108c1f6836f016d075e07481d689f731040d88b3084db31c40d88b44847f33bc0d88ba283af1c8c0ca40cb85be0e6c0bb821f076609b4073886b10da15dc41c88d11102060c11f82f5064502de0a482d6810b02145d28199035606c460d8b05030233c2042c08512223a2405b81b11746075c04288dd1222032c3b78b5703620ea406e8b8f093213ec7318b710542259c284836d0e7e1b941758b308a130ec44778b6506820b7c1ef889d1142395c132880b0daa1d2c37b8b9d0d1e15843d785891f1513ee2c385b70f5e1a3c10c41d7810a244474480b70dce06c45a28ba30542021446e891101961e8c3b78b57043e17547318b7104ea2274786834116ca1a041d3873f172e1eb42d286988197021476e40b7810a2444744808519de02dc76e891116fe325c45e86b30752037466d806f0fc6331c1db84991322139c67180cb02c232bc3a3873f030e1eb4347869d0b12161c0eb86d519d204bc2b087510a561b8429641d7924e13ec229416187360582065c3b7106e20f472b85090daa33a431d808b019502de04289111d1202da0b0c5a702c102de0428c7116fe0e740bb884112223b7427b8cef192e21e43f18cc703ae02dc1be863719d20e9c4828cae83af087c3598687098216fc4308ce910d218ec04587f2816f1a3c3488edb19b5021643a8085016e075a384c36f0e11075e1b983ef057e242a05bc18110e9021643a8915120620b448d83a312322174085890f076e1e8c05a89090d660a6410f80b7121a0d9429083ef070a0b5c48c885d016a245c39f87ad060e19f42da81d7039e132c04280890d5e127c3418dae816f087c16f839901ce02dc05f491b82ee05e458e4917923202d476d8187010a02244868d17122d2176347885d0d223b6c0cc8c0892332d140cc8bc292070e8c43a80b507860fac1f6836f120521d643a83a31e960f0c1f682bf10a521d67a58e8907463d2c1e183ed10ea0e8c7b583ea922b02d448a837307460fac1e18f0e922f0e6416f80be922b2c0c0d58ba29227022c3214911922206c40d28b1c92232dfc0cc8bf4901f203c0e0490f96e206645f4490d97b606645b2490b966206645da490997a206645ab4905843e2152429cab103562cc2178c17710a60bc40c149039d120b5a480c7290f5123261db86d48beb03cc46443318bea0faa091c12306621eaa45cc3bf117122ee1d183bf117523fe1d184e691fb0e4c17e46f187260e54631428b85ce0a2a132ce570f461bc413245298eb2135429448fb8eb21d8c23f47918cd21e4400a443f81ee10fa47cc21f07320cca47bc2cd1ea923d6300862d10450a2e1af828a91e70d0c17e48f185be160a06ec3a901b923be1c9839716c910ce1d4843291db0ea41c848eb8faa139a2f9c3a10be523a61a1832282e70ecc0b948e18e4a135c0ca48df8d4a03843d548dd96fe1f3c5d145258b0e149226ec3b70daa1d3408c8f4e864b0edc26e83248107004c04146d58b7e1b5246dc71b08e61c4a46cc73d00b5232607b8b96917f15843b3879e917b188c14c8cee91771fac45cc35d07d1139e2d984e6916305ec2ea85b5088a166c276805a90e31fd443848af878639f2455c2bf07860e847a348a982322142453c2e70671226e35187a8912f1d3432348958e7a201a449c3ad07623342448c0c1111b16d444647538d461d4a2fec5fd0435211e39e884684f33bbc13c87b886070f04181488d8d521cec3d4488b8b6a3b6c3d6869b0d52236a444c0f905f920162da86a3100909ee39e827a910f133427048858e7a1ea2382c7d50e0921f61be8e5a85e30bd417888d9047d214e1cc885290f30ebc1dd8cf090eb02d41b882d690e30dc41f4485f8a060d4a42ec68f0d223b6c5c7485b8fca32341db8ca290b30e8c3bc42f385e608fa42bc11f07160a2a13dc5670f41019613d806490ab0ecc35985bf03c9214e41b883d111e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfba1dac3bb076915461d18f46850b0294142454f8782241a1edc69108b50f5e2a783db07ae38822a7ce2b07ba3862275c54d1dcd08361b2820c83a302840e844a98fb63a12252c7eb045d128e1e2843088ef1f541e544679242125448b444187521a943d5430187520c0221ec7db047110761e1883088370f4431b43ff8e7e0e9c184438d8fd6002a19ac2e106a20efc19a42fb87860caa12bc6790e35093e1b581d5061501262dd8048842f3b442f2421388e617c204cc3c30131083e168840a841b0b441f741ed8b6a132a0f4c5cf0b3507461e68e5a805f0e7c01741c79076231c27041bf873e0fb20c9c1a3033a2a1a0b1c6010c121aba0abc5cb0bd904763a4834a822b036c08a405f8b5e017a071cf4b006e038c4d540e59dba1b844d58a4b035a271a066c61512222784525819b138d02e606c878700f301e40d0819716fd01e65fa81ad1639017e1d1890280931f4423b402f8fea0d9c127402b87420b1c1f64021874e16bc251401d8b960f0c775401b888a3a8a00bc6250efe19343be87771c5a35bc00d841b002e19fc1ff80791c52107471581bf00d6007402487010986387c7188dad1c2638cc2a7811d005a36fc6f480b903d9005e00d877f0eee1df47168d6f00f2084c10b820d1c5237dc70f8e13083a00a43248e2b00d600747188dad03a2212c4528021002e36fc2398e3280371dfc3b887771c6a35bc3be8e2d0c4a19341c6843d00f23cdc2008e29005600bc6f4802d02ae084c10b820d1bee387c709861f02c6015400d80e5019a36b402f884b114a3c2c12b892f0622140438e40cd9ade01e471480cd0ffe36fa00dc5b11c6a375435b88070036134c0a3884b0622229412b41639bee012c0b186dd1baa0bec5134157805a0e34227843d0cfe153c02c86db0986053471585df0aa212a423388d6805f00ac3bb877f1ade01e471486250efa38b421e8f37071a113c326850502ae19fc36d8193005e384c324892f041e22b40a6846700ba130c2528e2a832701640a6820f0c9219047098e33038e1c3427588d482af0834709864902ae083a015c7770efe35bc03c8e290c4a1df4716843d1e6e02d44398e13005219242208de9104a083c459814d0326017402a8217005607a470f825d1b7d110605a86250eee1dfc21e84010ee238d4016854f00aa084c10b867b02c637dc36e8e1f1baa0fbc17d8cb90542329a0dfc441037d24be3248f2a837f085c0df492583662c7a490c92114b2123c52e4921893a125c67a43e9873e216c1f4491f95f22afc0398a86923b1de40e749178936128452842f7800e38fc17b8e2a922b0e7c42d83ea92170e8c3d549038fe21eb242ec2df115109ce1d18272896712cc77d434b85c20d541a545798fd615e2429c73f10b90fd62b885a310a6167c4e183f5122a26f448b89cb0fa21cf402d89b50d42272448589030b46167c4e18915137a1ed44dc8341068e26ec4ca87e30c29240e2d188530b3e270c35089c90b4624544de88530b3e270c39e805b136a0e5448b89cb07621f442b8829d07be227472b843b1205246614e83de922f168c49c885306a71f541a949158b46167c487c8dd138524361d187ef0d2d242e347845b120726dc47fce890c2923be1a083de91bb1fac47f46cf879e1f121fac5a30b3e270c42983f5137e126c4e486a18d46140e3f385028d371f9c06e467d8d3600122e0c6a90e8a1ec21dac7a3043e3d4421d426d86ea19f2081c3a904d903be1da85c0804b040c077401b8036009221bc3a1086d0e3e36786a080130e3c004868f0706094a0f2c3b703c922f645e8cd30a8a2b8245ec5490a862b92450c3b7191522664448a8b035e2c22448ca93035e2c42444c19d034629c2442c0c50db921e62dd85bd17711b761b686dc80a7040402948758b7616f42dc8c1690db18bc201458f8b7616f44f2448b8b9a14aa040c58f0915003600680808e9f1d3c621853718891d3e2a1853d1899089630982250e9d218e30084188b2b16542c584fe90bb0e9c3d8485b870a0df41834859873e3cca01bc5d9006d214e2d185a1138112062e6848080a7135c029484d909a2cf414a8b36909b0a6c1488b4e8fe71fcc78b4841837206cc538482d836628ca40dc81b15ca14fc670481b8a8a14dc573480b8b4616842cf8b8a806f3d2c01b85d91e96265c0d789b0806f00dc0ce89948fe706cc0d38b0880a70b8c029476f8ede290c0d98b768edf06f40da89be8e8f1d1c4f681b316551d1e0de81b51365036e06d81a9036a2c2206dc0db1761050e3a3814316f11d1e0d481b5162d036e0ce8b2a81b3036c06c80db152a06bc58940db8376036a06cc1a301b11c8e31583fa8e1f28cc0d98b6a8def040433446e18bb210bc76e89bd035e268a36ac49716f118563078615036a06a44d846998d3230a43708c208d331b5434c46e1852227b2245c59509151a6634c89e88dab0a6c14a8c1e8a3b003428e4699851e279a343c0a30c7517ce05186428b83170408d818886df0f441b745a58982218c21d45098b66174c76c87a90f5e3bb41be86d10f91140e2d9888486a705bc2e983530d363b62216c3c904750fc605187b886a7222c448837d0f8d097e1e2825e84730fc411c842d046e0f14218857684bf0e8412f423984720fc461942398a120fc411c8409046e15da11cc3f118b20fc428482370472) (ReplayFast.packedGroup 6 0xfa23efc2c70fea22e2109c3d110061f7c1098eee881b0ea406e83fb0e4602da030c3c300c10ba6174840c929f15843a881870e7e0db4331894d8ec61e6a4a5c107030e0e9c39f85890b0e1a7c34a88b301820e1439387c30d7e198a4a4c1c90d3e1a544a3c7630eb2184a113c227026925162ea80a309623f82439c68f0a051d563f582388e5b0e043aa46b98d720242255c411088a12ac396418d8ba219940c647c18f8221ca2fbc417091513a630e85f70e961ac427443f78a520fdc2374943843e22da4a0c74b0faa08520b3c1670ec119a60c5815e813b0274334493f8c8618d4334c097002918d604e86348037006c2698668927b175c2e048638ba617023c9c78d0f261eb2270c4e1124d14c601888630a6124ee3fa82fa80c30b4403049398e2e235e39884628fb30f440fd472f8222245a318c185039d17be13a88608a231ee43ec88d70a21137e39484de89c3231427045738fd217ba274c411202e1cba272c4e50ae613a2158c2e106ae18c423c800281c30884158846301860382499c5cb026a3baa48cc4610e4524461ca8918920b1a9438b45c1878a0e8c2da85c08d0b08dc0e741578ad6055a101c5c7095a40da013c203004d0f1e31486850c25023604683c6807b023401e41c9811a0722139c08d04e5170604685c0890f02342434047811a011a425c08d1095035e04680d689a302342684873811a21ca219c08d08650c6e046831a80fb023403e4225811a089237bc08d0ded0d4e04683528a1302342844135811a04d23c8c08d0f21062e046818a91f7023447d4761811a1d82445c08d111504ee046813a89eb023427a46bb811a1aea237c08d08dd098e046826283f702340fd4669811a19a2057c08d015d030604680c088ff023423f4463811a118a23cc08d08f11996046866491fb02347454663811a198a330c08d0cc101ee046807a91eb02347764613811a184a00ac08d002922fe33c8400913716d444d48b7877639723fcc21f0ff120ae1b6882a8f930e242c987c8896715a425944bf8b9612fc7c14895879a23b2427ce8901990f1e3f583a311150a2e2da87b081571c64341871a814f1fa445b403d8156029c00a81350515007e01e801e850f1d6c1748338839316cc39e87e70a061a7c34a87ad0f2e0dfc3378f3d0c2500261e382af039200220fbc0f1030500261e38221050207dc1d4800900f605f4427400987520f1c11080091d7a0a1a3e2c36d07fd09ce3ea82730e7a1f1201dc55700750bee1cf82fa90bb0d0c42e43d985920f6233fc7cd0cfd02463eb809090e30d8449945e78b6622521a8c3bf06a104761d3811c85e30e1c2f34267873a0bc20e9c26703a5185e399861684cb0ecc13242758f4609d23eec399120907962df81e4844b11bc11246218c4223d20f8c56703e1183e307891085530db41544749859a21c2372c361117d072e0e586e4815f1f74057446b888a12c423546a7877e08f22e0c7db0b821922303c3c50fc20a221ecc07f0d4d0a8e1be823a811b0a8c04683d90c0e012c49f460787b20a8c49e860712a90a8e3f58749054625a44ae819d07b225fa151c155011b023447e8943127206d415148fd811a1d2449d893907b206744a442a387b22522059c34105be23f2046c08d07b202cc05a81bd054502363a483d9011a1d240d981a712b522b62dd86b68ab71044456434d8ab60d34097863b08e214ba49fc97b12ba06d44bf42138ad6084a49ec607129a06d44ac49378b7617da18cc7a3043e1acc13a4317926e0c5c18c8de4862f0c7c18b8e0e926f387418b8de6926b0b7c1da41ff83fe05aa3a4c17b07861d22303c607037606bc4b1460792ce06b44c844ed8b5a13b2210c74d08410c563f4831487b30f642b185690c0e1002499c133205523a63f4835a8e930e8c73c442185be23a2139c75d0eae198c28140918d2a02443e485870b221ebc1c0868c81230df41c387af0b161a3201dc749012100ce019803b09e100761e185cb0e660074210817b074609fc3f8827307d604e430f49319d3a1b72114c2290cf924be39f82ea924312c46ff4917814620ba483c3cd0142057a481c28f1e19170643987c689db171c25685ee89a31dac3b48612890f16d42e0817b0baa006c2688445090e3e1c42584ed0f6118b6208848a86371d7c39880d706350936110824c850f088414382af049b0a0473b862d0499235e2398eee91ab0db40ba46d19f0a13fa18dc5cf0f85035e36880d6862f0c6c18b8e108633379c18c8de2808f011c00a48b38f5a161c2c687c71cf20302456c8131f1922963b381330e7120ae1d3873f105510ce1d4843302061ebc34e861290e7194c771484b8d06195430947c589ce140c1bf837d1da61f1435f8662904b19ec38c406187460182365c5d308961b2c24340ff8b9e03fa40dce6715c2290c0d58b76865b1ffc1968b4503362f0a29dc81b0a7518b631681408a77338c674853b15d100460a18c0900222e3a403cb450d222e8a3ffc7ff033a06a459e47ff961606d45de416982d21e7a3c3c22102a51df60508642850f0884157828682a70f340a947778936085c21d471d8ba207420b6c16d0ef11c362eb86488e031fac06e46b785320eec1a4435186a23ae233fc5bb087519361e1802a88130b1c20446498fb63b82320c2b9117518963f581868c3f0c9c1c843318662)) (q (ReplayFast.packedGroup 6 0x194a2c5c7d70d720e9c45c86610b121eac34f866309a21832208c41101b112063f38751030e092434f86630b1611bc240441188222b8c460c1af16f1104601c848d091e1b842e880a3122e1044226cae1035e2dda208c4110906113433248bd8f46155245cc3a70cc21eb240fc5d90a53207c37043f9899e173420884b51f1a14a41fc894708de393a18dc73b063522b62d185a116a122ae3f38904912b1f5407f46ef897a14922adc5a10b3e2bd22aac21f03fd112e2aa89490a05095e2638256807300e406c40678d22086201cc039037606d437083f115121f442dd8917027a04dc53a83af14fe1684051865d14f2019c53b834107260b7c225889d0ab6395c1328a8108761d2c2aa81c9150d112e1d7805707be29cc146829700f6037c25e8a8680cf245c11d837d070a019c11d837d014615543688ee50fce112c40b455b8b7622744518e570a9a187421d85e51dce1d2c543853514fa12f42ad45e78cca3baa12ec219150d019e377836b14e1015e1ca890280730364370803900ae06bc2ec881f16f216842dd8b4f04760df40518067170219fc496854d0bca14d42a4854516ee2dec22584e680cf028c25e87e711421b445af810f16f603dc6ec40578f96245c09e80a3035e19742ec881f169e2dac3e68b810da212f45bd806711422d7c087834301ee36e46e48dd304ba0ddc1678dcc80731b845718ac50cba2b6444a8aed04760df401c80a30b76168445587e715d619fc496854d0bca14d422588bd0bce16cc02b444b882212dc22548ab922e04f40518aed0b762b1432e86d111562bac33f892d0a9a179429a88bd096e157e2af87630ab522ae56284bd00ce38546e0825d15560b3c710403981461e8c1d987cb0f9a2bac27384bd007229ec5728ab7043e07fc56788a1830e1d44124869f08de149244ac3f10dc11b462e884e7099e16cc340873d0aaa0df43688eea83ff0e740bb82df03fd207e5c1873987e202e2390ccdd0f9a337a360ca5d14be1acc50b429b8536326414f8c5a85370a641488c72838b0a840e2829b18bd019e0338e930d821212349cf75109519ae1db83bb1421157e20888c1082217343498653102619aa094c1290abd1b662c487ac819316cc064418d82be04dc0c6844d0e41015e40b80568ca71044278444b8b9a121424190170896194c79c462d90da1e82098c7ab02621e6a2cbc5970c590be61b882f88cd719ac36c462d91c20e422afc55f0c591bde16f80f311e500ee2d9803a8ddf1cfc377404780a6011a377cef10611197e097863b09d71bdc27545e9882217a2299c4a1115912ae1d4873d1dca016c40b44158b46167c5bd43f7844222520f5c6a50a0505a62b081690e7104fe2ae83f680731bbc2e686a50602040c22085890e62089423787630cde105432f87130a6600e4161813f03d50fde2e6841107ee12aa27fc5b30896113447a88fd09fd119e2ec846682fb05f440f44678996119c71d47a5852a0a8456640238b12008a3abc3b107762282390c13d0cca3cec74c452f8586094a125c4150ec614ba098c7590d5504a60988128840b0d94418873f0c4a0814125885a804b00942ec80cd01c61c563f587090fe51b5e2478ee6825304a400a44eb8ac22352274c4b509d110d633f8495042d009674486d711561b5c370841b0e2a06f40d98b83169e16ec21a8b8100a212843e6867f0ede009449684eb16f51c56370841b0dae01443b78435004a1c840da89b7139627244e187d10b761c52390ca13149e293452385bb0f9a1c5633f849b1da23b9a012c637070a04bc0128760886b19ec16185610c7604bc2e880a90f22135c21a8ed50a5623ec23e87148daf1d1c186861b908226cc0d7899884a3075473982510f4a186a362c7eb08711aee62987cd18a910e635d895308561b140d281b708722a72362c9530d7610ac5f9819f08722b9a35dc9530856255c35d81b1036e2a0a35dcb7d03562b9a190c3a909cd03063f380c081c31f9c1d486a50882040c39880e0818322e438840b7888a1c8435d40918d8a0c8436b816f01220df43ab80c10cc602da4b2c10301811b3e06086ce92c70a34389495d8e6211ba4a9c42b12a6257467442f391a20e4c1d7821f05e623e24a9c42b037a06cc5be47bd92c633ac3e68cec8ba7174c4a944338faa10ca075c0eb0f791aae355869d0c25258e3e987d119fd25862eb83d112a507be33d837510321e840f7879e92bf069c0d98b1a92bb06f40d88b9c92b70e8415f88ae92b30dcc10040cb8e96032a4aac6b3116d24ce15d840a85630e940bd82e1025a0f24321868b0dee0ac23efc67b0f31045e15681168cb70e843ef41ef8bfa196c0f7876c86570f143f0832a885710ac4aa895708560074499495594ce25644aa81810855256653389a9035e2712215c9df12b629240d48a670b5e10ac4ac495b93be256c533819d1389256e1f0895993be26a40cb89c492af16bc3f48156926729244d481ad1389200e03985c880c70f244998063100512a61e284a892ab29240da89c482db174c0b642458d1e0c1c0e6824492a71f54081816c84c716d402d84450d5a37fc763862f1d5105b63e3875704c500762e583c307461fc400e816d0a9525460748039028d104e2ea817b00b616d422284af0e4218bc763846f044a10042099038917319e475d443382de10ca1f4c73f0fd6) (ReplayFast.packedGroup 6 0x2262067c0c1038a068c06787cd07d306bc58f41c5812207121d0c9230df107160e280c10f9600e42ec83a107d21914206846904921a041ab80e5035e2e0c5bd8b6b0e9a046437c880912522324358848381461bba234c3a107d21764072840d0a7e00e406081c507420fa432287cb035e2e0c59e8b5f085a2dac3a6811908420d0c16f887f1106137446786b10df214345bd857f09ce0d8c1c08b4f057a054a055c4bd012b19ec167835f0e321c6c055869f08f21e6439880950bf9103601c83a10b2a0fa61e183a300c21d2445943a1874203621abc3a70e7e061c1ab82e10d3e1a542fd84790fbd0e8606087cb0bb206bc0d180e302aa2c221c8c6f70c490c9e3a6823485ff0b4446e808f07d1071606087cb038a06bc0dc864d0d4a0c844de82c904bf095c20641c581821f2c2ec83a90c7e038c06c802b059205541c388de838707140e140c183760302113c297168d03a635c87d7060211042c381030ca61cc43e186bf0c2503060dc80c10bb203a4113825f07e2039212fc039028e0302113c0d90182068c0d789b109520b2c58441478bae0f443998fd10f7205ec1d1870d0846019430f40e981d203040d787b3103d03a60608039044e0e841e281a3035e097c4d8817b0bae3f44399814701d20e443ed8f531365089e06081a3035e089c40889b0856f0f441d287d50e7e061c081869d0c19089e12f80c183760302001c2e1079205ec4768223074a1a2c001420187160e0418441fd8372293a08fce89142500f61af82b7007a047c1138856818311a43708469018207660dc81af139503062348039006e05ec1e1820103b20e8c0d781b905fe123424a89c90baa3a243f7823d0e663bac72d83eb064e0e440fe813900ca030217fc1b9035e0e8c29f85bb0b4217944718e57038212944dd42c7874612920ecc2c703b2125424b81af1391076616382010a7e16ec2d085e511c6395c0e081af037227244dd867f03b222aa163c2c7074200dc1e182fe840300e40dc842a83b30d74100400386ae076423c8135000511a62418469046e06bc5c144698aca14fc2dc848308d2168411b81af170212542f288e31cae07044a34565807215942cac1af16f9159611b8483819e00e443a8469090603642d081a30a7e06bc58f84950bca238c72b891f0cfe1904586450f91ba327a241c1af03462c6a234c03908d219140d78b83035e2df429f80d90b42175405184bd085a245c5b5811103821d3442e8929125a2d7c404854d0a1e08d42f2840516f6123c2418743089a1594021859488d30b440d181af00721fd423483ef06ba25223c7c0a10f1e241a4a4c949046e2c84587885d1621252611b8b1a928f10b45b5491f8346070458846a78d3e1a5423c465185a21a9a19cc79f06720cdc33d866f0ca124163f5824891eb23d4526480190021f4c3e68aec90032c1c3e88aea81870adc0614649872a0e4c4fd403980723a24324418d900204dc09e807b0319146e15e851a8c93036432480368c5f18ac317890a920727943e889d691f727943e689e28d871b0c63a87d3190d1b0e3e887cd18e507ce15b86c303e523d63e887d314d923ce3e889bc904b27fc3e88a0c8a371b24412851a8fdb1f34665451b857a029428d476b8ed61f443e98c1c8ed72fdc3e68bf88ed32c7c368c7cd1641192626280388a3712f428d458b814a0022067c1af03462c82043c08701bd00e601c8607019d115e22b87ec86b30f142e78eeb026e02640bd83a30fb612a421186490f8e01943b4876b072202141ac858b05ad035624a80d510ce1302067c0cf0da223844d381b314fd23860d781b913811b4601c82370da2033c3f6ca99033a29fa368c0cf08af06bc0d18b16819f033c22b88ab0c3726740d98a7488af00e411b80cf08ae1516547819d14e9115e06781a3035e2c3206ac5a10a9a148c22b40cf8c3600e42a288f311c200e430d88f301320f0c1d185450fda1f2c2f187cd05f61b441f68a8711f62b5c0878afd058a033c06a80f9123e36623f6c5bb11ea00943f688d511f72a1c0d989ac91eb08dc01c48f38a8a00dc47987eb02aa29c2479c545006e06743f581551515238654481b3046e26ba2a2c1af034606e42a280990116238401289c9136a272c35987cd043e0a4c2dd88b691c306bc0d182370a89235624a83da8a8b168458f8b21092a19fc3e685bb125a15342f2854511ba2c62455c1af037226da30dc0390fea22ac47b861a917329dc0d9899e916706bc0dc89b2915700e43fa815500c22262436ca89036626ba3fcc84113311fb64cd81b314e51ec6544819d1545180e2dd82170c051c5e25e846f0e2d1d6e220810312ba22aa1b1c3bb0f460d8a0fec0651c9e07f23a8c8dd10151bde1c285fa8abb1cc430943f9896a0fe2208c08b0fd9097e3ed825e853715742af4039882200e40dd81b514fd00e62278038838b0a6c05a81c48d2713e4349466187361bda329c7d512c90fa61b383e88c5b1f9c4a7453385261fe225fc5ad097d14c63e6853288430edc21040e18c7e0382048c7d7012110a6214853086571f544a542e98eb60ba207ec39f0655007e07e801e8c1b1f5445941d38f46074a210c11908410c6e3ea831a8a0f022c45b440387521a943d84039882200e4246848f092a06d40dd8a8714fa0fe62ae867907f2100c315886d0fce1ea4316871b0a0e))) (q (q (ReplayFast.packedGroup 6 0x4204ac095078e310201fc03f00f502560b7800f078e025410583511769082e0c2811483c70ec4407409598ae02540f18e891769078e0cd8b30812b025413781e30dce2cc461685a90d0e1f3c1d88389071a082c63f833f0df6394418e426f83c60d6a04ac2d5012a1f3c0c285c303361b9c5ab832d100e1acc10c821f0b4a123413788b6878f012c007420b8f9e08ec3438917070a0e1c63f811102561bec3a68927125220e4440864718c60ffc07f80f1041611621c6c6b3052e1f3c1c6435b8f9e1b9c5e88bc3163a2fa414b86b30719078e21687cf0dce0ec45e88bc3163a0a5c3598691043e01cc1ad85a510c216fc4348c1304d6078c438438d843e17bc1ad43898f9e319c34880730b4a16fc3438cce86b71a44401427f913a0c72098c3a9026105be007816f04fe00ac678427f99e21af46778c9716fe004c6208c71073a1a4426088670a46014413f8cd686b30f34025878e863b24441ef829718b905be0b7800f00560c72098c56102610c7618e8c1b06a3245c092812b00f602043c8431d83362e92098c94d02610c6e0268930860703c43e2402b8faa00aa0b7c16f1a020fc460c82a183362e8a0b7c16f1d1205bc18186bd05410c0e35e8ba482df003c0b783030b520e5c1f88ca3190a08ec21683af00e61a441c2837d19a2172443388d1101a227c0c180f1063624443e584e719fa03e43e28cbe86370cfc1a083ff197d0c0e1f88ba48543066c60d427f8922114a0b7c00f02c7012c08a40ff8202005204ac29718590206111845880bf0a243af80ff063615841be87971ec21eaa015c103075205bc2e98433070a00ac76c855d0f5500ae2c4869d0d561e9c3298726802731c40398b7e801f00ac04a803d0fee0d6c23d88dd003a003c3f885af0746171c2a5879307de0afc150400f80be09fc31481630d5e1a0c13f805f0e620f1c00e87f10b5e0e8c2e384b30a961e4c19883eb06060e242cd84d9001e004c20c80808543266453881991515054610f81e4828f04443b04033922e028c01985250e5613c204ac02b08f60252018c52509e200c43954095805602545718315063902560158095028e00f44d185af07521fa40108321096629ec3d78acf15ca206c037868f02c2054424941478056025401e835105423a240a3899d036229d20a3c2a11d12175c1d789610b5e0ea43f484b30f5e051c0f385fd0d1e1f3c35984390b7e09da150c31500310256015809505422bac18a8351935a06c454342a1862a0a84571831d934e06c453f42a1862a172c2d782a1156e268c348849900e214445768e89158a0c743e5815b049229ec5728171159d0c7624c857085430a843f480890aa21444744814705b21f3c6d44147935e06c45444095803200f618a802b807a0d441e1831d15ee20cc1d187ef00c208f4565802b051a2af410f8147160a1e8c1dd84a505f62a1456f8ad5073a02520a3c359028d0d46071803d063a1fbc0aa8ab0807b0c7401e80e504bf1a9416487e7060216cc12f40cb8ba2179a01ec0e515d200f41ee83d50f960c7457b80b91d12032a0aec51d010d032e55e83951596087c54281770b5201cc2168adf01962c143d1809515aa0e9c39f81870d1e172405f886705ba20340c180f106120dac558409580e605dc16f81ff012a02fa065c32b0f723f44777821515aa022c08886b1019502564398afa807b0394574831d012a09641a884f3160a00f456f80b9120e1c740e8811115fe05742c3874d12520924440864715a900f605c803d15610d463f3831c812b2ba455e8acb043e0ebc18e8af7097a1f9c39c8b050f460d4404a8adf017208ec48b80a306fa021c54284e70a3a2bec45081ff15a9025625e8357012a2ac21a8c31d059e2ac218ec64106a2190418e82c50fd60ad411c431d8c820c741a8c38d13550c7632084c516062bdc55e86910c822b2c18e89ab0016126403887cb0fb615c4582431d957a2c0c5658293043e2bdc3488641150a05dc1ce80730982218472b8869046e2a7c1dc843d160a1e8c35985c30a3202fc13586390f96078c3a5831d04720d4456f443d81fa10f2320c64d01ca190439c80b915d22c0c5658b05150a0e5c574842d04762b7c1c2868b067e1bcc1a0892f15a91a2e48b823b070e1f3c1d7829707be227472b86fb15fe04dc09e807b08b21992320c6410c9b3a2405c464195d22af41ca8b03053a2bdc565821f0c9a395c3208b050f9e1acc28c827104ea2a7c4d5842d15bd1906072864107e22a7a326cae9072a2c0c3488861098201cc5424641830a02e2312ca790e9a2a0a30fc5af0c3d17fe2ff824884e301c434882710b49187e0f3801c8ae31adc138c57104e118361a08a7885430a74150899a84ab023c12a45fd892212644d245fb94f62b9407c8ace8b2b165455245d78bae2b143d2899c8baf0a5c14c89a28b2b0a5c55545518aa201c40378a728aa32654039899a8a5308dc54c415d82ba07042948ade82bb2bfc0ae8ac88a530574561446985961542067c0c1019e06ec46040cf8182033c11b88e088af1f2c17d41c5830e1cfc1d3863f06ce20c447b86f6819f115c060c1bb019e03042ec81c50f9a06bc29441c5819e07140d78b80819f00e423480cf028e15fe1e185d28acb10dc0a34469819e071406081af037208dc206c9cb0f9a2722067c0cf01b2176407184a90596) (ReplayFast.packedGroup 6 0xe640488cf10f460edc1d08ce90e3a325c10f888f03fe21dc66d82a10cc1049605c838b01d60e343f38391035a0bcc1c88185172e04945ab81f70e3a0e845ce4125872217d40878341051e105c1bb82cf009e04941fe44179b960b3c59843a18b7e10843a6811907410e463f382df075a0e6401e8a850b6a1a8c44686a106b605dc3d480af15f62b2c3948b0501f2087c05987a310bd0e3656f81ad16e10e2e075865104150d6e3f382bd0b6a1a8c261888d12721ea2150c5b50d462402092c7e70b6a1a8c26186a10f521c6c08785f50f16372a009cb7f002616a40c140eb854204940758cef06660494075816319dd0a8609280eb0eaa33ba13ec5b512410496150812504fa0cce1b383a310621cfc1c843058d1e0a2a150c755024909f60b1812484eb0d8c49341638fd60552092c1251d12058a0c7c3bd02361d347a788c8824b063c0a68095024a058e0b1818f84fa3a240758c97031e32bc1828cc7054233c413e8ae918e2028c48b835b19d204dc13a8cdb0b6a0cca13acc7116fe0e74359821f0526004c13f85a910c2219c13a880d0f96060c340879486b7245c0888cf1192e1acc2df874d1192249c49488d110121be467187b507aa2dfc13f8cda831f09f474480eb060a331c16f8ae9068631c41cc82a119e20edc3d1827d192e0a4c10f86b309ba33a42e8835b19b616d45bf817701ce022c0c7813706650d6e638821f05261e8c34880bf98e22dfc0098177017d0c16216827c85430fc413e427f873a147a13ec0eb00f22ba2133c29309dd07a62da83de824b0fc4092413b8b6a2412075c0eb027607a43db413b81d609f467c813b03d230645d18125035a2c0a0f4c0eb054104ee075827d06a633e2075c0eb168a099c0d68abc81d709f40f4830502f60d6c13f80a107160e242da838d10a61aa407585d1027503ae0a685b5079a03aa09dc44508d6166c26a813a871b06b45d28b7116ca1f3c42e871d173909fe1ad81e90dce15d41c581ad174a2dc41c687cf068a09fa1efc85307ab028c2ea84b1078f3f843498f86871b0a745d28b5716e21f3c18c438b871616d41ad830503d20e3405180d0871b05341e880ea871707a413e8389835a2e3a1adc42d060b0c140f4c35b1d1207a41c58a9e86b70d6c0f483d3012a16d43738389078e0e34092c17b0b6a111411d80a30baa12c434389171fc20df42cd812509f2121c26c438d853a2b2c5828adf043e1f3c18c8861113a0e3419f834115aa214c39f868f079f1b340e6885b04750f1e54f804b17690e262168388871b0f7c78683b119450e261c4838b87a6058a1bcc44506f10e261e9820a81d717540bd84450146057c258859b01d6204a1bcc17d06671734258846b1f0e1a4c20b833283d30f4c0c281630171035e2e785b5088a03440be80158136027c00a40d18b9e16d422284b11fc23e1c0be86cb082e01f4236883f01ae134426a80d103d108a61e787d5111a0de4445837f071213d4114861287131f543988ed286f3182436986ce86b70f4c1a98094866701f46ff427d87a6113c04a827d035a2e8a122c36b048909f61e9844f012a09f4141c1ad168909f61e9844f012a0e5414e828304fa224c182831d0f9e06b45b8834507be078c44e8b9d06321c745ab431d835a2e92182c3d300f109f6216827c85070fc413ec3d3089e01e404a420b885a02e20b7c7c10f8d031e22087310e2d02ae04a800f0156031c0b7804b0fce0af418e836d0e7e061c415869f070a0e2c172866308c60c14141416f83361f9c2ff8b64818f031c055809509e6224c15e800f0726082c0bb816f18ce321416f87a303362f0c48380b1022231fc3a6864710fe22041998929043a09f4464416f841602ac04a80c7001e13cc3f382bd0096316461b8115016204546288907079a1e3c3a68111070205bc2738c4e8417082c007431d9d122f6a122c2dd06f20e9c12287aa84fb1ac40a941f7974a09f458e40c78156003c0258b310efa031a055c00f0156012c61640ab801e025405581f706b6318a0fbc00f012a02ac1c483970b5205dc048831d0f460ebc147821f00e61f9c1c6836d030e1a3c12180bf10ce0b7440681f707fd0e360258c3287132d941adc3a70fce0db439f84e7065b1ff41fe431d990a32fc5d280730fce0db439f8187049218b43fe868f0b92066c4338c1b0a46114c24680328157003c055826685e70a8c273426780963092055c39301560ebc007809501220a3c10f820b02ee01cc13387a3009630dc16f81ff017e1a3c2818c4e84cf01cc0bb821f051e0e4c1d78095001e334416f834104ce07fc05f887319f9099e62c82cf06ea356a055c00f012a0244055826703361f9c1ab85f317b5099e133819b0be62f0a16ac7e704d5099e1cb85a902ee0ebc147821f00e6066c16a87a304ce0bcc44f80570f960d84135804b063a05ac41b888f05ba2ed41e48034863b17cc60742f3851e0e5c0bb883905e6060a16ac19b0be6306a055c09501562d94137c7e706ad09ae1b085030d4e211a055c2ed0fce02ac598420b80962cc20b7c647041205aa04ac09519b6003c0b78c0906a233e41f88cfb1d120ec43e78c7d053a0e5464e821f0d66082c666827510c2227418e833f068232ec39f826e83a721bc0e9826a84df08ec48b838710b6062c0e6851708b1082e73186430b6e141a0b7c095030a)) (q (ReplayFast.packedGroup 6 0xfc40da8b55169a2d4c5ad874d0fa2070449488090e5e08d20c4c1b5019e29d20b7c09d0071053e03b811900ce06d40dd8a7481df0f241708355009600d2033c07707e2019a055c28f044d019e03b83d300ce02ac3c180ef06a2051e067880081df019c077878306a2049a077c0ab00ce0d440da85bb0f06000c067803914fe18945438a830b42125435982190c061a3c29b87b5150102ae31f806780ce02ac07787d30fa204ae0da8ba681df03bc0da8ba716920a5c10f873f06da02740628ba1173616e429b859f02322e4c24a86910bca239446883ce81df06d41d380ef013a04f4493892911a22024062809d06da1cfc1d380ef0476245c1c2838710b6044409587c5039a03fc22c8069028e2d0459d83271685051e1ca828f102904f633f8b7303822e7a055c06700671f9c316873f04920db43fe803280cf0f4c03387cb0fa204f40558800827b0e9c34b8127819e06d4544406780ce04f40da81e9024d04f60da86ed024f033c5444067824e06d41d3873f026e033c2dd8a7f14e62a1c24a8066826f0f541454127836a09bc37687e70e7e033c01c818714e629e4541868f072a0a3c10f81c103c6249c538833f11a219ec1678707048104962da80b71039046634380a30baa245c0958118818b1b7402580c4823312c47c38fe1009a1caa03bc1bd036a26dc0da81bd085e01dc4dc40f58e9a07040a7823480ef0ebc0da81bd07a60fd403b8025056218fc3c182b7087226ec4e4840d1382272c2dc874d052e1acc24a860304ee14dc34787b5138501de1d381b5037a0f4c2ec89b5051e01dc4e5832b0faa0b644e4836f0fa603d203bc3d30cbe10e43e8836d036a06f42ea8e6313761d340e089291012072c15583ff1386040403b410983960baa07ac0f5092a270207ac73f074e0db43ea8eef06de061c7108f610c22132a075c36d0ace1d0c154834b0f421e6c1728844818f29940e08a388157033c03dc5b5049101de0a3823480cb01dc1ec401382f60f4477782150f72004c7e84041897a146a01ec127114d004e03282788013004c0188009046e00f40208c41035a2cc2004c01301560b1400482b50fd602aa020c009007a0534009873f06d6093c17582e302121a041608251008201ea055c0ab007901e62c6859302de1f22004c01300120b143f58103018e1d52004c03d002601e400482af04420534055817b01420f341fb8281031a25444834009802600f40a68009014202e203cc03d002603d40758caf198e0d0c16f80790d4a0b245bf839b01e6140c3f38ce30882095c3948cd705fa151c43d852709c901e607a80eb192e00f46638079023233c4657834305be33bc35984dd19d2004c1d480a3122e08ec092813d026e0e1c255807b0e460952092c4b705350466015801281d703ac092803c81d7004c12f803d068e03d40a68013005601e40d6838d122e03ac5d182df0f9e22a45ce813d026e01ec0408664818f1a9406340f5807a10b403c40eb863a00f6009825f007902562d98737080500f60098031002600f41528094813b18ec029809c806301fc356827c802703ac00986ed002603ac17f803101ea0a0c63840f5802603ac3f381c5006203d41c48cda81eb0624018818b01d61f9c00983a709ce046407a81ad19c503d6039839d02ee063c1db87a301d61f9c00982490b3a161c39f80f5030620dc41e8865035a074464b821f111e09146204119831600c40c7818901d61f9c00982490b0e061c34783a709ce1cfc5bf8b9703a204645ce81d7897a120208ccb57051e087c1a283b70b7e1d3408c86f9119a234c46885eb0d9a0c8c0e68b3105ba3da20c7c14d01d6004c137838d198d062601880ab829a02e2018c0eb0fce004c124873f007a18b41b687fd006200ce25e8032806303ac00987e7007a083400880eb0026062c13787e7007a08340c783b70e7e0db43fe862d04920e9c27380ab17ea33a46718cd70b86046c3a684cd0a7214344698585097a06240458030831f331c0558ccc831703ac009832b174a062c0c78061035a33c20c7c32b09ed062e00980eb065633ec3f3803d041a02ac67840ef85c2190c31a8355012e03fc02581dc817f0af43648284802703ac3f380bf00261a8c26183771849004e00980eb041e02fc638814d015631f205fc0eb017e03bc08ac6a30fce16d43d487310d422234261846f117e1c42077c01301d6083c657814d015632ea05fc0eb0fce0454273837d0476045407580130ace0724281868f0d4209cc0fb87e709ce0e041be826b0896083c48d820917ea336c6748cc705be02fc64b82bd03de075c0c786b10af902fe16f83bd0f460e6410f836303ca02fc421826101dd045607587e7022a062c151869685430d8401a418b80260454075820f0542338c66d85f3198e062c67887a3076e2dfc0ff821d043e325c15e83588317004c3dc8fd1012e062a150c01301d6083c0a680ab0096312a08ac0eb0fce004c15086a3098604541bbc2cf0f7d04561078114854303ac009820f0412012c6204209802603ac107814d015600420fbc01301d6083c0a68cf1015633ea03ec5cd02fa01f2009c0eb002601840b185768027004c63882831579004e0098caf15aa04960d68b6480270e2c0758399017204945748cc716fe03cc0fb8ce3089609cc3508ce919e2336c2108209002507de3f3817705be) (ReplayFast.packedGroup 6 0x1814300876c81ff257c215403f807e068c03dc19d150500fe54e81af1635005600a803f0fde071201fc07b002a0314019803f0346067407f8205150503fe01f81a7043210aa01fcc150276301c01f80ff040a2f0207fc0ff06ca12543488b1b01aa176c22d8423182d03fe3e587cd0a420f1460b407b802a031401980ff00f604c412281a7033a0ee40128607049310344e489b502de272a122c2450263113c0988038848b00943038107048a23ec3e681b3164109160838495022606cc2c789cf07b6279203dc44f00f5044e5858b21163e0eec0b740ff802a044c07f81a7033a04ec09889c084830fbc16282188287243401c4113802a00cc07f811302630d943f5873f02620862089c13b13b606cc58b40058cde1c0c38580050c25041e49289e281ff005409d8038813719ec3d0408187d22a8200ac033002a014a01fc0c11539005601f801500f718b401c403f8dda005200fc5a30b3e2c6200ac033002a00fc040807b0072026c0d4801e807f1f4c07f803f17e503fe03d8039013600e41b687cd0fa61cfc08380d7833a2e0a04dc36d0f961dac39f8112810333ac0d48c14802b0054019805380a62fcc0da8b1a80a706a401fc19d16f900560198015007e06a4023c03f036a2c7a01fcbf7003f06745c04015818a00cc00f8015035200e42b0836d0bb21cfc01d8107036a050c0668b191642014c2dd867f039e24b42a686d6803f0314019801f007e067401c856106da16f42ec873f0076011c083801116f62e0c24a8519125a15340298ee7039d014e25b855f013e026c04780ff0615011e012803906da0ee439f8107034e27fc522816f149d00fe01980158bb2185405c8053002a034200fc6150bb21cfc06c805300760db400f8bf117c20ecc06b8011020e2fe433f816f125a2ef42a6803f0c321b5c0408047039d041e3ea811281af1854414861901ad03561ce869100e6035206bc0d101ae1e0c0458bf9020e2ef43598942844f033c57340d18b9a16d406883788437173425885aa820f041c14b828f1789041e5fb82931779031601980c5178e06a464481a7141e058c61340c5818a00cc0838205026e08660b18332841b237450c41fd91ba2d4a00fc5610e7e0e9c1b682e1114a1d9c4388307003e1e72089c561022507a650987d1144104de09b819d034e26da09bcb0d03662742083c107035206745a74107979206d458640c5806603145e381a31581031601980c50a8a04ec06740ef8c7e09ba062c03301b1027659b829d16b1019e1d386968067019c062810703d204dc11b809d01de2d3c6458c950b460fc464d81fd03de00cc64c41ef8b721f340f78209842e07020fec09d192a14f40268c8e83df125408c8c9083d303140338107030207f4509410780ce03140f481ef020e04de11b8c88820f041c11b8208820f0e9c2da873f020e04da0f7c0c503de283c0d98b4a83df07bc062813b019e186a0f7c0c500ce07ba104cac5018232420f7c1ef158907f60d98b4e83df06e450941e9818a07a449d8ac1121a033a0f4c0c500ce322456286ed019d03f63ed8564818b03141f880fc818b03f411b81e901fa03140338cb1196607bc0fe820906a23182104c3bb02de046465441fd818a019c56781f7835e2d7a0f4c0fd03d2083c062806701fa07a40258c2e83d303f411b80fd018a019c5678115019d03f607e80c500ce07a40c08a2483df32c43e68cb2832b1c940ca41e981fa0604062806703662d7a0eec1b314ed03f606280fc828f1f345b440fd917206bc0dc89b881d70cbc10d40c581d61f6406240eb818a0fc406280fd0dc103160a380eb06da1cfc11d83510232216c062808e83af0eec5c08b3d16f206363e6816f852605ba075c1470302051c03380eb03ae077407581e9031a009421c83a50b7603ac2d181b3149a19fc496854d0f06291424a85e50a6e072c1548a46831b03ac0c681e98f9a06cc526418d83860eec07581b313fe29340b78a45031a0e9c39f828a83bb06cc52741d7828e07463f381cd86da061e39f8681030d03ae0c080eb0f960db44de8b830f9a1cfc0e68681065a2e02075c9bd170616ec0e68b790b42125c0758b810a6219fc347892d0f6a153432f8b7b0bca14dc5be40eb8e7e0e9c1b687e70c5a03ac0c3c18704921ff475241cd8e7e0e9c376828b03ae2e020a3c067028e074411b81cd14f507460a3806703a21f2c17d8067028e29ec033814703a201ec06741d1883a074453d41d78d1e14c20e8c1fd019e16d4376878310a606e40c6c68f038616ec52689ff0d66087c22d88b7091a022c2ea83c6831314dc540414780ce17640c4818d0f961a0422b82490b6a00e406781470c8a2b9c29d8aed15ca18fc266826f15b21d3405184bd090613c43588405104e23220c6c1890b46019c2ec81cd031a16ec39f841d0146074425e87e70c7e0d5c0eb868104922b645738ae50a7613c43a681c1099a101441341d1877616ec1d385d915d61acc33f892d0a9a04dc01c8ae315ce12542f2853d0a7611343da868f04ee013c2ca41cd819e16d41d3817b0146175409283de831f070456c418d846e2bb203dc7cb00f5062620e86e0829f1ca43f587ac80ef1ac44a24067829e019c03b81b50311062e29b8e6e8313012c593416f8b761acc3488514829f06d403381bb14ed019e0338077029e05bc0c480ef0636)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac63986b3092a180c29e804d18d1012646e8b3d072603d4025804882a7005c0e089270f4601640a5825900660b7c1d98567073223e40a9817703ae083c3f38d850a7a177c5bb84c71afd075e0a583b304b200cc16f80170382249c3d188f902ee0e640a98119046e075a00bc059002e2d2446e81b518e9005e02c814b0232005c124824184b200cc1cc82df076604640da8237023f168c0bb8cdf19e601cc348849504fe099c43385811041005e12c80330ace2e4c46e8b830682015c451854d023e2e9c3f381c9002e09ec1ba8b34823f16842dc84950bca14f408f414b9d12046445680590482052c124c7e705e5052e0da8e89046e01340a5424180962c9201ac361006907ce02c8e8911ba326c0da8b5a81570e4c07a81b5015507be29e877682fb0e4c07a414b99363264647853d03dd02761cc814b036a02720a5c1b501ea2d6a07dc1811679031e0c08b8281432e0c0e08b6a806b0f2401a405980b2028406381b3036a0902063c05903e60286050841b00b203ec74480c7036606d421581810a6e27fc5228a1302fe035452640c79d1200cc05083d10836016407d880b050206047e881110836193c21c826f128216e411a88d3101217ac47386470bca1b544de40a180b200ec050814b03e605dc0d981b51456291c186842b1d12031a050c05901f602840c081b5036600ec13089ff144a29143d185d51d12398c5098a330eae1552050c05901f6202c0508e8902fa0604019808904c226f45bc8b3d169e10e42dd8497109a01c41cc81d70776087c32e863b025e2dac04582df116e1ac412485350a861dbc25a85e8849316ec3d185e511c6223c3f38d1c82fb028402c80fb1016060429b8261137a2de424b85d51cc609da050c05901f600ec1e981bd04c208044e089b50c921e8c1d88e89136e087c14782490fc626ec16f834101ea015c215889d0fce18ec097886904ca223c69f808b063e09a202cc3f1014205f40da8059046e1a1c670405982fa06d40508275046e05dc01d8cab1d1210b46498cc300b21ad213ac23719cd05f60508b9b0d0e2e540be823716f505f601d8b6116820e64744842d16a62dbc0a9c28f01eb0d040f140a181f6202c0a981b5046e00ec05080f50f4605f4744823b0d0e10b41d58cd918de32542aa8cc482fb00cc0588cac81eb02843438cec814305dc2dc8537099a02843d1811b01f210b448b811101ea3304632816b106e20ec1bd88c708a1028629b85010076337c63a8cb302d603e441d88c70141054e11b842d1d1203ec0a9868700962cba0a9c11b122e04440a980f500962ca20a9c5b917262d245ba8b8316b60d0402b88a30a9a1b5c08fc04d171103ee07d859f023205f41fa40fb86a603ec0da81b30232047c0a982418302291a0a9c5db0a6a06d40d98177007614dc2a1842b0cba18dc18680b114660eac13089ff144a1dbc50982df06c60e741da892709d2293208fc0fb036a06cc0bb81190076047c0a9814b1456291c186842b1266031e50c87e314ca28e413a80c682a7047c07d8119036a06cc01d890d04c227fc5128e8914260eec0a989370d62034c7a4862682a705dc493815306c61334387865d0871047e07d81b5036605dc08c803b023e052c5158a65148e298c186842b1d121f8c50c87dd1471047e08c80fb030206d40d98177007609844ff8a25149a16ec1ce811f087219740588a33126a284a08fc5bb0076289426681530876047a07dc11903e603ec1e8841b02320a040bf8240850314dc21884388483106c327824084e727244da89b713760a4c1d98f4484833f44088803b127a080421c85b904de250411a88d3101217ac47386470bca26f42508b8081f7046407d81f3938605f60c0827881f7060408c80fb0872111409785d10b6a05f43b040fb8232098407d81190fc607ca100c9b9037a2d7a0f9c53704ee09bc24681c10e9a24a4404823502221a8c120837d0dd503ee26685370a0209842dd85d51d12398c16c81c304ee09bc24681c10e9a24a440482350a1616d40888405105e3bac81c837d09f203ec36383170f26388a01ac04b006a0b9c49f415381f21382050cce7110e33b2043c3630d6901666368363198501261478b22805b06d415180491511009e0508907079a0af428e8087005a010c263805906d607cc0a9830b0402009c140403b85da09cc10c803b0bb21932151c1b503761894544429b8a9214f4573427385da046c139428597c206d458842738076036c139427d84fa2fe2141cb19036a2fc213ec1b5164109e60d981bd16f509de2dc820904dd09ce01d82ed02361852137c70f036a06f44dd426184ae272c0da8a4e84af06cc0de8b8280770bb401d82191d12095a0ecc1d910d9095e176803b04320e7c12b836707cd095e01d803683e32e9c0d98a6c82972d040d98a04811f2c2c0d989ce80770bb408d836500761cfc3f5813b011e2452089c0d5022504760d982171641046e7448032820b046c07a40db8096036a01dc03b023a16cc082836d0ace07c444284d302ea01140a542558dbe11d2128cb010fa22b9a127ca9d0a7a2a5a126ca9b0a6e2a72122c5a30b4229fa0a9c2bd0e821cd4178846302a509060af8eeb1e92111a0c7c18f15d9088605083cd02f60abc11083a50f0e01fc2a0824c843300cc06c803706ce1fac12042178b72128410b86fa8263) (ReplayFast.packedGroup 6 0x1d8c3b286c71c8202ec0638e450dc632e200fc03b003d02ee17c86730ec6196472080c7083e38da01ec59f0076005c0038561013a1fac1d18373007a153c06284230176274c5ee811d17b1031e43a80c50bca238c72b80c70296069c1ce8a2f14620c64511403d813a1fac1d183730661007e4f581b3164d001e04e820f0226001c00f809d007a181c1b985bd02f20e8c0b183e7033a2ccc1cc8b35165224d45924113822605dc003801f013a0e8c1cc801706e6181c01e816307ce2ee443c8baf17560b7c1da8bb68227005c04e81631611001e04e800702c601343a740d5963614dc58c401f8076005c04e8153003d02ee25280d4807b15841b981330ece21c445283bf0176013401e86df1d99001e04e820f013a001c3038113000e05b41cc85bd02f202741d1803b06e61fac0b1856107ce048c7168e0b05de06740a8416d8226054e04e803b02c606745934113800e02743038017013a001c01d801f073202741d1801700760dcc3f581630ac20f9c0918d851c1638b41778bb717562ee443c83b4800f02741078006803f058c5d64007803e0274003803b0226058c0a9819d165d054e04e83a306e610c40b184a508460f9c1d5815302da06745cc416d833a2dcc0828ba682a716f42d084950bca239441c8153033a07f40b78b9a82a705ac59481051669044e1d18373094a108c06ac19d0295007e04e83a3000e005c01d801f013a0dcc211809d0746001c00b8373086212941f383ab02262c6460880d5179d044e0898b1f183a2fac45e8bd282271a4424a811302e22c3200fcb0f17ba03541b983e70189001e04e820f002e02741b9842310ea0e8c01d87eb02c6048c1f384a5003e05e40ce814b02a612c4003804d039e126c5d38b99173e04145b9415397222db45c98b8d0fba2d42003c399000e38ac1778151964a2cd41da8b3282972da45b08b63020a2d7200fc37308460e8c1f384a502c61fac00f814b06e60e8c0b187eb176e126c026891c829721d42f288e31cae031c0a584b1162e301c6068c0b17ca2f340bb87dc82970e640038d7f1c560bbc5db8bb9076a2eaa09ec3ad11dd03262578804818f2f745ef867f0189001625785b50d461f9c37587a90e2222343a983810e62001204ec017013a185200dc8eb06fa006a055c16b0cce09fa04ec01701b5021e58981610505016602c8bd5033a2d7a02cc1a9036a2c3a00bc7d9002d006e3ea85090c5605b200bc18102f6016400d80170872155c26785d1025e14ac52986590bee133c2ab84ff019100d616f834110a1006e00d8035018e021c04e849703662cfa04ec017136a02ac00b814a810f04f40d9809d027a05dc0638017006a022400d80590076054404380730ace1fd42ef8db4810f28a41e1837308161fd415d82cd0ef2021c1bf82a082a304f40638017006a022400d805902a2159c03985df0fce36d20a8c017036a291204ec13d0366005c00d809d04c104f60c08035018e04f424b81bd16f104f600b8035018e04f400d8059007627044dc848f073226fc33c89bd0fce1cf413d826b04da0cfc74489bb0d32078a09ec9cb092e2e4a063c01b018e04f40a881b3002e02aa0a8c13d018e005c0d9814b836a27fa09ec0c7002e26d409e88dd00b104f60de8b3c818f016446e80c6810f28dc0438a16818f031c0d98017006a022400d8059036a291403985670fce36d46d8853d096a1dba063c05911ba005c01a80890036016401d8201018e1f9c1358261037a1e8c5bc80a116d601c449383b705be347447c80fb91fe2d3a063c0170036272c00b83f500b21f9c39e826b04ee14f44df826d0e8d02ae20582cd13cd027620582cd13ed00d602c86a1003704f40d98e890066175473180c700362d645b980ab03022e0200dc0c7003604f474480330baa398c02c84db029600d459d8b37015603ea01ac39904e22d3404e8034829700cc2dc8b3f16a22db414f86b3043e02ac45b841116f1031e09e81bd018d04f62ea801b0b72005c02c8e891cc600cc0a581770736054c0a8813d1416287c0438a3e827b3a2401985d51cc6005c02c813d13f227f405588dd13fd04f624a8e890baa398c33584db02de1a440da813d1425054650186c1142e054451b415391ba09820a5c9cb139226d44e088d5136d04f62dc845b0419046e0da882c80933b9423084868037016422285d50b6205ec2cd84d3003607ec3c8804906fa121a024ce5b06fa0e1c7728465089100d60fe8b4e802f0fc402c85f3002e04640248035023623740da8c648237046400b8049006a01642f981b51d12046c09e83bb02de092446e8cc8827b2374645411b8302330201ac0590be62cec01a80f591ba2daa01ac05907623a2401a8b4d16da05bc1248b728093005c02c81f304b200d45ba88dd036a332a00bc059002e012407a88dd0d0e31ba07ac1b50d0e2d0a024c017009216ec08d82df076e01642b3839901ea05dc0da8e89027a0ed41b189270c3a1d2c424856711ba0724675413d89b61a1c2878c9481eb005c02c80f511ba1a1c5be40f5802e012408d839905be0c4402c856706823a2407a8057113a395c132874b03921a1c09e40f58d0e2d52024c01700921a1c640404980b2005c02480f503e60904107844b19d903d600b81b500931a1c5d04017823201640a582590066005c3a68153009206d411b82490b46)) (q (ReplayFast.packedGroup 6 0x162013c027008e021c0088e8902a1021e5d387d11701019e2218234808f144c008402f828e2d9a008c02f0022011c03387cd010206bc008802f008e019c3e682370f61020654481a316420f0c2348b3480cf009c0178011046e0202023c011078a11a40238899005f00443e5802f00ce056401382370f9a049c0ce8b3480cf00443e58159004e011c026cb33033a2eda023c237002100be25180118022009c2ec80b9005e1f4c3e6814b035e0fc4400402f8f0a06bc0dd8b808023009c00887d30fa206d40d4804707e22e9a008c7cb002200bc3e6804d0796016606b827c809b17cc008402f8022009c5c085f302a10046008818501b500462f185dd004e00bc3b58285179200ac1d98b1302ee011c2ec87ff073a087c1a9801100e609fc348886710ca2034291818308aa03c42c0801b067a021c16e87c500b100be01787cd009a0fc464d404d86a2009c01787cd00660fc40a980ed0d862e0c16f839d0232047a017c02719920d440138c9907662e0401987cb18e6087c1f88119047633cc390837d0f46139c0ff811c804f009c107804d005e0302026c25f004e20cc25e87cb004e083c030865111320b441b8867b06ee1c640758657104618840f040278f96013403385010bb203bc31f80950182009c05c4095809a1f2c0e6404d809a1f4404887cb0bc606ec0da8a89097a2cd4167837507ad013602680950f96139c1be85d9047602e204ac0a5098e097c02687cb01e61a8c1bb8b2b035e0252079c5010bb214ec20a801f15c629ec5678ae502ba2ada052c5010bb201342b7853b021e178c05284bd1bad02962fd80f303ed013602680a50d42205c28140a5822a012c12f84150a021784052816b165630f46108c3f02bb13340ae416b806601620aec0f9038e05aa079c0f301ee2dea05fc01f1ee602fa093cbb70f9a2ee205fcaa1011e302a052c4bd017e02943648485009a0ca208ecce50f9a339a076c7ed199103660168221007501261f8817b01b2140401685b5088a028c2ea8e890476245c4a2859b06fa13e4024900a81b30454016404f89861a8c3f38377165500b602787eb02aa00b400b8888809f005c016818501b100b600f8017005a013c16582371515013e00b80d91d12005c00f8039019e049c02780ed01b205741f8811c824f005c06c8e89002e007c076878502f205b40ae816f024e05c41dd818d032505c600b801f0072063c0b880d881db00b41678017003e025653881b5155500b60168017003e02540768039032a2a6454e8a9b049a29bc2dc81c9154212542f288e311ca12a472b88391546070421d8a93151e04842c58a9102d62a320e4c017003e065401c8095049a2a74016883314de2a6c060816d021e03e4254823d0fde2a8c1df83ef1bb622443c0874d1bbd065611b802d802e176405c8e89012a0fc400b801f0072013c0ae80ed005a047600f8039031e16e40bc8785086a049a027c18f0bb214ec29b81b5150100b600b802d091a0474027409591ba005c06c8095046e0fc400b801f02f21e1424a802c83272adc0da8a72831f2b9c0da8a8282e30ea400b801f02f2057421689171dca0444347817082f329fc0da8ae282e316e409383bb003e05e45758a7b15b21254359834902ee0e6c42a825b02e105e60da8179092a2a1a093c01f024e2bb20bcc1b504b905c601c801f02f206d4576813d15b21d340b84179951229e4312817185be0c9204ac0950f7602540b7c01707e203620aeca75036a2b1204ac8dd012a005c016804f891a00e406c80a3085a057448b402d809e00b204ac16f098e0252027c017003e05c40da804f155505c600b801f009e29c20b7c01f002e05bc0b88685091e14a20b8c171036a2b8c247844c82e329fc2478a7c82df005c0678039003e00b432d87f5086e00fc1278aa310ea0824448416d818200cc548402d802e033c01c801f01b200b40da844d027a191414d85e511c6395c216818e805b005c06c80cf0072007c5448a8314fa29ec2dd853d0bca238c72b842d0059054e3ab8c9b0766332a04ac6a50b6602542018745044a11bc3384151833a011a00bc007054a005a094c4d70251052e1f88b82827f00ac0034017802e036a040c193010104f601c8226824722642bb411d8fce1d6a089c13f07f1041e1c9813c81db156c00740cf803e091204fc09f043501e61c18078818f1fac30f40c185da086200ac2ed002902760768194811f113c060401f829a033a00bc351000f027446e8007002e007c0d3819d1369007e04e8163033a2c8a00bc017000e023c003809d002e058c5d44007800e007c00b81a703662c62003c01f000e005c4ee819d1385007e00380c7003e001c04e87eb06e60e8c028833081ff24343f7862f07f5007e00b801f0a86073a00fc01f000e031e04e8373002e08ac3f940c5820e069c0ce89c8803f007c00380c5013a1fac1d184670b6a1eb41b98e2d0076091c70582f5106a376a062c09d003e001c00b80c506e615843f583a30b3e17640e780ff094a108c2dc84cd018e179447288c509be1eb40f682f6818f126c24e81f1020e041451f40c58076091a05dc03d13a602360d98b0e807b069c0ce89b8803f167c003809d00760e8c3f5803d003e0fb471283c1018a0a441498a2e803f027400387eb08ce023430583a306e6005c01d828d003e153c17c86730eba) (ReplayFast.packedGroup 6 0xdc0198995003e16d41e183f50cba10ac02685d51162396c4da808b0a6500c600880070062256c4d94031858e26ec0088007004a10ac4d88105121d00be02c80110bb22e044de8017005a29ec05c806116be019c5b5885d16fa1c745a7867f125621bc0178b3d0a66022c01840678bb2004400b820a80b301640d381b9016a004c1308a8903022c8202cc01100b2017a030c011002e0364060405f8026272a02cc017002602045c140558a7e062200ac01f002a2a0a023c7eb008d014e1a3860c809b0e8c4ca89c3029e10fa025c4451ec9009e013803d8baa05ec20980c910fa049201dc12d0cd900e600889a30092028c5738031804e0342002c7e7095e0012009c01300620f4401c823b0dc100e6008813e8063004c00885d90172005c066402f802200c40164015802200e401280068027129c008802f0fb61eec009801f01ba0052009c013006600ac008803b000e2a440d3899e80271f6c1e2807907460bb401e804b002601342518a6f034e2652026c011005d004e17687db074601342bf8012809b012c1e2819d0082058c2188a8a8097218c00f403d842a108c2548fd10f72004c042877511da04e4485402f90c600b2008c02f0096004401e87d104c100f6017803d0096014c0d9804b007a00bc008804c80971f2c0a4802f009600440198614807b00f4017801111fd00f602a81bd009600cc02a803d005e06cc5894055812200bc008804b007a240c47f8032809b29343e68a4e800b0374351889b111a0014398846f0d1100fe3378962807b061401780110c2900be3e58059005e00fc01e813b009a0bec05f404d809a00f401f8059002206040d986d10189013601e803f005e016400887cb05f623ea01ec1a70022016401f8054805f0164026802f0f960524026803d009600cc046404d807a01640258011145e274c3e6803314620604114804c805f012c0d9802e80b31f2c0e2890d003e012c02f81dd00b2012c0c084271759017e02c890d00960044026818113a501663e581c5121a01640d3804c80b3069c0258011084e27aa01ec04b002200f2026c04b0022267c0478a2880970134008804b00b21f4c3e68257149d0136026804b00b2021c0d98059009a012c00888f480b3017c0dc805f00b206cc026804b150e1f34544405f80b201340258011081a06bc026804b002226b43e689ae80b301640d381b303020134025876880b301340258011030223ec02ac19d08190136033804b002209843e8804d03661f2c02a8b3d08821cc408186a50e8e19ec161846f0e25013602a804b0022019c13087a30dc218542ee85e10f96017c41281770736009407083a908821a9418081eb08720184394858700b2398c07c84cd009a138c46188cb02e6154c10e81830e8e01a429740558022019c47f809300aa012c008806704c21f440d98b7900e208b41cc87a30dc218542f185dd0f962d3c426821f077601ec2ea8e6316d60b7c2c1868f012a19ec1ba80b70ac202943d040b780221b841ba867b0c2a175473187cb014a09b43cc813107f5029600887cb0e621cec2378689013f12d41fd409580221d1a049c01100ce23fc025806700be004413087d100aa29140398177045a02241cc87a30dc218542ee85e100c2087c1dd85d51cc601340ff8173148e20dc43085030e7a159c0c1868f032236ca033c3a31066012c02a801f00221f2c2ec80950366024c07181d9007229d41e183bb15060b1c46e83eb14f21894540833f0baa0b7c37a8066812b015400f80110f96024c47b8998812700443e588f703021fca02ac7cb11362434008861501ba024c02a40058d92001203ec36108f207e203dc3990a060b5407a868f11e101562da85d5019202da006c00d00a9018600881e880bf004447989ca80b3004452387d114c901360088a410fa228ca025c7cb0292178c2ee803f012200443e5804b037a06cc1a983cb005618545c08b4f01122de45b581c3167a3bbc3dc82df07660e6410f869100e211cc688858280970244008804b0fa606d44e4404b807e02440088a4d14260d4c01589bd148a27fc00d80ab148d00fe015803e808310c401b403f8f9605240088091002b0e8c15384fb05ad004600a87cb02aa005400885d9046e048a008c0150302004401f8127033a2cd43e6804c80230054008820f0285004600a8011007e01043e581550d75010600a8011041e2434030801f00f62a7201fc0150c0e004402080fd007d01062518014804f16d40698445013e01f200ac041004e1f443e980150255009e00a8041004e20040d78052804f009c020801500a61a1c0254053810e1f345c1404b833a1daa020c02700820d4c01c4041804e1f2c144837d0ebe2254020888b0caa192c0b44041804e1f2c015805e804f005400887bd07e2014a00ac01506b61f2c013804b0071009e04880410fa200440134041802a00441ad813d002a1f2c025801500221f2c0208b7d0efa06745f9404b808215843728871026622943b386790c66095200ac04b002a045401c404b81b61a1c00ac1150022024400a87d1004f06d45d040158022014c008809119b2007c128825f002202443e58c9519da0eec3d18015195a31bc10f842d04762df4662837d009607fc2738c3e80231f2c0088211004d011e1e082b902aa077c1f7838106ba1e3a013c0270fa61f3402380111d12))) (q (q (ReplayFast.packedGroup 6 0x1fc07a8b0b1686040c539810f01ee0e8459d80c7167a0d1c3e78dd506be2c8a081c56b00fd03f603f83f3167a040c4da80fd036e29ca081c0f507e22c2a07ec0f51616084c03f40f580fe1fa407e8b3d00fe03d4539856b080e06944da409d813a166a07ec0f514e60f8403f40fb8a962cf207ac07f03422cf43fb819f136a055459140f39672008403f40ed88f601fa016c02d057603cc07683e3002503b607683c10b8903ce3f5839f01da22d2078c39d061e090a076c2bb07ca0d9c009402f80c20664017402d805a0b3407682cb0566036c077c7eb001503b615980ed0596031c4e88b0d0b8e152c0d5856b151d03b63f884ed0b8e0b2c159854b01da26dc0cb856b133903b60cf856b000d03ae3e5800b00ae1f3c06a408185320a4404040e1879204d416d4097807206c4030400f812e003c5ee80e1018e32c2070c00f17ba025c070895715ad03860d68b66801f2d9c0cb8ad7033632c404b819909fa28ba003c007001d002e003800a81bf001c3f240dd800e28f206dc007143903660038c5c81af001c56540d5800e29a2069c007149503460038a5a819f001c5b840cb800e331a064c00714c103160038ce28183001c5ce40bf800e2c7205ec00713c102ee0038ae88173001c66d40b7800e335a052c00719dd028e0038a2c8143001c56a409b800e32ba04bc007197902560038ade8127001c5824091800e2c0a047c007150902360038af0810f001c5044085800e31f2041c00718e102060038c8280ff001c5a2407b800e2dfa03cc007174901de0038b8680d7001c5c74067800e2d92032c007138d01860038b3080bf001c4d5405b800e325a02cc00719e1015e0038a6a80ab001c52b4053800e292c51e8341145900ee23c803a806b1a9401a867b05861f9c46d404d800e325c0d88b56808f001c5b881b1198d0116003852c806b014c05a80470c7610e43dc86430586013402483750cf600d43f38007016a011c21c8049198e1d340268caf16fe19ec1ba8055017a015c3cf85670ada011433b8ce301f236ea02bc0570ee6110202bc67b06ea0b0c40c86c70e3201ac3894055800e02d402384390092331c3a6804d058619ec0038caf16fe1a6c35281eb07521104129871319c61cc404180f90d8e04346e84035800e1ee40d88b7116ca1d341a080350f960f7470e86a508821c7c3638712806b001c01a817d02220a540af83cd16ad014e1c382230cd1013e003823e809b0754023860f06d21cfc42d81fa8093001c5d281b119e1011e3f587088083001c4844009800e002201fc28f09dd00de01b80070b3100f600386f08073001c6204037800e292c504828f143900ce003862280630dd404d402f800e2ed2016c0071859009600389f2803f1fac0094017800e0bb43aa40158faa0042009c00704710046003800b1495001e0088015036a06a40dd8007002e00b400983b114de007c44e8e5700ee24da00fc015036a06ec00381a914de005c00f8a830e3a29d40308a770cba014c53c8011005a0f4c02b810703260a5c0188a868027001c00a81bb036a004c544401f8022005c003801507a6176402480b8802f001c2178014800f00540088017000e0f4c47f4007803e00dc0198015037a004400b8007004a10ac0da80390d4a1f9c18081030882161c3988e6313760894237803f02f9007e00a81bd0022005c0038025085606d41e9803907ea26dc4e4802f003d00e60088017002a06f40da805e806f0054008801707a61852018c4c300fe0b24032816501be025c065402f8b7200440f74015802a00bc01881af002200dc01c871d0092011c0c740398bb2131405c4037802a00bc0188039046e004400a81af005e00c401b80398062176402680b8806f00b40d98038806306bc370803707860e8c3f583eb06e21fe2017c011000e00bc0188011002e001c2ec8033019a081405d402f8022001c017803192b2004400b88fe805f00bc0c08011002e1c54003402f802a06cc0088017000e009421585a30026176413080cd142600bc0f587e7148e0c0422080f9099a14dc2c3872909c6398c4618313023500be00980150022005c13081b3000e009421585a3149a19fc49388c5005e291446c805b148e1ca407c818a805f004c00a8011002e09840d98a4d0cfe24b42a68007004a10ac2dc85a3092a179429e801f8ede01443a34015803e00542ec802f1dba3b7c1e1823d059a2102017c0150022001c2078011000e00bc00f80150bb2183c05a8031007a2de2018c01f016a00440038025087201642ec860f0b76004c2d084970bca238c2ea8e571cc60282017c01f016a009421c80150a6e07ac13c4015803e016401780311dbe3a240dc8a8714ea14c434780150b6a15e200ac0b500220054067821711ba0152018c181016a0314018813707820102018c1a7016a0044003802516361c0446e875101aa085a017c01f016a00445c086e1000e00c401780fa8063168420a88d916f100be00f80590a621a3c05a80110dc2001c01284390752085c29b8ee504f1007e0178011006224343f7801f005a26542048006806300bc00889bd009e00b2017c059005e00c411b8011002e1764026c163024500c601880371d1200c401b8995139200444db80330cfe1acc495886f009a26ec42e842b004a02640458272809b27244db867f125621bc49388c50062) (ReplayFast.packedGroup 6 0x1b6c23d8009000a007433d87031176014200fc7890ee20dfc1be8338803b1b6c23d8005058e1f9c00e847b0db600140178009003e000200ec0310db611ec00286ff11761a7c34a84790d4a1a8c00480250fce0d843cc8731003a000404480231096050401b8da11b4e36946ce8da31b3e00a420f86e880631b6c23d80050dfe22ec048401f803e1ea2012c025005f1cec4ae40258dfa1f9c36d890b014e1ea40048001000a007e2c3804a803b1cec46b401b80ee16bc3f4801d00362c5406381571035006e03b85af0fd20cec00d401d862a01da00dca7d003606845bb401b80ee005e2d780ed003a073a003c1a1035a26c2001c3a30ff50006000801b002e000c4ad80248007005c00180dd00360004069802b00ae001c007804f003e028c009842b02fa0a5c054401f86da009439f8108802f039400083c3002e20c40514017805e005a001c00301ca1f8c00040038002006c32d8003003d006e00d8031007a00b445d403d8062036c00d80010c7a0392018c00100361c1402b808b000e003c043821f05260b1c069804f12aa244c072401b81ba019404380070062028c000800f02ee004c744842b01b61f7402b83530036034405580c880630374003800f010e0004032841d01a6039401887d900ad00c6018839d02ee022c05487cf053a087c35983190876255444e892b03a63c32018c3ab075a0ecc1db80d3005a015c3f081be800f001c017c0e50fea23dc012400780021b6c3f1800480030194071802f0062033400386db058e0002003c0d10072021c03980570b5202f40078691003e0dcc003839d077a1e8c0bb821f0526099c07882dd060500e62078205003d00c607184a3019900be066890d0276007a003c0db005a2162002c00f00e20004002808f000e24340d880ba8043008404d839700cd00861c9839b00f500160078001000a025c3f783a306e61de40174005801e00844868001016a0012010c37500420004007822b0c1d008e05a808480430004007803106ea008c0bf87e700a6008401e8e89009a00d433d8038807b02e40d8806a80631f9c39f803103961f1408081668073011c02483b70f4602d421c804505be00f403d80830072031201ec2df01fa02d4044874d076e1e8c0d8803d068203cc6858dab043e00fc09881e50d1e1ac404f871080a70dd433d827a80470e8c16688ae800301c400780010012017c004842700490006004807100be003c00480dd0fce000419f818700a5000600480d30fce01941cb8177075a03340e880a305be00041d486a5088203a4190872900ae03243d180f9016621dc43d888f101a08740b0806904a60b0c012400180121f9c00080c90e7a159c01880248003002404380d30fce074405182df00ca0e5c0bb83ad0b4e03e403a87290e761cc405980af10ee21ec02b84890a4e20343d18161111e008c119821d043e08c435180db0162118c21c80c30cfa13343a6889703b6184c27180010a0a19646fd4075801201940e880a301f2021c3f3889b0112008c0128375006209b403a8d9680e30534038809180120392045c5bf0121021607e8023010901c600787ef00e2022c0074091802610aa045c3a30012022c05e83c307da0b34012408b874606ac05f83c307da0b340304071829a061400480e2809f0024075400f8012003c0278009001e002c1e980a480db1f54005404b9dba398c30740278b5e0022011c02301a201cc032402380e201b403540138026008c056806b004e03ea011c013016a008c01085d102f605dc07281ab1d12197404c83c30746001c05080d7012a022c2da80270b820e6c06f82df00960244049859705321acc3d1821d01cd03fe36d80ee81fb01bc038807e815b004c05680fb80423b740778012815b004c010844f000e06ac056807b07860e8c3a48060815b00842278007036e004e00480650042017c0118013035a034a009c7eb11ba004c08980fe81533a2406d40238012008a049c0790356024a011c41d01ca008631d8023025e15840ba80a90f2204a405688fd0c6e0df40104039873605dc10f806d111e20dc0b04023825e1584343830d06ea00e4011834d00a3025c01240398ef61584097863b00720d3c2f8858908e2122a01cc63706fa158431d87750efe1dec3ac837501621a1c097830d00721b642454039849611c423e802500161c4438c847f05a50056028803880230024072801100121b6c00a40118012034c14f86db00221f2c02c80fb016218ec32e812f00b6022c065821f0d6614cc45b886b0af60d8c275809a81f7016400480d3053e1b6c00887cb087216fc03d817701f6026c744805b0d66250c3ee808b0c86032a07dc00901a601ec036839d00b216fc36d80110f9603ec744805a81f71cfc1d3805904e2169418280b881ab0c540044021855a0ff4730828a801f272406a800f13c60084280801d149a255c0d689ac80430084215400f81f6035400783e1135903ee0c28f10801f003c0d08a4c801f0084215800f11ba03543f883f314da0e8c53183a1045e28fa010c8e901a9003e007802101a902963f487eb014903de00484bb0b9603d62d7857281db1fa40f3407f80fe03b407a8b0b0b9603ec079c07f062a03cc53981b7136903ce07a8b0b12ae01fa076c0ed0fd201fa076c07f01ea2c2c2e5815b00fe15645a080ed168e03cc17680fd1692)) (q (ReplayFast.packedGroup 5 0x5ec007c0090289001e0038018800b006c007801080030014000402b81ea0002014c0630001009e08b8000804b080c0004023814e0002010c4bf0001007e2b18000803b1564000401b8b8e000200bc5cb00010056256800080271fa400040118bda0002007c5af0001002e2d68000801315ac00040038ad2000600d801d01de009405a8001109e016a000c0b5019a00041e8801f001e009401180bb002a005a000c0250012032c007801102f6000c176800102ee008400580b500da016400985d5003e1b1424c8855017208742da8445013a23b200fc00f004a00441d4800b00b20024065817b0006000400f80b50026175436281c10b7e249c35b88390d1e3b94062816100d201bc13180b88007000c012800b0fd6026a012c1b10001008e0d580008023004404140098fc60b1c04840058b5a17e2000c0090002001403f802901ca03340018067005600a40118025019d008e03c802900f6009c002807f00c200d400f802c800b00240008005019e008c01480258baa012a011c0290c1d0016014807b06220014011829d000600240338001004a01e40be80c10026183a016c17d00260302014c01d001203bc00040278c1e255c744801d004e00e4019800f0532016a013c00f01020a7c06c4017893e005a012c01d00d9001e7a1800713ae065c4de40038012000a011c6db003f1f2c005801b80120002001c0010006006c20e8edc8037038c001c01b0fc6000c00d83a70e7e0db40e583090202010c3b0401b8002033400f82c70199000e000801b06da004c0668039003e04cc1df8121066a000c10382d6803f03fc002401b8002096405880cd06ca00b442c8040802f005c011863117da02dc4ab8017103602d401180170c62007c5f64017802e073c00d8025011a06ac11b8054804b0f8400480550fd6002c36d83a302160012011c1cf01ee008c0e789571ccd008e00480550362006a00fc0f71485007600e86db08f6001200ec47b058e0024066801d001203941b086950d3e0f24096803b050e198c0fa8050803b1f9c00e802508be196c0188300803b008c00e87e7057a002401384c9014e1ebc388878b003d009616387e7004a1ebc2d78030804b00bc3f38029006e1cec309801d004a1c44011837f06fa0e8c01e84b901c900f623c836100fa0cdc0fa82d2806f1f9c05387a9121600c62c3804b000100be01785af0002161c163804a805f00743f3872d0f5d00963f38029004619d4337867b0c260b1c01240298e620ba42c487a8804b0e3c16940238fce007445d87130cf6008c0048050804700743f387130cde19d42d780a70f5e1cc43c483810c261a342c885ec803b) (q (ReplayFast.packedGroup 2 0x10041fe8021004e002c00b845d0c2e0f347ba80248003001c001801f055a0ff407080290001001e006800901aa001a008c01d003e10a2006c0d5084a000c004805d057e0034001801080371e340114019803600aa007c477001e004600f802707f9003e00f83fd08021814793801d00223fdc00b800e8023) (ReplayFast.packedGroup 1 0x13000a006400f80031232006c001801f000200541fe40018006001c000800f1fa1000600f8009003a000c00380010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30648 : (runProg 6 (evenMask 217) (s30648,get4 s30648 0) p30648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h68 h78 h80 h98 h103 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30648 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3324,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z4803,Z988,Z988⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5272,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2506 113),Z7541,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),Z3575,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1195,(R Z4914 u78 78),Z1195,Z1195⟩,⟨(R u103 Z2024 103),Z5498,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u49 Z2682 49)⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,⟨Z1348,Z5046,Z1348,Z1348⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,Z2872⟩,⟨⟨(R u16 Z682 16),(R Z4298 u20 20),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1486 93),(R Z5144 u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2309 45),Z6630,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3088 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z4825,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R Z5316 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2549 113),Z7666,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z334,Z3617,Z334,Z334⟩,⟨Z1221,Z4933,Z1221,Z1221⟩,⟨Z2050,Z5577,Z2050,Z2050⟩,Z2773⟩,⟨⟨Z536,Z3875,Z536,Z536⟩,⟨Z1382,(R Z5072 u78 78),Z1382,Z1382⟩,⟨Z2232,Z6114,Z2232,Z2232⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z783 16),Z4739,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1528 93),(R Z5182 u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6973,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3104 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3458,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1117,Z4848,Z1117,Z1117⟩,⟨(R u68 Z1863 68),(R Z5368 u20 20),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u49 Z2587 49),Z7822,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z363,Z3696,Z363,Z363⟩,⟨Z1239,Z4966,Z1239,Z1239⟩,⟨Z2071,Z5654,Z2071,Z2071⟩,(R u103 Z2819 103)⟩,⟨⟨Z559,Z3994,Z559,Z559⟩,⟨Z1414,(R Z5095 u78 78),Z1414,Z1414⟩,⟨Z2251,Z6350,Z2251,Z2251⟩,(R u124 Z2987 124)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5216,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2395 45),Z7151,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3527,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1158,Z4884,Z1158,Z1158⟩,⟨(R u98 Z1962 98),Z5432,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2628⟩,⟨⟨Z406,Z3756,Z406,Z406⟩,⟨(R u93 Z1281 93),Z5002,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u34 34),Z5732,(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z2845⟩,⟨⟨(R u16 Z584 16),(R Z4134 u78 78),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u124 Z1449 124),(R Z5120 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2278 124),Z6466,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3032 124)⟩,⟨⟨(R Z934 u66 66),Z4779,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1641,Z5247,Z1641,Z1641⟩,⟨(R u16 Z2454 16),Z7312,(R u16 Z2454 16),(R u16 Z2454 16)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3333,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1022,Z4808,Z1022,Z1022⟩,⟨(R Z1787 u39 39),Z5280,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),Z7545,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z299 u66 66) u78 78),Z3582,(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨Z1199,(R Z4920 u78 78),Z1199,Z1199⟩,⟨(R u103 Z2028 103),Z5510,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u113 Z2719 113)⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z3830,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨Z1356,(R (R Z5057 u20 20) u78 78),Z1356,Z1356⟩,⟨Z2209,Z6054,Z2209,Z2209⟩,Z2877⟩,⟨⟨Z750,Z4334,Z750,Z750⟩,⟨(R u93 Z1491 93),(R Z5156 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),Z6662,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3092 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),Z4829,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z5329 u20 20),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u113 Z2553 113),Z7704,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3642,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1227 u20 20),(R Z4940 u20 20),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2056,Z5599,Z2056,Z2056⟩,(R u126 Z2777 126)⟩,⟨⟨Z542,Z3883,Z542,Z542⟩,⟨Z1394,(R (R Z5076 u20 20) u78 78),Z1394,Z1394⟩,⟨Z2236,Z6138,Z2236,Z2236⟩,Z2946⟩,⟨⟨(R u16 Z787 16),Z4745,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5193 u20 20),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2338 45),Z6981,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3472,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨Z1133,Z4853,Z1133,Z1133⟩,⟨(R u109 Z1906 109),(R Z5378 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),Z7844,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3713,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1243,Z4973,Z1243,Z1243⟩,⟨Z2076,Z5659,Z2076,Z2076⟩,(R u103 Z2823 103)⟩,⟨⟨Z563,Z4030,Z563,Z563⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z5101 u78 78),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2260,Z6378,Z2260,Z2260⟩,(R u126 Z2991 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4764 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1591 93),Z5224,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),Z7219,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z247,Z3536,Z247,Z247⟩,⟨Z1169,Z4894,Z1169,Z1169⟩,⟨(R u98 Z1968 98),Z5454,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z5007,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u34 34),Z5738,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z2851⟩,⟨⟨(R u68 Z599 68),(R Z4190 u20 20),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1453,(R Z5126 u78 78),Z1453,Z1453⟩,⟨(R u124 Z2285 124),Z6482,(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3037⟩,⟨⟨(R Z959 u20 20),(R Z4785 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1654,Z5253,Z1654,Z1654⟩,⟨Z2482,Z7352,Z2482,Z2482⟩,(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1029 68),Z4814,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u103 Z1796 103),Z5294,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2517 113),Z7576,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3591,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1204,Z4924,Z1204,Z1204⟩,⟨Z2042,Z5533,Z2042,Z2042⟩,Z2750⟩,⟨⟨Z512,Z3852,Z512,Z512⟩,⟨Z1360,(R Z5061 u78 78),Z1360,Z1360⟩,⟨Z2217,Z6071,Z2217,Z2217⟩,Z2887⟩,⟨⟨(R Z773 u80 80),Z4534,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5161 u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2319 109),Z6681,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3427,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z4837,Z1101,Z1101⟩,⟨(R u68 Z1854 68),(R Z5342 u20 20),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2557 113),Z7726,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3649,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1231,(R Z4947 u20 20),Z1231,Z1231⟩,⟨(R u103 Z2060 103),Z5604,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2787⟩,⟨⟨Z547,Z3935,Z547,Z547⟩,⟨Z1403,(R (R Z5083 u20 20) u78 78),Z1403,Z1403⟩,⟨Z2240,Z6186,Z2240,Z2240⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨(R u16 Z791 16),(R Z4751 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1557 29),(R Z5197 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z7015,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3493,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1144,Z4859,Z1144,Z1144⟩,⟨Z1940,(R Z5403 u20 20),Z1940,Z1940⟩,(R u113 Z2605 113)⟩,⟨⟨(R u68 Z385 68),Z3722,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1247,Z4981,Z1247,Z1247⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u103 Z2830 103)⟩,⟨⟨Z568,Z4062,Z568,Z568⟩,⟨Z1440,(R Z5106 u78 78),Z1440,Z1440⟩,⟨(R Z2268 u60 60),Z6418,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3022 u60 60)⟩,⟨⟨(R Z906 u20 20),Z4770,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1595 93),Z5230,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2421 109),Z7236,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3274⟩⟩,⟨⟨⟨Z263,Z3545,Z263,Z263⟩,⟨Z1177,(R (R Z4905 u20 20) u78 78),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z5459,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2660⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨Z1310,Z5016,Z1310,Z1310⟩,⟨(R u98 Z2173 98),Z5746,(R u98 Z2173 98),(R u98 Z2173 98)⟩,Z2858⟩,⟨⟨(R u68 Z606 68),Z4214,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u124 Z1457 124),(R Z5133 u78 78),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2297 45),Z6570,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3080 124)⟩,⟨⟨Z968,(R Z4793 u20 20),Z968,Z968⟩,⟨(R Z1658 u80 80),Z5261,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2486 u80 80),Z7504,(R Z2486 u80 80),(R Z2486 u80 80)⟩,(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u68 Z1035 68),Z4819,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R Z1815 u97 97),Z5303,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2524 49),Z7635,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z329,Z3596,Z329,Z329⟩,⟨Z1211,Z4928,Z1211,Z1211⟩,⟨Z2046,Z5538,Z2046,Z2046⟩,Z2764⟩,⟨⟨Z522,Z3857,Z522,Z522⟩,⟨Z1369,(R Z5066 u78 78),Z1369,Z1369⟩,⟨Z2223,Z6082,Z2223,Z2223⟩,Z2891⟩,⟨⟨(R u16 Z779 16),(R Z4735 u20 20),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1505 29),(R Z5174 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),Z6909,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3452,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1109,Z4842,Z1109,Z1109⟩,⟨(R u98 Z1858 98),(R Z5362 u20 20),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u49 Z2577 49),Z7789,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z356,Z3677,Z356,Z356⟩,⟨Z1235,Z4956,Z1235,Z1235⟩,⟨(R u103 Z2064 103),Z5613,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2815⟩,⟨⟨Z554,(R Z3978 u78 78),Z554,Z554⟩,⟨Z1409,(R Z5089 u78 78),Z1409,Z1409⟩,⟨Z2244,Z6246,Z2244,Z2244⟩,(R u126 Z2979 126)⟩,⟨⟨(R u16 Z795 16),(R Z4755 u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u29 Z1567 29),(R Z5207 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2383 45),Z7045,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3233⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z3501,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1148,Z4864,Z1148,Z1148⟩,⟨(R u98 Z1951 98),(R Z5411 u20 20),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u113 Z2615 113)⟩,⟨⟨(R u68 Z392 68),Z3729,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1251,Z4991,Z1251,Z1251⟩,⟨(R Z2133 u97 97),Z5719,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z2835⟩,⟨⟨Z575,Z4102,Z575,Z575⟩,⟨Z1444,(R Z5111 u78 78),Z1444,Z1444⟩,⟨(R u124 Z2274 124),Z6450,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3028 124)⟩,⟨⟨Z927,Z4774,Z927,Z927⟩,⟨Z1624,Z5241,Z1624,Z1624⟩,⟨Z2435,Z7271,Z2435,Z2435⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z270,Z3566,Z270,Z270⟩,⟨Z1184,(R Z4909 u78 78),Z1184,Z1184⟩,⟨(R u103 Z2020 103),Z5468,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u124 Z2671 124)⟩,⟨⟨Z478,Z3811,Z478,Z478⟩,⟨Z1323,Z5025,Z1323,Z1323⟩,⟨(R u98 Z2179 98),Z5807,(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z2867⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4258 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),(R Z5139 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z6598,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3084 124)⟩,⟨⟨Z980,Z4799,Z980,Z980⟩,⟨(R u98 Z1752 98),Z5267,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u49 Z2492 49),Z7531,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1018 68),Z4804,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z5273,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2507 113),Z7542,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z3578,(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1196,(R Z4915 u78 78),Z1196,Z1196⟩,⟨(R u103 Z2025 103),Z5499,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z489,Z3826,Z489,Z489⟩,⟨Z1349,Z5047,Z1349,Z1349⟩,⟨Z2197,Z6030,Z2197,Z2197⟩,Z2873⟩,⟨⟨Z696,Z4314,Z696,Z696⟩,⟨(R u93 Z1487 93),(R Z5147 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2310 45),Z6634,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3388,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),Z4826,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R Z5317 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z7671,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3618,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1222 u20 20),Z4936,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2052 u39 39),Z5580,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u126 Z2774 126)⟩,⟨⟨Z537,Z3880,Z537,Z537⟩,⟨Z1383,(R (R Z5073 u20 20) u78 78),Z1383,Z1383⟩,⟨Z2233,Z6118,Z2233,Z2233⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z784 16),Z4740,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5183 u78 78),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2333 45),Z6974,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3462,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1119,Z4849,Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R Z5375 u20 20),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u49 Z2588 49),Z7825,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z367 16),Z3707,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1240,Z4967,Z1240,Z1240⟩,⟨Z2072,Z5656,Z2072,Z2072⟩,Z2820⟩,⟨⟨Z560,Z4006,Z560,Z560⟩,⟨Z1416,(R Z5096 u78 78),Z1416,Z1416⟩,⟨Z2253,Z6354,Z2253,Z2253⟩,(R u124 Z2988 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5217,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z7165,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3528,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z4885,Z1160,Z1160⟩,⟨(R u98 Z1963 98),Z5438,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R Z2649 u60 60)⟩,⟨⟨(R u1 Z408 1),Z3758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5003,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,Z2846⟩,⟨⟨(R u68 Z593 68),(R Z4146 u78 78),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1450,(R Z5121 u78 78),Z1450,Z1450⟩,⟨(R u124 Z2280 124),Z6470,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3033 124)⟩,⟨⟨Z936,Z4780,Z936,Z936⟩,⟨Z1647,Z5248,Z1647,Z1647⟩,⟨(R u16 Z2455 16),Z7320,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3335,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1023 68),Z4809,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R Z1788 u39 39),Z5281,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z7551,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z300,Z3585,Z300,Z300⟩,⟨Z1200,(R Z4921 u20 20),Z1200,Z1200⟩,⟨(R u103 Z2029 103),Z5521,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z509 u66 66),Z3843,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1357,(R Z5058 u78 78),Z1357,Z1357⟩,⟨Z2210,Z6057,Z2210,Z2210⟩,Z2879⟩,⟨⟨Z768,Z4354,Z768,Z768⟩,⟨(R u93 Z1493 93),(R Z5158 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6670,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1091,Z4831,Z1091,Z1091⟩,⟨(R u68 Z1851 68),(R Z5330 u20 20),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7711,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z343,Z3644,Z343,Z343⟩,⟨Z1228,(R Z4941 u20 20),Z1228,Z1228⟩,⟨(R u103 Z2057 103),Z5601,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u126 Z2778 126)⟩,⟨⟨Z543,Z3884,Z543,Z543⟩,⟨Z1395,(R (R Z5077 u20 20) u78 78),Z1395,Z1395⟩,⟨Z2237,Z6146,Z2237,Z2237⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R u16 Z788 16),Z4746,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1553,(R Z5194 u20 20),Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6990,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3488,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1134,Z4854,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5385 u20 20),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2602 113),Z7846,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z376 u4 4),Z3715,(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1244,Z4974,Z1244,Z1244⟩,⟨Z2082,Z5662,Z2082,Z2082⟩,(R u103 Z2827 103)⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5102 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2265 u60 60),Z6382,(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5225,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),Z7227,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3264⟩⟩,⟨⟨⟨Z255,Z3538,Z255,Z255⟩,⟨Z1170,Z4897,Z1170,Z1170⟩,⟨(R u98 Z1969 98),Z5455,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,Z5008,Z1304,Z1304⟩,⟨(R u98 Z2164 98),Z5739,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z2853⟩,⟨⟨(R u68 Z600 68),Z4194,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u124 Z1454 124),(R Z5127 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2287 124),Z6486,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3042⟩,⟨⟨(R Z960 u20 20),(R Z4786 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1655 u80 80),Z5254,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2483 u80 80),Z7390,(R Z2483 u80 80),(R Z2483 u80 80)⟩,(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1031 68),Z4815,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u103 Z1797 103),Z5298,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7587,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3593,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1205,Z4925,Z1205,Z1205⟩,⟨Z2043,Z5535,Z2043,Z2043⟩,(R Z2755 u62 62)⟩,⟨⟨Z513,Z3854,Z513,Z513⟩,⟨Z1362,(R Z5062 u78 78),Z1362,Z1362⟩,⟨Z2219,Z6074,Z2219,Z2219⟩,Z2888⟩,⟨⟨(R Z774 u80 80),Z4674,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1501 29),(R Z5164 u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3428,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1105,Z4838,Z1105,Z1105⟩,⟨(R u98 Z1855 98),(R Z5347 u20 20),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7729,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z347,Z3651,Z347,Z347⟩,⟨Z1232,(R Z4951 u20 20),Z1232,Z1232⟩,⟨(R u103 Z2061 103),Z5607,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2796⟩,⟨⟨Z548,Z3973,Z548,Z548⟩,⟨Z1406,(R (R Z5084 u20 20) u78 78),Z1406,Z1406⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,(R u124 Z2975 124)⟩,⟨⟨(R u16 Z792 16),(R (R Z4752 u20 20) u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1564 29),(R Z5198 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7019,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R Z188 u66 66) 68),Z3495,(R u68 (R Z188 u66 66) 68),(R u68 (R Z188 u66 66) 68)⟩,⟨Z1145,Z4861,Z1145,Z1145⟩,⟨(R Z1947 u34 34),(R Z5404 u20 20),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u68 Z386 68),Z3724,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1248,Z4984,Z1248,Z1248⟩,⟨(R u109 Z2116 109),Z5710,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2831⟩,⟨⟨Z569,Z4066,Z569,Z569⟩,⟨Z1441,(R Z5108 u78 78),Z1441,Z1441⟩,⟨Z2269,Z6426,Z2269,Z2269⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z907 u20 20),Z4771,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1606,Z5231,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7240,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3284⟩⟩,⟨⟨⟨Z267,Z3547,Z267,Z267⟩,⟨Z1179,(R Z4906 u78 78),Z1179,Z1179⟩,⟨(R u103 Z2013 103),Z5460,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z2663 124)⟩,⟨⟨Z471,Z3797,Z471,Z471⟩,⟨Z1315,Z5017,Z1315,Z1315⟩,⟨(R u98 Z2176 98),Z5749,(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z2859⟩,⟨⟨(R u68 Z611 68),Z4215,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u124 Z1458 124),(R Z5134 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2298 45),Z6574,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3081 124)⟩,⟨⟨Z969,(R Z4794 u20 20),Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2487 u80 80),Z7509,(R Z2487 u80 80),(R Z2487 u80 80)⟩,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,Z4820,Z1037,Z1037⟩,⟨Z1818,Z5306,Z1818,Z1818⟩,⟨(R u49 Z2526 49),Z7640,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3613,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1215,Z4930,Z1215,Z1215⟩,⟨Z2047,Z5541,Z2047,Z2047⟩,(R u126 Z2768 126)⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨Z1370,(R Z5067 u78 78),Z1370,Z1370⟩,⟨Z2224,Z6086,Z2224,Z2224⟩,Z2892⟩,⟨⟨(R u16 Z780 16),Z4736,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1506 29),(R Z5177 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6951,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u124 Z3101 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3454,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,Z4843,Z1111,Z1111⟩,⟨(R u98 (R u68 Z1859 68) 98),(R Z5363 u20 20),(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R u49 Z2578 49),Z7802,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z357,Z3689,Z357,Z357⟩,⟨Z1236,Z4960,Z1236,Z1236⟩,⟨(R u103 Z2065 103),Z5620,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z555,Z3982,Z555,Z555⟩,⟨Z1410,(R Z5090 u78 78),Z1410,Z1410⟩,⟨Z2246,Z6266,Z2246,Z2246⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨(R u16 Z796 16),(R Z4756 u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1568 29),Z5208,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z7051,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3234⟩⟩,⟨⟨⟨(R u68 Z192 68),Z3503,(R u68 Z192 68),(R u68 Z192 68)⟩,⟨Z1149,Z4871,Z1149,Z1149⟩,⟨(R u98 Z1956 98),Z5420,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u113 Z2616 113)⟩,⟨⟨Z395,Z3730,Z395,Z395⟩,⟨Z1252,Z4992,Z1252,Z1252⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,Z2840⟩,⟨⟨(R u16 Z577 16),(R Z4122 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,(R Z5114 u78 78),Z1445,Z1445⟩,⟨Z2275,Z6451,Z2275,Z2275⟩,(R u124 Z3029 124)⟩,⟨⟨Z931,Z4775,Z931,Z931⟩,⟨(R u16 Z1625 16),Z5242,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2442 16),Z7277,(R u16 Z2442 16),(R u16 Z2442 16)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z276,Z3569,Z276,Z276⟩,⟨Z1190,(R Z4910 u78 78),Z1190,Z1190⟩,⟨(R u103 Z2021 103),Z5469,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 Z2672 124)⟩,⟨⟨Z480,Z3821,Z480,Z480⟩,⟨Z1327,Z5037,Z1327,Z1327⟩,⟨(R u98 Z2180 98),Z5810,(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z2868⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4270 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5141 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2305 45),Z6610,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u124 Z3085 124)⟩,⟨⟨Z983,Z4800,Z983,Z983⟩,⟨(R u98 (R Z1759 u97 97) 98),Z5268,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2493 49),Z7534,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1019,Z4806,Z1019,Z1019⟩,⟨Z1765,Z5276,Z1765,Z1765⟩,⟨(R u113 Z2508 113),Z7543,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3579,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1197,(R Z4916 u78 78),Z1197,Z1197⟩,⟨(R u103 Z2026 103),Z5502,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z501,Z3827,Z501,Z501⟩,⟨Z1354,Z5050,Z1354,Z1354⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,Z2875⟩,⟨⟨Z724,Z4318,Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5151 u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),Z6649,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3390,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),Z4827,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1846 98),(R Z5322 u20 20),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7672,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3619,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1224 u20 20),(R Z4938 u20 20),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R Z2053 u39 39),Z5588,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u126 Z2775 126)⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,⟨Z1386,(R (R Z5074 u20 20) u78 78),Z1386,Z1386⟩,⟨Z2234,Z6122,Z2234,Z2234⟩,(R u113 Z2939 113)⟩,⟨⟨(R u16 Z785 16),Z4741,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1531 93),(R Z5186 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2334 45),Z6976,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3467,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1120,Z4850,Z1120,Z1120⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5376 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z7829,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u16 Z368 16),Z3708,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1241,Z4968,Z1241,Z1241⟩,⟨Z2073,Z5657,Z2073,Z2073⟩,(R u103 Z2821 103)⟩,⟨⟨Z561,Z4010,Z561,Z561⟩,⟨Z1419,(R Z5097 u78 78),Z1419,Z1419⟩,⟨Z2255,Z6366,Z2255,Z2255⟩,(R u126 Z2989 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4762 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1583 93),Z5218,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),Z7203,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3531,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1161,Z4888,Z1161,Z1161⟩,⟨Z1966,Z5443,Z1966,Z1966⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),Z5005,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u34 34),Z5734,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z2847⟩,⟨⟨Z594,(R Z4150 u78 78),Z594,Z594⟩,⟨Z1451,(R Z5122 u78 78),Z1451,Z1451⟩,⟨(R u124 Z2282 124),Z6474,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z957 u20 20),Z4783,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1650,Z5249,Z1650,Z1650⟩,⟨Z2456,Z7332,Z2456,Z2456⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1025 68),Z4812,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨Z1789,Z5284,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z7559,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z308,Z3586,Z308,Z308⟩,⟨Z1201,Z4922,Z1201,Z1201⟩,⟨Z2030,Z5527,Z2030,Z2030⟩,(R Z2731 u125 125)⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z3847,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨Z1358,(R Z5059 u78 78),Z1358,Z1358⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,Z2884⟩,⟨⟨(R Z771 u80 80),Z4422,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),(R Z5159 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z6674,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3094 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3418,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1095,Z4833,Z1095,Z1095⟩,⟨Z1852,(R Z5335 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2555 113),Z7717,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3645,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1229,(R Z4942 u20 20),Z1229,Z1229⟩,⟨(R u103 Z2058 103),Z5602,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u126 Z2780 126)⟩,⟨⟨Z544,Z3885,Z544,Z544⟩,⟨Z1396,(R (R Z5078 u20 20) u78 78),Z1396,Z1396⟩,⟨Z2238,Z6150,Z2238,Z2238⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u16 Z789 16),Z4747,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1554 29),(R Z5195 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6991,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3489,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1142,Z4855,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5397 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2603 113),Z7848,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u68 Z380 68),Z3718,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1245,Z4975,Z1245,Z1245⟩,⟨(R u45 Z2084 45),Z5675,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2828⟩,⟨⟨Z565,(R Z4050 u78 78),Z565,Z565⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5103 u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2266 u60 60),Z6386,(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3018⟩,⟨⟨Z883,(R Z4768 u20 20),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5226,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7230,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3272⟩⟩,⟨⟨⟨Z261,Z3539,Z261,Z261⟩,⟨Z1172,Z4900,Z1172,Z1172⟩,⟨Z1974,Z5457,Z1974,Z1974⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨(R u65 Z452 65),Z3793,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,Z5011,Z1307,Z1307⟩,⟨(R u98 Z2170 98),Z5742,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2856⟩,⟨⟨Z601,Z4198,Z601,Z601⟩,⟨(R u124 Z1455 124),(R Z5129 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2288 124),Z6514,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3051⟩,⟨⟨Z962,(R Z4788 u20 20),Z962,Z962⟩,⟨(R Z1656 u80 80),Z5258,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2484 u80 80),Z7493,(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3375,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u68 Z1032 68),Z4816,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u103 Z1808 103),Z5299,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2522,Z7611,Z2522,Z2522⟩⟩,⟨⟨(R Z325 u39 39),Z3594,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1209,Z4926,Z1209,Z1209⟩,⟨Z2044,Z5536,Z2044,Z2044⟩,(R u126 Z2762 126)⟩,⟨⟨Z518,Z3855,Z518,Z518⟩,⟨Z1363,(R Z5063 u78 78),Z1363,Z1363⟩,⟨Z2220,Z6078,Z2220,Z2220⟩,Z2889⟩,⟨⟨Z776,(R Z4733 u78 78),Z776,Z776⟩,⟨(R u29 Z1502 29),(R Z5172 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2322 109),Z6683,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3430,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1107,Z4839,Z1107,Z1107⟩,⟨(R u98 Z1856 98),(R Z5353 u20 20),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2575,Z7731,Z2575,Z2575⟩⟩,⟨⟨Z353,Z3672,Z353,Z353⟩,⟨Z1233,Z4953,Z1233,Z1233⟩,⟨(R u103 Z2062 103),Z5611,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z550,Z3974,Z550,Z550⟩,⟨Z1407,(R (R Z5087 u20 20) u78 78),Z1407,Z1407⟩,⟨Z2242,Z6214,Z2242,Z2242⟩,(R u124 Z2976 124)⟩,⟨⟨(R u16 Z793 16),(R Z4753 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1565 29),(R Z5203 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7021,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3216⟩⟩,⟨⟨⟨(R u68 (R Z189 u66 66) 68),Z3498,(R u68 (R Z189 u66 66) 68),(R u68 (R Z189 u66 66) 68)⟩,⟨Z1146,Z4862,Z1146,Z1146⟩,⟨Z1948,(R Z5407 u20 20),Z1948,Z1948⟩,(R u113 Z2613 113)⟩,⟨⟨Z389,Z3725,Z389,Z389⟩,⟨Z1249,Z4986,Z1249,Z1249⟩,⟨(R u109 Z2121 109),Z5711,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u16 Z571 16),Z4078,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,(R Z5109 u78 78),Z1442,Z1442⟩,⟨(R u124 Z2271 124),Z6430,(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R Z3024 u60 60)⟩,⟨⟨Z920,Z4772,Z920,Z920⟩,⟨(R u16 Z1616 16),Z5236,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7247,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨⟨Z268,Z3548,Z268,Z268⟩,⟨Z1180,(R Z4907 u78 78),Z1180,Z1180⟩,⟨(R u103 Z2015 103),Z5463,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 Z2665 124)⟩,⟨⟨Z472,Z3799,Z472,Z472⟩,⟨Z1321,Z5022,Z1321,Z1321⟩,⟨(R u98 Z2177 98),Z5757,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z2860⟩,⟨⟨(R Z614 u80 80),Z4234,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u124 Z1459 124),(R Z5137 u78 78),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2299 45),Z6578,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3082 124)⟩,⟨⟨Z971,(R Z4795 u20 20),Z971,Z971⟩,⟨(R u98 Z1749 98),Z5263,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2490 49),Z7514,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3382,Z88,Z88⟩,⟨Z1042,Z4821,Z1042,Z1042⟩,⟨Z1823,Z5309,Z1823,Z1823⟩,⟨(R u49 Z2529 49),Z7641,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z331,Z3614,Z331,Z331⟩,⟨Z1216,Z4931,Z1216,Z1216⟩,⟨Z2048,Z5554,Z2048,Z2048⟩,(R u126 Z2769 126)⟩,⟨⟨Z533,Z3866,Z533,Z533⟩,⟨Z1375,(R Z5068 u78 78),Z1375,Z1375⟩,⟨Z2229,Z6097,Z2229,Z2229⟩,(R u49 Z2895 49)⟩,⟨⟨(R u16 Z781 16),Z4737,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1508 29),(R Z5178 u78 78),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2329,Z6959,Z2329,Z2329⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3455,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,Z4844,Z1114,Z1114⟩,⟨(R u98 (R u68 Z1860 68) 98),(R Z5364 u20 20),(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R u49 Z2579 49),Z7810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z361 16),Z3691,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1237,Z4961,Z1237,Z1237⟩,⟨(R u103 Z2066 103),Z5643,(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2817⟩,⟨⟨Z556,Z3990,Z556,Z556⟩,⟨Z1411,(R Z5091 u78 78),Z1411,Z1411⟩,⟨Z2247,Z6274,Z2247,Z2247⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨(R u16 Z797 16),(R Z4757 u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u29 Z1569 29),Z5211,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2386 45),Z7087,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3235⟩⟩,⟨⟨⟨(R u68 (R Z193 u66 66) 68),Z3505,(R u68 (R Z193 u66 66) 68),(R u68 (R Z193 u66 66) 68)⟩,⟨Z1154,Z4872,Z1154,Z1154⟩,⟨(R u98 Z1957 98),Z5426,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u68 Z398 68),Z3732,(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨Z2152,Z5721,Z2152,Z2152⟩,Z2841⟩,⟨⟨(R u16 Z578 16),(R (R Z4126 u20 20) u78 78),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u124 Z1446 124),(R Z5115 u78 78),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 Z2276 124),Z6458,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z932 u66 66),Z4777,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u16 Z1626 16),Z5243,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u16 Z2451 16),Z7285,(R u16 Z2451 16),(R u16 Z2451 16)⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨Z277,Z3572,Z277,Z277⟩,⟨Z1192,(R Z4911 u78 78),Z1192,Z1192⟩,⟨(R u103 Z2022 103),Z5476,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z2674 124)⟩,⟨⟨Z481,Z3822,Z481,Z481⟩,⟨Z1330,Z5038,Z1330,Z1330⟩,⟨(R u98 Z2182 98),Z5846,(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z2869⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4274 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5142 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6614,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u124 Z3086 124)⟩,⟨⟨Z985,Z4801,Z985,Z985⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5270,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u49 Z2496 49),Z7539,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1021 68),Z4807,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R Z1786 u39 39),Z5279,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),Z7544,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z3581,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1198,(R Z4917 u78 78),Z1198,Z1198⟩,⟨(R u103 Z2027 103),Z5505,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u113 Z2714 113)⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z3829,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨Z1355,Z5053,Z1355,Z1355⟩,⟨Z2199,Z6050,Z2199,Z2199⟩,Z2876⟩,⟨⟨(R u16 Z729 16),Z4330,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1490 93),(R Z5152 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6654,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3395,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),Z4828,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1847 98),(R Z5327 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2552 113),Z7680,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z340,Z3620,Z340,Z340⟩,⟨(R Z1226 u20 20),(R Z4939 u20 20),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2055 u39 39),Z5598,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2776⟩,⟨⟨Z541,Z3882,Z541,Z541⟩,⟨Z1389,(R (R Z5075 u20 20) u78 78),Z1389,Z1389⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,(R Z2942 u125 125)⟩,⟨⟨(R u16 Z786 16),Z4742,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5189 u78 78),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 Z2336 45),Z6980,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3471,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1125,Z4852,Z1125,Z1125⟩,⟨(R u109 Z1905 109),(R Z5377 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),Z7835,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z369,Z3710,Z369,Z369⟩,⟨Z1242,Z4969,Z1242,Z1242⟩,⟨Z2075,Z5658,Z2075,Z2075⟩,Z2822⟩,⟨⟨Z562,Z4025,Z562,Z562⟩,⟨Z1425,(R Z5098 u78 78),Z1425,Z1425⟩,⟨Z2257,Z6370,Z2257,Z2257⟩,(R u126 Z2990 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4763 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1590 93),Z5222,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7207,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z244,Z3533,Z244,Z244⟩,⟨Z1167,Z4889,Z1167,Z1167⟩,⟨(R u98 Z1967 98),Z5449,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R Z2651 u20 20)⟩,⟨⟨(R u65 Z440 65),Z3760,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z5006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2161 u34 34),Z5737,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z2850⟩,⟨⟨Z595,(R Z4170 u78 78),Z595,Z595⟩,⟨(R u124 Z1452 124),(R Z5123 u78 78),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2284 124),Z6478,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z958 u20 20),(R Z4784 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1653 u80 80),Z5252,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2478,Z7341,Z2478,Z2478⟩,(R u126 (R u124 Z3301 124) 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1027 68),Z4813,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z1791 u39 39),Z5293,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2515 113),Z7567,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z321,Z3589,Z321,Z321⟩,⟨Z1203,Z4923,Z1203,Z1203⟩,⟨Z2041,Z5532,Z2041,Z2041⟩,Z2734⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3850,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨Z1359,(R Z5060 u78 78),Z1359,Z1359⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,Z2885⟩,⟨⟨(R Z772 u80 80),Z4474,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5160 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2318 109),Z6678,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3422,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,Z4834,Z1098,Z1098⟩,⟨(R u68 Z1853 68),(R Z5341 u20 20),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7725,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3647,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1230,(R Z4946 u20 20),Z1230,Z1230⟩,⟨(R u103 Z2059 103),Z5603,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2783⟩,⟨⟨Z545,Z3886,Z545,Z545⟩,⟨Z1402,(R (R Z5082 u20 20) u78 78),Z1402,Z1402⟩,⟨Z2239,Z6154,Z2239,Z2239⟩,(R Z2970 u60 60)⟩,⟨⟨(R u16 Z790 16),Z4750,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1555 29),(R Z5196 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7012,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3491,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1143,Z4858,Z1143,Z1143⟩,⟨Z1924,(R Z5398 u20 20),Z1924,Z1924⟩,(R u113 Z2604 113)⟩,⟨⟨Z382,Z3719,Z382,Z382⟩,⟨Z1246,Z4980,Z1246,Z1246⟩,⟨(R u109 Z2110 109),Z5693,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u16 Z566 16),(R Z4058 u20 20),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5104 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2267 u60 60),Z6402,(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z904 u20 20),Z4769,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1594 93),Z5228,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z7235,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3273⟩⟩,⟨⟨⟨Z262,Z3540,Z262,Z262⟩,⟨Z1175,(R Z4904 u78 78),Z1175,Z1175⟩,⟨(R u103 Z2009 103),Z5458,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z2659 124)⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1309,Z5015,Z1309,Z1309⟩,⟨(R u98 Z2171 98),Z5743,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z2857⟩,⟨⟨(R u68 Z605 68),Z4213,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1456,(R Z5131 u78 78),Z1456,Z1456⟩,⟨Z2290,Z6530,Z2290,Z2290⟩,(R u124 Z3079 124)⟩,⟨⟨Z967,(R Z4789 u20 20),Z967,Z967⟩,⟨(R Z1657 u80 80),Z5259,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2485 u80 80),Z7501,(R Z2485 u80 80),(R Z2485 u80 80)⟩,(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3376,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u68 Z1034 68),Z4817,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u103 Z1809 103),Z5302,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2523 49),Z7625,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3595,Z328,Z328⟩,⟨Z1210,Z4927,Z1210,Z1210⟩,⟨Z2045,Z5537,Z2045,Z2045⟩,Z2763⟩,⟨⟨Z519,Z3856,Z519,Z519⟩,⟨Z1368,(R Z5064 u78 78),Z1368,Z1368⟩,⟨Z2222,Z6081,Z2222,Z2222⟩,Z2890⟩,⟨⟨(R u16 Z778 16),Z4734,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1503 29),(R Z5173 u78 78),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2324 109),Z6906,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3099 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3451,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,Z4840,Z1108,Z1108⟩,⟨(R u98 (R u68 Z1857 68) 98),(R Z5358 u20 20),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R u49 Z2576 49),Z7781,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3675,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1234,Z4955,Z1234,Z1234⟩,⟨(R u103 Z2063 103),Z5612,(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R Z2812 u39 39)⟩,⟨⟨Z551,Z3975,Z551,Z551⟩,⟨Z1408,(R Z5088 u78 78),Z1408,Z1408⟩,⟨Z2243,Z6242,Z2243,Z2243⟩,(R u126 Z2978 126)⟩,⟨⟨(R u16 Z794 16),(R Z4754 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u29 Z1566 29),(R Z5204 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2382,Z7029,Z2382,Z2382⟩,Z3232⟩⟩,⟨⟨⟨(R u68 (R Z190 u66 66) 68),Z3500,(R u68 (R Z190 u66 66) 68),(R u68 (R Z190 u66 66) 68)⟩,⟨Z1147,Z4863,Z1147,Z1147⟩,⟨(R Z1950 u34 34),(R Z5408 u20 20),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u68 Z391 68),Z3727,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1250,Z4987,Z1250,Z1250⟩,⟨(R u109 Z2122 109),Z5712,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2833 103)⟩,⟨⟨(R u16 Z572 16),Z4082,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u124 Z1443 124),(R Z5110 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,Z6434,Z2272,Z2272⟩,(R u124 Z3026 124)⟩,⟨⟨Z924,Z4773,Z924,Z924⟩,⟨(R u16 Z1623 16),Z5237,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2424 109),Z7265,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨Z269,Z3563,Z269,Z269⟩,⟨Z1181,(R Z4908 u78 78),Z1181,Z1181⟩,⟨(R u103 Z2016 103),Z5467,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z2669 124)⟩,⟨⟨Z475,Z3800,Z475,Z475⟩,⟨Z1322,Z5024,Z1322,Z1322⟩,⟨Z2178,Z5769,Z2178,Z2178⟩,Z2864⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4254 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1460,(R Z5138 u78 78),Z1460,Z1460⟩,⟨(R u45 Z2300 45),Z6582,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3083 124)⟩,⟨⟨Z979,(R Z4798 u20 20),Z979,Z979⟩,⟨(R u98 Z1750 98),Z5264,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2491 49),Z7521,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3385,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4822,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z5313 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z7642,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3615,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1217,Z4932,Z1217,Z1217⟩,⟨Z2049,Z5566,Z2049,Z2049⟩,(R u126 Z2771 126)⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,⟨Z1380,(R Z5069 u78 78),Z1380,Z1380⟩,⟨Z2230,Z6106,Z2230,Z2230⟩,(R u113 Z2921 113)⟩,⟨⟨(R u16 Z782 16),Z4738,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1527 93),(R Z5179 u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6971,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u124 Z3103 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3456,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1116,Z4845,Z1116,Z1116⟩,⟨(R u68 Z1862 68),(R Z5366 u20 20),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u49 Z2586 49),Z7816,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z362 16),Z3694,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1238,Z4962,Z1238,Z1238⟩,⟨Z2070,Z5646,Z2070,Z2070⟩,Z2818⟩,⟨⟨Z557,Z3991,Z557,Z557⟩,⟨Z1413,(R Z5093 u78 78),Z1413,Z1413⟩,⟨Z2249,Z6289,Z2249,Z2249⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨(R u16 Z803 16),(R Z4758 u78 78),(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R u93 Z1580 93),Z5212,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z7127,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3237⟩⟩,⟨⟨⟨Z194,Z3506,Z194,Z194⟩,⟨Z1155,Z4875,Z1155,Z1155⟩,⟨(R u98 Z1961 98),Z5427,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2626⟩,⟨⟨(R Z403 u80 80),Z3733,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1255 29),Z4997,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2157 u34 34),Z5724,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z2844⟩,⟨⟨Z581,(R Z4130 u78 78),Z581,Z581⟩,⟨(R u124 Z1448 124),(R Z5116 u78 78),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2277,Z6462,Z2277,Z2277⟩,(R u124 Z3031 124)⟩,⟨⟨(R Z933 u66 66),Z4778,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1628,Z5246,Z1628,Z1628⟩,⟨(R u16 Z2453 16),Z7292,(R u16 Z2453 16),(R u16 Z2453 16)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z289,Z3574,Z289,Z289⟩,⟨Z1193,(R Z4912 u78 78),Z1193,Z1193⟩,⟨(R u103 Z2023 103),Z5494,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2677⟩,⟨⟨Z483,Z3823,Z483,Z483⟩,⟨Z1347,Z5042,Z1347,Z1347⟩,⟨Z2185,Z5859,Z2185,Z2185⟩,Z2870⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4294 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5143 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),Z6625,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u124 Z3087 124)⟩,⟨⟨Z986,Z4802,Z986,Z986⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5271,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u49 Z2497 49),Z7540,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30648 ok30648)
