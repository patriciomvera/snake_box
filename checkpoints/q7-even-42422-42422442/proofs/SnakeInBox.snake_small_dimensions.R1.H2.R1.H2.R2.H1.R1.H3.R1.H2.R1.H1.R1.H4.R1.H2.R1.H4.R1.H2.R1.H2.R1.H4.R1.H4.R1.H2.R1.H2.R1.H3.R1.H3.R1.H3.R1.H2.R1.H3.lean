import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s34473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 1044936278686498838) (lf 57349)) (node (lf 88859811084653856798556166) (lf 1135030264486920288) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 9371864818334892130348) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 882806692436803640) (lf 16577847527) (lf 16577847527))) (node (node (lf 22541129293831) (lf 89620666875920) (lf 1108013062688784420) (lf 22541129293831)) (node (lf 1062952877763625100) (lf 98961281417232) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 9371846809433940754486) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028083) (lf 15973843099) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973577) (lf 918823944785068062) (lf 1044943978355015748) (lf 1140973577)) (node (lf 134702859460757) (lf 783712101364776988) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 1144050653250650190) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 127552476348424) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 237595) (lf 1144021519950659638) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 774711499179786280) (lf 1548443) (lf 1548443)) (node (lf 6376054863) (lf 129752775114766) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 1044943974731137038) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1107999867609726998) (lf 1335443)) (node (lf 2751782949) (lf 1144000075715018768) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 1116988373153202222) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150634525732254580904) (lf 891820488761327684) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 4496818192) (lf 9076680881059448520742) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 112155286831120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15034097864) (lf 1135017065582231616) (lf 15034097864) (lf 15034097864)) (node (lf 9298276040563618382004) (lf 7231763262812585050120) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 29139004465157) (lf 819747502097350696) (lf 1108015263859523652) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 7822320292945868685340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900403601495457864) (lf 747682759421771784) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 139104664527037) (lf 936831195260567564) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414155484147122316) (lf 123156241842240) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 9150404808059149271080) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 1130537656821645332) (lf 123709958095056) (lf 123709958095056)) (node (lf 3211543) (lf 675621313871790100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074084997) (lf 3440987) (lf 7231952429390097743908) (lf 11074084997)) (node (lf 128105521160357) (lf 92363272028176) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614601) (lf 1116991671687970868) (lf 114912455614601) (lf 114912455614601)) (node (lf 1135037413930598604) (lf 108862053744710) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 95118293049483) (lf 138549404860432) (lf 1099008062591500326) (lf 95118293049483)) (node (lf 368657) (lf 1008918473160097808) (lf 368657) (lf 368657)) (node (lf 102762974726248130400632900) (lf 1008922871206674496) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775538391) (lf 7305649318299359805448) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7822230220957683957892) (lf 918841537910636588) (lf 1099008064738984006) (lf 7822230220957683957892)) (node (lf 1515577) (lf 7822203200455068467230) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 138004682309640) (lf 1826971) (lf 1826971)) (node (lf 1040509) (lf 114358605250572) (lf 1040509) (lf 1040509))) (node (node (lf 1843357) (lf 963880284506996808) (lf 1843357) (lf 1843357)) (node (lf 8523358271) (lf 7896161319033439420456) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 1130538756467507222) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7305793440084505690132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3309943) (lf 1062958374717014052) (lf 4764852231)) (node (lf 11745452171) (lf 1116987273641295888) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 900819985864589366) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 15570526296) (lf 16443662515) (lf 16443662515))) (node (node (lf 25840603766799) (lf 85767142006812) (lf 114361558040632) (lf 25840603766799)) (node (lf 31339638464533) (lf 1135030259721961488) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7896161336625625464904) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957968363702) (lf 9002839845076273135624) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642887) (lf 98966985769012) (lf 135255768875096) (lf 14429642887)) (node (lf 12416639157) (lf 1008893184392560670) (lf 12416639157) (lf 12416639157)) (node (lf 6241755165) (lf 138004279689228) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 7231871352502177021966) (lf 3195139) (lf 3195139))) (node (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 7896026213243641315372) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 828753601303609382) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 1099005862360285204) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 7305793441184017317910) (lf 1106053)) (node (lf 96218610196615) (lf 1144050657881211000) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 900815587818078254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 114361558589496) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205138888510980100) (lf 92369915805712) (lf 7305739406784581795878) (lf 9740205138888510980100)) (node (lf 34637770711055) (lf 1144013269854748688) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1116992771199713334) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104664576181) (lf 135255769178230) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1543675923) (lf 954852741804097566) (lf 9076689904751377694788) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 819740898383806492) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348821) (lf 9298276022413756923988) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521933496) (lf 129757942448136) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1269907) (lf 112161125400640) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 6715398561528040243240) (lf 1564827) (lf 1564827)) (node (lf 6375989279) (lf 738675560972320788) (lf 6375989279) (lf 6375989279)) (node (lf 3195149) (lf 114358739468302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3424597) (lf 1098960780235833366) (lf 872488965)) (node (lf 2751782921) (lf 900806791724777488) (lf 2751782921) (lf 2751782921)) (node (lf 8486466154191170060422) (lf 9372062977818008420398) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 107758045659163) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 109964249595920) (lf 1062958374851231782) (lf 11476787339)) (node (lf 385069) (lf 123151745286160) (lf 385069) (lf 385069)) (node (lf 14430150867) (lf 963882476215304256) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 1044913188002447368) (lf 2023543) (lf 2023543))) (node (node (lf 10537312403) (lf 954870334661230632) (lf 130855843971142) (lf 10537312403)) (node (lf 100617327796375) (lf 8265096193911231774748) (lf 100617327796375) (lf 100617327796375)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 1139548160517701820) (lf 7231871351402665394188) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10551960982613777399830) (lf 136347495456832) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 92364211748904) (lf 4094009373) (lf 4094009373)) (node (lf 827427) (lf 828747553654112278) (lf 827427) (lf 827427)) (node (lf 3375389) (lf 936838892378947604) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 1044936279626022948) (lf 13221601413)) (node (lf 1044936279962468516) (lf 954855485616750608) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595131529) (lf 8265042163909842763828) (lf 128106595131529) (lf 128106595131529)) (node (lf 1135037413527748780) (lf 129755660902470) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112710479093893) (lf 139646432993296) (lf 882806687940509752) (lf 112710479093893)) (node (lf 532497) (lf 123151745400848) (lf 532497) (lf 532497)) (node (lf 117112149942421) (lf 1008923970718318656) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204444672183) (lf 1062939681140015112) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832446984211) (lf 1008900880973979692) (lf 15973613656) (lf 47832446984211)) (node (lf 35737953558569) (lf 810734798640676894) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056395) (lf 698136016963354636) (lf 2056395) (lf 2056395)) (node (lf 8523817025) (lf 127552744783884) (lf 8523817025) (lf 8523817025))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 9298167911833444024360) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 882795697320525860) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 9002893894868871446548) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 127557308809252) (lf 9597689991)) (node (lf 4094009381) (lf 819750793317302288) (lf 4094009381) (lf 4094009381)) (node (lf 1495245658989871116) (lf 963870381587300406) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 9224480056519836713138) (lf 15973179480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863667727) (lf 1135014318951071772) (lf 129754720829496) (lf 43433863667727)) (node (lf 93089501971846011145191444) (lf 1144052852273938448) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 9150593976835685220424) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393817) (lf 1062957273326321672) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7896026205551422750854) (lf 100066497396790) (lf 1108019664321953908) (lf 7896026205551422750854)) (node (lf 16711622839) (lf 7896107270340352737310) (lf 16711622839) (lf 16711622839)) (node (lf 16980386013) (lf 698139315632504846) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 7305739393590442262542) (lf 3293443) (lf 3293443))) (node (node (lf 125905424130181) (lf 1117009268907638868) (lf 125905424130181) (lf 125905424130181)) (node (lf 1613893) (lf 954857684640202796) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 891803996086911014) (lf 16443547845) (lf 16443547845)) (node (lf 3309881) (lf 936838892513165334) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1062957274265845782) (lf 1597573)) (node (lf 100617059360903) (lf 783712100156669968) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 963865983540789294) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608430249) (lf 138004280049720) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9740205152083120300036) (lf 107213926793232) (lf 9002839861568947552294) (lf 9740205152083120300036)) (node (lf 131404458746023) (lf 100060793061392) (lf 131404458746023) (lf 131404458746023)) (node (lf 1504253957890457670) (lf 9298276005921082507318) (lf 1504253957890457670) (lf 1504253957890457670)) (node (lf 136905641205973) (lf 1130538762775740532) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161191059) (lf 1008893184392585246) (lf 127556502880324) (lf 14161191059)) (node (lf 1499191) (lf 918820090991345692) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9372081019704308629600) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040507) (lf 1099008060578234376) (lf 1040507) (lf 1040507))) (node (node (lf 10478164980977407000588) (lf 5235040320) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 7822230227550390878248) (lf 2056371) (lf 2056371)) (node (lf 15101321375) (lf 891797948303196180) (lf 15101321375) (lf 15101321375)) (node (lf 3375377) (lf 1107999867072856078) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1099008061517758486) (lf 1409392645)) (node (lf 31338833158153) (lf 1008893184392282128) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 7822239241346715402292) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 127556503429188) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559947) (lf 116553870237712) (lf 130855843708966) (lf 15944059559947)) (node (lf 4362461201) (lf 109956397858832) (lf 4362461201) (lf 4362461201)) (node (lf 14430134419) (lf 1144026463994478656) (lf 14430134419) (lf 14430134419)) (node (lf 69826975260727) (lf 1044916486537379848) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10537312389) (lf 878297596391964716) (lf 130855171981382) (lf 10537312389)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827037) (lf 114359612276744) (lf 1827037) (lf 1827037)) (node (lf 140204310388959) (lf 7305793435686459179020) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12819095695) (lf 138551552344128) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 1116985074618204200) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 114359612391446) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 936856485638996004) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 783720896249823248) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044945627757707400) (lf 954862082686828596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1144045712696983726) (lf 1130538759688732742) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918820095354028164) (lf 878296495806578716) (lf 9002893914660080746552) (lf 918820095354028164)) (node (lf 3691405331) (lf 1117009263874179088) (lf 3691405331) (lf 3691405331)) (node (lf 134704470204565) (lf 1117015860944044096) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421719) (lf 1062940780651659272) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10256777044238822162438) (lf 107214061174830) (lf 134155989549172) (lf 10256777044238822162438)) (node (lf 66524816023605) (lf 7379517371482252951582) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 747682759690207244) (lf 6510321749) (lf 6510321749)) (node (lf 8389599297) (lf 7305586271203111387150) (lf 8389599297) (lf 8389599297))) (node (node (lf 1351717) (lf 116553870327875) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 8929278100447367282850) (lf 138002669273124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227943) (lf 1062958373643272212) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3506557) (lf 1107999868549251108) (lf 10134610055)) (node (lf 103915460010125) (lf 954858784151683088) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1144014369366474806) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727597867093) (lf 15839592603) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 129757942841400) (lf 783713206178758790)) (node (lf 99517816152213) (lf 6715371533333206204444) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 9372081006510169096264) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440164409) (lf 1044943974328483848) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1237129) (lf 100066497511478) (lf 1237129) (lf 1237129)) (node (lf 16711622825) (lf 954849988058923038) (lf 16711622825) (lf 16711622825)) (node (lf 14832803997) (lf 828747553117241358) (lf 14832803997) (lf 14832803997)) (node (lf 3449251) (lf 9002839848374808018958) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113757855906) (lf 1008923970718318659) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 1135001672419377196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 137999850078246) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 9076536757075279380502) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 891795195497594902) (lf 1597575)) (node (lf 8486285992611741450374) (lf 918820090991050768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 1144009971319963694) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835670185) (lf 138004682702904) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490004101) (lf 98966985670672) (lf 882796792335859750) (lf 13490004101)) (node (lf 1071961176664260774) (lf 1116992771199516688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1504253957890424846) (lf 954873077803057216) (lf 1504253957890424846) (lf 1504253957890424846)) (node (lf 139104664461493) (lf 630578720528236552) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 774711505823563816) (lf 1107993268392230980) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1008892084880932892) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 698139315229851656) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056427) (lf 936826797213990924) (lf 2056427) (lf 2056427))) (node (node (lf 10537312397) (lf 116561319460928) (lf 10537312397) (lf 10537312397)) (node (lf 9224227824150015983770) (lf 7379517376979811090472) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 138004279754772) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 1107963581578280974) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 936839992964333604) (lf 4630683653)) (node (lf 128104447402149) (lf 774711497837576208) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 98961281515572) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127590605) (lf 130855038312516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 123151745310736) (lf 1107976775717814310) (lf 42334217707533)) (node (lf 3020234769) (lf 1117002666804314128) (lf 3020234769) (lf 3020234769)) (node (lf 64327403610181) (lf 136347495546944) (lf 64327403610181) (lf 64327403610181)) (node (lf 113039213253971786519461942) (lf 1044917586049024008) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 14295408773) (lf 107213926957100) (lf 130857454583878) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 774706001621647390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 138004279656456) (lf 1810587) (lf 1810587)) (node (lf 1148555360443547838) (lf 936857583540027404) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 8265042157312772997160) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 138004279771158) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 7231952420594004721684) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3277173) (lf 1071964474460110884) (lf 2617319431)) (node (lf 7181033515) (lf 918828887084204048) (lf 7181033515) (lf 7181033515)) (node (lf 5302214667) (lf 9150593965840568942644) (lf 5302214667) (lf 5302214667)) (node (lf 1144045712696983726) (lf 15839395995) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918828892453707908) (lf 85766403784732) (lf 1044943977549709368) (lf 918828892453707908)) (node (lf 12282388627) (lf 1117010363385823248) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 1144050653250650176) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310323383) (lf 936849886690082824) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671546503) (lf 900827139535339566) (lf 15973810264) (lf 10671546503)) (node (lf 11511308765289750364200) (lf 918821190502973470) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 6241820749) (lf 114359612309516) (lf 6241820749) (lf 6241820749)) (node (lf 991329) (lf 6125057700878335901710) (lf 991329) (lf 991329))) (node (node (lf 88253503491431971867082756) (lf 139648916504654) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 7527082324569524437036) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 129753379201060) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 129752304910356) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355901063) (lf 3408255) (lf 1107975676206186532) (lf 13355901063)) (node (lf 1062952877763674276) (lf 1135002771930857488) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 7896107283534492270646) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727329169461) (lf 134155989114996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95668115988614) (lf 89620801388574) (lf 1099008063799459896) (lf 95668115988614)) (node (lf 101716973625493) (lf 774704902110019612) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 9298276018015710412876) (lf 122609976533143) (lf 122609976533143)) (node (lf 8120901689) (lf 114358336815112) (lf 8120901689) (lf 8120901689))) (node (node (lf 1515669) (lf 1116992771199623222) (lf 1515669) (lf 1515669)) (node (lf 94905178124558540946620442) (lf 9298275992726942973982) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 114359612325902) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 1044942875219492878) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1117015860944044099) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 8265042159511796252716) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 130853025046566) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 1044926383081701398) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 1062950677195980822) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1144037459110920259) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 810743594733699118) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1130511270958104632) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133315338245) (lf 85766403489808) (lf 1099008062457282596) (lf 40133315338245)) (node (lf 1433647) (lf 954862082686615568) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 918834384776822838) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641320661) (lf 134156257550452) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140957193) (lf 918821190502998046) (lf 1062958376864497732) (lf 1140957193)) (node (lf 134702322458773) (lf 9371729701549977747484) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1144052852273938510) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708437736) (lf 129751499603976) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 253979) (lf 109955995140131) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 7379472340983537303592) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 130852286742542) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 1062958373240619022) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3539279) (lf 127553415872534) (lf 1597587)) (node (lf 31338833174565) (lf 756691601501437968) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 1135002771931119662) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1117020816129196200) (lf 891820486613844036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 80396297311661228071944203) (lf 13086752784) (lf 936857585284857894) (lf 80396297311661228071944203)) (node (lf 3154485289) (lf 5235015696) (lf 3154485289) (lf 3154485289)) (node (lf 123159329734856) (lf 1144024264971190336) (lf 123159329734856) (lf 123159329734856)) (node (lf 9150688575524852891828) (lf 7305550239107557474312) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801187861) (lf 92369916002344) (lf 114362497564742) (lf 46732801187861)) (node (lf 135802505339063) (lf 9150503880653881835548) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691900407449987498056) (lf 1130494775062216712) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1139548161054703836) (lf 7231862344203410636812) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302559) (lf 123151745310784) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 9371765736944066543656) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 1044917586854330388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221568645) (lf 3473755) (lf 7305739405685070168100) (lf 13221568645)) (node (lf 128104447385737) (lf 900812289282998288) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1135006070465888308) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135037413930598572) (lf 138001997561926) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112710479093899) (lf 138546787147792) (lf 1108015261846257702) (lf 112710479093899)) (node (lf 4362412049) (lf 1117004865827602448) (lf 4362412049) (lf 4362412049)) (node (lf 102762089264516544363790356) (lf 1117009263874179136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538359) (lf 936838891573641224) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237015) (lf 94568939372588) (lf 1108015263993741382) (lf 1237015)) (node (lf 35737953558581) (lf 9150368773764572102686) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 1098963530357309448) (lf 1728715) (lf 1728715)) (node (lf 8523849825) (lf 127557308612620) (lf 8523849825) (lf 8523849825))) (node (node (lf 15033680028) (lf 1135017070347386952) (lf 15033680028) (lf 15033680028)) (node (lf 4228309039) (lf 9150539916047970631720) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 936856484565254164) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3342711) (lf 9002902910864219226148) (lf 2617434119)) (node (lf 15772016811) (lf 1135001672419213328) (lf 15772016811) (lf 15772016811)) (node (lf 1495245658989871172) (lf 918834384642506806) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16577880275) (lf 16846225496) (lf 16577880275) (lf 16577880275))) (node (node (lf 43432789811215) (lf 1008892084880957468) (lf 127557308973112) (lf 43432789811215)) (node (lf 64325255864357) (lf 1144037459110920208) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 8265096218100487585864) (lf 48934106488855) (lf 48934106488855)) (node (lf 9150697582724241866934) (lf 7305793433487435923464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429905047) (lf 98960543318068) (lf 15973843176) (lf 14429905047)) (node (lf 136901614297269) (lf 1116979577060065310) (lf 136901614297269) (lf 136901614297269)) (node (lf 8389369885) (lf 129752775098380) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 747675609374965774) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 1008922871206674499) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 900814488306450476) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1130504672680280102) (lf 16443613413) (lf 16443613413)) (node (lf 3178809) (lf 1108015260638298132) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 936856484699471894) (lf 1138821)) (node (lf 127005338443943) (lf 1144052852273938499) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 918829986595995694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 101165472350264) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605864921497911300) (lf 107213658325008) (lf 828753596807315494) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 100059853537296) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9150539923744552026166) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104933028069) (lf 135255768916086) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82814444134824463330082835) (lf 954849988058832926) (lf 114362363347012) (lf 82814444134824463330082835)) (node (lf 9002839869819446395028) (lf 7379517370382741323804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603593) (lf 9372081013107238862932) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905708339384) (lf 1099005861554978824) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1269899) (lf 112155286855744) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 783718698434543656) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 747682760227078164) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 127557308629006) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 129757942562838) (lf 1409359877)) (node (lf 31338833174537) (lf 918821190502694928) (lf 31338833174537) (lf 31338833174537)) (node (lf 1035945575395639430) (lf 9372080992216517935150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726059) (lf 107762542116932) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 112155286855696) (lf 114360350081062) (lf 13624270987)) (node (lf 4362461225) (lf 136347495432208) (lf 4362461225) (lf 4362461225)) (node (lf 16309199059) (lf 1008918473160097856) (lf 16309199059) (lf 16309199059)) (node (lf 69827109511255) (lf 1062927586511929352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12147925139) (lf 963877533915988008) (lf 1107999870830952518) (lf 12147925139)) (node (lf 135801968418983) (lf 9298275991627431346204) (lf 135801968418983) (lf 135801968418983)) (node (lf 778315) (lf 1130511267736879112) (lf 778315) (lf 778315)) (node (lf 9335178535360133824700) (lf 747674509863337996) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551960982613777399822) (lf 136352529055808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107741) (lf 954855485616947240) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1130504671606538262) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 738671708655091732) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 1062950678135504932) (lf 11074183301)) (node (lf 1044928033423917192) (lf 1116985074618007568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 9298059832039456702516) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485231) (lf 138004548599878) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 734173611149213724) (lf 1044942878038065208) (lf 112711552835717)) (node (lf 11215908652483279650832) (lf 136347495546896) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 134704470319253) (lf 1117010363385823296) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775440087) (lf 6789149491433807593480) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 30238650327047) (lf 1135001672419401772) (lf 134154378182744) (lf 30238650327047)) (node (lf 66524816023607) (lf 7822230222052832739358) (lf 66524816023607) (lf 66524816023607)) (node (lf 1663131) (lf 698139315498287116) (lf 1663131) (lf 1663131)) (node (lf 1040481) (lf 129751768039436) (lf 1040481) (lf 1040481))) (node (node (lf 1368227) (lf 1008918473160097859) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 9298275998224501112872) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 891802896575283236) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 936857584076898324) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 129756332064804) (lf 10134560903)) (node (lf 3020201997) (lf 95661806960656) (lf 3020201997) (lf 3020201997)) (node (lf 1495245658989821964) (lf 1008906378532094006) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 2007157) (lf 16846274648) (lf 2007157) (lf 2007157))) (node (node (lf 81604190059559036492267526) (lf 1144003926019784732) (lf 130854232457272) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337364) (lf 711654507326717980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103366625961301253300994070) (lf 9298167929425630068808) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393785) (lf 1071964472581062664) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237141) (lf 100060054945846) (lf 135255904059510) (lf 1237141)) (node (lf 12416622761) (lf 9150485867354883948574) (lf 12416622761) (lf 12416622761)) (node (lf 15101304989) (lf 698140415144149006) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 936849887092736014) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 1135023662652096579) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 963864884029161516) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 1130512369261789222) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 738672808166719510) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 9002893895968383074326) (lf 1138823)) (node (lf 127005875364007) (lf 810733698323546128) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834057990151) (lf 1008901980485582894) (lf 47834057990151) (lf 47834057990151)) (node (lf 136904835899593) (lf 129754721378360) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11342520455) (lf 95668450738192) (lf 9076626837863919976486) (lf 11342520455)) (node (lf 131403384938639) (lf 954863182198259728) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322848423038629232654) (lf 9372062982216054931510) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 136905641205941) (lf 7231754255613330292744) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013723795) (lf 1116979577060089886) (lf 129755526135876) (lf 12013723795)) (node (lf 31339772698647) (lf 85767141982236) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 9372081032898448162936) (lf 66526426882121) (lf 66526426882121)) (node (lf 2072827) (lf 1108015259832991752) (lf 2072827) (lf 2072827))) (node (node (lf 10478164998020038606868) (lf 13086867520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 9150395800859894513704) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 114359612375060) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 127552879001614) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483134469) (lf 3539287) (lf 1108015260772515862) (lf 2483134469)) (node (lf 3825541129) (lf 1116979577059786768) (lf 3825541129) (lf 3825541129)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639757) (lf 138004280148036) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740152582155) (lf 116561319460880) (lf 127554489614374) (lf 24740152582155)) (node (lf 532527) (lf 954873077803057168) (lf 532527) (lf 532527)) (node (lf 16309182611) (lf 116553870327872) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162423) (lf 1062930885046861832) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12147990677) (lf 819749701120606252) (lf 1098987168514900038) (lf 12147990677)) (node (lf 135801968320663) (lf 756691603112132638) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 85221278679048) (lf 1810643) (lf 1810643)) (node (lf 140204310388927) (lf 936856484028383244) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14966579343) (lf 139648916504640) (lf 14966579343) (lf 14966579343)) (node (lf 12684992669) (lf 1134999473396121640) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 85222218203158) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 7305658332095684329492) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3285391) (lf 882795692824231972) (lf 1105927)) (node (lf 3020251147) (lf 810742494416699408) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249747592) (lf 9150539922645040398388) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 131407344877742) (lf 13959913560) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918828891447050372) (lf 878297595318222876) (lf 9076680890955053170744) (lf 918828891447050372)) (node (lf 12282405043) (lf 1135023662652096528) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1135030259721961536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310421687) (lf 9076545756577952743432) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044239291965446) (lf 900815587817930787) (lf 134156257984628) (lf 10256777044239291965446)) (node (lf 66524816023593) (lf 819741998834958366) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510321741) (lf 828747552983023628) (lf 6510321741) (lf 6510321741)) (node (lf 1024097) (lf 936831195394785294) (lf 1024097) (lf 1024097))) (node (node (lf 29140078370853) (lf 117653516173379) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 783720897457799212) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 90170356072484) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 9002902902068126203924) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 127554355396644) (lf 11208351879)) (node (lf 130303739076749) (lf 963865983540641808) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 7527172402059630149686) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867061) (lf 16846258408) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86871016292486) (lf 774706001822973982) (lf 1099005864776204344) (lf 86871016292486)) (node (lf 134702322573461) (lf 756690503600504860) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 8265096220299510841420) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131097) (lf 1062958372837965832) (lf 8121131097) (lf 8121131097))) (node (node (lf 1515671) (lf 954863187500105782) (lf 1515671) (lf 1515671)) (node (lf 1116994424628740264) (lf 1116979577060179998) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 3482023) (lf 7305793436785970806798) (lf 3482023) (lf 3482023))) (node (node (lf 8412490009117514285188) (lf 1008923977362178134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 1144008871808335916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 127554490163238) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 6789149499130388987926) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1044943975268007958) (lf 1204363)) (node (lf 8486322021408760414342) (lf 85767141687312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 7896107279136445759534) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 1130537659237564472) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490266249) (lf 100066497314832) (lf 1044942876830105638) (lf 13490266249)) (node (lf 1071952929991475342) (lf 1135007169977434128) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085556937) (lf 963880277192015936) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664330421) (lf 1062926487000285192) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220629) (lf 878296496611885096) (lf 129757942939716) (lf 1220629)) (node (lf 34638307581975) (lf 1116978477548437532) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 698140414741495816) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 639588118806249484) (lf 2072701) (lf 2072701))) (node (node (lf 14832345229) (lf 117658683621440) (lf 14832345229) (lf 14832345229)) (node (lf 1548349) (lf 819747496393097256) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348696) (lf 129752775163924) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277077) (lf 1108015260235644942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3342681) (lf 747687704002871332) (lf 4630814725)) (node (lf 128105521160359) (lf 783718697226534928) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 954862082686713908) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 42334217805837) (lf 123158389325840) (lf 129757942693926) (lf 42334217805837)) (node (lf 368681) (lf 1135017065582231568) (lf 368681) (lf 368681)) (node (lf 48933972254741) (lf 138546787237952) (lf 48933972254741) (lf 48933972254741)) (node (lf 113038991888536552793096246) (lf 1062931984558505992) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14295670933) (lf 900814494413422636) (lf 1099005865715728454) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 7379472335485979164702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827027) (lf 129752775065608) (lf 1827027) (lf 1827027)) (node (lf 1148555359906676926) (lf 891789697939456012) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1302685) (lf 109964249645128) (lf 1302685) (lf 1302685)) (node (lf 4362592311) (lf 9298059825442386935848) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 129752775180310) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 7305739396888977145876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3211639) (lf 936857585150640164) (lf 4764803079)) (node (lf 11745468587) (lf 954857684640038928) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 9298167918430513791028) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 16846258384) (lf 7986913395) (lf 7986913395))) (node (node (lf 1171471) (lf 107212853215260) (lf 1062958376059191352) (lf 1171471)) (node (lf 16308953267) (lf 1135024762163740688) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653250196) (lf 1144052852273938496) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310192311) (lf 828737104132898824) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12282224791) (lf 918841538044854318) (lf 134155988795480) (lf 12282224791)) (node (lf 11511308769138242404392) (lf 86866653610014) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8389369941) (lf 114358605537292) (lf 8389369941) (lf 8389369941)) (node (lf 991297) (lf 7231862345302922264590) (lf 991297) (lf 991297))) (node (node (lf 88255274414894044227608610) (lf 139646433083459) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 819749694476828716) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 130852890828836) (lf 15906709733) (lf 15906709733)) (node (lf 3309873) (lf 130851816538132) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3441023) (lf 129757942677540) (lf 13356032135)) (node (lf 1062944631225090188) (lf 1144009971319816208) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 8265042165009354391606) (lf 130306960662733) (lf 130306960662733)) (node (lf 112434676557187077582258228) (lf 138005085749364) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 783713206178758790) (lf 86865915412510) (lf 1108015263054217272) (lf 783713206178758790)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 9372062994310682837068) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 127557308579848) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416360585) (lf 1116999922186387510) (lf 12416360585) (lf 12416360585)) (node (lf 1564861) (lf 9372062969021915398174) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 85221681332238) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 1062957273728974862) (lf 3211529) (lf 3211529))) (node (node (lf 30239724199943) (lf 1117015865977405536) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377215173) (lf 9150485875051465343020) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577798375) (lf 138004682555430) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 7231952421693516349462) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3342661) (lf 9002839852772854530070) (lf 155655)) (node (lf 88859811120685952352403462) (lf 1135043456478969976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 7379517380278345973806) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 891813891691561016) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134926016521) (lf 89620801110032) (lf 1108015261712039972) (lf 40134926016521)) (node (lf 3154436111) (lf 1116991671687872528) (lf 3154436111) (lf 3154436111)) (node (lf 8707854109071898132676) (lf 7896125297933001785398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905641320629) (lf 138005085782132) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 89620801503262) (lf 1071965576119238724) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 7527082315773431414812) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 9150548947436481200212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 130851011231752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286299) (lf 109955995164736) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 9150359772062875484200) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 138004682358798) (lf 6376054815) (lf 6376054815)) (node (lf 3457291) (lf 1071965572495360014) (lf 3457291) (lf 3457291)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 129752439128086) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 819741997224149008) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1144009971320078382) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1117020815994978472) (lf 1130512371275055172) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9597722763) (lf 109955994902544) (lf 891803991590617126) (lf 9597722763)) (node (lf 4362461229) (lf 116553870213136) (lf 4362461229) (lf 4362461229)) (node (lf 1728595) (lf 112155421147200) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 936826796945555464) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10182981046450943836164) (lf 107213658521640) (lf 127557309087814) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 9371864809538799108124) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987481672) (lf 828747552714588168) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1139548161054703804) (lf 936838891842076684) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551816850382935736334) (lf 123158389325888) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 900812289283194920) (lf 4094074909) (lf 4094074909)) (node (lf 942181) (lf 747682760361295894) (lf 942181) (lf 942181)) (node (lf 3293463) (lf 7231862348601457147924) (lf 3293463) (lf 3293463)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 936849888569131044) (lf 10000375941)) (node (lf 128105521160329) (lf 918826688060915728) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107132035269) (lf 1144013269854847028) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 127556637646918) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552835723) (lf 138551552344080) (lf 7305793459875714990136) (lf 112711552835723)) (node (lf 532521) (lf 1135019264605519888) (lf 532521) (lf 532521)) (node (lf 102762974726248130400632852) (lf 1135023662652096576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204444672231) (lf 738665111585325064) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 30238650327059) (lf 94563235029036) (lf 15570960472) (lf 30238650327059)) (node (lf 31339772813353) (lf 9297942726354516951070) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 1107970729612066824) (lf 2056403) (lf 2056403)) (node (lf 8523849793) (lf 129756331868172) (lf 8523849793) (lf 8523849793))) (node (node (lf 303139) (lf 1144024269602144328) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 9371900844932887904296) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130494776941264932) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 882786896731209748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 9076689887159191650340) (lf 4764917767)) (node (lf 1417261) (lf 1144008871808172048) (lf 1417261) (lf 1417261)) (node (lf 12249052438445024641036) (lf 100060793143350) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880243) (lf 15838961752) (lf 16577880243) (lf 16577880243))) (node (node (lf 43433863553039) (lf 1116978477548462108) (lf 129756332228664) (lf 43433863553039)) (node (lf 64325255864341) (lf 1135043453861691408) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 9298113886230101524552) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 936856483759947784) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118208171532435) (lf 900827139937992756) (lf 134156258181236) (lf 118208171532435)) (node (lf 12416639145) (lf 1134993975837982750) (lf 12416639145) (lf 12416639145)) (node (lf 15101305045) (lf 130852286726156) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1044926382544830478) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 918828887084367916) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 882796796832153638) (lf 15906676933) (lf 15906676933)) (node (lf 3211577) (lf 7231862349700968775702) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 882787996242837526) (lf 1204357)) (node (lf 100616656707719) (lf 1144052856904466556) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 95662746632238) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 138001058037816) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205152082650513412) (lf 94568939094032) (lf 1044936279760240678) (lf 9740205152082650513412)) (node (lf 131403384971431) (lf 900819985864507408) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 9150548930943806783542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104933028053) (lf 138005219999862) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10134659219) (lf 963859941058854942) (lf 127557309071428) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 7896026204447548293148) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426882133) (lf 9298276029010826690656) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905574121656) (lf 1108013060809736200) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1286173) (lf 112163272884288) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 7379481348182792060968) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 828747553519894548) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 130855843512334) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 1099005862494502934) (lf 2483101701)) (node (lf 3825541157) (lf 86866653331472) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 819754092523339828) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 107760394633284) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 5235040272) (lf 127557308825638) (lf 7453250302387237781643)) (node (lf 3154452497) (lf 138546787123216) (lf 3154452497) (lf 3154452497)) (node (lf 14295916691) (lf 1117004865827602496) (lf 14295916691) (lf 14295916691)) (node (lf 69827109511223) (lf 9002650693891923230728) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295408787) (lf 1116999921246863400) (lf 127556637098054) (lf 14295408787)) (node (lf 135801968418967) (lf 9372080982320913285148) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 891797947497889800) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 7231952416195958210572) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572064459407374) (lf 138549404860480) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058221) (lf 963862685005905960) (lf 12685058221) (lf 12685058221)) (node (lf 843843) (lf 891797948437413910) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 1044925283435839508) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 9002839860469435924516) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 1134999473395925008) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044949476249747652) (lf 9371846808334429126708) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 140203773452463) (lf 130855172530246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552966797) (lf 711654507528044572) (lf 1062957276547547192) (lf 112711552966797)) (node (lf 1466419) (lf 138546787237904) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1135024762163740736) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440055) (lf 747672310840082440) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447049751) (lf 95668450885678) (lf 135253889826904) (lf 47832447049751)) (node (lf 66524279136297) (lf 9150395795362336374814) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956932425629850) (lf 698140415009931276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040449) (lf 1108015260101427212) (lf 1040449) (lf 1040449))) (node (node (lf 1400995) (lf 1135019264605519939) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 9372062974519473537064) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130512369127571492) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 891794095985967124) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 130855843692580) (lf 11208302727)) (node (lf 130303739125925) (lf 900815587817930768) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1116992771199598646) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727329415221) (lf 138005084799064) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 96217938911371) (lf 1144000075715338268) (lf 1098979471933505592) (lf 96217938911371)) (node (lf 101716973740197) (lf 9371657643955939688476) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 9298276015816687157320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147481) (lf 9002893888271801679880) (lf 8121147481) (lf 8121147481))) (node (node (lf 10134659209) (lf 107214598045750) (lf 1108019664590389364) (lf 10134659209)) (node (lf 136901614280873) (lf 9298059819944828796958) (lf 136901614280873) (lf 136901614280873)) (node (lf 14832804045) (lf 738675560569667598) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 828740402667782158) (lf 3326211) (lf 3326211))) (node (node (lf 125906229502117) (lf 1135023667417153620) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1008900880973955116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369543845) (lf 114360350629926) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 1044925283570057238) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 9076680872263355498518) (lf 1204359)) (node (lf 127005338427527) (lf 85766202163216) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 1116988373153087534) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899561) (lf 138004548485176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13490004103) (lf 95662008287248) (lf 7305793449980110340134) (lf 13490004103)) (node (lf 131404458745999) (lf 963870381587218448) (lf 131404458745999) (lf 131404458745999)) (node (lf 1504245711217672206) (lf 918844280247222336) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 136905641074869) (lf 7305541231908302716936) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 130855037763652) (lf 14161207443)) (node (lf 65424767508519) (lf 954848888547180572) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 698134917183275016) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 6789041407241773760524) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606860) (lf 116559171977280) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 9371756729744811786280) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 137998642118676) (lf 14967038111) (lf 14967038111)) (node (lf 3424531) (lf 129751902257166) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 6789149506826970382372) (lf 4630618117)) (node (lf 101716168335525) (lf 1134993975837704208) (lf 101716168335525) (lf 101716168335525)) (node (lf 48933166948361) (lf 900818886352961588) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 129755526684740) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 24740957921293) (lf 117653516083216) (lf 129753512869926) (lf 24740957921293)) (node (lf 385041) (lf 963880277192015888) (lf 385041) (lf 385041)) (node (lf 8929188018558074372242) (lf 117653516173376) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975031351) (lf 6124994647185017716744) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474325) (lf 94568939257900) (lf 1107994367903858758) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 7822176178857304195102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 137997836812296) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 882782498684698636) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105014031999119) (lf 139646432993344) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091053) (lf 1144006672785080360) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 137998776336406) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 747678907909849108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 1044942876695887908) (lf 1006706695)) (node (lf 7181017131) (lf 94562295316496) (lf 7181017131) (lf 7181017131)) (node (lf 1044949476249731208) (lf 9298113875234985246772) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139654017663150) (lf 15570960539) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828892453707914) (lf 819744752848519196) (lf 936857586492817464) (lf 918828892453707914)) (node (lf 12148170899) (lf 1144030862041055248) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 1144037459110920256) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 135805995245751) (lf 7231952413996934955016) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159251) (lf 900815593925050414) (lf 135255769612406) (lf 12282159251)) (node (lf 11511056563710617616424) (lf 9150404802561591132190) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389402717) (lf 882790748511567884) (lf 8389402717) (lf 8389402717)) (node (lf 1024065) (lf 675618015336906766) (lf 1024065) (lf 1024065))) (node (node (lf 29140078338053) (lf 136347495546947) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 810742495222071340) (lf 17114325151) (lf 17114325151)) (node (lf 7852564549) (lf 137999715860516) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 127557308678164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 129753378652196) (lf 13355835527)) (node (lf 130304812884109) (lf 1008901980485435408) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871693) (lf 900819986267308086) (lf 130305886871693) (lf 130305886871693)) (node (lf 66528305913909) (lf 15973810331) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 95667109314694) (lf 783713201077731358) (lf 1108013064030961720) (lf 95667109314694)) (node (lf 103916265447589) (lf 7822176177757792567324) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 9298113888429124780108) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131065) (lf 1071965572092706824) (lf 8121131065) (lf 8121131065))) (node (node (lf 12416376969) (lf 954863182198366262) (lf 12416376969) (lf 12416376969)) (node (lf 516157) (lf 1134993975838097438) (lf 516157) (lf 516157)) (node (lf 14832738461) (lf 891797947900542990) (lf 14832738461) (lf 14832738461)) (node (lf 3514795) (lf 936856484162600974) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1117010363385823299) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 7822320301741961707564) (lf 117111747322053) (lf 117111747322053)) (node (lf 7986798631) (lf 138004279902246) (lf 7986798631) (lf 7986798631)) (node (lf 3522875) (lf 7231871356900223533078) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1062958373777489942) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1116978477548142608) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 9298059828740921819182) (lf 118210990497927) (lf 118210990497927)) (node (lf 1117020816129425576) (lf 1107986673805738040) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 900812293645844612) (lf 100060054863888) (lf 1062957275339587622) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 1144014369366392848) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027423944) (lf 1008916274136809536) (lf 14027423944) (lf 14027423944)) (node (lf 9298276040563618513108) (lf 6051171642093026263048) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 29139004465171) (lf 878297596123529256) (lf 1108013064836268100) (lf 29139004465171)) (node (lf 65424633159703) (lf 1134992876326354972) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210438565960) (lf 738675560167014408) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14020088513050675216444) (lf 936830095748923404) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 103914386137229) (lf 117653516083264) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 7822239234749645635624) (lf 4362575925) (lf 4362575925)) (node (lf 15101321425) (lf 130852286791700) (lf 15101321425) (lf 15101321425)) (node (lf 3293461) (lf 7231799298206673846292) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3359067) (lf 1044926384021225508) (lf 9463472261)) (node (lf 128104447402121) (lf 810740295393411088) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 963869282075672628) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307497500845) (lf 1130538759554515012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000833945388945089052676) (lf 136350381572112) (lf 1099005863568244774) (lf 81000833945388945089052676)) (node (lf 4362444817) (lf 1144024264971190288) (lf 4362444817) (lf 4362444817)) (node (lf 64327403610133) (lf 139646433083456) (lf 64327403610133) (lf 64327403610133)) (node (lf 113039213253971785714155574) (lf 6125057697579801018376) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 99516339626117) (lf 900827139401121836) (lf 1108013064970485830) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 6715398556030482104350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 138004548091912) (lf 1827019) (lf 1827019)) (node (lf 9408965512754617893054) (lf 1044943974596919308) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100797085) (lf 954873085252239432) (lf 15100797085) (lf 15100797085)) (node (lf 4362592303) (lf 7822338313941447966760) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 130852286808086) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 828743701202665492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 891802892078989348) (lf 1543626759)) (node (lf 11611234443) (lf 963864884028997648) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9371954894725486215220) (lf 13758980235) (lf 13758980235)) (node (lf 16577896691) (lf 15973613723) (lf 16577896691) (lf 16577896691))) (node (node (lf 17043571204107) (lf 900827138327379996) (lf 9002902921859335503928) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 1144031961552699408) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 9150503904843137646664) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 1044936277746974728) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14429708439) (lf 95662746656814) (lf 135255500439640) (lf 14429708439)) (node (lf 11511308769138242388008) (lf 954849988058808350) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6241820701) (lf 85221547114508) (lf 6241820701) (lf 6241820701)) (node (lf 794689) (lf 936838891976294414) (lf 794689) (lf 794689))) (node (node (lf 88255274378863047984037892) (lf 963886879429279828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 7379517379178834346028) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1098968479434702884) (lf 16443580645) (lf 16443580645)) (node (lf 3424565) (lf 1098959680724205588) (lf 3424565) (lf 3424565)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 130857454305316) (lf 7305658333200028598407)) (node (lf 1062952877763674252) (lf 98960341893136) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121510062301325) (lf 9150485880549023481910) (lf 121510062301325) (lf 121510062301325)) (node (lf 112434528969722038816768052) (lf 135255500742774) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9346855575561) (lf 900809546275553310) (lf 936857587298123844) (lf 9346855575561)) (node (lf 134702591025301) (lf 9150359765465805717532) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 9372081008709192351820) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 129756331835400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1515657) (lf 1135014320695902262) (lf 1515657) (lf 1515657)) (node (lf 1548467) (lf 9372080983420424912926) (lf 1548467) (lf 1548467)) (node (lf 6510338127) (lf 127553751859214) (lf 6510338127) (lf 6510338127)) (node (lf 3227913) (lf 936857583674245134) (lf 3227913) (lf 3227913))) (node (node (lf 56628540203047) (lf 1135030262339436640) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 9298059827641410191404) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257863) (lf 1107976778201088038) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 7305739397988488773654) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 9076626829067826954262) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 1135043458626453624) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 819750794927980590) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 1130512370469748792) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740061023700435124228) (lf 86865915133968) (lf 7231952430489609371686) (lf 9740061023700435124228)) (node (lf 25841409253391) (lf 1135006070465789968) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 954863182198456374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104664576213) (lf 135255768875035) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1204243) (lf 86866653634590) (lf 9002902928456405270596) (lf 1204243)) (node (lf 9002857885867424759972) (lf 7822230220953321111580) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 9298122900026426048596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 1098953083654438920) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1302683) (lf 109964249595968) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 6641611585233067819048) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 698140415546802196) (lf 8523604047) (lf 8523604047)) (node (lf 3178765) (lf 9076689875064563744782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3391829) (lf 130851950755862) (lf 1089541)) (node (lf 3825541159) (lf 86865713807376) (lf 3825541159) (lf 3825541159)) (node (lf 1035937878814244998) (lf 9371954891426951331886) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 114362363895876) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 109962102112272) (lf 1044943976341749798) (lf 13624254603)) (node (lf 3154485265) (lf 117653516058640) (lf 3154485265) (lf 3154485265)) (node (lf 5839167571) (lf 954875276826345536) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 639585919782993928) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182981059645083369476) (lf 900827139132686376) (lf 129756332343366) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 1144000075715428380) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1130504670667014152) (lf 761939) (lf 761939)) (node (lf 1139548161054572732) (lf 1062939681408450572) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10551960965571011592206) (lf 136350381572160) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 918826688061112360) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 1130494776001740822) (lf 827459) (lf 827459)) (node (lf 3326231) (lf 7305649324896429572116) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 828752497295687716) (lf 11074117765)) (node (lf 828755251310133384) (lf 92364211552272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912455598217) (lf 7822320306140008218676) (lf 114912455598217) (lf 114912455598217)) (node (lf 1135037413930401964) (lf 138004280164422) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 95118293049477) (lf 139648916504592) (lf 936856486981173304) (lf 95118293049477)) (node (lf 335889) (lf 1144026463994478608) (lf 335889) (lf 335889)) (node (lf 134704470319301) (lf 1144030862041055296) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204444672215) (lf 1044925282630533128) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47830836371475) (lf 963864889196724268) (lf 15839395928) (lf 47830836371475)) (node (lf 66524279136309) (lf 9371729702649489375262) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728667) (lf 1130538755527983112) (lf 1728667) (lf 1728667)) (node (lf 1040505) (lf 1107999866938638348) (lf 1040505) (lf 1040505))) (node (node (lf 319523) (lf 112155421147203) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 9150548923247225389096) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 828752501791981604) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1044942875622146068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 114360215863332) (lf 4765048839)) (node (lf 3020251173) (lf 810743593928343568) (lf 3020251173) (lf 3020251173)) (node (lf 1495237412451287052) (lf 954863182198341686) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16309182643) (lf 16846258264) (lf 16309182643) (lf 16309182643))) (node (node (lf 43432789794827) (lf 1134992876326379548) (lf 127555697573944) (lf 43432789794827)) (node (lf 64324987297813) (lf 1144050653250650128) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9298122893429356281928) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 1044942874816839688) (lf 2039929) (lf 2039929))) (node (node (lf 118209782145171) (lf 1008905279020490804) (lf 135255769809014) (lf 118209782145171)) (node (lf 136901614297257) (lf 1144001175226941470) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101305037) (lf 1130538755796418572) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 7231952417295469838350) (lf 3285391) (lf 3285391))) (node (node (lf 125905692598437) (lf 1117009263874179139) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 94563235004460) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 1130511269750145062) (lf 15906676901) (lf 15906676901)) (node (lf 3277113) (lf 7305649325995941199894) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1044942875756363798) (lf 1335429)) (node (lf 127004935774343) (lf 774704900767711248) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 954858784151830574) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 127555698122808) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9740205152083120300038) (lf 94562496643088) (lf 1062950678269722662) (lf 9740205152083120300038)) (node (lf 131403384971407) (lf 918834384642424848) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 9150593966940080570422) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028021) (lf 138005220016246) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 129756332326980) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 900805692213428252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348809) (lf 9372063005305799114848) (lf 53332287348809) (lf 53332287348809)) (node (lf 1024123) (lf 130857722511368) (lf 1024123) (lf 1024123))) (node (node (lf 10478020865789331144716) (lf 10939383872) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1466523) (lf 7822203205952626606120) (lf 1466523) (lf 1466523)) (node (lf 17114603743) (lf 1130511268542185492) (lf 17114603743) (lf 17114603743)) (node (lf 3211535) (lf 1098992667818098702) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 1108013061749260310) (lf 4630585349)) (node (lf 2751766537) (lf 954849988058529808) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 138001863344196) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 116559171977232) (lf 129756332081190) (lf 1155085)) (node (lf 385065) (lf 139646432968720) (lf 385065) (lf 385065)) (node (lf 16309215443) (lf 1135019264605519936) (lf 16309215443) (lf 16309215443)) (node (lf 66528440148023) (lf 7305577260705321746440) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516339626131) (lf 783720904101576748) (lf 129755660353606) (lf 99516339626131)) (node (lf 105015642742935) (lf 6346436652957855711262) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 1130512367248523272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544902398014) (lf 936849886958518284) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10671546511) (lf 138546787147840) (lf 10671546511) (lf 10671546511)) (node (lf 12685058205) (lf 1008898681950699560) (lf 12685058205) (lf 12685058205)) (node (lf 843811) (lf 1130512368188047382) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 1062939681945321492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 1044936279962468488) (lf 1144006672784883728) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 936859236700815496) (lf 9371864822732938641460) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654017663206) (lf 138004682817606) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 774704907278172292) (lf 774708756574732316) (lf 1071964475802288184) (lf 774704907278172292)) (node (lf 3691421747) (lf 139646433083408) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 1144031961552699456) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775308983) (lf 1044926382142177288) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10256777031044682629126) (lf 95662008434734) (lf 15839592656) (lf 10256777031044682629126)) (node (lf 35737953542185) (lf 819741997895434270) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 738675560435449868) (lf 1810525) (lf 1810525)) (node (lf 1024121) (lf 1044916486940033038) (lf 1024121) (lf 1024121))) (node (node (lf 1466531) (lf 1135019269370642508) (lf 1466531) (lf 1466531)) (node (lf 17114325175) (lf 9372080988917983051816) (lf 17114325175) (lf 17114325175)) (node (lf 1597603) (lf 114360216412196) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 1044943975133790228) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 1098992669294493732) (lf 13355786375)) (node (lf 130303739125901) (lf 95662746484752) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323595) (lf 1135007169977516086) (lf 130306155323595) (lf 130306155323595)) (node (lf 64329148440629) (lf 138005219033176) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 96217938911367) (lf 756694358199435294) (lf 1107986671322464312) (lf 96217938911367)) (node (lf 134702591025331) (lf 6420223628153316507676) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 9372062992111659581512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147449) (lf 936857583271591944) (lf 8121147449) (lf 8121147449))) (node (node (lf 12416376981) (lf 900827140072210486) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 9371864810638310735902) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 747682759824424974) (lf 16980353237) (lf 16980353237)) (node (lf 3350935) (lf 1044936278149627918) (lf 3350935) (lf 3350935))) (node (node (lf 6641602578041397330052) (lf 1144030864524427348) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 1116987273641459756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9003074085041038983332) (lf 91269867700262) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440955) (lf 1062939682079539222) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 936857584211116054) (lf 1335431)) (node (lf 8486322024707362447522) (lf 900805692213133328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217785703672605851654) (lf 1135002771931004974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474212521) (lf 130854233006136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342520453) (lf 107214061027344) (lf 936856485773213734) (lf 11342520453)) (node (lf 855780147877691534) (lf 1008906378532012048) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1504253957890457614) (lf 109956397858880) (lf 1504253957890457614) (lf 1504253957890457614)) (node (lf 139104664461525) (lf 936825697433911304) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 1144001175226966046) (lf 1098986069003272260) (lf 14161436819)) (node (lf 65424767508503) (lf 963856087936139292) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769429) (lf 698136016694919176) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056435) (lf 7305550241306580729868) (lf 2056435) (lf 2056435))) (node (node (lf 85837127663780156267462668) (lf 116553870237760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056347) (lf 819747495453573160) (lf 2056347) (lf 2056347)) (node (lf 17114587295) (lf 127553751908372) (lf 17114587295) (lf 17114587295)) (node (lf 3178773) (lf 1098956382189322254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 7231871364596804927524) (lf 2483200005)) (node (lf 92919941079177) (lf 1144001175226662928) (lf 92919941079177) (lf 92919941079177)) (node (lf 1477229061188665412) (lf 918833285130879028) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 130307900154029) (lf 138004548583492) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143965709) (lf 123156241842192) (lf 1098969576328855590) (lf 42333143965709)) (node (lf 4362444841) (lf 1008916274136809488) (lf 4362444841) (lf 4362444841)) (node (lf 1744981) (lf 123151745400896) (lf 1744981) (lf 1744981)) (node (lf 113039213253971786519593046) (lf 936831194992132104) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 12147925125) (lf 94562496806956) (lf 129757942956102) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 9150341752166807830558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 127553751810056) (lf 2056413) (lf 2056413)) (node (lf 1148555360443678910) (lf 1044942875085275148) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 122606218043535) (lf 139651063988288) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980091037) (lf 7822320299542938452008) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 127553751924758) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 1044926382947483668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1062957275205369892) (lf 1543577607)) (node (lf 3154468875) (lf 900814488306286608) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 9371900851529957670964) (lf 5302231115) (lf 5302231115)) (node (lf 139654017630382) (lf 16846225616) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 7527046286980775231620) (lf 89620667170844) (lf 891813887195267128) (lf 7527046286980775231620)) (node (lf 16308936883) (lf 1008923970718318608) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 1135043453861691456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204310323415) (lf 7305739390291907379208) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642899) (lf 900815587818102830) (lf 15839592536) (lf 14429642899)) (node (lf 11511308769138242404404) (lf 900806791725056030) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 6510321693) (lf 891797947766325260) (lf 6510321693) (lf 6510321693)) (node (lf 8389402689) (lf 9076473702282449567758) (lf 8389402689) (lf 8389402689))) (node (node (lf 55528894341157) (lf 138546787237955) (lf 55528894341157) (lf 55528894341157)) (node (lf 532537) (lf 7379508371979579588652) (lf 532537) (lf 532537)) (node (lf 7852564517) (lf 127554355945508) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 127553281654804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 130852890279972) (lf 11208417415)) (node (lf 846771849111306380) (lf 1116988373152940048) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 7822320307239519846454) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727329300533) (lf 16846274792) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95668115988618) (lf 819744752982736926) (lf 130857722904632) (lf 95668115988618)) (node (lf 134702859493557) (lf 9150341751067296202780) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 9371900864724097204300) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528305946681) (lf 9002902895471056437256) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220745) (lf 963877534855512118) (lf 1220745) (lf 1220745)) (node (lf 1007679) (lf 1144001175227056158) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 1130512367651176462) (lf 16980353181) (lf 16980353181)) (node (lf 3547567) (lf 882783598196326414) (lf 3547567) (lf 3547567))) (node (node (lf 8412526040113556504708) (lf 1117010368419266646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 7896107278036934131756) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 129753513418790) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 747680007421476886) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 114359276339222) (lf 1597579)) (node (lf 1384489) (lf 1134992876326060048) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 954858784151945262) (lf 127007083520135) (lf 127007083520135)) (node (lf 1049465172316979368) (lf 1130538758749208632) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 10939269136) (lf 9002893904764476096550) (lf 1138699)) (node (lf 1071961176664227982) (lf 109955995140112) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15034097868) (lf 1117002666804314176) (lf 15034097868) (lf 15034097868)) (node (lf 9298276040563618513076) (lf 6124958618387998687240) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46731190509587) (lf 810740302842593320) (lf 1099008064604766276) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 1144000075715313692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12691900407449987498068) (lf 1130493675550572552) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 139104664527069) (lf 7231799293808627335180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572181645) (lf 117660831105088) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 7896026211044618059816) (lf 4362575901) (lf 4362575901)) (node (lf 15101305041) (lf 1098963531162615828) (lf 15101305041) (lf 15101305041)) (node (lf 3162391) (lf 7305586274501646270484) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000343173) (lf 3391835) (lf 1062940782530707492) (lf 10000343173)) (node (lf 101716168319113) (lf 819747494782369808) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035271) (lf 1008905279020466228) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127393965) (lf 114362498113606) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81000834017446539126980612) (lf 136347495456784) (lf 1108013062823002150) (lf 81000834017446539126980612)) (node (lf 532525) (lf 954875276826345488) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 963886874261880896) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 6789140484234552836104) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117110136348821) (lf 918828892922937388) (lf 130857723019334) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 783713200876404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 130852286693384) (lf 2056415) (lf 2056415)) (node (lf 8523849849) (lf 1062958373106401292) (lf 8523849849) (lf 8523849849))) (node (node (lf 1843359) (lf 963880282359513160) (lf 1843359) (lf 1843359)) (node (lf 4362592287) (lf 9150503887250951602216) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 138004682424342) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1044936278552281108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3277175) (lf 1044943976207532068) (lf 2617368583)) (node (lf 15772000427) (lf 1008900880973791248) (lf 15772000427) (lf 15772000427)) (node (lf 1053954476615417994) (lf 9372062981116543303732) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662547) (lf 16846274768) (lf 16443662547) (lf 16443662547))) (node (node (lf 43431850270731) (lf 918820090991370268) (lf 9076689898154307928120) (lf 43431850270731)) (node (lf 1482805) (lf 1117015860944044048) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 1117002666804363336) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372063017957968363734) (lf 1062950676256456712) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159239) (lf 954858784151855150) (lf 134156257230936) (lf 12282159239)) (node (lf 101717107974313) (lf 963857187447767070) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369933) (lf 127553751842828) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 738668410120208398) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 963886874261880899) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 7822239236948668891180) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1107975678689460260) (lf 15638241477) (lf 15638241477)) (node (lf 3522869) (lf 129757942546452) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3506559) (lf 1099005863434027044) (lf 1122313)) (node (lf 8707709974640019669132) (lf 918833285130780688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9298059833138968330294) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434676557187076642734132) (lf 138005219967094) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973581) (lf 900827138461597726) (lf 891820484265033796) (lf 1140973581)) (node (lf 103915996881045) (lf 9371720694350722990108) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 1135043453861691470) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 1107999866670202888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101165137297544) (lf 1144014371850010678) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548459) (lf 6420241649148895789096) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 138004279705614) (lf 6510338079) (lf 6510338079)) (node (lf 3260681) (lf 891790797451083790) (lf 3260681) (lf 3260681))) (node (node (lf 88858040197222780681601030) (lf 1135030259721961539) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125907571875973) (lf 9150503889449974857772) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638257831) (lf 1130538757541249062) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 828744800714293270) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34473 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x113c22985df0c3210b421d905b20da3b0c833805b07c2072c1498f5d0202023c3c187810fee211c40787e925b6138c2708fe920e24b6432e906f0dee0f5c1ae82e525bb05ac7d452db87b610642f9907125b219748d3906f0da21bdc56c52d98dc2192c2e845058202141220ac3db0346202c3bf8415011a023c07192cf0a0b4a1c7ae45038a0614ec28251e180f6478296bc4a90a014b5632e85e90ba14b4e0bb8fa8a2f30f848bc52d183324a3a967c02d00523c920a7c3db0832053c95b880aa59b17cc2738418a597023419ec8470f010cee19d838506794a8601e92a0a59317743808620a58f01740508006a58b1ce432c52c3838e08ac960c20124de023295fc65d0dfa1b8a95ec3e308454aee0e381090626080c95cc1510fa64ade42987a2861f01d4213430b861e0df418551c180f64702353c4450bbe186a350c6c90f39192635385b70d41191e32485b50c8d4ad61c1837b0e754ace24d8567091d4ac62f681f6a55f13242a646518c4e1942956c0a5019d4aae32e85e90d3d04be1f085ed03ee04bc09f802501861032954c3cd06694a9e2e68024a2a3438c8a286f722a14a960728f8ca547029407852a1814a034a94fc10d014a009294ec65d0d454a6e0e592998c12087294bc3e10aca159c20647f586f21fe43fa5295864221ec3f0c8650fc14a4e13c828104ba0342948c6e10dbe0ccc27f528f814a0342946c18b030a0342945c4ab0cd14a264348856a50f02940795285839a09740125283a4ca023a934c05b24d14a0618a8202a4ff0a0c329527d802e17428edd1db0731105e1ed8416a4f70f6c033841890b31f1c4298858a4f30b4c1cc52778dd61ba4873527587020e4c13b5273839618142e8527180b2016c853526f8caa1de2936c3810a9949ae04587c38f862176434877a8fb321743ec526987b6105c933c08b24cb201c4338778a42f005490b482990ca20a2931c5d10e2e198c2a6526187b6071c3e6880704061abc20c525f809a102a92ec5f90c39496e00387c110ce1d7a92cc1c5237e078292bc3d907dd49564338806a4a714e42a5848697330c545cc41dd838a0772928c2970ca5492e38b924aa49f1e2c3e2524d8ca6096c1cc524b8cbe1532924c1c700c60c4c100924786b249163e688670fc5490e34d8726a483115c2a9846482bb05742ca81b881b3165c1ea873a81ab035400580d8a47f15b41fa8486a47b1c542c986db0e7148ee0c183c901d206aa91cc7150d7e1ce2235c6970d0e1742233c4670a5211aa91bc7130ade1a34395523589da48ce3b887b89a23344466a874119a534463a687551a211ca62b98728a4631c4c39387290cba178c2e8522f839201042f582fb047e07d2916c04d080d48ae00d80150b2a03ca3b1c0070ec61d82914c62d08bd10ae03c842aa44f1c5435f87390a7619a2215c3e309f6181c215522587a61cf2911c5df080948862f082390c3d487e0e583250476086a3cec3cf0e6d1dae3b5879c899b131c266854ca43b16640e1521b8bfe086a145c6090e1502a6054828b01e148662ce84a0a42f006c079521585b60e62909c70b174148461698336a41f48043f247678ece20e42904b2387c6058c2154afd97fe2c8c05c8afc8e7b1c5439e520d90a61f9a905c3e10392013c012520989521532903c43b0f951f7e00280010fbd481643487989b0b36146c1854ca40717b402784089007211c40147df824e1f7c290520190d21f0a8ffc4dd0a4147f60d780f6a3f710fc3e5c5fd23e91dbe3b787ca815b062c05651f990a620e28fbc0ab01e510961f18424a3eb0f8c21351f38c0647c63058298a3c30f8c8f051ef83ca00928ebc01b02d11ed68eb87b4a3db124c8f5c7730f7547a638a873aa3cf189c32751e58ea62d928f1c715043a1814304873ca3c3182c21351df8c12086a8eec1cb0439476e33285d0a3b306fc0e08aeaa3af21dc4244139825a04e401251d584b60a728e9c56d09a947461f1842aa39f0f8c305842aa39b072c305821ca397159c24d84868f1721743c5481b90ee206a3cdc8530f35472632e869ca36b159c24347dfa36a1e623bbc7770fbd471e2b483b1238b1c4c39451c390d21ff28e0c60b043520be424882d90ee20b2410c7ab10951dce3b988208ee31dc441751bf9006211c3e451bd8ae612328ddc61908a946e629091b78ffa46d64348836a3671f7443287aca363186438547378e2a1cda8d7c187031603ca8d6c2c9056629b28d5c25b053146a62fd861a8c4b096c31e81e704f1188e31185b30c49469e2df85c50c9d21c62d985b50c9d1dd63ba8870a34b180437051a3871a0a828d0c1cd039e0e628cfc25b04f946763e688670ff5466e22e854ca3331c4c1da863f0e55465e034809d001603ca8cac07101e51eae43787aaa3270eb412d81e3232211fc13c519183c6463e1d68276a31b0f941f3854c914f22a44538024a317143425384c4a313032c0f5827ea30f01e4213518585a6460e12d83ad073146060c08563032545fe15f82c914ad45f655880e9145145ee1678320a2f317a420546578f82195643387cc81f319542de865681ef03dc00980f8a2ef043401251758952135a436c86f10d945ce03480f2a2e321dc3da484f90fe1ef642787bc90eb21dc43a47b1875a09e23bac7750f612ffe8b88bff016e29828b8c0b501762b0a8b7c45b0909) (ReplayFast.packedGroup 6 0x4bc4270880d100e211c43388610ef24b6c8388059063a4ca47f452dba0ce1bb435d46b7811e087c2e9934c8ca3023c10f85d3052317fc30e408f8b5216942d182910dce41ac96d907125f240e402c92f7208a1c0497d906f07c617f404785d50f061e0482887f7108e10ec43187d50852080426e82830d6e1cb4328906ca5ef016418a92f6a5f34b6c14892f9208a4cd611d935ea5f34b6c14892f920b6419c00087830f021fdc423883b10c61fa483883e30bfe072c37385a50b464cd4188821b0c3210a426e85230e961ada99ac6e725e54be697c92db852200043c088470faa168c2e9906b0df641bc2ea905107c24b6c81c80590b5208042fd9334a5b717ec0e5906d259f189c3edc64f0e771afc2e8432b80b64bc2148c5a90b4641ac967873b0ba641ac96790670bfa0cac981904500021e0442387db0fd21dec43487fd20e21bc40e583e31ba2373c30d843b20a200bc2ea906f25e60c448e6828307ae0b2c1ae826520da0b7c3138291051a4b6c2e88721263719841cc432b8b4641ac96785a906561cee81c805926850cae000877b10d21ff40e585d320d64b3c83385fd07c637446e7861b0876414401785d520de19742e886270c564cdc19591cd26361b8427b873a86570cac1988398a66f174c2d387210d3e1a741d684b70c8e11841f652cfa68a4bec82d906b0ba64b3c81c805b000216a42d19336a59f072c99f81cb259d4d4e1eb8354a68b17ec97d47cda0d21f3410f906b0bb64d4c9ad8233208a1c04833906f26be40e402c934520a24d8482d85fd26cb10ec30f5361a6c24d8e2fc906ca6c341ac10f935326b608cc822935f207241c42fa80590e0241bc32d90670dce4c4697884e1101a211c43093110d6d4d7e380906f20ce41c40e585ff0436487c1888fe92626416c1f1931926bb015c9a253138be64c4a9adc6ff26b308cc82253578bfa18729aac7f710c54d4e835934f0bfe4d461149038a69f176c996534d8bf618729a5c1cb04354d263bd8088a68f17f421d85df0c414d1601792e110bb2174044532d843e1872994c089005605bc7d4531380b60f6c271931308314c9605280f4a627201c405886710a61de43d180890006054296fc01b01ad1f36834906b0bb61f3483393130dce4c94822870120de4ca481c8059011e1dec3c188690fee1ff441d92dea65317f40e5932ca64b4c4c37390670bb600043bd87830f0221a43fb88470ffa20ec3ea93252072071c02c92df20de1bec9409070a5bf17f48ff843b20a20f6401792dea3ff0f8c214925f23fd4c9698985fd07c6072c992821b0c32109a92fc4b724bd4c9698980010f02211c3f486e726514c4e2fe931320e24c9482293032072071c02c85f52687023c3c088470faa0804999c2830bfa4cca981c5db26054c96989907100021e0442387d5264a40e499dc1c700b24a062fa9280a64b419c0008781108e1f6c3bd88690ffa4c4c83886f10bfa176c9928311239a0a0c8fa843b20a20f6401783ef08c20f5c165826520da024631386448003023c0008090a64b1e0442387e925e54c4e83385fd07c64cec81c8059011e1dec3c08869108e1ff43ea87e9262641149939318a6274c9437c8059038e17f42ed835904060b7c2d6931320a24d0621d861aa67717f40e5933b267f411411d933d864e086a99dd0672676000402b80911fd21dec27d833310d21ff498d533ba0ce17f42ed808f0ef61e0443488470ffa1fa437c861b087641441ec931305be4ce61eb835c8f9b41ac834905b00b61f3481c81c70bee4bec2fd808f266f1e0442387d504024cd61419333a0da4cc63138652a65f0c5442387d526194bfe2fc86528f9b41ac83481cb0bfe4bfc3e69045265b08ec995c36904351f362ff81cb0f9a416c02d808f0f02211c3f49329043618641eb8a9ea6530c4497953118e5a479c83652ffa0d217fc83585db25fe4114981c23b0c394bfe83485ff039641ac2ed92cf80fe4a0c10d821d25b2186a941c5ff0bb641b4313925d040e194a930c3d705951cee1e9873a8f9b416c2ed9311208a4a0c81c87cd004e00bc01592cf20a23ea483383e10906103426893028f9b17dc0e3805b0f9a080414186e701161e0c3bc87f710ce203c93090710bf64bfc2e2865320d91f3602d87cca507016c1ed81cb0bfe487c11d8fe904360c9c838928325994b8e9718640a64f0f6401783f125c212ec989906f05fa3ea2992c31106264c6c991c4fb1fd14c860bc8fa8a4bf12e425e905124be3ea298fc7ab0f6d4c761318398a63717f41f184290dc610ec32e9051262a41ba98cd0510876109a42ec85d0ff91af60ce81408d731af42d586b8a62f17f41f186cf0df610a4837843b20a24c5601792e0a62700bc1f892e1096e41bc2ee929ca6231be4833530f838e17d418e8202a61b071c2fb8202a61717fc90f530990de4c1e425859aa60b071c18992f784061f3697b87cca6071bcc8375301850a080297fc3db038e17dc10184190622137437152fd850603ea97dd05b25f3419c02d907125064bc297bc8670ef2023a97ac29320d94bce1eb835aa5e30f6c2f984e108314bbe026817ea5db201c43392eb8ef20232974d1c310114b9e42387d4a5cb14f424252dd80564b72971c5c50d394b861ec85d525bf12e41f852db87b2190c32385c508c21a7c1f684b920dd4b661058207043e)) (q (ReplayFast.packedGroup 6 0x21a440787d50f1e1064102814d01d54b061f0840aa43f4b9c20c51ff8b6a194a8edc5430a7a13f28ebc38d052d3c961ed821f047a0fbe81c81c70bee0c4c1f782028f9b00f404e479982e23fa22d3c5dd0c4108761bf8296820f00e425d810907e205443fd808f90ce1e7a040d069011e041c040821d0b4e1c0483785d520d6414497b93508b4f087408385fd0102174c99693430b52168c2d3903900b202343c088470faa0804999906a8b4f17f4981906a843b08749a84505a3ae03c210ed0450466087408393430bfa0f8c04085a90b46141481c8059011a1e0442387d52502080c83891db0df610a4837843b0baa4142282c21d020e02042e985a50b461414373934300ae02343c187f710c6169c83883170d76139483345a78f061fdc41d877b10d21ff40e586e70bfa1bec833906f262e47fc30c91c0843b08cc9a8821d0a0b4be47f4421d8102041c83393430b4a168c02b808d0ef61e0c3c088690fee211c3fe879910c61f5413a9039043a41c437884e5062e1aea13ac5a90b460c4c101421d82023d7408393430bfa0f8c04085d30b4e37446e781cb25b641442ea906b20de19742e8821d1f5212ec08483ed024a049c230818d05be035431a869e843b04047ae804503324b4431b92ac820f041c373905b00b6419c10e86ff0e0241c4990906e843b4d448228233208a419c82d80810b4a168c13a821d20e109d608380810ba61bec83785d520d64144240861904e912061f0804925b1041e82d8107043e016c11982290202040c82290391eba3c940e585ff243e086c7f48327263241c220ad2f125ce4a02083d05b00b602042e985a300fe04040818f5d1e4a02948338415208a120481c81cb0bfe08ec90f81070c4112060818f2502023d74052805b0b464c9499a44158102416c0808f5d02063c9483380a500b6174c2d285a300fe087483885fb082a40e40e587cd043618841998107889e3fa41f0804909c6141401281a3020e053a10ec05b25e21384378880d100e211c43388610ef21aec046831725b9020610e848125820204991905b0bfa087c114932b20714c8e37f90710e0241bc83386e726434bc427092f5900e219c41a8521097a4c82960d35909014a060e39280a3b70c54189932320e1120610e810102063d7479292f523b61bfc838848120b64d0c9979039038e01642fa92c0a65f17f4995c1cb2655120610e91db0dfe41c402d848120724cfc941c1731fd1476e8ed905b26864cbc7f4805725060232997c1031e4a4be608086b71eb9476e10e92f504ea41c482281031e4a04047ae805b09024be481c932f101909d682281031e4a04047ae83d70bf637446e78ba51246249430982b505822e2c5c0906b20da096c13a8627052a476a97ac21d06e2087430c81011eba01fc822824707ae0ad497a8c08843b08749a8c1031e490fbe3eb87f7101e10642719066843b08741f79350a6bf0664068535b8c3a188c2ef844ea5f704240a843ef8bfe072c10e821f04360c440408233020241147ae921f064e02947f490712632416c1f1906707de13943fd88670f3e0544083810925f6009298cc5ff0396087c10d831125f2139c40588530f46054c0d19286843b087402b805502063fa47ae86b71e49087610e905b26324d0e2fe83e326854d5e0d780f2a68f04047ae5319811a087482d92838ef621a43fe83ef8bfa0f8c83383ef26310876835928304394ca62e085c300494c960e38781108e1f54994421d843a016c992808ca67f0f6c18e92cd261a4b9e973880ca64b41c43c187f7101e0cac83344818396016c6e88dcf0202040c7ae8f25014a4be440388670ef24c94013802f005641447d483e125a200942408473022215340d98504a64b016c04652f987b64b347f486b7835e4a1a10ed06b02063c94941821d20b6419c35b903925f2016497b9051264e1ff4434877b01194bde1f185db009210ec96cc48308111ade97b821da0d64a0c10e86b6a507040c792802f005641447d4848325a11ade81c932520cd08762fd81cb267e072c02d840f02063c940808f5d20d6176c2fd807f1ba2373c833808d0ef621a43fe83ef2506414410d821d25b21ada9a2c48108e615329a0c5df26814d0e0179318a66f13c42a652f9a072016403f8247268e023497c9050a66b05e4046802b1f514c9608081031eba3c9420a9335208910560818f2502023d7420a85f700b24c9414192c2882b000c20a92dda5ba3fa220ac5f700b20c4c2718151029e1e8c4298414a66b4cd40159320a66b17dc02c81c725834c9414192c0a6530804988c28301e94bee0228fa8a5ef4bdc82d52f98ef621a43fe83eea5ef419c6e88dcf0202040c7ae8f2525b6414401783ef0ffa21a43bd808d00ae10ac7f443ef805e0f640818f2507de0fc423084bb25a23ea296dc5df08761ada968c04502024b447ae46b7814a072c1f080490812102c012848108e612b435b47cda0ce016c20785fb00fe1f34828844f005e186c04685dd0ef641bc43487fd25c11f36052823b208a103c2fd85df0c364b6407a46b78a9a19460d980f2811f41a43e685a30b4a174c04786510dce1adc838906b04664114380933520ce41bc81c85d520a24d8c02c821f0c3e10ec988905a8d6f19449ad808e8ca3023c10f85d326ae1adc0478651207208ac822905b20e201642d285a320ce) (q (ReplayFast.packedGroup 6 0x477e0e5833323bd4ae63b18808a55f4b740a8529983960c9c30482168f03072c3c050718346070a7d4c3db1f5141be925854d022a12d2088c1110a9941a626792ae87e30f641f84203838e080a833c3b10731414607e808aa07301dc0e5833325313fa6015808c9f53138c20c4ec380ea4742413c4c30f4f4c2441347818c124cf2211c6290a99102e03d91ce80071e04001842d20d217f41f18fe9081641a4211870120de1bfc838865b207217d483386e700c6139418e86bb10c61fdc3d392fb1f5241440bd8ec2a0a3102c83484230dfe41c481c831d0bea071c031870120de196c373906709ca1aec42f88530fa6080c10f87810bfa000c216843520a2177c30f4423a0d21e042fe83e3000610b496d84231d854a0e27b9336a30f17f41f192f29fd3461c7f4525f8202021a822c3e300f213ec2145039a0d21e042fe83e3000610b492f90389ba3018c95d4dcf8ada135a213d24506b5102e3c090690bfa000c21683e30816108e037842688174a0c81c90450f020f8c001842d20d23b0c02c822b2572002403c8fe90626108c83885f520ce139421a92d3257641448378fa90bbe13442054423a572005c00492e91d8641a43c085fd07c6000c2168dd11b9e419c21a90510bbe102c204856d084613c427b86c10a9a116c2e844238f020f8c8348003085a108a979c42d084d4ba676192db800641a496d85df20a210d483352db8f0241a42fe800325b310b430d52d3845601642fa86eb262d4ae63c08003085a1f2c8345283a0d21e042fe83e3000610b492fc07b084d487e11992f2a0b7133c0bf4f5d8bf2187a3ccd1ff0c3d1e067ae8ec302fa3d74761904520ce1e64036903900d63fa43c0905a9ebb416c001843320cd1f9e17286eb0ff91e6682d8003085a41a43f3905b208a41a40019067085e414421684331d863d743cc90389ebb010c11e809c8ffb08ac3f5c315248e4a023f3d067086610bc7619051048a010c04e478d90ce1e323cfc31d09ce4ae498647998f321e0611385f700ce138c95d92d282b321dc3f5837882a7021c040c7e710a61dfa001d0690102014c0ac807b00f201bc03a90391fd23b0c7ae81c7243e1e0437386ff0e02419c838906f063a17d4272865b0d76217c43188530fee1f4c3bf87a7040a05440a9800301c202223c0d21f00ea3d740378ec300f23fa403d903900a6419c11481010f3e000418e877b0f0241c443488470ffa1f5440385a3264e41b4828521f80f640e403a8f5d00de3b0c03c8fe900a6411490dc22b06261e7a211c5fd084541b62fe93408f3f071c0808285000249bc0ff4159810241a40ac817d0f3d41ae230935e9e4b04245a6c4bb0072049a3cfd0690f3e0202430c4bd0a41215e3178652900f071c11493008f47197436f479fa0b61e7c81c85f71d8605643d186e70dfe1c04833907120de0cac270865b101a211c43086bb063a4a0a3d1c15902e61e7c81c815900a63fa4761905b0bee0f6c83384e30832201c433877910ae202c42987a302f23ea40848151063a41c42fd935a90af087c99a479f82b201dc7f48ec320b61e7c37386ff0e02419c838906f09c64bd4195479f84761e7a0acd05b02b201b481c85f7208a01ac7f4831307b6014c96c43ef89c60fba3f4c5db0121086e17284bf024d0566761904520b6014c10d807700e205640b0815f207208ac833841520e2215c37386fb02d641bc822822b1f5200ac25e82e5011a1e0c3c087f7108e20ec3f485250eba0d7242bd0451d8608ac7ae9067082a41c42fd86e30cba41bc37b816b20de17dc822822b1f520c2c01582e5169a4b0c07080e924d120e62e2865284373b0c822905b00a63fa410d906709c60fbc792903887df0f6c41c421ba0b6086c1f78fe91d864114029906709c6215c373823300021e0c3fb883b0a461d745204857a0b63b0c90f90390f3f17fc9ad43ef9fd23b0c82283db00a6087c3cf8f2507dd1e7e3088fe91d864114029921f20720824836933120d5086e7f48ec3208a416c1ed805304361e7c83384e31e4a40e441cc22b24351e7e7f480530032487c81c85ff20ce4b6c31086e70f3e41bc37d9071062e4c4a3cfc4e307b6497c2908837107220d4434885310ce215c405877f0f3e106400080890b4616ac001867d068a054296dc5df0bba41449ae906ea43f08ac2fb930484373fa4761904507b6014c10f906709c6086c7929039243717dc90f81069e4b01cc9a3421b89c6087c00c80010df21e0c3fb880f10760cac29090711572185437d925f20dd041e189930c810341a40408ec326320204761906902fa05c4822905b020e026c7f4821b20ce138c032844920a24c84969421b86220c4c90d41078f3241140328f25013a003c021803f20a23ea408386e725b6419c81c84e30bfe086c18892e8820f3c9404e803f1f52010c828800f00ca0f6c83384e3020e40e418993218df24ba2083c5ff0436188418885d3020d3c960328f24a6330f8c2fe8443084d47060e591c0a62f4a0432d93038d764d543eb52f98d9e0cea90dd03909b7072c90d44d989b214cc26d441580ce1052974c1090976054429092dd8f4e1fdc41d52dba08a0c4c2fb806507b64b6683384e30832202c42987a302a2042496952d18d9e140a963d2e925c11e3e2fd92be8ec317dc03381c707b6028414292c70eda1da43b087f7108e) (ReplayFast.packedGroup 6 0x203c3eb9377091d48be2718419085e41e68aa91210bbe210a0a7c7611e9a00f4819916100d24c4404e842d2712430c031938f2286138c2fb84191012203c8e187d726ee43ec0bd8fe30212053c0d192a305060804110908522ce48bc224916d20f244829c4c06926223fc48b553118ec23d34819916126224eac21693a900c6087c052806909c617dc20c880f0fae4e22988d1610ec23d3424786f900d200f4819939f043e02949ca87e30caa4ec48b3823d2186018c98881fea7630c4c9d7d0c3266e459a9cad085043e4e5418993aba2ce08f4861539586b20b849cb4761a06645843b08f9b24b64eac10f93952242010c0be817721f63f8c0848031275e4e7c84282e103b21f1c3cd8127096e12f496085e922d94e569d58069006a4e549d893af84d64eba9d8c21f02ee3f8c25d93ad275f4e7c84253ad8bb207748df83f0a75701a4057809d00860104890908504f609ac9ca8b83045a123a9cac42f22aa4e548b353a9a2864e3e2219166a4b7455422591668ec34e3c81981771fc6042401881771fc6123c04a809b013210b407f80a100ba3a34744925b210a459c22193a722861d8486153a78bfe17849d2d34b043207d48c281f2a74717b40fa538fa71e4e5a9d0c38704f94e3e0be9033021203fc050805d22c243ec92d908500824e7c04e806f00da450c8618227271d4e7e1219166a4b700c405781d1038a08b413582e104f6223c92d81d8a73b17b40f952bb82124aec0a8531980de4c629cdcfa909c61d9e3b3880aa5730424050803107b64ae47d4539980720f6408488651e494e5e0bb8fe2a72b47ec8a153938f361f1a9c8c043089202725cfc34106760c4c5cf538f8bee05f40b8817721f640cc99e8fe2a71b4e2c3fd448f82fa43ea244c4890a6a123a9b7c03926dd4e2e2fb80670caa4e26988820095b32b6456f850915a14e1e14991dd8c0a47727f8c29310cd3fae7f584e31fe13ea60328fa8a70b1a042e853838fda212a9c0c2d306094dfe3048218a6fb098c2e8537b8232009235dc4e50d754de6268840ca0cb16f43204fe7a0ca3f9a9bbc227020d4dd62fc93738bb618729b8c4bb0a414dbe25d83eca6db17749b5c5fb0df618729b4c5910b414d9e2b385a0a6c70f3c1cc535fa5e213849af53618ad21c8a9afc80b23f2148a9aec60323a14d6e3f787a8a6b3159426a53558c4e21029a8c5d507e14d1e10192e708314d0e1428200a6830dec19f533f8bbe102283cc03925c13fc627390789fd73fac2708ff0a67b138c6e85337847a01b404e53358a7616823d1c5fb0df61e8a999c1cb0c0a4d2c012932f85b20462434c86920914cb62d19256956712ec559506589c61394832532b8bee089c6e853278f7e14ba992c4d122f14c8e0378424a64301bc42f53138b2e06e296ac58f0b414b3637d861aa58711740564dcd9b9637342a652bba56e001a948c5db0c3d490e973930ca3c71c3432e870aa0df179420448778bf2479a437c7d7040121a6113903c90cf181410c48658f36001a214c60b0851217e2fe842890ab4634837476181fe1d82429c6092521214630092ba829f01940a7484780b24b0a097c1c9025d1ff602c87fc8f3f019c3cf43ef80ce0fba422c1cb23c5210e1f093128fcf01643f3480780b2201a13ac06304e921061f092d4907f019c99f47f987b64b32083c067020d1fde3899242832706040c941a5830606920d5c18303551c76387871c83b707140ed41e1838a07820ecc1c503b1077e0e281de832b06040ca41978302065a0c7c181031d06460c0819087db0f641f643f387b20fca0d6c183035906a60c181a8834f060c0d34205838e08120ffc1c703fd10661ed84188403071c100472f8e221cba3dfc7f90f7d1ece3fc87b28edb1fdc3b647838fee1e0a3b4c8470ed12036423880c8f4b211c3d240a390aa028a40bc855102d042e432810a9023219440847dd90ca1f723f6c86f0fd91d964378764902b21bc40a47ef90ee1fba41ec85310bd1e2643487888ebf219c3af45b190a216c2297c8450a5d1fce420852e8fe3210c29747ef907a14ba3f6c83f0a5d0de63f983788f2b1fbc1bc47858fe20de23b2c7ed06f1042e3ca810a81471e1405140078eca001a3afc75f000d1da63b480068edb1db400353178c064af2986c06726190cae219832a861f0f8c18752b183924ac2945c71725154ad62c792b482bb061c0ae522987ca48a2394c7130e5148ee2c4923aa45b0f84916522387c2488a910c5ff244102a603980a88233062408c46698e2e19a239ac7150e691ce638a87388433072c10c42178396085a22fc3e508bd06860c281a083ef07240fb41f5839207d20f8c1c903e107ce0e481f2880f0f84203440d87c21032318c7190c611c9e38987268e4b1c4c39247238e261c8a214c3e308510b760e782dc896b0f9c25a41ef839207ba0dcc18703711cae389872a88130f84204440587c210128efc07723bd41163039044a61701dc985523d879e48f206cc71501b1473603d91cca4070f8490151998ae64662989c47908114c261c68387066d0a0625484fc84f709ec1bf8280a60b10f48fa51b7a5c246dc29253018c0e47d297ac06f23e94bce03792e98c0647d296ec6270c8112062f28480a30b0f348c240f1835e03c23ebc7f70fad4b6e22e848aa5a7164c91252bb87c2197496a864b0dc9)))) (q (q (ReplayFast.packedGroup 6 0xa48908f4d014a482a3cac4970ee61fc2267c4cf22cd137e8b580bd05a2430c819814f1e2643ec1f79160899f45ac05e82d1218601d48a180712066002414685e103ea0b7c26790fb020e0c4c3e9920d06b21b9c92e44cf801217840fa916b09930dbc92e428d817a45ac10f82d1051a430a168c0731fe10a360a782291e2502f690f817921f602f40a78f131f36015414690c305a2486c81942d182d6487a05ec14f1e2602f49e04289814207fc07581450ec502f605e8f4d10ae459a05ec0bd22cd042e2df8838817b0cbc90f9161029e3c4c264914308660a3486185f707b6177c8b585f91f3603f40508029009a046c0e380551d0e3a2c20484610c3e087c828877b0ef21e243b1865524aa02fc05e8201261a3ea420c83a9050e0a2416884df02161e52264c5df243e45ac2fc804d08764b0426484cf0a7a1f2c95e80790a01133e90f85df009a10ec96084cf276645ac2fc80af1d1a3a242459069257a163425053bf805610d43b053b185c2076290fd1551fc6053c789921f21f60a34861822b00563e6c02a8101050a021c8b387790caa4d0c0ff85f70626450c819843f27a9487e7f1921f22cd4b662f693f4a43f0a34861814f1e264ec4842822500563e6c02a925f051a430c0a78f1327624214112916b0bf200ac7cd80550ef61de48e1865502024d0c90f85a30bee45b48a185dd0e02458496c814f1e2600ac3b0906d22414ec67cd828d2186053c7898101045209042f0802b00aa021c3bd8779238619549a185a30b5a17dc8a191612762042481980790f9610b421d876122414ec6902814f1e2600ac14690c3038e3e6c02a876301423d3402381f505be0bec09384bd22d9487e11785d705ce021c3e181dea0d7012c9ed428da2ce3e6c146912120d643ec90f9085065e488290fc5df27d60b841718fe322da1344026832f258141ae2ef916b0c0a08ec197861e851b459c0a78f131f36040402a916b005e0a348b6906b21f6487c842822f010e1dec8e19161086a4b8290fc23b0c0a178492e836906de4d2c00481f4a0d7053c789802f04664f5c3bd91c324024f3c8429221085a4ec2146c14f1e2600bc14691671f3604048b58055277e02243bd877f23864804906941521f641ac11c908527d6053c789802f1f360154080916b22ce4efc044877b23860a34900877f241a41ac11c90850bb2495c230941521f608cc9d58f4d03ba09941708fe327c6011400993fca0d7053c789916b282a43ec1198605277e1774017925d0dce05fca04921f210a0c442ec934b2756495c009800920d63d32a0ac5dd0476504e380925ca82308e40fa53e3a2ce3a3474494110bb24f8aa08c2df029e3c4c0178f9b00aa04048b393bf01121dec90091c31d1a3a241f89257096e11848b087611fc601149d39085045e0774132819925be0502146d1671f3645ac3028077261643ec146934b047242149f582e102d63f8aa07c66105b94fae0a78f13046600b40808055010e1dec90081df03b2176413591211e9a215e9f69154851b053c7899167261643ec11980771f3604048b5860500aa3a347448311051a215c84285e1274e08e4013925d010e1b9c3bf920d06b1215e0a78f1300aa00b4043877b0efe480490681df06b2174c2ec86e72242186c197c44522a90a36194832f22d618147468e8927d60e641468856a7d70554188814f1e26459c98590fb04663e6c080805522d64fac890802f010e1dfc906816b1fc60b94170916d210a177411c925d0dce487a9f5c37f05be459c98590fb00ee072c7468e8907c2177c9f5908505c60b848b68fe3009a134435e80252586103235ec0450d7950362f6804f2749502e10c918526950c9603b83252695502602585eb060607d2a03c049080d501627c91d0a80717b4027840ca803029c91453ff84d628e29fec19901ad4fee3bc92551f5245829e1c14f1e2610b421893c30c3d4fe62e285b50d454146014805520a14fde0818000a7eb013c96053f388da15329c9d39303bd4fc621c93e8a6af01c49ab53ef8bb21d829f6c5df088a4fa29f5c04f274d4c960269324a7d3012442153e7894e4f9623488170fe14f8e8428047274f08e49d353e18bbe4eca9efc779010d4f760a78f13004e00b401590851fc64f6e12085e127b30be40fa53cf85c64f3a9ebc14f010e3c4a9eac0790f954f4e23093d18bb2495a9dec5fd27794f3e2eb81dea3fb195492a82011f520a0c8fe9032a79b111430f53cb82760c229e4c45b0c614f1e9078358a7274e4c0935079829e3c4c83c8431009244829e2c1af00e24a1a9e1c5df22414efe0a793bf1e254f0689093bf886a45829dec43f061d4eee2fe861ea773053c78993b7886645829dac077274d4ece21d8408a7634b848b053af8c16086283cc14f1e2610b42189078a48b0b84189939f248a0d529d5c03304d607729d4c03905c2077a9cfc0630626080a9cbc5eb03e94e5616983cd06714e3e2988500a71316cc8fa5311875a467a951c1570231496e121804100da4e9a917c5e103e5217e01d85d90ec20b84402876f03bd1d8625d83f0829f05c40a7448fa41e0d720a7d0330ec23d3401e814f1f360174247914300de459c221933710be027486184dd043e091414290fb062607fc3e992b725f64e5a247d033029e3e6c3b08f4d007a458492d93af00ba00f42fb9167245e) (ReplayFast.packedGroup 6 0x510c3e054459bee0f8c72480670bee0f8471a80350b72062c0c381f3043e39c41218d3b020610c40458779288719549a192fd84024bf46c054418a96062429c818b039600941f085b9091a358ca208dd903e608e47385441830a09ac4a088d1126302dc448492f8312062c498892f00491fde2b783b10fed1d9e270876725e150fe305807b281950f617d81f0a87702ec0ca543986d605faa1bc3e707c613faa1ac5530176065442b9428a86717942f184d2a8631c64a17c62d0a9950b60e681cb052d4fee18193faa8570f841f28484a853154c23454278d121a642e854258b7e16cc351542388aa113c2fe91d0a843155ca0c541f8bd24c94960941d81920682a0dc5430a7a1402a0cc3a9016a0652a0bc5710d1a504e1db8726a80350042a6538b8aee4e2a9fec13306154fee2f581f6a7eb0d941068246a7d70f4c14fc6c70b261ce214dc29f070e0a6a9f1c4a70fdd4f76103833aa76f1b6c9db53db826a13529ebc58f278f0f4c8f453c38ce619d467253c1896204629dcc5330a014ede0b18338a767179c0f953ab8cc612d29cfc66510714e363648738a7170edc8e2446988ae11a29c3c68f0e4d4d962f18090a6a3084495453478ed216c28b5c569076a163c1e791c50e7247a431a916aa6431a34932482b8bca4b023bbc77710554bae2a1848aa4cb0ed492fc5690e4d487e22b8462a43704ec26b51fd878a16140a686af035a0c848dcc7e10f7145de2f48408a2db01cc14e516b8c0248c28b3c4ad023145863d9882aa2ab162407481aca287179c0fa512183c60c1a87dc4a909fd430e22b8496a10b01cc0125079a3d6125a837c6072579419e1c68278a06712a42694fe3870e09e27a6c0af04f520a641484c09e27215c23243a38746156405d8e8b8246065a743c857032d2c8e4388f5c90af205c3d747c38c0e4bd23c2c4d709a6013483744df8bc61a7c2e28640899f081c14b44598ee6124a20bc07908490cbe02c84330bee02349328418863717649d54319897600e48dc83f0851b178402081f284d3110c99042678bbe4d920cfd3cf05c64f1a0a7c5dd0bbe447a0a4c05524bd03c69d487c3000102f60228141030a067c2a640a3a2d602f40789167065e0bfc8a180a30bee430c11d8f4c814743ec26f84cf164645ac05e832f05fe450c42b916701e20a3406d814f1e263a1c7458fe320663fc47a6823b218602340e283db0ef61de4900865524aa07749868417083209a4133831b063205243c2876308b2028a7a6c0bd029e3c4c146885709be2c8c87d84cf1fe23d3405281d101e245ac123810d80e604327f1d16b017a0cbc17f9143210a1de432a906720f23f8c03890fb09be133c0e88b2310ae03c4146814f1e263fc47a680a501f605bc0ad8505048d43ee83c8fe3099e0cbc2ec85d722424c948b6508589be2c8c8aa5079a2d602f419782ff228603c48b3907921f6137c59188570bf20a340a78f13011a1de432a90670ca616d41b8861aa0f3137c2678b2322d60cbc42b9167051a053c78982e1011a1dec3bf9201241a077c2e983d70bf20d74423c6e70c35137e8b580bd065e0bfc9dc9142899f45ac05e832f05fe450c0a78f13276e459c0789085048243ec0a78f1322d602f419782ff228608e486185f71646215c14684cf108e1de4141865524aa137a591d16b017a0cbc17f914322ce03c40a78f13004e00b4017802b00524f7484291211fc63d3487d81c904720f840529079218645841f7903300e245da197d167065e2c8a833c857051a02f48b582830526430c7cdc5f704013a36351869d05a6419a26fc107261a106426f90329647053c7899121005e10b405e8b2322863a340398071218640cc2fb93fb23f93a368908b232286053c789802f085a215c14680bd1d1a42142ec8ff11e9a02948fe8779051a02f47cd916aa3fb10b48aac857099d3fc69d5810324d53e6e9c580f50526430a746d1211646450c0a78f13005e459c078842d10ae0a3405e82390482133c86190fb0ef217dc32a9255273e0804101841920660a0c26fc31109ba137a591d167087e455242bd16b22ce17e405e814f1e26014c02b805900b640cc861914305262c8c8e64839821e0b72282c073270d137e0d780710a09133e146814f011a3c4a086c29301e903c605e810d01e10bc61ea85970e7103c68b0914322d602f4178814f1e2603c4842802d05a2430c02c828d25d645ac05e82d1218617dc178814f1e26016414691fc8993163c39c42f1817a45ac21682ff22860bc48b342ff80ea4ba2178d16b0bf24f0a078d16b01e210b48b385f90bc2187a078c0f1228602f4086d167277a4552078d16b22ce178407884c901e2053c789810d1fc600ac8b385e1099e45ac05e82d121860a340fa800b009e4484178916d271a06d2178d41322d503c60a78f13021a3f8c015916b017a0b4486185f7099e43ec26f884705060bc400d80f085e345ac05e82d1218617dc0a78f1300b204347f1802b051a02343bc92550832137432a930d0622137c26781af02d106d625f9350821b459c2f0916b0bf2133c0a78f13017a0b448618059051a012c9ed81f509be0bc417f810d036a1de441c808c836f13741889346836b04348b580bd05a2430c2fb814f1e2601641468e8d1d12195492a930d04021064188828309ba05a40da81b7073218bc9624839805e)) (q (ReplayFast.packedGroup 6 0x51947108d57124e201492b85d91b960b4411c8942924f040c3c1876f06ae372c168821f28da4144a228d7486af08bc18d408987fe0184a328d5f1a6e38c4014810301120d5c6eb831b0bb21f2419e89271fe2414402c8d7d28aa37ca493c42d08624ba472243579a6e0224a3783570be2180c30292711be6022c3bc91af06490d5e313894306ae0154a2a8d7c86af179c048846101125194718808b0ef6470c92b85d51cf20d5c6cb936f1cc10d5e02593fa864b19544038d7c85a307241c08539128207c4008808fa84e1c9a044c627043e08a411782331be6375c70781cb0c0a179c4a0945300221742030c3ff072606241c0818b04ee482ca37806106ae357c718802902063984493821f045208cc6cf8df31c1e39f430282d126960c946be83111b6e015427280890ef61de48e1808f25c24bec73c94091b2d249e13286270bce51bc730818b0312482c7188103005207241c9838924ce18049788e4508a2016c998892b01161dec8d791c3052e4b8473c865d0ba2249c11a83d71c1d4bc630083e323a21744368864ea4cf39843138541071239f49338e450c06519a933c05b24ce0caa6cfc21f045208cc6f987811c1d24ae02d81030052022c998877d05061f64165435786ae24ac1ff49598bf2193a495c5410bf2189c1c4946686af17e41ff8381072609dc2f383570c3a08e431389298bf2250a1abc5f907fe189c1c0839304ee179ca37818b0312482c0e4854b030a14e42a381870df6134c393864106ae009449491910c3e472c0e14929831206140fa81410c3226f44e189651b3e23721abc5f9039200443ed406187fe189c1c0839304ee179ca37818b0312482c0e485390a8e34a469b85f923f634b4699895906ae00942e8804b03ca346426a861d09761b9c0308d2100ce24a437f8d2507ae089c5d549299a6634b43b38d4480c31b9c6998d2d26960b443618d171a8a01843b343579a6647ec69685f9031606249058d290bce14e42a380111252348411c934b28221874168836305be1b9c68b8d2500c20d5c37d84d31a860f5c25c899886af34941888d331a5a15042a38d4509fa1384978892b10160b149068356925334cc69685f90bce15042a394730c3a24a46a284fd09c251de4959475858a267a494cd331a5214e42a386ff0df634942698d43044e12e449454739a66090430c8d2528e31be41eb89aa92b317e40e4839303120e240c5861f2442079469091af004a345c14b828512b151be0c58189241610b49748e2b1a5a34a42178d329c5738ac21884351c8138ae71084331c5547c619e814881f70e4c1c4818b030e03ec8f8830ea8db00a4828808b1aea01641498de8a8cb1794a324d6da35e35b2a35d1af1ae551a608081031a91519e39c864ea8cb11dc048546380b61062a30c62724e5516e10f809c937f06240c589bf13820092a1ec5e527ed4a9e0c4818b0b964a9a9fbc47708114ca625c8766970708ac0464b218d1a1c9a467c18903164ca23c7c311033d0ffe4678381072609f46b183ff1c6a1e3c69d804128922e0c5908e5926a7112c7384b219642392407f8a5720db10bc7324b838f1e34ec74092e908823962590d1af1b011e3e1c0839304fa233c1ff8e35004e358c3c78dd9009639c471a878f1bb22e0c590842d08621f2c7244b838bc2087c114823303e237dc70985ff28b64d2a590ce350f1e37642f08d9b17061dec3bc877f2386481432a920d036a3a0c8368b211c922fd46fb82390bfe07c4a1e934b05be384c97ec31126a52fd60c581870bee201c97e4b219b3638d40c285390a8e399426a936f0976396421f8bf501762c82836c5e1000a01646fb823903e2399416f8b4c8f1f040c117831b0f920cf4738878f1c92016c218808a8f1f08bc18d87c9067a461c8288d81277a39621ffcd63004e013c021804d2892376469d8d9b045e0ffc3c78b839cca4fdc0a484331b02392472c93bd1ce11e3e117877b0ef2480492a81dd2762168c2eb8e711c263a0c3808e650f1e41b4724478f80b610cc1958b8308323a241b284dd0f1d0ffe0218d3b0206013c6ec822f009a366c01383ff07fa51843bd8779240249540ee81d92762175c16f8e711c263a0c21d8e490e02399419586a30cba3a22a30c42d0001517e05080ff017d517640287830001516e1b1861ca8b346bc6be54579c7e10cc7294d9f8cf2048c6cf54558316061c14980faa8a70e3c2a38781287a19a2a28c0f30539513ea27804f00863472a27cd2900823722a26d1af0539512e02b92fa919f233c74054499ac609ac6ec5447a88e0a146fc54478a96150429c85471b0951160c5818701f525060c4818b1281510e937808a928307cc0e485b9004924fe0c4818b127e25040125441a88208841178d20a883370c1148d1c928f375c1108df292870e4c1c48653127746bc14b48cf87020e4c13e9441031215041c4818b1ac637dca218025039216ec2e185c91bb209ac1108919288e38d4a248e491286233c49d8411128e39c430d864f0d8e1ce2467c1c91ac60e041c9827d0a9614e4467893f09161114223824a919f0614a2288cea89347d421e843b0495511e1c0839304fa07246ec8d6304d60614467854b0a720fa4246893f288b02dc446544387020e4c13e94411bee358c0c5818707c20f8c71a8e49006a17dc03394451bb209ac2ec822103ba) (q (ReplayFast.packedGroup 6 0x80c15682048123040c0308d1b09c634842fb8d31007e014c1c98381030a0e241c78d25066a0c4c9bb8b0d0faa02d405b880d17c2321420c827d085e11dc6944061807e01ac036806f00d2024403080fb09c605f40bb889101fe35c46b7932b1ad122466a98d512656352a3e2c5f71ba103ee6ab80ff1ae902466a680ff1ad501866ae80ff1af500fe030803f013622ca01fc3ff00c2224c48d88b307020e4c01f827703ca233c0f381c9254e024431b85d107c608fc121823703c606142a08389071e151c0c3817102ee474c44b833509fe26f446e88ff12ca25bc4df8123029a361a01fc3ff00c2224c48d88b30312062c01f81c9008208dc121823f004a03ec1f181850a820e241c78547030e05c444b833509fe24f446e88ff12de26fc05a814d1a9903ee1f1891b0312062c44b88a6807f0ffc0308893123622cc0c4818b11a600fc493888d1122519a01fc8d1006a018444983ff123622cc469821f012200fc4988461063609ac3e2878b28be03ea498c54b0a8214e42a38dd3085e375c8fd8dcc807f06242a3818b114e295c01f892704d6474c6c48ab31ba5234e468809108c20ffc0308893123622cc10f80ff11a635b4a35803b0bb2514c18d48d391a203fc1ff80611126246c8d78d731af610bc6be91fb1ae903ee030889307fe246c8d78d7b1ae605f40b8817707fe0184449891b0a8e02448e9842f11a612ec49888971afa4ba407d493180c2224c4598389071e08f419a91fb1b5a4bfc7028de906262f7a469cd971ad24ef46c848d187fe0184449891b116635546a78d5d11a235746aa821f02fa05dc6a9885f1a9523462178d5f23f6355a048c0611166025c04848979c6251a472240918312062c04885b90b760092048c3ff00c222cc1c981890702062c4a180250b8e024412188968123251c0c58189128600941ff806111664fdc04888d3046e23441358dd6925f0f5c4c348d1830a2344498893e91a70e4c0c2838905325114a2388d3125e02ec4ad53f7919e0ffc03088b307260e0413b823707260e2473a91af052e4cc24a3c18b0312250c01285c707fe018445983930702191413b82431abd250e1ff8393070207242e4889692371794021844727ed22ce030891b241622ca48dc9431abe0e4c1c081c9001e072c13b8dd7128e09ac48d48b3928638c49ff8d5f00c246bc6be80ff072606241c085390a8e062c0bb8e6109aa365c25d88b30576009452d804104ed51a62178e60a7ff250c6af91af1afa03fc4a18d5f00c20e4c0c483810316222c012804104ee4ffc6eb4943912601841ff839307020e242ed844b0c3e17e42ff88cf05320104a228277288e250c5bf8d6504d6376a4a1cddb044237e2449c06107fe224c72e86051caa08f44a1934aa8cf025c0125453a37e495a4a1c6050c4e15041c4894326e925060208940924f249c6aa52ff8a96150429c85471aae09ac6e652679afa0a146f952538c4e4bfa905c18903160f84021802492770e4c1c49266924f09ac6e448939ab2224c07f91af1af1246e0c4818b1232246c012489784ee1912449d1af1bda3564030839303120e041c4818b052e35e41428897112600940208277000609ac528406180c239741ff862700c239542fc865307260e2449d83ff00c2249c72a83930702494c9058276a4a7189c2ed87e90c86514c929545586d6091a044c3810a72186c30f8089048d482e0c581892416113c910545387c217e40c483810a72062c0e59273004a0fe45c7861aa89b376c70b906b1b394fee8e18763023e0fb29b7c6810cd14bc60e5823b170d49c672984351c4d481e2d081c2970f176c1c785470c4e4dd42e887010dfe19a2493c061124e17f41ff85db07c6152c1c98189070214e40c58b87090e397431386450c8209dc0e480250ba207949ba8b8f8d021c9a5c3d207124f3954030c92700c239d2577c4351cc124a61198e0e924f018469f91af28d20e4c030818b03120e0449382772416493c2a585410a72151c57785f10bfe37e411489291b092bbe8d7839300c20e2414e818b03120e044938277241607240c285390a8e49c410c944725e200940f5804b09aa37e41148aef170e2e3c0918d9ca5e3511c48e82291bf149c603091af28d20e4c1c4829d031606241c0892704ee07240f28239004a511c44b526785325112927c029005e3552493c18b030e249c92780f328d1493e0308393071251346e3cdc705660aa452a4dc794a20afc5354d9f845e08cc6e34ad997c60b0454f492980aa201c3ea833d23f638ac045492780c234fa168d24f017d0226380872680c30ffc313806128ca02242ed80910c86118449482d115b2087c4938d151a3a34a4135831b00661f143c5945f28aa345a493c3ff0c4e176c321892905a247eca32892b1c56249a495c02d0052353a493c18b030e0ffc2ed80910c4e190c4948ad901e6087c168846128ca249c02d892b1b923554081826b011635cc3bd878928bd2b662fc8541071218749a58943a71a193a495c92700b60ffc31385db0c86024449482d108c251942a5818b030e087c49591cb0c3203cca34808b0ef61de48e1925524ae0fb42d185d9096e518c6e984dd0a1a2b62495c3ff0c4e176c3218929039617e41c085390c361c9c32186810ba224f415f898685a317e411c82d0924f0ffc2ed809108c2189c32191fb0bf2) (ReplayFast.packedGroup 6 0x249c6b180a102fa05dc7328e131b36138c18992ba928722940a188a701b601fc03e885d1c6a39c4133c5fd04cd24fe07593de914b0834453807b00da21be72489431a750836453895f00f639241ed80771b7601cc6c0886f1a7624fc42e8e3500a639640c389271ac600a407e9051014228a44528a430ef608343b181451519257e4378d3b127e217471a88a71cb237dc4af8d8100ea01c44938e491b76358c01480fb1cc9257e6fb886f1a7624fc0c3885d1c6a229c0298e5912be36ec03c8e490bee249c6b1802901fa41449348a290ef203a44dfc6550401257e4af8df6937b03ac3bc495f90de34ec49f885d1c6a229c0298e59030e249c6b1802901fa4144050877922fa03aa437c93f030e229c02985410a8e01a4036806f00d636046fb8e491b76399427f85f709c63ea45b48ab5101e0384437493f90ba38d445380531cb224fc69d806900da01bc0358d811bee39246dd89271cca05dc0e385f71ac64ae46cd493f843e217471a88a71cb215041c4838f0a8e39c49f685df127e358c07e93cd1b0217fc2fe85fb00e237dc72480a3067e141c6dd84e7063a31e249fc21f10ba38d445380091cb20e042a083890bbe4b049e686230bf217ec91b873d15761d0455e485d914e014c004893f12be01cc0368d811a7604044de822f046639c46ec8e130bc22174a0849bd914e257c0368d3b005e01cc6c08101127e014c0048393070206140c5808b0ef6470c90089bd0b46495c73884612442376413c81dd01ae51224dec8a712be01ec72480731b0224fc0368d3b020200bc029808b0ef2495403b8dbb1f5239924afc93f114e257c69d802f137a37dc69d8e4912ca39924decdf712be34ec49f88a707260e2403a8d81052e0a140808a6c92cb08a402985f701f636ec0388d810202510c403495f9bee24fc45383930a820e242a3806900de01ac6c082971c9236ec73284ff050a138c60d495b82ee366a49fc93f1a7610d4732494784520a14189814924de07fa49fc8a700de41b472448a7914e39c2498ca53017629fa493c04908f24a32453ce59031206140c58187127e47ec4938e491a760f6c02d8931043e0ffc9f68e35086200bc8d78d81093a118408088a50116229c50b8a290ef6011407393fb1b3524c672c8947126238d42ef93cd0bf23a02498ce590a9614e41f48930928f39644938d3b23f639242a083890a72151c9f68e3508623a042fc8b230c46187c2ee85e10e723a0c6ec8e6509a61bfc25c8e1304622eda4a1c4331cc924fe72c89271a7647ec724803f27da38d421891af156204046c049278a9614e449387cd272224c6246849c924f0e4c1c081850316090c01f8279007a033a469c1890316072c03d802491a300f406848b38bb200ec93581dc90bb00bc83582fb1b363a0c42e81b481d7071c3c68655040207fc07585ad028a1d7a449c58b0355224614c80f690cb36f46fc80fb1cd11e962a0838923d11e1e03d93ae842b2ffc50e408f845237ca044c2331bc100d669d8d3f1a6e00fc01a8d1700e63484044821f044e085469240898c4e34dc2fc85db007e00d468b80711a3601cc69080751a5a018400b801907260e0429c808f042a090413b8643011210b441f92311a89023e31385f90bb601c468d80731a420e241c78d25066a0c4c3298a3f048e023c13280711a3601d469680731a4234949bb87d10fb20a0c930408f8032005c3138009070214e4321808f03ed0fbe37f861c842b005c00c85f9170d00d669b803f006a34b403d80790712036c1c982971a420a141f78865038e346c68a80a100a600241c08d3b042a176c3c382770f4a07d2432cd1b1a420e241c78d250fff0cd4113831317111e9616f85390a8e41ac17d8d331a32135c6a184bd021200c44af8865024d1e1e917944116fd0fbe69d80351a5a34dc1f7843f1a610fbe1f78d370bb600d469685fd043e00fc03d8d21050a01e468d838901b60e4c14b806100a60e0430d87871a4a090437f836704ee351418e8bd08f0f0a1468d831303fe1f443ec926087df34dc01a8d2d007e01ec690828500f2346c1c480db07260a5c68a8061071e09ac68e82411a4a0cd41898a68865f180c9984035806a34ca10ac2650f0d00d6698832f1a4200d41418d3f1a7618149984035865e34841f78d3b0726036c1c4829d007e082403b8d1500a6002410a80350f0f09ac9d98d1c806b5194694842f1a36138c2a08547081e13fc5fb80350fd2114210ac39301b60e2414e8627007e085410480771a36138c68a8053002e002400c83810a72099413b85e703ea00d40478640806b118423b8d29006a10bca2f87870f1649543ff932d08310fbe01f80771a36138c2a08547081e13fc0308a72865f036c0fc838907260a5c092cd3f1a6e17e49988d3a81231b1c27e406180c2024407f81011a290246030803f012234546a4807500e601c46ab8d511a9a08a40928d531aba10cc1f741258166357407dc4e3065d02ce01581791a95024603081031a2e01840818d330206018401f80751a5a01cc69085f7038e0f6c0388d1b00a600241c98381030a15042a384e309fe02440bc8d19021200c407d831d1a8a1e9444887cf0faa48143b1880d016202cc20c812515f610b421784b704fa20ac6944891830e080414180f68f4b018410f94411a6e1784102c6ff269903ee97d87a50faa))))) (q (q (q (ReplayFast.packedGroup 6 0x64107826503e608261048652841f00c431380a10052015c1c0853901161dec3bc878924aa02fc3fc84611cfa48c43204147840a00fc029806100ae0e4c1c4818724ea24ac49f808b0ef61de492a8e4507b6083c14b80770412375c6af8d7d1b6e07147f8826b01421d8c2d18b2f028e1062107c891007e01fc125820f00ee01840298057125600c4102893f01161de492a877b2402005c6eb8d5f1b6e0c6c7f887f91c62175c73a8e7d26aa39e249fce45125310cc730489180c2015c0c38a47144628ec0748d7c8fb710e4a1e4205807e01ec03a807900a601846be80571abe36dc6f992670052028449f40b39af236c46ac8ded016600a40508285137902ce04590510165078623b92028113180c32940578062087c02b8089011e07841ff803f00f6087c02b808903c2179c1ff803f001207cc132892903ea0bec17c808f00e6014c0308d971abe35f401580a10bce0e0429c8e751caa189c393864108c211dc05f8e2b0f124d220f0c22f1bad022602b81e11a6d015e10f85db00ae07241ff803f003202242fd82050c4e1f6c9ba4205843e015c1ff81e1006a08141198e16840b022410f85db0409022644881e1043e015c1ff8035007e01dc0b980889123087c02b83ff007e07841c98389030e25042fe85ff0bf2224403e494180ae087c1ff803f0012176c0fa894106de18724a0c21f0bb6015c1ff803f001207d400c81e1006a07241c98389071e151c19c934f011201cc10b829d0c4e17443428668811308a404443ff808e0ffa02bc1e1043e51042ff80571a3a08b4692930b12824dd469f494183c208b46928d1b0e021bfc6a18d4503c234cc10f92911a6210b421f84451a5a34a403287f900764b1a02bc1e1288217fc10f854b0a8214e42a3822f1b3e4c2c6d1805712821b9c38086ff1ba637746ef9291085a000c21f84451b9a4ca46e44941a6ea376a3c0c39307124a648b68780924f315c3a08c5490df34dc6f982251bad0ffe2f3827303e507860b8817703c20ffc0be821f0a82151c493895b0892110c27f894112be250c036821f007e08b44378da292bf01b410f854b0a8214e42a3803f045a21bc6e6494380da087c4a1803f045a21bc6e949438316062403681cb004a138ca3a49418a82151c27f8943044e151c29c84d50312062c6c58def1bd225046f2495b843e05f41ff89270a82151c99b809d00d201bc27f8943044e37bc6f484e30bb6087c1c98389052e08b46e181f304e601841578a729287089c6d24927924e382c6c68da90312150429c85470316112422184d51c0213fc70289418976138c4f089dd012a0092493cda91c1615042a3809d00de13fc70284e3124e246c70449279c16363429c854709aa380425d842f19c10ffe0be821f008625044938da91b1a38046f08e0b00c612ec04c83ff2522188c70285fb0dce10bc3b38e1c9283176c2ff80990c3d249e2a385390086135401e8381071e05f4020830500fe087c2a5854107120cd44938dd31b4636246e1944f09760c4c04c83ff18ee10bc6e649278a8e14e426a8185030e07141118da51b1637946a882e11bde12ec6188a83160e2d2c0a580b1273107860be8927007a0104021802707020e3c1828db71b2e383c6eb8d5f02120b8471885d91b2e061429c854709aa39845a684bb0ed62a0c58387c9016a0782493c17d1c1e087c49382271be5249e0c4818b039601b49058025007e0f8c453844d0139229e23f928c90df09cc4a043ff8bb64eea1f7c1890316171c2e48024841b180432940319cb200c410693531a75083673283ff1c92016c1068e3507de376401d8031085a21bc117808c90df00c403f83ff041a11447248e3507de37642ec803b085a0e0429c877b0ef2470c92a931507e20cac74184b71d12177432e86fb114d0ffe0188e59087e39c21f7c3ef0012011c1ff43ef841a38d4018842d1cb239c4225843f1a763994724802f00b60fbc4379409043e08e4493808c90df39640188e71089634ec21f8e4900b6083471a802f1cca10b46cd886f043e08e47f489279bee1de44b2865517e921be018842d1ce23964732843f1c92112c69d805b07de366c1068e35097621bc2a3853909aa17841c081f505f6384c4528e890cba229e8e2869c914b1bc43b3486f8dce1bec3b380a287df39640188e71089634ec21f8e4900b6083471a8e650bc210b41c0838f1d064c543fd880524aa1e0c1958e890bf621bc6cd8fe9043e07d41f7830890df00c472c8e65087e39242258d3b085a083471a8e83262a1fec92a832b1d1220143c1880123f212e402d802f20d6384c37b8b83011a14846fb821f09c6477c6dd485d850626fa106ce59006211147384031914e08340188d8100ea01a443748438bae0b9c9c94031841a229c0188dbb00d601e4437403190ba38d445380091cb222940188d3b005a00a46ec8d630bda210a018c8a512be083442e8e351cb2020c4938d3b1ac600c44ad48a590ba38d472c88a5124e0182452c943114e024c72c885d1c6a249c6b180a11286087c0a180db114a37dc45380530a82151c69d807d14521de407582831d02180c07c92bd0a021b1c3538e709453229c029808692bf229c03788a51c92050c6fb854107120e3c2a3817d1cca13fc709833509c60c4c54a4943914e250c69d806f1c920f6c4528df7038e217471a80531cb2) (ReplayFast.packedGroup 6 0x8140599266840b024c51d40b381ae00fc03785410a8e01ac27f838900da0e4c034829700c2015c0188205288e02cc1218a3a816700fc0378069071201b41c9829700c2511c0598a6d14e629bc20892fe81af00c406b8209914e06142a08539030e481a0a3c1710a01035e004803d007d02ce03083930702294451d824304ed01f601d85d903b90006018800100fa02cc06b8e2b01e2515a06bc07d000200c41c9838907c6234c06b803f00ea0a5c18d8e5d07c601f44698031000202cc07881471bca10d46f74147800202cc1f1807d11a6035c01f807900ea00c41c48393052e0c6c07882cb0bb617f4216861b1b06014c2a08547028e1bfc28092bc828f051c21a8e38828f36cc4a38e0a81af02cc2168031090249c4018807d114d02ce03e80310002015c1c981890712062c05982cb01ae0f8c469843f277a0a5c197944712aa00940298079114e0e241c98297288e254c4ab806101161dec3bc86550f1a152c2a085390a8e35946fc8d85051236f206bc031000201f405982cb01e2051c2ed80571c4224fc01f80610032005c029808b0ef61de48e1865501ae01cc6f48e4d0c4e17e43278653041e0a0c32089650401035e0a38031000201f4059893f04123932059c1471c7e02cc3bf892907c601f446980d700b201546b740d787120f8c03e88d307260a5c0c581890efe00940e483ef0166000401892f70bfa015c32980d68eff000401883e300fa234c1c9838900ea0a5c72e831b8bfa4cc206bc92b030a062c6ed8e39005a22cc04582650ef6035c8e193d28167015c03e8147007e018402980191c7e3564469807900ea00a46f68db1016635e44a38e08828f000418d8147005200c403e82cb1ab10c6e018807d028e00b4017831b1282372218dc03100fa06140c58890859700b40178185031603c49278dc908fe0c6a0a3c07d0062051c45382cb1cb91df60399286864b08e41ff42cb828e00c400085db0c4e0b2c320864308fe099413980030062120c23f85f90c4e194c141877d052624ac192477d806211fc230805b00ae37b442e8f9b233a4f42165c031028e01f4165432580b6015c4598e26859706140c580d10c7e033a10bc01924f9051e0188001007e006400b82170c4e17e40a382ca841f189c10742cb807e00c4000807d042e08240388073002e176c2fc80190c4e174402d805700c2022c3be87d90ef2495432a83930702190c13282770ca6193c14182cb1f3636943fc8dfd0d7e4dd412083d71bc108262fc862707260e24928803f002e176c2fc80190c4e17441c7854704124dd419286690d0a1a04a0892750c850c9600b85db0bf2006496742098bf2189c104803e842f016c02b806101161dfc90687790caa1dec01f83db00fa00c400085db0a960e4c2a083890a72151c3c0829d064a17fc03b885f0b4616bc6b28d851b7a3fc40508ddb0ec608e4a088109042e0b7c97e944c90bf016c045877924aa10646de84e31cd11e0601f807300e22192192cdf9288e3e6a102c0170032176c31385f90ba2186c3278541071248e2078c445287901f6004803f008e011402480270002015c0188393071201f442f85ff0f020c94102829d043208ec078805b1c2e250c71c893b1bb5250e004803f008a367249dc95b25961f22078ce211b22372c6ba8e050bb2040407847818002217c2ff8009007e00c42ed86270f01217e49d8009007e00c400085db10be37e249dc07d001200fc024800100ae00c40fc80591c56250c49d944712be1de432a82010bee39324afc0270119250e004803f0bb6217e31385f90f031e04313800f0022051e1c08539028e193a192c009007e012421683251c4e10c471f432588fe127203ec009007e000403f803100fa07e419280450092389c6c9804924e20164023802700ae3fa43bd91c300064fbc72947818c82032c321407d800200248fd800100fa250c3c08057001200fc0248045008e217a4adc5d927511e062a380090bfa0044018854104764c2c97887810a02473a42fce271b26000c704885f1ca5250e000807f006237b4192c5fd001200fc02385db087e4a4430d8371048d01f600491870003000403e8031085a12045778e30800301f402b89431c6200bc0008df312be39144ad8009137a17dc02c808b040a0c943bc495b92b601f24afc07d12be00244ad496588c24cb24afc3e300fa06240c5895f1bae0724023802492bf01f40008df300ae01644a18e31005e26f4045877b238617644ad804512be365a000c07d128638c402b896507c6234c03d8045008e365c6eb85d9137a0004730877b23864efa4dec10128b125960188185031639144b28dd704e6011c0674965928638c40c3895b001201146cb896502024a1c6be49658bb2016c017805701161dec8e1895f8ec239824adc031114e39524a1c03100922506241928c927f229c018492b820235e2494c187250d224613980ce90bb11fc2418e26863709cc06b4205801246ba03ece75040a24fc03e80310c4e00fc0388073040a014c03080571c8a357c6f98db7005217dc41f808b1cfa1de442e820c80fb081403e8e44841f0e0429c8147a46215041c4873880fb00fc029806100ae357c6be80291252022c3bc865500fa36dc03b8df30bee201a03ecd7d1abe00fc0308147040a01fc0a1807d006200244948e750c0a189c02985e7002e)) (q (ReplayFast.packedGroup 6 0x32da62ac2df1c2e31540778385075a39c40f18b07060a19ac1648e17027604cc7348cc116321ecc2ad83ab10e539c61648baf05920ab46094e69823604cc58c8e658756460272ec0f7015934c625786c10d0a3592077ce1705be31547248d110e2a38241648e171c9203bc6888d3116c231ac1e28cb701c6162468e87bb0ee6125c22b8cab1aba070a698c715134a061c734918305ae251c3a780d919a20a4ca308d311b25394e2c993c681df394c16489a51c92096c70b91ab052e036c0778b611a221c5472e8cb700e2162472c8c6b078a39c43db87bb0f561dcc24b84571956357458c8e65127e355c05780609abb0eb40998d5281df392412d829723560b244d089a5075a061c07780ed1a221c546ab8d8b03da35a413c8277008a178c6ae4e719a3a32da734c18704b61c5468b91852816352c03b82729ccb002400983ad03da09e413b863d01a1397612d83ad0e2a03cc8d79287003e09dc0f68d569cb30b4c19a4e539c2e0b7c62a4e4d87d6442a439c8730e3909b613683989c930b246c24e3f8bf61cf26aec3ad06160c240f58d5c9c7312d42a64e358d521c1a713c6190499387625a94309c2f0b246694e138d521cba704c001230938060f689409bfb01b49bf4df9853a0a5c3028df780da4d2a6f9c06d253537b603691dc9aaf0f4c6ab4de98d920bc26edc11b1bb5378642c867c908b165c1ea88449bbf1b6c39e4ddd876222426edc0af031d376634a813b0615375e30086e484ff0eb413f83049b9b19349124d578c9a192c6ab4dcb8d1e2ac26e4d31f10bd370e8c692309b7b182414c4dbba63e347268bc3d30c9a0a643048d1685430f4c2cb918d0ba235a432682a09ad71d6c4fd4d0d8eaa3432422c8451ad6345a686c75b1a1936de1cf885e9b670efc68e4db18c321c326d6d1e10a0536a60b0841d0a05369629985430919368e0e78d5c9b3f1c6412f83989b3b01a404e4d53819a354a6cdc6850611364e0f68693061536461608bec9b1b0f240d54d8b83120b548c14d89858e2eba6b4c0ef1ad1361e0f581370615361615a8c129b071d3c668413d827a50726c0c06f02fd35ee0cd80cd280135e603b82189aeb1a741844d7381ea09ca6b8c81708d135be00f80f2908b40e4422807304e535b62d991fe9ad71414422807703710e4e1c6837f0726353a6b4c0ed0049359616b866883e70c1c184804b03e5358e16b8685244d357e36392d29abb0b540124d318b2e34c26acc6930e09355e1d6918323420b5c2e84d3182d606e262acd3118a935562348cb69aa715d40d04ce182762f4236cc6d919c135466928009008647442294d4fa3424df41cc4d4d808e4ab26a5c073269535261e991d499e70b5c1cc41a5829a0692594cb2910be33ca6a2c27f061934661d68d189a8701242064d318eaa34c269fc6630ba134ee23f849e9a631d3c1b78cd09a4b1154226806f23a1348632b81da9a3b038c2c481aa9a370bc410680d89a3309e417683989a2f165c1ea873c9a2b19342e84ce18da6174262dc25f2791315662a8c5a990b16140d54c578aea315a63cc3b3019a09f263bc64b2791315e1d980cd02f2068262ac755187d306e0a68c098b0a06a25ffc54309092fd609d84d897c3158ca0c4bdf87ee17ba5e8c3f509b12e262e88b8704260cda13fc38d04fd2e1e36186cd0ba129be2b98a6e887f00dc21f42cb846e0b2a5c1c3a928692da602c8b82969708e49da412f809a04ba4eec5e913b904962eb8124965f0f3c9db4b0d81264fd2583c3ad22412bee01b93b08ec300e43b04aef80be4d0a52bc3a914ad254e1d88952927f0eac49f432f80de0cba55ac0671f35053e2ed814e8ff310d498a41b5807206d2179c0650ff107de2f381f6821f0bcc08743258bd20c92469c3e311a52ace027939c956315dca09428d84860a32214c07b08512a5602792b0951b1c4c0c283b70e5618e4319854d095e1742537c71308ee11b493691c494db0f4c326820b2355295e2b0943a94a7480c24082769453081c95449e18b1e0f3c39c49dd880a15d4a0f49bf8aba506242fc56110bd26f634a84d692cb48d40d444cf879a133a4afc4570ab214ba4abc5310a76255634a921a92a71a3c3924947871a0df40f1827892870a6414e80a5210925061d69067060d24fe2b1819492770704587492b89c23d52494c6c70e0d22ce026906910551f661e987d8914f15c49ed48918c7e1ca2432c1350341217e05b819490bb162439c83b920f206aa39dc6c50e751f663c0878d85660ad454f4781a35a3022139c3d5262507de023827303ed06c60d883d301ed1dfe2c491ed034d10fe25e82e7024d0676022819d25be1af2087c10f281d0cbe22087cc864b01349bc431b8c124d2a165c06d0c125032144ce9f04423a72107c6270413180c32742058bc64b8a092c2e703bd035e00491f4816722a447f80e31375015e32786c720dd000600080b31a6200040598d370062035c1c98389024a0a74313942d052e081400080b3006a11fc6998057072e152c0c485410a8e062c2ed832527da47ec3f486411a3a34a46968265007610bc9d684b7097212ec6a18d19282a011405e8d25004a1a3ca384125800202cc09242058166000401a80310012229a06bc001016600d401891af00120822059c0b301ae00fa059c09500ae035c01f8061071201b41c98069052e) (q (ReplayFast.packedGroup 6 0x2c36586928704ed3dc68df895a8d3f17ac34f4f6f9ede1bd437c8f969edf3db43798f709af73dbc37c8f928227044c1cc46619a2a35ec330506d87aa061438a83b720d94ac60dd80ec865b304c7d44113865a044a934c00b24d14aae0fa92678016002407952639b3e083269fd18d1a7e153292bc63b0d161c928c2cd690419460612482470136186a833c1870e2a4684833411382263ea633282dc9d1b0b3c190c3c506413a2e1b8870c9b930e942ae8e8a9b0b15bc2694d6b82aa495a68bc6952795334e1d98d5283ef07dc6c44c27878e309a076c2c701d930ce8f590c2971f0b3c61f41f7843e0b240fb4b298d8212bc27e4a6d8c0e498a4d0c3a70e3907de0768d111a1e26844d2938b1562178c1db857701de1a041b88d851b2218d42e8860f0416093c12481f702ee0682076cd8901da070a500cdc91a3927f61da8b8e8e37007400b91848cc3079c13b40ed81de36440768e490e36334c38a83d3030e27f450082f1030e0f4c12d87151a1a0ed41cc8b290cc235ac6194a018e2a0f4c0c389fd01b2192c1788a6d04b637a435f8d17140217424fed1a1076a27f2500ca01041e3a0e1da839899a70bc40c383d304b61c544d289a119a60ed41cc8b291bd230cc330471b8eaa36440768e4901b20bc44d289a10e36192c686873b1a2f079c30a837104920944149817104e533562f486a299a309dc3138c5d8bce190261fc3a5187d31662f48e8c987f46cc8ff4c338c6a18ec36c48d187aa1c540c391a111a24712609c01b002a03d25d7cd7110bd2ca6107825b1a2e0364178864b0cca174416e862503ce006c0068b1981a209da468c6351d05224695584d68e0b1b6c96b40ed9f5203b43a68bae81db03b40e1435186a230fc62c8c3286a31c1462c83508e0b33441a38c6a8a9f0b6c19b4367840e07961e691aa81db364407683b51a2103b66878c131b222c6407683d1030e096c0778d110e262c8444883992342083c1b3919f04ee31743828b290f5221d40f243679a22224459080ed01de317459487af102e153a107c5cb00460b720f2c1e50c7618d41e383d104b60d9c8d58297041e193c6b48c270c02044c281874d19910d9e1058239046a174434083668a9f061c1e8825b0e260e6444880af0a9e0b7400d800d01a1153e34087270a9e1d3465b846919551c163a68c6a86cf199438240ed87a2061c12d820706ce133c8d580ed1a221c4c448839923420b6446881e51cea35a2468c27711a2091a330cddd0e4a47140f3866124cd2ca61d291ff1651309e2c191809827304c66a8c26a5530ed44484cd585623352609c2b50e9a304a953c6cf0e152c862b78b20a367048c8d94c8f85b20ce262cc343069631621a8c351191d35c66b887aea5371cec93ac57324e9385e1bf877c96c3385c5b052998d1a1c1a949c65d0dc149f62b08468a4eb18e434587229bbf0f3c6ef52718ae61ca439386330c724e12175c1230cea0baa937c5fd0ba149b6346870ca4d71a343915269801203d262ecc3f0e9a3172933c56f0d45498630c824ea4af0b645145251823a04843b652358bce48d2194c329052d011e12d919f04f2011c927c5e103e948e6341928aa46b01040fa47878d9e058c97c87870a0548be2f0827aa4371a443418d14a41317743524d4b8bfe352a903c6910e1947fe1d2855d0246064a60dc3c5183546e62d9869e96331d3458c47dd8bf61b923d6c04f27450ba63d687dd05d10c860a68585064246e40d451dd8bba1a7a5e4cbaf0eaa2f228d9d1b305d535ce00d80151ae521ce34885d08cff158c1d58873127d19ee00e800f01a1169633f85a50cf534563258d1483e70ec40f9872aa3ab3e247a080fd1df1473e0d9918d1ad146ee2c583cb0351224e1e58892a35b106c229519d87ea474a8c3c1cd03960a623bec29d0efa0a628c2c0f32859460635a872e97130b4c3498685171145f638c931c81df03bc6c8c2c91b2145b61e28d1c99e71c5c6795121853a0a5c842c6052695360e1d893869a1b34346c18cd2a0f315b4904506da34215dc0c2938b1d06189c06c50678ae61ca43198e82827b15d41d7813ca0a312c42a64ff1879e4e327f4c3050bd60c227d4c2c919a93e6e1648b609d3b157c38e43798f7a0de20f9c3070bce07ca0fec87f0e5d07ee0fe81fb268d3a0636483389a1f343c74e44ed8d5e129c286814d09d938fe39786a90e1521ce3d988729aab14c426a41918a8a14dc26a40ef81de064455880ef075a36240f18e491bba18d434c86890d1e0b244d289a119a217445368e809a1f1d6c3a68d0e8e3f17e471f41919b12078c07782c906d62c6438f9199061632ac08d8561016e06443d788171aa93d5635784a712cb16144b24ddd84b609e238fc0ef1bba070c0c382c901de3d5466889a1075a1c7c6c4836b03c60eb47cd8305026e4a4a7cdc9471b113d561648b191b120dac0f180ef0d1e46641858cab023604ec2b080b7198206443d78817163232ac2b08177196e127c22b846507d20fac8dd8c9c9d3b3a046684e8982be4d4238fc6350e3e3a04741c71305e203642cb86011b8536261648d889d031d1c66a4e7d82ee091a136c3ad05da09b273cc40d2806012413b4e758b82171c3274e71875a1a6431d8724832302dc0c8431b8a0601b418d4c558756217a077c0ef18aa0f4c6884e69846608a48464e1781c6) (ReplayFast.packedGroup 6 0x67430a85db0bc217ec0e98bed1bee1b3c364893b04d244ba5f6d075044642d249dc7550e82333c2088cbc83a72ee430a85df0bb6178437f85fb0e821d540e990572732477c036934b20221b3c3648ccf04d2138c88141d3833a10bc30a85db0bc21bfc37d81d3228224ec84141d3833a10bc5dc87550e821d4c5dd81d30bb6178425c8bed045a41825f6c5df0df609a436384f11a224eb46634bbb8df61bfc30985e10bb6177c30a8bb921d206748668435085210bc2fd92f521b52ee616281d3058e2ab25d2c1ad15c124ee9c6826883a706742ef85db0bc21bfc37d8953161a35ac93a87230ad20b1415d8bd517d22fb45f2851507d6445c86482e320a5067630a85db0bc2184c37d893b177232845d2938b12a62c346b5872524ea2c3c61a8c9917c6325409181d301763ebc0ce8f26977324ec30a85db0c261bec5fc8bbb0e4615a43ae8bb897f31bec37f86130bc2176c2ef8615127630bc1a78c490eba312c76d81d3189a35ac391856917f1312e37d86130bb624ec3ae8c490e9a312c58687230ad2338a626c74d189731fc3648cf098931bec37f86130bc2176c2ef8615127630bc3ae834f18922c346b587230ad2338c5fc81d31db53126624874d19e1312667582cf069e1aa43638ce706424012617c74d0eba31343648c2f1892254c6728bba9893312c9b08c4899cb0d2436386e712a60c2c6758ce71bb2339476d8ed5029a40160df8b6c9db7413482084b9208d3b5676d900502da3b54112802d23be42448db9086a00b3fec25c90049db73ffc8ef816d2116089476d4c4d99e2254c6264c2f98fe254c617493b8c2a178430986ff0df624ec3aa8c35174a1aa43a98741193a328c36486c718c2326c1a282cf037e0c845ab493b8616046c3aa93b118c21d4c3a08c9d19461b1c64d93b512762d5c1e2814d0b0a39929dac753037e32729d8c6c90e82328a9d7d05704623ba2770d0cd05c6415a76aced509723b829d6c56509a5410e820842f20854ea608d84d8a1f3163487d5083a1f2420a847c17709b11f369a787cca097412c7648edf04463b42825d04b046208ac81f504ba0960894847539d8ada134a92cd25907e543e687c822321814e668668223213907de0fb8ae2a72701b410c44298dce3c447748ec91dbe1d4c01d82231da246dc2178ef308524e3636791c0a36f12e48db5385a0ea08c4874448f891e077a8dfc03b279e46fc1f9537f9042166a972c56725ca168298fc56522e9108ea1986410e32108a732ce65263e06a29bec2d306c24f2a94dcb0d05e218cc94d53798aae1d7450a537587a61cda9b2c5fd25794d8e31993c8a6ab16648385257874a064a276c58509d9461e1b88db09ad70ed492b41a5878a069263bc3651ad52a361318c76824b00dc09249438aee2a32075d1871285017602e80ea973f050c5cf4e018bba3802968c16325a13b1e119822d1d8d419e0f590669bb30dbc6ec52a382564a8a978c5df25e14d4e2f4840c9b1b03846c65351820203fc74b534f8026002406753498c161742994ccc50a12333278dd3291d4e040c78d4b5589062d529a3d1df09f94d0e11290ac960f2c1c2034b7f96fe3e22996d2df1e014ca607f81011d314c761d8872aa62b328c28a8cc6a627006c00680d2a5ff15dc39552fd83d6014297bc4ad02d10ac6492891d0562222a978c04925814b8e1cf8194a5bf4444218912ca5a7154c2a88ca6a54712c495152cf82c63962183c5dd0bc20c1a965c5df25814b1e2aa855119894aee58f8cb1016e2aba583c04f160d246648c82bd124539a61d894270e5538e67348ecf044e3b7216ac2d507220b5c71c4ec5a5763b341108ec4a57708bc114903aa4d70724935499b9836266a951c2d525454ae625786d10a014ac66378c1b199949ae0e582469a871eac52b4cb78bca10125aac5e51a852cde65b8b55166e0d2c5985067826e01427f4c06f1f53010404e4f9b8f6a06a27cbc313033d39260208d9c9b231c5416993629b1336246c8822304623b3a6c8d08d044a3b726c4d049207a08ac7634d75835e05fa6a2d0731e0208948594b07875a01240268d44928f251c1b58b0694a329446658517197d35be16a812b0231354e05b8af8854b306c54542a3854a0a8a635c5550aa632ba5bfc1011df10a8e5bf8c6b05462e025bfcbd317160ae453542a596fe0a926a4c07100d205fa664c1e328a92d561a9834916a932de5998b63069a2d3a151c2a3054e2902528c5110a12330a15bcfe91ae90a961528a51056e28ea5bfc2bd05620b0c5bf4cab8af613a2152c2a5055628e2635c2ad0546295262bd1ff263e306a61fc01500120502439c68310e52d861ea9066961b15bc9354113830e044c0dc466595624d949c546618bc619121b3c56f08d61c9a107c675187d06b60768d8882bf057c108833a81db03bc0fb87151c920f4c07681851b220ecc12d839925623e6c1b3820f0e7215e42c982c918d632dc5b08cc9078a05340d687bb0ee6430c24c8cab08224aa46a98c9d021e315c6d88d0c841f1c5472483d3030a36441d9825b0732083c38d86651f52045c90b8d490e6219821b3c1f70e2a0f3c07681851b220ecc724825b07320b6c2678367040e4ac438d8f9706ca2c3419d81e702be35bc68a4f9783ee0f3c0768d910766392412d83670c96133c958871b161a079c36c82c91349)))) (q (q (ReplayFast.packedGroup 6 0x4046b086b71afd1de610f80fb047208fc0e486e50bd61de40178e7b1cc6517497047798ef203ec11c8e328ef3196407d87190e2e07241f085ed24e6393c372c7190e2e0f8c9a4423f81f608e411f8d388cb303ec11c823f1a7203ec11c81b701f608e432c87190e2e0f842f692731ced1966207805b01f608e4719802f0cb21de492a877b238608d4708823f0e321c5c0e48e6308a21fe41958e7b1cfe17ac304892f0ba1196610f808c86671c5c38a860906661b9207dc0fb048208fc10f81c91a7237d44bd897d138228241f0804f19ca17c430186011c8e39fc41f8db9101a1f544038d7f13021962406c80d1899196602c87190e2a281c73f85f504020a0c32c86031c8e4bb4626c32b1cc5281e38c87170e2a18048d286590622281a504c0fb048238cc4be897b047e34e410f836b005e37d402c87170e261a7c6468e7a940f0a0c0ff49c181f6090473b498180e200a40158d61253e36624bec0fb048208fc69c89c101f609044be8c4d1c8d25f6120823f036e34e24bdc37101f708fc07d824e867b1c5c38a86df0dc213741888980836f10cc73140fb836e34ac1c5839101f6183c2fd86110bf20cdc19e8715082a25ec3a38c8092f71c4c1a586ad8e9e328220ac7130e2a33b43a08cee867b07242f08da71c9e0e441c58337086639bc20a8df081f707242f08da7036e34ac07d823f0e321c5c67285d10d5a38940178cf1043e1c5c38a833d1b82351a19ecdeb1ca24cec3ea833d16d11ab6389871512fa10c47218ed51cd61c4c38a897b0d5a28243a78a0c8d5b1c4c3568741140d25ee1c8838b066e25ea76acce31d1d390e4be84310e261c547218e6b8c32270c3a089c49c871c5c38a8d478dbe058c3704981a486076a4bec21f0e2e1c546f385f712fa38f44c086df0dc213741888cf1261a4b9ca3149818c3233c4497497d92fa379a0dbcd2b047e072469c85e1130233940db49818bf235020dbcda71a5e348c38c87170ba226046a38cf10bee019c10f87170e2a370436f81b70dc1370630c892e9303348c4bec38b07221aa418a833712f925ee377897a92fb1c544c087130e8225f26d3c7190e2e0f8c9374d5787c629b269ac5fd049d34ae11f824f0392178469585f91c3134ae38c87170ba23864671c7151ce9324e37787fc84131c6438a8208991b02343bd8e6323861fe24e0ce3312ef10d4731496f8e9a0d6a07dc39107160cd411f853f0a8a072412785e119c603ec30785f90bfa141c747838b07220cd470c8e4f1bf636fc18a84e7191a1bc47354415862a1c4c38a86ef18da32443a28c9281f707241c8838b066a08fc12785e119c61c6438b8ce50ba20f8c1c8838b066a087c678896f0c3210546938de31b56383470380fb1c05105629f854507c6141c20a8da71bd637c46ff84e1062e25da20ac3e319e214fc2a28507138237046da84151b5d27061f18715062626044bb897b0d56351c7288e3d1cde03ee01780fa92df14fc2a283e30a0e0e441c583350e2a25bc4e089c50d6a387c6ff83131b8133c66788d351c8610c47174cf199e234ac2198e2499e310bc21a8d2e99c71c6438b853f0e2a17ec37294370ba108fe0b88243046e37d411f8e111b72087c6718e470bee05dc731933d1b3133ae0b88db899cf381c0338de299cb1c6438b81c907c217b42e84ce384860f8c38c87170392312e62585d10bce39ca626c3e30e321c5c0e485ed0ba2312e3018e7698934b6424d94028caf17dc1108aef0cae01f2617c06d008208dc04e4bf98bd24c7a5f6c8190f66295a194c38d06512ee638a8d56833b188c0ce85fb0c3d19f61d88569270d16ae2ec92588a434e6c27185ab0a4219f4944883697470eb48c18d9f0ca524ee25e8c3a8fa30e3c1c4833489ef13dc837478b95de517c3c587d09243491c986491f897a2e4242cc45b0915123e49089230686247a134c4e30a41022e02c82290115076e2fb927a83a7435421790c680af17ec30a802d0df61bfc2e986130bc2176c2ef819d03a6216449d87e52402076c13486cf1bee1b1c8228ba317f218540e9802d0df61bfc2e986130bc2176c2ef819d10b224ec3f2920103b609a436786c7174617ec6fb90450b6a2fb4247805721ed123e189903f091e43020edc1db085e436c830848f2281076e8669057223e0f5c17181db0582290249dc85903a606742ef85db0bc21bfc37d86e7177230bc86690571276447a617c6e7085e436c830893b22812fe68669011062642725f6d0032062123c7f74ba3972e1d345d14bbb80763e5a5dcc5fb005a184c97a48598df61bfc2f085db03a61b9c42c87c7241a41d4874915f12770b8c99c48598df61bfc2f085db0bbe074c2d2d11320ea43a48af848f80764f3a016c5df0bb6123c88986ff0c26176c0ce848f21d2074c30a85e10df61b9c83a8f0322be00b4218912f208a40940cf83110626470485a448f83a6067430a85df0bb6178430985d30dfe1bec373848f0b4a10cc21a9103219a415c88f9045005a40440cf83110626470484e45a59dbe3c447648ee909720b8c01d85a510b2077a247c6e7091e3b7c77487410eaa10bc5da8ef30d9241145cb91c11d760c4c768448f886a433482b911f0eaa00b4770848e8853483c0ef41d3833a18542ef85db0bc2184c37f86fb17722eec0e993af127610d4214493ba70a3c0a0e9cbbb1772) (ReplayFast.packedGroup 6 0x17b41f081b70e3215241cb853f0a6e07240ed808d03d21b945368d391bea1ff473f408d9a5e391c222808c83b7022c07d80810f5a08ac17d940905be339438b83830e260e4414892d9056e11140ed828b1be9076e69c87fd03b50a46045823901f602043d6822b2812339416f81b7096e1a5417984451b320a440edc1db1cfd0bce01581b70e261c5411f408b847203ec04087ad04560bec67281b70116349c70881e90bf617fc222808d1c3e339c96c84b70ecd022e11c80fb01021eb411582fb19ca17c402781b7088e3fa404e92d91c0e01ac25b939b1b5500ae11c80fb01021eb411582fb281233940db8c490d2a0bcc9018447088a10e404582f91c2a12dc2cc8d991a72391c015805b114a149473f883b0c121e0c5b48df485f303ec0db80810f5a08aca0482fb0472312434a82f301161be470a42f38936067420a82698df2384211cc081047211dc7334239810208e4901423f99d233bc3a18cec84731114731422b81f602042f685370a8a08ac02584d725b2500c22284771ce508ae04080fb15660e541c1822b280611e423b827c845703ec04087ad07060e449e5419d847e188a0c8c6950e1905eea0484d2811b381c1c583910bf617fc728808d1bd50206040817b1c8e1c6438a89591c9d05ee38c871703920f8c0f48c4a8103020424287190e26317472d408b8e321c4c62e4081833a022c040840f036e03ec29f85370a8a38cc0c884d31cf612e45db845102f608ac0b684ff1b72138c5e0422b9c2239ec1c183911b320c241728b9083230204719819d0116103c0db80fb28120c640c88d9909762edc1798450833b022c04081b701f61c5c38982391c6634e402d819d04d217aca0481911b321a9425d82fb02fe1d9c7088e7f0456477c6fa4269833a020471982391a72022c0db80fb1cf612e43fc87fb100249548fc832b04d239fc6dc91df045237d20cec0811c66022c207823908a206dc29b87130a8a1b9c18c84d31cf64f0c37b84b90dd2311c7088e7f05f206746cc43198bd61ada11cc08b010206dc07d82390bd6502435b82f38dce38cc6cc84bb02e236e4271939b0b460c62148c4e10fbe229211cc08b010206dc29b854509a638cc73d817b19d6384437b85d509c60c640bb8d9882f712e42ea840f036e14fc389854502f636643b088010f3647e40ba84ff1b72138c9b88f250ce6341a0dac82f0b35067671981b50ff649540ce81db8c0239da0cec7170e2a1b7c37084dd064e076c6fa408d866e08ac5cc408b8102398a025c04b27b1020632c819d0bc2103c0db80fb0e321c5c29f838b0a6e1c541c885450392020435484fd011a1adc26982391c5e39b40458d9520d638343758233179a2f1c49686b50ba22e842ff8336811717cc02d8715097e06d43fd925505e610646da808b178a1aac5e142398cb202040ce808d0a7e103c2a286a909fa06dc07d84e10656202440591c323f20a4411c86e90ff22184701906b1b1d08e607d819d010214fc20786590a8a1aa427e808d0bc21adc2708291065620248e181b71c76386c11c906b09763682148c6f104662f1a11cc02f07da08e423081b8811b178407d87190e2e072430685d10a7e103c2a286a909fa51dc27084e71b6a0234045c229046637c49858e0c810319640ce85e1036e03ec38c87170392022c30685d1042e004492780811c7a1bfc19e8e0281030b7c373802f01021bec37f829123be023419e82291bc50a46148833d84660232148ce1b1c1a36ac2ea84b90a41023644582c91249020616f86e700b60a449a5831106c6387c119835901020232148c395071637fc114888b19c60ad414c891c811706742f081b701f61adc19e802f269a028c7378e9107fe1fe46b38291100a040c6ff878301150cf620787170a7e1c542a28e3d0bf6214c6f38229067908e62a2853709a614fc20784fd1d0a38dc733823901451ade07d87170e2650240c8869c8cb303ec2f08f5d033a06dc07d83950716488414c8dfb0452290c15a8b8c833b03ec0ce87190e2a25646a0419d8082112c927809d00d614fc20780fb0bc23d740db85450c460674910836f0a0e1de211cc4b90dd2138468241b98e321c4c32041b7837208e421681b725b233c2242c0fb0a9214dc24383ff090906de32c81b701f6012c09d924e8cb306dc21680fb0c4606e411c80fb047e1eb4678423f8a6e15144de41b7837208e469c81b71c8d06e61c5823f00d214fc03581b900da006411c8719072a1c5c1c881c90cb235dc6f58daf1c8e17842e882970bf60a1419f8e51063a301c53480e31679196611f80690a7e01ac036823901f6151432c86b70bf617e4283817d0ef336fc6fd8e191d1e089c2738b9e8d6f0e2c1ca82971afe37d4142817d1b7237d41c583910ffe384232cc23f00321c6438b81c919ca17442f08e33085e398a11fc42d01f63ea211cc42d01f608e47f4823e847307a411c8e330a7e0f8c0e485370e3215241cb85ed14da39fc3728df501f610b496c92030f5a196435b8e7a8cb30b7c17d86588d6f0b7c2a2866b1b9e0be432ccc931c2108fe0f48d38847303ec0f489771a7210b47f441e9839217846d340fb81f607a421691e10cb208e20f4c65903d208e607d82391c8d07a611f80fb04720e442a281c907c601ec37281e703d21de435b8103020235846bf92ad014a06649bd46b78206)) (q (ReplayFast.packedGroup 6 0x76e03e828b048615220ecc67300f905b603e81db020e0f8c1f090c50df2074c03e81db07c60f84862828b1c4203b421680190022027499b821f0486413c0ec900902da3f04170835d0fca480457d826b2206194479841d987c60f8484a8e211c4a0c4c031835b0fc619540ff9105050a0a3c7b9407d87c60f8403e91008123143c28a851b133e266404889aa824f03b41cb8106812302441ac89b70e8626c203ec28b085a0064008945b07c601f482f828b085a30bc1f190a707c6041c10090d91c8e0f8444b81d301da0a2c195817102ee269480d850f0a360c4c4cf865925a225b2069c0ed00220f841f3801f131a03441f588a7133101f61f18107040243640e980ed051610b40ec90a71146049c79e80d304ca01f2069c3e30022007c0f480d280fb01f43e3879b07c605c40bb901b1f9e0b84792412787c603fc7c0817102ee406c0938fce840305f414541d98076176408380ed05160f8c0ec87c70f924834401820107e611841f18e4707c2225c0e9842d0541080628c84bb06b63f3c189816d203507661f181d3051607640bb8fce83a7041c1f181d30b9610bc89241d381da041c14583e307c208042178549048608f412280032146074c10f842f07c605c40bb86f9202e3f2c189895b241e0d6a100c54907c60f8410080ed0516087c121823d048a000c84a90c506aa0f8c1f0817102ee40249228fc086ab0f841f182010516091411e90950486000c10f80ed07c60f842d190c502e205dc8048fc1062600dc170842906a9080614583e10a9208f484b85f7020e0f8c1f0828b0a9209140e9823d212e087c0b8817720164cf47e141db851609142a440ed851610b400c8011013a0a2c0be821f0b56041c14583e307c20f5c2f98243047a410c10090c51c0a381c0b8832b02ee3eec25d81db0a1e03b20edc10703b6146c290865883b70f8c1f089e503b627ca100c5b90b8217cc21683e1085e421c0b88ffb02ee3ee4084879f21a608043cb843f259a434232cc10707c60f844fd89f70a2a076c4f442018bee019c2e385c107c21954100927f219d17ce1f085f3085e432a2f9c3e321b116ae083828b07c616ac21791250a9209141eb90d48b57041c145842d0032004404e85cb048a0f5c2d545cb87c244322d5c3e307c2074a2d2c569084f16342d0410787c2109c88585cb084e15241459145048a43841218003085a17042dc861b07ae1b9c11e90ab0076087c08382a9156a1f3c3e99201241a4f3c8a586fb229a0c541ad4107843e01f43e08655020e05c480f44278a920a2c2f985ab048a43a435583d70b96196403385a50a9216ac2f9821f085a1adc37d80a325020c5421346b78b8216e430d46ab8b5619ce21685c10b72211a32cc28b0a9216ac11e85f3216916962a4828b0b5608f42f990b50a920a2c2d585f30b4a1f3c32c45a5848a090c10f83e12402169232cc5ab085a17042dc861b0b9617dc2a4821f15de0a2c2d58245047a10b437386591c1638347b6828f21d519662e585f70a92087c577828b0b5608f412185f3085a0f841eb81070cb237546e98f5f051e41da32cc65906ba1f94900915f279e00ec889465985c20b8c7ee816d205116ae1f0842d1cc60f8c44b85aa8be710b400085f30ca311fc0dc46438032007c32845f387ca17cc23d83e70002190c2a6842d2431190e2e385b90e260e0c1ca802b04ee190a2f9c001085a06e62dc81b90541172e14583e30a92172c852823d2259172e1f1828b0b9605f486b45cb8be6152414583e320ba0f8487f821f07ae05c40bb90191f9a0c4c4ad82e1241e0d52150c32b09450a3e2e785c70b8216e401180190022172c00f84a1093a03d4079864f0ace0a3c15045f385160f8c2a48243225916ae19584a08a930a2c21680190022027229bc26b1e9514863ae83978a1e0e5a242d2df086610d488044458b26153220ac42f1dcd0d66346835887db10444c94391807616aa1acc3e107ce3612145c359085a0a2c2508390851710b41454397933e1d2c4db80918b260242145c28b06b21282076c0ed11750d661f083e319e20d641458397085e10cc694832a872f0d6414583e107c633c41cb8d2d06550e5e1ac828b07c20f8c6788e2b06550d661f083e319e20d641c8832b87ca0f9c19543919df20f8c1f0910b0862448a1acc3e307c238ac699433d8ace50aa195c59f0b3a1532145c28b07c60f84772842f1ddd0a2e21a828a86330d8496742f981c6224a048c3e307ce0242179c0b71e250ade1f183e10c32026c22842918e2a163c8c6428b87c60f8421990fc84d312fc1f9423f807217641168f7107e508e62d985bd0c89021e07e808683b712a46aa90fa83b3256c880891b226d049e1eb912d05c200dc116812703b61dac79e87c904d60762093c109006e3c9421f8127220244ec25b822b808645e20edc1db04ca4a840f4c47f226d076e170822d15f61f1c90681db0a0a44e20edc31106a906de26a917709ad067611690e281f71cc4327408d8c0e2102040c04f0056234ca1f402b8056395c015808119ca17e472f402b81f602043d685ed0e2e1c4c115940905f608e401586e70d3a02340ce8268811b0204115802b047203ec3d682fb088a09a2045c6cb09f900ae01580fb01021eb40db85370e261c542a2808b088e4b644aa823e8117022c07d80810f5a08ac17d82df19ca) (q (ReplayFast.packedGroup 6 0x33c1a081cb039219146c489188c8b15a42e485c30b76005c00e861f26d61c8c0798645093623a22e6c3410396003c0e7889f118e0d0c1df858b11360cd40a1816b035203c4475402191320dec59083b9004203b42e6889f12c236ec4c745cd91320dec59083b911d61d344638d1d13b100861bd8b210b9a00844ac84b50ad247141c487130b9200742ce854d08de117a4b9c99b12d123ae3db87ab12c225b43e7897323fe23aa4b9c74d13dd25661bd8b210682072c4a1896d0f5245c44ac496d92c20d0c46a91ff12e5258646b91ff132925660e5834112860ee44a88343113e34744c74951913634744b8494382c64be249ec68d22e922664b082c9113103c62b48b0d0d1a136438684d701e24cd249cc1850e260edc8d048eb8e9a23aa497c37b066924b61a18e8c8f3b19443ce49258dae211a490c343171d24762fe8ec291ff081c90848e9a6a23a940818f1891bb02e405b8afe8c3b0a7430e829691b716ac3cf85f908992316009800901a122ee0a683470d5e0f148bd48a98a1a3d52452c03f24063762451c2d306c20c2244bc70f0ab61fb203ec07d10bd222e2c08411093121ce131936290d31b14326937490c317748e441658962059428048538dae1b442d5484d8afe3632423c5930e6919862bb938b15621f7c330483f8ad216342d08b0d0d1a4c7c81990fb009a1f6a417c3b10e4d20362c785690e721f548f441ff8aba048c0ff4807900e1d043a68bb2900f2f3c3aa8bb4900717ec30f861b0dfe091a400c1ad116d1ffe04c809500491ff639385310a721ce48d086428ff31bd499c47e397921d743a98bb28fbf0ed44fe8d6b238a18d42d547d58c02471431385b88f9f1b244f047c78bf24a423dac07508491e7e31386030b55021e92584cd0d49015602a8029010d1dfe07184570efd1e6e2c682808f2f15fc7cd859a8dbf1b8c6c886de8ef301245aa840d0bd21caa3b5c629014e117a008c01125351d9e0088e688ec300446d1473b802246121b3c01106cd1cc600888728dd7004493846e580222e2236cc0111a291ade008921a8d5700446b4467380222ee232cc0111a9d0e4e00883928ca3004436c40eb802203aa321c0110e75187600894608be700444a145d180222e1a09cc0110271173e00894268b9700448b545c780224cca2e0c011250911ae008846a8b73004491845ab80221742012c011004915268fa85bd08bd14862c986c70e69146e03793048033010400c44c58086101a23ec313124111ee2ff823d1bed016e02d843326bd10fe110822f1a4510a6008827d04f202948f7438d871a0dfc18243ed809e2acc98893a2805b188c2fd802d0c3d0f9e1b0939480471a3c9fe4011804600421f2c58f0e690f8e1e791e887c321a4116822121190e5e0ba8502867b0e5419e435b845e08847674359a06a08a475f43558afa166a19ec02b04f10cae2848321a6fe47fa011c75d004507661b481d8856f166c158c81710990a861da91c485230f5414f428f8f6a166a145c49f089d086601593a48403157433a918a83ff47fc8b084c483d30edc0d041db8ae6360a0ecc2d3079e3a020e9c2cf068e1abc19041b98ade13520b6c36d03c60c2a069c0db034d02ce28484a70f4e1312008c011035a22ea03ed0c310361ea201fc69517e9008e008807d130e26943ac89ab056e228c1638924803f1ecc4af4019848607d2008c01900fa0044069803f0022007c05940198022006424d80b3007e007e389832a80330044059807d093a4aa4160893c80230f94059856907c20064243801f00220cf431f81c1019d00662e385c1016603b4327856900fa16842c88643003226ec454816d11fd00660e080b301da008c2b485a10b1a171c2dc81b90c8a0ed439387a30022007c06883e307c2113c2e0817d02e2026c30e867d272e000c2e083e3003209dc12d8219056251dc11682212112424c2738ff283730f8c1f0844f016615a42d086430b8e1704076864f238a0dec1bf83b50136041e14e82a2816702cc4628755114502ce03e81b9020e074c2c785c70b72004400f85a10ace190406880b31372076446e40b3802206e40e9801f00fa041c2c785a10ace03442e385b90c8215941f183e1089e02cc47489cf13da02dc7998f41097605dc78e40b38022007c06880b31e8a1d5405b88da83b302dc7a241078e2a0cac08389c30eaa261a0e9c1850ad60a420dcc1b9141a1d544db41b98e821d344d8416d81c63e32011c0230b8e16e41f083e3089a126c01f832b0e261904739403f80320044946803e820f126c2e385b90c8200c2059c7551319008e03e898700fa041c2cf802302da061c059402380fa041c0118d7d0b3e05b60b6832a8047167c2e780230032004400f80f5235e03cc8e7816d85221c4c4e287451385049e2c684fc820f01f43aa874d13862714076c56925a9034e24d88a88123163427f407d80fa03b414583e307ce02440698107133e05c427f410780fa03b41f640d38b1a0fb44cf409181da041c04889a480fb074c0768107085a17042dc807d01a6000430d812702da14844d2416d8b8e17041f1847b0522193c727832a824f10b40e980d3000206e2069c0d301da24e407682c11145034e008828b00fa10b40e981db04f64cdc0ec816d01da228c4d580d3024e11f44d281e9056a25420f4cddd06f60e048d582911ce9) (ReplayFast.packedGroup 6 0x228444b89b50b1e1fc43f787a918aa0ae44c5489783060f7c1ee83cb0b16225c3db89779a3a26424b9c9970aca25dc3f889730b42163c4da49778796162c387818307be0f744c8896112ee22824b9c49b12e525de2b193271a3925ce4c5870f03060f641ef83dd0abe1fbc409846292db275c0c183df07ba16244b6858f14161c441e581c10b3a230c47389af1a3a0e7c3db8a010f561fb44e6855d11fe27aa4b8c6db0a0525b60e088c311ce26bc1df839f1402273415cc567057125a61ed83dd09211fc62c4899088b311643f84833829a13ac41987bf18351abe35783c5029a25924b0c1c111b120a61e7880c8fe720a43f949598b1203a41ed83dd0926208c3df923a92a303bc554494d87ba0f7c3f649438c660d124a0c74f163922be58e8741163d1ec630781e30f6222bc4a0825f0d0a0d12491c56911b64714391837b076217a494e84c891b711dc65b48bd9e9a24fa44fc4e509c23ff244cc7ad0d2a4b62446c38523451ba67fe900709c23ffa173c2e711191aee32d86e90d7522366f081de801f003c4464889801e22623cec00f0f391ffe00787fe8f3f003c3cf4853801e214a428c00f11b51f5600787d48fbf003c3ef4661801e1982406c00f101910a60078428811b003c0464011801e0042420c00f1b4d1d9e00787668e77003c39d4801801e34fa1b3c00f06cd1cc600787308dd7003c6ab46d9801e1baa1b1c00f06c51ade00786d88d57003c35b46a7801e1aaa328c00f0ca1190e00788bc8be7003c32145d1801e17ca2e7c00f0ba1172e007920a8273003c09c45bb801e173a2dcc00f0b9516ae0078850891f003c420446b801e11aa1acc00f0b710d1600785aa804b003c01242fb80c64c3a0c7d31b0e4d007602782fa801f003c0c7801c85130a24114822f1eb1073e113822d1d79007600e800f868a003a0e5c4bd002f00dc353400f801e20040078016839316348e840178b76222424781cb0392005c1ac8e7d039d003e007889e9113248c007888892470074491493da0f642ec1128f0892730ec435142d181420b42400c8010ea61d744d645bb8b7626b43a789a6926b1d4c0d6489f913e063e007818e92670f44401491982ee07a2486c1e71bb924262b881c2920b47049a349018ae61caa10cc06d008217ac10c48eb85b24f02421c07b11d5012e2f6804a8d4f042442143398bf21a9a16dc6c305b60ce247fc53d0a7648fc6ed919c91fb015c90348f9814e11c491448f78ade1c12478c3b725fd1c162ee85db0e450bee17d93968b8f05542e3419d833a000a372c5930e090d8e1b186e48b870f142e1420182460802134c03904d103ee30080fa882b10cc20a4329870a0ca2382c1630e090b2e01582ca91df00ac5a548eb80564e9a213c565084d235e1b489428b2b15bc49e41658b2a059246ac56520650e4e1c383928ed700ac92d447588ea1daa00cc5e100310cf61c1833c91a318dc62d48cb88824bca463c02b1b8923060158d1e83f7071c0fd48bd8e26370a372c3cd0dc922de65b8b0685ab0e3c16a426d805609b2457c5db1c0122a61b78d1691370da49534395876a23421c9c395072522662c9922510e6214a446c59310a61ce2334c2db0cd1221634683b7026a48dc5e884d9090207a2440c13519a5200e3898e828e370f4c1cc435986da005a168c03305a207721a7c359044208bc76541cd8cd624820c7c75d0eb622dc0e688bc801f1c6c0c7800f07a60d3a007c48f076a1c4c49c91a1001e01821a7c34f0eba20023c3c17909a91c6e38d875d0e9626ca38dc18f100119ee1d2885e831f0704007818e839b19f400b418f839a07240c7848e8c8b0da43c341cf839e07241d683048b9b4ee42d045c982d6140a00ec755003907fe25381fe86bf0d7c47f45c3829a22a22ddc7550eb628120f4c57703d1123e24782c9057e2232247c89f058224d21a7c2b5129900862c68565095245d437e8500802f008400b89ad003b0b2446040178b92170c0e58017003a1d5444f81bf056a2534079871b05360f4c3274345858e227a1a1c5650b4100860e080208573126c2d04021837e008444288f9120a0ae448092a9057a23c215cc8cb01a302dc6db85611ae100860df8021113203441a182b91101003e007801d019e4aa433d42b9857e223493282b911361d343e788c6868706fc44c80210592034215cc66b0d1a2484457418f876a09da068c1bf11ae227c1d280d106e20da44918969078a263c500898925520ae449a40d1913e235c0078017003a03cc4c780e3031e4aa40688989016e3c520c7c89f11ae003c00e80cf126a02d478a40f19fd63f9c82e4021868222642b481cb0392008446580f106f62c8439389090cd623e41a1834f11ee23bc4a1890d094e07fc28588fd0136389a078c34111f20d0c1a788f711de073c0e5833502e249aa010c8990042063c2c787cf053e1ce41a2848f01e225cc1a183bf12a103c63e783410b76072c00781c90f6e1eac4b6868d01e249b46d881771005063e0108899001e07340e4801d031e4aa41da8b18831f173432288eb0b160f2c46a88d7126a25a41d280b5031e1ea48b8887523760c5c39748d591d60e741a1893311aa02d40c787a922e20be44b8418f8682003c4b6818f023603c2475c9b3068625fa1a2c345069e25a2322c5cd0682072c0e78335066e05c4935800f003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268a232cb5511e10ade15b846505e6268c3ad89f888cb204415bc465056e0bcc26084c3135e1d4c4d144c389860bcc3ae89fe89870bcc26187571171130e3ab8778898313044da82f30eba280a260c2f30982130c3ae89f089872ac4340938b0bc60edc59084c30d8e14845aa879f0b9207a2260c3b716420bcc4cb84c10aa2268a260c3b71642265c558866b05e60f641ef84c1104a206c4c889a30afa25a2261c6810bc60f641ed85210f3e43fa232c2f311c610de3ae88d882bb0f540ae42b7856e236415b82f30eba238a15bc2f3086e1e9c26182b70376240c4c588ed138d0ade3d3857b08ca154c15b81350dca0f641ef83dd0b3638b47149382856f154c1ec83dd056d130e2bd846507b20f74455855309860ade15b81e88987154c1ec83df023604d441388b088cb1194261857b113a1c3c3ab83df07ba06ec2cd88fb1092060c3f744c38986119444e82f31172272c17981bb0fda03bc4888743030616142b887f28fdb0bcc38783d907be0f740dd8911030616144c0474385e602bc05c81a107662522261c46505e610dc09a8133023622742bd8885103e0f641ef83db098620944168cab0d521d5c3a188fb05e226d2232c2f307b20f7c46189cd13fe15ec2a98465023604d441389ea88cb0bcc4ff85530af60f641ee88a10b36212c40a84650172252c1d981a10ae206ec4f587ed1229228617989ff0aa615ec1ec83dd056d227617985550abe272a44bc5510aa627223f9c2f313c61fcc4b3488583061d5c44247a78f4e220c3a98887910e068c46189af077e23d2443c887110606ec3ab88fa910f06ec48a47ed8aa2060c2bd87ed06ee166c44b88488fdb15442bd83df07ba1fb49834885932e1fcc4b1488385e610da3f9c70f07b20f7c1ee855b0cf21fca3d3c2f3086e2ac433583d907be15ec4088885110615443d384c090231d7440848838eba265a40fc1bb121520463ac89a88ef30bcc0d646e5876e15dc3bc81e9009a0c9420685e511e1160e224912c8927010c41542b7815e0adc2324437835a22e2179c887114206fc47d82f312c215740c088be85e7221c44188870b0626d4372899d05e6261445084370a2626a43e7889c886f221c45086e5133a1614179898507b60f744c880e30926207c40884368b07160c44389608b071d1c44389a9132e1b94443899d0b060f6c1ee81bf11f60f2c45689af0d1a2644248877310fa309c397896b0d520da438348ad87961b94443899d0b06060438883df07ba158c3f687b712ee2282372c887115a26d437288d9037a228447d8991128a0f1491e896a8dcb221c45689b5030206fc45088fb0dca265c2ae88bf932211661ef83db07ba2514071858906ee1162372c6e5113b25ac44e8990915b221c450899111be208c3df82f9110522761e289448e3f1c7c30d48878eb6221a21bc3d907b610da44ac58d25ad1a6e34d9198906716144194887837e221c48988bf11da2752443c3db07ba0b2444383bf115a162444a874d1192163c7f883d3113a0a7c47088b492b34af421285b30012102248bc40911a9241e03c91f4912b22b4466889491eb24544a289d691e7245c4ed88ed877e2512473c009271123962028cb70bd21c8a470c49123d6306a466c0e912f5223e24e80ec8fe30e241c0880c8ab30f4c40642f3837e238424d888f0fe2221c481890705e61d5448a42f38fe2223c3a6891705e623341ec83db07ba0edc40683d311ea039424a881d102a118c2ac875b12162c8447248e18fe223cc4ac87f111c223cc4768915037a239a479c8e10fe20f7c1ee8181031a06fc44389150ad203b448b871112e6240c2d092a90a7614f42bc858d11e6263c4ca890a92e70bcc447494d8ad21682476c56926d12386447874511c223b44a6888f0fe206fc1798902929b1fc42b392d526d2245a476c973111e1fc447681bd0e8a245a476c973129a23b24b9c7f10b1e16842b581bf119925761698361165d25660e088cc929b1d1444748e5922606f447248e18fe206fc44348df8b0e25a2447c7f1110706fc47d47f183061fc444188a1111e126c46f898b132216244ac80e3129e25ec1e98377101a25cc1db88d891bf237c44189b4911f1fc446f888301da26d2441c7f107b60f744a680ed093625f447088ab115a16244ac889507a620341db83b50922220c4478d431039238607180e1138e257417983d311c225fe1db880c92fb0efc4bd89c7115a25f4179c3d907ba36dc2b082f292f70f6c1ee858923da06aa4a6c8df13b60efc46f88c9128b16244c448df92f6162c1ed83dd11be126c4e388ab01c625fa46fc97b0b160f2c3888183130e26344a289c71a3a1edc4a681c10aba237a4a2c98d130e1fc42c5871103060f7c1ee92a9132625f44a289958aba4d6c4df4993930e162c1e5898987b60f744c4498d8fe2263495485690b42163429e853b0382263c3a68996931f0fd48ce923f02ee4d3ca11498d92f6261c2c583cb07b60f744e3898981c647b468e49878e9a22824bdc97b0b161c440c183db07ba22b4248881d129a15840e0888293031fbc409846492fb0704470497b8b160f6c1ee897d12f625fe24988230f7e224a4bec0e312f71d344c8497387be0f742b080b727c914be0c183df07ba14bc3df81a892db162c3974897a2e234744eb47f192da1d544b9855b0e1e060c1ef83dd12c2) (ReplayFast.packedGroup 6 0x4c60dd86c70b261c541d9818511be1404a0d80c7095e12c406081a1026200942e080ad036203dc39e83990526235c41c46d18da2232496246d18b7e171496245d182c2055c06085d08aeb18d49fc88f0890f08348f441298376164c1d981850aea03346698d5d026204a40b5848707a64f1c32588850e7218f44294487a47a164c38a80f7116623cc1c386d10e6636a4a0d84868da3211c49286d1117e09f2479c73923d24e7c93148ed9846038c5a248e38aee1b2c3ef48e1a5a2478446b40c7876604cc95180c691bf14cc9c746318c620d1245fc63d0c6e0d12459c8bf0049085e36e86d5042d121e25084871166122a45bc3b313ba22da17ec70305fa1c2a46cc60d0c260d12466c4af0a01232616e8d9e918750c446848bf8b824b0a45ed1e105fe46aa45cc16307cd128e65885990946328a45ac1611171031e0d080c18182031a351c63b0d4515b6254856d12a9128e25188b49173055c01248b58a2a393222cc6c708b2140a456c0f711d1043e2bb810e8a9f081c1b2854e904f2c3494c86330b9d079e24d83f5089d075e0eb807d08c64aa40f341d788c60b240eb4769876a2c820ebc1d700fa118c65488b50ed22d7c65a80e31156333c2ac839b076e209c58b48ab81c6162461982f88ed322d42318ca903ae01f40de8b170ed2333c65a88ab0e8e332a455c561016e19f461e8d710cf51da60de8b170ac202dc2ac839b175e32d232ccd6b0be516c64688344856f17cc9ba40c7818e00920ebc769056e1fca0eac1d503ae16c215bc75d08c60adc4558759199619641608bea8cb301f40e18d6b01b2198c17844c38212001a15bc75d056d043e44b83d3076e06143898dcb09862ac49c586810d1608e435b86590d42043c16e931303d1130e1db8ab124ea1b6434084c2912f35ac3ef89fd09871adc3629374856f01f40dd846316be15fc3ac8ab12716332c340868b03ce4aa431a8ca90be632d426182b71821001e0a892b7000d198e35f86b6822b198c08a84b4902318ec31a83448fe71d743a58cce80fb01f423182c9199901f6231807d03cf0b04456407d916a225c23187550fe60b240df8b5f1172070458b881107560f4c3e78cb518d24f5c264858901c645b4325807d0f6e17cc65487ab0c7a079c45e48b985920b1c5d648b59156118a458c8fd0be522b61648bea91570ad41648c10832b0e940ca48a1918a4a1a44ec32502fd1da60d684628b631da42d841d98afa32d20adc15b03b1225e49a8462910f1c5c90a488584b631e2441c75f0f8121461d6827c87bf0f7c9604011802249420fdc01103f5001e00880068edb00443b6475f80221d7a2d8c0110b611da600887688ec700443b148278b1201f2412c58901c601f22adc55b0cf2268240fc56709364b52408c741199d1fce3a78cca8fdb1d0c65a477999e61b7a3abcd9f0226304c16e47438b12130a231caa70eae118c3bc8a7288c7118c3a1875507a62b6c3d3c3b510191de61598aa68eaf297415f8aa68e872b743a68aa68e571a34745446388c62b5a261c0e9186648ea231c75d154d0f7e00684b487bb0dbc6c942738c0e09ca1edc7d50f3e13f21ecc59306f60e048f49431001d0bce2c984a90ade1c4c39191c50d2e0dec1c0800f285e47a20dac773092100460088811110506662b7846b0e450046008872b11061d2c4da40118e56004414f875707720f4c4a788cd1321004639588830ea600440cc818d05e6070a008c7430332220c2ab83d907ba0bc4354899d135e06d4261856f00220e544c5893717da118a0dac1991106155c1ef83db036a32aa3a1c74311051d5e14888fa8e8715ec2bf857d0eae23ea139d1d1085601d4139472b8eba220a330c6cb0d820d122e4c239266116b62b787270e460df431c86330ca21e7494586b68a5f12bc6b245178c524712107c2cf068e083a288c63b0e5513061b78706833306644414465812e31dc0498024886f139488442b78d6e4dd20ccc199086d0a2e34a8ce083331d2c0cc81bb0ef1066615b87530fda1e9c145819888b314849c5860308c90a2e145851120da2ac49c585c90bc61a043cf86a1098211644ba83c5128a22c222cc1830aa2142422c88b48983274c28489d088cb0edc29086d90c4e1982145d38b1562178c40880890c4e1482044c853001e211c1e98088833306643ae84c28333066414583b70982277423281e885170a2c1ec83db21f90a2e0cc82f3094106663f9859305e60664372828b16522ac49c585210d16189c24f885085170f6c1ec87f303321b94711889709ba0bcc2d6851703761d0c2bf83bf0a5e050c28186db0dae0a2c04d8df702fa05dc84a90c51f820c4c6e8835312f11fce2c984b102ae13fa0ccc1990d8e030c28141998b26209406184ff0a06150c0cc40c382c2030c2e8c16b03d1066638981850b2615dc2a684af0dae13d42e8881f104e11e422881990fe64db40bf836b0d45209e0f481330d4618e42f48da4904b02540618918903f113c22983f726da1a8c09994388193178c35140c38186032401247438e86242a28bc9a90a2e265a3f9c5dd0bb623c23f6c7531022505c44347a78eba26ba3bcc9b511e623223abc3d5053e274a3a1c5171225144628889f50a2e277a288c5110a12279a2e4c90f0a12242a261c99d0a12265a260c04d264a20ac47842b7856e1d2c15b82f30e9a)) (q (ReplayFast.packedGroup 6 0x3a4861412b825604dc01246798d421b241b486ab0e0d19de1b891b08cb3254c347836f0c6a1964383466d87a6225c29893c70e72192c32c431f8952266a12cc6b7278d07ee1d5867923fe1dd474e411d87561c3c167811d0cda0b9433b8765063e09640fd47958b021e521d1c20122c20e8a0f5c1eb004927162c093e293870ec440649c18aca135a4d4c9a9183526e64dc92bc937b158405d8d7114ad26ee8869145086a3bea4dcc7b5136f180c4dad1e105350c362f0830c936706141d9819a93631b1c1f249af8eba32a24cec75d13390b9e2eb82e6935b1d4c58e49ab8ea633324c7c98f162526a63de887f184d269e4ba8dc6934b0b045f7437586ea217a4d1c75317e11ff61d687150d1e254c6b586350ff92686326877c932b09844ca499f94aa295c50a49798eba25e24cec753195d0e9e1d382910341266e2b7943305e52666257936e932f1d2c3ae8bf28653081c12640d3840e4f7419b814301a60ca24cac3cd24f126362bb938b0472263249bc75d0e962d9a45bc75d126d1fbe45b802486ef20844c841a9903645c40c184570922103c27e8503094a050c3f783770351237646e8a21017629924b8d0b1050a3e322bac57512e11ec61b687b0843700e410d40b38af602ca4bac2c912e9248649086228a9f0f342a74583887a160a061c157018521862ed91a8843308dc10c402386de008a0d0c1a11a190e9e0988d10873b0e741d34843815a075a267c25b099d175637d88608aa3234c421435f879a0d7a134c5d504d1021e2f48086816715440594993867a34624c8c5570b35263e52b8be6931b0ec42dd8726931702bc1f4924093131d0c65c49878eb230524c2c74b163d26063a58cc692fb0a9c5f7497b8eb232e24bcc759195925de3a58cb092eb0ad41608bd292e70b045f2497194f628dc0748ace9293480c529827882df1c4c9c5857702dd22d623c85ee89830b9425e8c30831f25242814175898230840718b4282df063c408405182ea05bc02888b492d7058c4b844458e2a11120dcc4a9037125a62ed922e92cf164c6ef496382023e3a4b0cda5273925567b581011db1253e77d81011f15252e36e833a929312bc370494580d601bc87d4669895e19a247ad1e111e924ce8f087c3067523ae299853111be1f0c27f416782ce23aa47acd3511e919a636a866891eb093c47a8246909b03844264575926603842ba493396ee03945a349218d96015c30f491580864d4a484d3d509f923c645f893291c716cc83245b78b6e16fc30f485da776140a426c0e318451a8e3e58502872f106c385839708a115fe0728b70851f15fc147884c8bcf198438545d184fa179c13b45c1a49648222bac0e3184914561078a7c898303940708b72874f0e9c1d28b1c815b02b426085078eba1d6455544c1815a0f6c954875d15421d2c557829127d6128e5138a6b08eb1d0c551446b88ae03a442e43db8eba04a63a98aac815b02b49548131025206863ae894882631d744a241298b320a440568129038502b605684a90eba04c449b89490b260ed40aec56f05e61c9c31a863b0d0e11ac1ed892482631d7405684a90b321da44a2859305221b1c14f852109fa0e141bd83870712180c91c8131068a2424a1841318d221c0c2ed85e104f102b62cc875d015a24dc4a481311ce206840ae81c28343252473889370b260614836938b0c6a248442989030eb232e4656894b16c504c63ae80ad126e252496981310eb232e46618cad188223c458d8d711b9104c635183b50b261c540c28577271615d42a6863b0112214c23a850702d60682056c75d25a602b44a2813108b334c434789150d961302098c75d25a602b4098874b197a32c495d8d7111f904c63ae92d3015a251447185770dca1f7c3a58cc70ba2140c20d84a2815b166414893eb053e070c05681310fb2116428a4131853e0e241bd85210d8e4fac91e85931b5204c40b981570e16030430685c082bb061c06c867302b9252e22b885c92931d643a98cd6928b1d2c3a98cda8a2b1d4c60b8cc516ca213428a857f051d24de3a5875919b11cee499871a82bb03640ae873b24d24a3c12f862710a1240e49b890316b524de07180e5167d24ce1d691889243164c31a863b0ce6214c91249198a662ffa1dec3bb077a29a248ac81112a5244e02b870c908f214c4234911895213f403c92d68e77057417880d9182649a439d490f8bfa140a3b3c5730ecd190e35b88888a2f145c32145558aaa155c58e490b8aae154458a490381c2303247eccc7188a47fc58f48fb99322c3c8ff8c348d470ed429984af0e4e1a8c8e248f58bc2186a479c25b126523c665680b71635235e8ff8a7c87430e841cf8a1e9193248454e48b783124142459c37b04ed14461da868b0a211c6e45980c500491b46855831321c1066e38a825b0e35031e0b9870a815b1b1c0dd8593076606146988133254635741ee88c902c205c406380c10a6614d427e819b08360d1412f80ad0ce64892056c0f70da202b497e88b48337232445b819a91930dbc09986c70a063604098419ba54605840b880c70182419c0cd46d1a80609da2e0c7150da24cc49d0419b8d8e06ec2c985330a6a066c46f84fd02c2055c45a92e90b82357c72e4885a406177c6c448398b6616dc2da82dd249911662e884588e6703840718c1e87333d1c77f80fd1f21) (q (ReplayFast.packedGroup 6 0x14a63ae89a50a0d04d62cc81a1156219ac0f4811b016604d429447798b32068409e87590eba1de460a490b8eba25f2293c9650a4e1e5a0e8c3a505be07443d693a905d1212e385870d0bd617ca1d4c4dd07510f9e6078b0117a60f9c60543a9921607641d4859b054e27621d4c84b0f560ea41538af892af14244e740c394d6030c513486b8c7218cc42945218aa61d2c2348cbc85bb0a7c1c282dd06f61b1c290876511be1a2c39348278eba2662174c2e924ad13ae435855a87cf142441342598eba242c3a983d30af613743f689992652358c1b7859b109245c495886a10d920f9c32586b70286356446c84ea807f0f4c01f8dd91ac6255c2f682588643155c2948a510641209e2ab8826935b26f459c479d998a4ca41904137826e47ac3ce49a38eba268a448c75d112120c63ae89ac84e709cc178482d8e86303a40dc753194114a63ac8cc289d722243a981b58af63284208881b0a52149c27581b51061206e2bd859b1092206c41684eb092314b424849998ea6310a392c7250ccd22de8ff8cf6801f394c325800e841b143c10643978c1a0e5a095c36102551c9639288b682df0ecc0b745178a7a145a479c8b71a1d0f261df83c889db0e042764535830e23ca16ec6c11331008e16f8022822f045c16e425d818a09720b7c18502dd145e29a851685cf00dc17345378a6e41d24f8d1131fb212fc8af49efa19243b425f8fbc872f1b2c1cb49ed82f207a2194c3650651220e01c81c51106256a4f5c37b1c2d27a6a0c899e87930f2c1e48c1885b31d4c662415582aa0b621bcc2cf06f2306a1a3c2cf068e47f21d4c3a917d247fc5ea43a994ae0ea46538123186d04460a081890221085657e8214931f263c65249e78d5603624f2cda523a5278e46e8ac693bf40848a684e32255277606c8d1b0c4e2c324edc36527b9225e05d82cf068e225a100c2cf040107662bd81d884030d1c10048a39b96070a1d7cccd029a31ba1b1c133075e061416983cd06c6228a4eccbe90a122faa4eac5c3151522e636788b893a747044ea934a82570b4c7448995025518861838620932b062c4ca46858d0a274a4cfc99f1541275e15f82bb14810c6e8e0831a93ab182428149c78b6616d44e34991a2de193a410c2c505762952242c821132110569968485082a3bc24e9c6930d6e0362105c20b0c1e093a4e8d1f31d8526be29992ea86c745f41b1439385360a5c2fc83929357407c273912287530ea42ab81928c23184430b83449253102c494829a93134464273900c831f063c27f4929852e469c43886030725240613092c284a3186412847ed8eba479222cc75917dd04f63ae875916c504a607480e11599030e0748aa28047261c0ad89890eba008c4d58b5f03b61fb44d740238ea61d7401180c3025226743a18cba82530dbc3a5875d0d1e116449482a917e5030e1b791e5126e1a3c49440238eba02b42cc812907621a3c48086390c6619840e1813301860dbc011813d02fe1c2412193b29313261c0ad859903421d743ac8b630ef31de44c489788ef34aa43bc4987930e1d7460149cf878a05343cb49878ea6261a4e6c89b0c8a1864470498782b616640e189871b961d7460b49cb86c2058c36e833b0c16140a4c3c75d130d24d64818a6a82b7056c3ae8c03126a1d2c60c4935930e269c0b6892f8ea6305a410c82128411cde2cb81870e6d17262df91b882b7056c3ae8a7d0b92056c3ae866705e21d742cc88731bd21afc49a8c43076a24ba2e4c15b0eba172453e46678e9631122e4c15b0eba172216ec66705b926de05b80b517b124be2cb83d50eaf1c540c38d1b04be1d5a439c759188117261538bd4841b1044891415b8b921d74439815b139a0eb4106415b82b605b44228599125e0abc3f145c990e61d744e585c9025304a43a989b6939b02b414889cb8eb21de24bec75916351de64be8aaa841b0f540c380d905e20834300825f0ef126de1538bf0925f078c1b6824901b2494c3d848918ea631ba444c75319751c9609885730e4921ce3ae874b056a2aba368c6d1203d1ff622b93e68e6f15cc39b927501b20bc42f9810b1c391f761d687dc8e4b360c09845c987620f5434787fd0e4a03645b085c884bb09749614827a6fe295a3eec36f0d2a22a49be870d0e0e0b5c3ee416d87aa1ff209fc695027e05b23cec3c922a91e1e1c982988eef0f3c364836902aa323a3b3c37d268105a6006800902d11ad602684088d0f35449a945bb821635b4352454182f222443c345398c020d12276c5390a8213b43d245ad936e47d2222c37d125d0b6616c812d22cd0d7e1e5814d0d6a4a5461342eb895211120ccc1990b5a18cc31c86870d6e1e720f9c57306c20b4c175931d03e627241af42eb87620f4c34c85ba840308043bb82ea83332a342d681990d2e19343ce4737a4ea2c843468b0d06fa0dec91386330be60d1439b85f90e051a061b49275104d14be34086330c72190c42986890a5d1a062b9931d151a1d9c34c864d111116ee34486810d6e484443982130b751a062b987d510e6194215bc3d324ea0adc36c837d0d021adc43983448d031a0491342b78b7a193415b49c98c6618e432849c78c721d9a276c7d50e710cfe8eb833e834b13b491981a49337115c4e242eb874a0baa44bc3a51b9219d48d9479f9b92458410047658a06237c3cf91c4826f) (ReplayFast.packedGroup 6 0x8348ad90f30de245a2106d27722ba1bdc87a41f7859226920d6c479280d04ce0118133035a07da101c30f136907de3aa8ae083e70acc53c41eb879a08448eb8e88826b070409a41e983d21d543a08cd883d3344c3a68cd683b7076c39f87491765076e5e78751176907660718346836b1d3c0da41d18e8e1d6c66d41bb88fe22d20dac75b176504d60998755026a1d340994135804606145d28023026a043c0fb4185804606b40118aa902b7008c0ad40ef804603ba0afc02312a1056e3ad8ade826b06ec0ad87550269056e0e08132827f008c5544135826a07040118ba4826b04d40e08023035a29d209ac1c1004604d40d68a30826b04d409ec023035904d60118ac90e860aa456092a914bd04ce01181ad155104c654980e3190d04ae3eb8202823b0a945134117875a0d844ca812b05a64e0474481ea81830f546f483b50cda0bc435f80c0822714a4517403f946a00fc5a240e5909a044a061c9030185038616482bf14b503062cb875681670f0c08e40ad91da00fe07280e116e9008e2cc80b3015a04c447980231b961d7433340238eba02cc01180ad126e056c1e881310e26166447986670d1e254c1b7803f1ad614d412d8d8b1b0e0b5c353861c807f02b44c280b30e4a25dc01f80b70aae265c4f487af102e148201fc03f015b1d7401180b3015a030408b906d1b962d2208bc0ad004606ec8f240c1804616640d0906d027902b605680c1022e04d409981db0fee04fc9f5866d17ce27645f2827303a104fe09a80c1015a02cc0ad815e826704cc09ac117015a008c059882723ca268c0c3815b05e20364342867306de244a08bc117015a03040598599054e261c0da81c2826702b401180b3169206d40ad4117818202b401180b30b32209c8f2883102b60e9c09a40c1815a008c2cc83db030a289c9bc8a1503b61fdc0b6829103022a845528a5501aa075c0ec849f154602ec6ad87fc815b008c05985990a0e0684060813d12160ec43fb8b6112f202dc4bd8b8303a211640568a5080471d7405980230cce166447981311b9641c201fc74b155d008e3ae81f30266068c2cc88a3022e07cc0f4813318d64d5401193eb06c600fc0eb889112ae0b62011c0b30b32261c01182a7051e268c28482d9027e0ab43f141f38eba02cc41381170266068c0af810f26a9045e0f4813307b606146e58659022d07a63ae81e90266076c1ed80b303e635744d182a7130e4fac01f836305b2075c9638957112107ce0f481a30266076c1ed80b3106215540f989a3108608341478987007e0962106c5090a1e0b64145881a83e707a409981db07b602cc153898727d604d601f82d9026a075a0f4c133034602cc41382b7030a1d740af418581661d7453e41338eba07cc4bc85530b32068405980c10fee141c0d19355030a2ac49c581330d3207a41068459015a09bc528828f130e0f4c339877c841b16640d080b301822ac4344938b030a0ec42838265054e26343328239130e098c72986df26e907ce3ae8599034202cc06083b10ae61c9c34489c725521fdc2838459054e261c29781f30d6e075c52893750d52149c3ac8c6c81831d7443940b3818204c43ae874b0642265c05687f30af61664479876913021424954832b163e2ac433585770fbe1b94059811b03d202bc106432b86ee47fa190c0c10eba1d2c1608aae856317fc19d42739aa62f92106ccbd198e32c40e893150a120e5c0eb41d18aa650a41588354832b45b46d98c70826b15ec242412986d2173c3854113825229e2060c75d026a03040898195036b19b408782b701aa166424f811705e2036435f86b700ae0b044b98af9016e3d0a0cac1350182044c087921c822f1d745518a55142a26f455041138eba030409a82df022e057c14881d71bd241b41ea80d905e2165c0c387151a3627743178195036a0ed4401832d022506d62bd83a907cd065606c8d1b0c5a0bc4362933113ba0a442cb81870e2a15cc39b872310aa35ca0afc599120603dc0e1857702be269c3ef82c7056a2e2c3078f8a82bf4e2c1db849f094234ec36c89ed0d8a18343854117818204d45358aa30afa045c513906d0522277450a937903ae0cac55241178e860aa455092a914a9030609a85990ade02b4421857b01820bc406c8de90d8a1afc0dd88310aae15fc35b827300ae1d743a98889022e31bc4f382cf06f20d040be837103a2057c10684531035057e24f84a1117e2f7a08bc5570f3903062b788430af602b409a82df0fda15fc3ae8753111206544d980c1022e4ac41d787b722e22054424815f0b3606d463592c707ea229a0afc3b3015a057c99441958afe1d74444875307b604d443487ed0ade210c0568831073a155419082d90cf2224495883af078a1edc3cb8a010f56143c4ce819524ae206c057811b07ea2f444f286370e61057e4408571114e262c4ce40c18766061412d83d30d421b241b48777110e057c35b80c10ba115fe1ed875d056a24ba2b8c57110c915be4d182c107b5121628484848a5315fc5a04527878a053429343798c961aac4588706864315ec195416f83060de209ac507026a210c3ae8759134904d62bd84dd0a0e16640d0813520da242c3ae8759064215bc1ca89a4826b16640d0921d15624e2c2f1877907a604d400781d6826b1de41e98599034248743ac875d026a14a412d89a102dd)))) (q (q (ReplayFast.packedGroup 6 0x3b0c47440a9809e234c305807b0bda00ac34280a5004a1a840548d4d019a4d1491591d0819b12c425986650b6102a602786850d4211cc241807b014a009430585ed019a04bc54a8761278a03bc9e08119037a199425980a90c611a8609a928e8393182c03d81c88d0b013c305851b23c210e42a8894e87cf0f9c76c435186a2300205cc685017119162fc87e9076a204432f87268aa72e9c5998bb511562ea220ac0110c364af420a445593761154008452d96c61d345bd449f8ad2056a24bc02b24064b64236907888a722e4322442388163b0c14b42518c32212c128441188220042209cf3f04d641820afc1bf02bd0fae1f58ae915ca1d2455643eb87d62b9c3a28aaa87d71cfc3a88aae87cf040c79741db83b62f345d8874517950e9e229855300210e7632d82e6857b105400842b7827a03020adc0ef0181043e1f58010818304d4060401182b6004464d83a719420adc65187d9053e108a008c6cd02b60044361839d074e32842b183ab10be02dc3d7881708d2325a008c15b074e32841f386c3073a004449f87a922e20af40878c1b0d410af60ad83a719420adc65182bd07cd00460ad83a719420f9c15b8ca300220af63e784228023043c0ad86ad015e056c64a8c970b020f9c1d38ca1056e328c2c789830d860e7415e81bf153e2d5c3ec80b1016a306c1e2814d01c61ce45f187b70f76399435486c50d7e0e1c3d58773117e125c24c852d082625944288c3523fe004441d849e8d9b056c54f46ad874e1ab2364c4a70f290e9e0ad83e7056e328c447815b25522b6215bc15b0e82328415b83a683731634254842714de06e215bc15b07ce0adc54f932105822f8a15bc15b07ce0adc350c1bf16ad0ade0ad8a9f03461a843db82b7192d1a861d386c302b61eac47d83e70cfa1d04650468f816e49f2211c74f05790f6e1e28a00856f056c17c8b5684cb12a4211415b8e9a1a3c159826502b61d543ad8c1d056e0af2132c3db04ca45fa1edc2c90e9a2af4350815b0b1e0f4c39c86a907b61b343ad8755057a2ff433e93eb0f9e2f5c3648bf68d9b1d540ad83d30f4e2aea364c92d021d0f6e0ad8b3b0f4e0f6a361c1c102b51a860df815a890b1c1c2e0870a874f1d1c15ec3a7057a2dac2428c9e857b2ae464f86a119da4aa415e8bfa8d431d5464f43a7837e0e9a242c48515711a3e65182c915791a1e29993348b9b16342e640b9942602e45824685936e24c233cced309ca3ad2339caa503fe29f2333c6871a4912161df8cdd090a0e741cf8a0119bd12160e083a687b71d545b642b781da1e3415b8780873b2c3c1648a16856f0adc24e431f876a1562087cc61021e1d5463f410f821e1d34640410f863e2f743ad8c7d073a301415b810f18e62c2c4de8c74873b0c7c1548bdc863f0c7c5a884850eb631f4954828f1ad631cc3a68c810b1e09bc3628c0508d631d218fc1bf090905b62048bf9080d056e09e839c827f45e42f4848f099a116c20440c1827e056c1ed81c3027e030418f413381364982060c13302da03021edc3db057e04fa2add1ff0eea156a332c07526b9198e1e986b70f0d196609a81c28c5f2744494461d918e08a4460433f879a0cfa1a8c26506a2278a2aac7130aa916f630989168b3316f43aa874d15d1165e2cb8599155509ce05c8273016a2c422e4c3ad076a1722309c8d5009a4c7a2decaad0b371d0455745998e9a2b9a2cbc75b0e8e2aba2cac2b50592303a05cc0b701720ea22bfc639128515f602192ee8af748b4203804302fd15de3a38b668ae71d345be45718e8232c21aac75519f106d60da8355179515be29e85a08aaf000c9a18efa8aab1c540e845539df6451421991248a9f50c404445358e9a2cb2294c89f21bd149e27084e3205d14963ad875516f1148e3a78cac8a431d3c5b143b3840e0f348dd83b31125121e41f816b0b290e1e2c7838704b6097c24384c88a234af4837860307c90ac61b487df0a2216f436682b10251147e2b4882e8a3b0db4385450f8e9a1d6c61443d9893625321d9c0db0286276c19a837d0faa22321d4caf90592283a1b3d1e713210d4646e80b516490c7e09e874d07510bce361854e82bf0d440af835105e60d4407783b285e70d2c077850e844f432c113909a85af0b5c1b78d9a8503112402192c080b712a42b487130b1a1fc4179831f0a9a18a41ec885306ce0f9430182808047008c02d435180460d42287c023152d1426011851c8a0f008c28f44e98046148a24fc0230a4912160118c7a88b3008c66043e7804632721edc02314bd0ece0118ade8753008c57143a7804633a21cec023156d0e5e58e80b7195d0de6873900109c643621bbd0bd20fe088c87941a183424f5c0e843639b72398c2718e4686ab1d545d841e98eaa1d6c59541d183d21d3c0e8434784b633448cf432d8b021cbc43d887d0ee21dcc24884e8865713fc9808500826f162409b43218dae37320fec7bd0b1607f216cc5db25b90ab63a08b64854f1c5c38c8344854706fc15182a70c32184c40f82d9055a0abc523874314450b661378a790eaa29aa156c2af14890a8e30686190c2609bc14782a2854b0ad415242a7856a0b24309826f0c320a961638b8a84df09bc145428f8ad21f7a145c3d3099109be33193d684c70dec9d042598d1a1e145864239a57a41bc2fe870a8423259c465896a841b) (ReplayFast.packedGroup 6 0x3ac1c2802d008e0ffc0788807010a3b12023c62325ca011c45492ca8a9704f4035851f250e01d428583a70ace16842c78b228a1700f46ce406b827a070428f854b007a1f3404e88c50aa214647c4806f1f1601ac7a98f7d05d2138c7ba81d70a160a022a8c03d013a01bc03684790a4e146412d829b1bf20f4c591854f9f263e041748f788a97152c28f85198592153c07185188a9f0b1c5d4454b827a07042a8851d0a4e152c7c4801106a23dd47be82671f15152e2a5855f1eee0c947c9854f1efd157e00883511ee6153c7bc4551827a0704753851d0a4e3a942a58ea105d23a8c754854fa38200b414d828b1645152e12d8479129223141bd91208a2f4c7c97b89c0814f029c28b4049809211e49474539894e20ca295d15d05d24472294c2c9056a305217ec2fd0e824aea293c2c90549147e0df813c8a3b0b1c16082c91701146e20884128a330b1c599422185920b1c5d54085810a088433c451788e2117a28ac895056d144e21382b68a230adc213858d26ce488a286d2af0831142e2c689448a1312ec21144fd8b1a41e227cc2b70d0e0242011c6ed004513b617d831d260513a63a3875b1961135665681c3186d128e37484a321ae139c87744a389c614a21cdcb5d059228ba161ca2f166a0b0c5ae40bb818202ec556858f0b3502ee25980c109462a9405d858d08c6163c5578591144e26a43408a8a817712cc55080c10b1e16642518aa509aa030455185310a761a34a0b8b212642134c4e08a15073629541f4811b01763a1c90f44d58abe15845569417142912ce060858f0b2d128e060858d08c612dc09a8a150b22289c2c78aaf079615e44d48a8b06d212cc25188790e5e166435484e503861c1c3358672894703042c7813509462852259c0c1026a28542c78aaf0b22289c8dd87b7094716643d581c311ad0e8e32e85388403030410081d707462a842518b611052275451344a38402075c28684b3096e0edc1d8867314290e8e10081d709460edc1d883b5142a29f41d18a548947030410081d7094e1434406882907aa2a2c3578a268403030410081c1142904de09b8aa28403030491e8a8b040215a425b86e70946135432e886b02721a6428a44d58182128c9548a5505161352251c0c1154213a4178828b094513a6060923d151608042b484b70dce19742748139238a1a641da8a7d112e2952274c65d0dae030439088110ab2295426ac2a914d5080606085690b1e1c8c14f8ab10e4e29f450a837b076a1ce452a820103ae48f44358a8b112e2a82100c0c10ad21c9c1da8a550b1e0dec39c8ab1142a0a7c53e87230f3e080405d8a8b13922a82259c66b0cea19c453e829f1559126631c85eb0e450d7e167835e892b2bac05b8b588873062c0c487fe886b14cc46f87c3012110ce3aa8a1e820b02dc07181050f221e4c8b887ab06eb0dd468e41b78aca06da218d07320be0ba482a442f9ade4cbc1b942af931243fa152c2a514820abc535442da1da434417490dc884710b42844419885a13a21f8c42d07e10fd62168418802310d40084085810a0042041c08300210f9e28c8010872f144c008436d8a1600421a8c43300210c96218801085d310bc008419585f206520b7c3c502dd03d61d282e8819b03d4066432191ba0d42186c64505b10c1e8f9842285fb0e5c55642dd818e1442151c54b0a2d045627a81148503177c140429f8a3e056a148c593064108d61c484ec83ab270c0ad41c38cfa056a0d4c5890351034e1e680d2836707140ea41af854e200209fc5df0d6903962b2858d112a12a498f860709aa47d4004813e807f039401f415f94fa1d5454340c7835e0a7c1c4837b27d626c40af85930d8e06cc06381c3054617e49298653238a35b43168f5d06e212120e1c1af0d8e1c0c38581b327d626c40af85bb02e60b72063c1af1362164c363853311be13f403c92e90546031a0d9c1af053e0e249f589b10b261b1c2b2879b095235b42a741af852219620c2c4990a5612520afc15f02b5059696b84a91211057e363815f05fa0a8c4d885f9053e0dec1c28185060e059430f41858d8e057c17e82a3136217e49f5836d0f3105961b68707060605ac281817723c2091a0afd3eb13621b1c0b2851d24a6057a0b2c6c7053e0e141bd89b102ca0dbc3854165854617e430f86930619057e3d889a68273471449c8722825f0da41b8934a825b0a8c15b41198d82233207ac5272046139c8ae40ef8ace09ec624848a819b406c89684e5227902a622883a709360c92040c88b0021006e2f6804f23c2006c21c80cd0181006e015804f11a6478421c8081046a17b4305851b00f602a4474801b081a04d408c91cd02aa009405580f501de416c09640f5809e006c2f6840d0c16146c8f08439015203d4474412d8a9a06cc07b411991a6182c03d80f501de05fc09681390d4e02ac83481c9038503be0b581af01de15940e140ef89ae501407740f589523b0a077d1f70999006e09a85ed009e478421c801b152a03bc066d2970392168200dc02b009e234c8f083f50bda182c28d8439010208d405483e711d215440f180f5003602ac0a080cd0a6614ec4d78637117e1bac32f87090d0e0612066c43911d2182c066811909f205fa08cc54d0ace35d40e140f58c16146c21c88e900f6009406680f301ea0594149820711a219840af40cd8872)) (q (ReplayFast.packedGroup 6 0x164c10f85d30c2e17742ed85e1048a0b4c9ea857726ca08ec2b9859b0b6647d400a805d1e0600bc05e83f3100a1e0c0a440bd843e185c2ee85db0bc2091411d857305a6164c2cd936527aa15dc2d991f5002a01748128593043e185c2ee85db0bc2091416993d50aee4d9411d85730b3616cc8fa801500ba3c0c01785df03be02f483a41dfa3e21f2205ec4b7005e16cc8fa801509ba16d42e9835703be0b7c337867501f6028c27b84f11cce27c47a580a7017903ee2fa84ec80bb00c42da85d300223b247688d3d1d763c4401d828509720fcc3fd88050caa01743b782fb014204940ef8f0f01463a6c75982df11f203ec2789283017a16b62b282b68b37164c2b982d3277a09142ed86170a5904ae18e812a8b2715cc16993bd048a177c2ed85dd0c2a0adc9b08ee92226053c7bd86f302022b942bdc75515550b4e16982450bbe176c77491030c2e176c2ef82d306a2444a169c6170bb60914169457788c215cc30b849c8ae709142ef85db0c2e3bf48878011228d15be2b7910b1dca0d4487e456f8ade004419291228adf3bbc1748ef88a331464887455fa50641ba29bc53715c915460dd890c8a9714a455582b314ed14de3ad8aac8a5b3aac0088f948a33449c1928efc85a70b4c77982e91e05142e1f2828b1ad909e635a90690b6609e400991f4899733fc3aa8cb8893f00b40b24467a47a074222fc74f155904ae35c85f50256218a215c74d1a010cde215840b066d10fe3aa8572855b0ab45b344158c72100424c869711ee17ba209c52d0eb615da1f6d12f097a3f421f5cfed1d7208947fc43dba22a44141a88eea87074c5c837873c86ab16348e0890501210cf6784915706a244da18fcf09223600448ab43198eb633fa184c3091de63c0c1748ee886130b4c889835122050b4e0088325225d09c6138911a852b1d6c1aa42798b6a100422f4277a47a056c15b856903a1056e367816311bd03560ad85650a66058c2988501093e167c2b383610af609e422a86cf09fe257413b83eb01aa478418c40d586c21b3c4e581bf05a60dec1e683310c42332406a88ac84f3056c0b1843484ef15ac0ad427185d244da131c43f0c39088632e8cd4843b0db40ff420988da41a20f6c57f26c1078629b8351082506ee1bd821c82f718cc9b0414182fa1152035c06b1f1103ae4ef89ab09ca138480b40cd819a03ac27284e71efd03ae4958f5081cb477c4e940cd9f0e3e642718f5680eb04f403a80010a3a4aa440f80ea80eb04f40e0851f00e902163869175027e235203ac2c70a4e14741648553063e01d2035cf7d09c63d4a000c06b0002021447480cd2382352c1d340cd800201ac28e808511d20334293825b05320e141bd83d304c609dc0a084551292039431f81d08283149c28e825b000201ac04288e9019a0a641bd82770ba2098c28f86232522050447181c325550506293851d04b60004035808511d2033414c838506f609dc31180e5027a159c2b791b481cb1eb496c889902760dbc18440cd85fe0e9c4b48f5c810b149c28e806b0002147c066808501ca0a5413187c70a323e2a072c51d0a4e096c8cb8df8819b096c617806d210a09dc04e837b00165142035c0cd00d5021612d829b05323924459406b8a3e04f40e08001010a01ac11080e50a3a00b44b48f5d0c3e17f40a0836d03ae140c0bd8eeb09760ba40b58eae82f7040c00883511e61050628e89690c3e17f47ae8f0502063cd41928f3a81cb1464293808501ca485c93381411e92040c78041418a3a149c12d822102f6004425d84b91d623c2c0a09409231d05ee77381031e6d039678d855f1d51033628f813d00020214035806102fa465c28e8527093a096c2b38df9070a0dec1c583d304c616740bb82770ba218fc31b846f246a30bc2a683090536197c34e8b2307461c2a042c0850a3a127423b827a810b2acc3d681e12622149a038c51d04f60fb4293406b80e20004072806b010a04040bd406b80d6039409e8df708f618243cd8171019a075a035c06b093905ee78d808506a2040c78b406b80e204f42b280010a3a149c12d829725520dec1e982c704ee06ec0bd806a8377150c09e856500021274246851d0c7e03ae1638806810b3c6c04280ff1d460ba475040e580e2000409e85272382159403085ad13720a6c00980790b1a12a446a8911041250c407294092506117c237827b0a3902167498e9505d23a6203acba915e62ccc5d98b97174e0eac1ed4071827a14742938075076a2c842ac82c700e101d628e8001027a147c24e9267232e0b1c035813b00ea09ec9cb896080eb1474293825b00c218f4237914304ee0e0c27e880704de105432693d680d71474293825b13ca4d6431e86370a7612ac1a2880707a619346de9224800304f40e0851f00d60004450407185922ed43a38bb0808f043c233400180d6147c933806b0a3e04f42859287002a03dc04281c1255a01c4023847f00ea1934325858f052a0cf4238825b0ace0a2c01680010a9a06bc07583ad04e206ec0f6817f09961af20f6c6fd06e503ae19e827903da20e203ac2c700ea0ed439440858a3e04f40e0804708fe01ac9569287002a03dc12d89eb01d60f4c163872900eb0b245d987411769011e035813d03824ab428f850b250e005403a80f704b601c40398567074e1a1c95485a10122163c0eb854b13d6) (q (ReplayFast.packedGroup 6 0x3e1e9800e81570d3c11981ce814b02ac05291ca837b32cc22c8aa50ad24aa4653827707360e5466381bd162a1a3c40c87b30cf6085c61d41bd88b24aa413b81bd073509de6538459076a09dc6638559105909de55288ab194d085e0e18747198507ce258809083db273423341db876a497c8e288110cba23320e0c2c903e506e6657874d19f9058e15f8a40821b062c0c48024820f14744eb8174819304340dc84a1247a06e406488e102c6163444a90f90c2623548f087c3020e1f6c3e89361092e0704236855509f907068f088d50c2616f49f08885049a076a086c16311c203240dc84a1021a05f449981ec821b07040dc859f026a03244708163042e043413b923d03da47d436e876724be07420f6d23d0cd2140c36e81ec84ef0c9c6d6410d8b1a058c0bf82770546024415e85430a8a0432151d1e1129647d213bc163037223848fd80d50a05085e91e80c911c2085a0e0c135247a032447081c1187e085e14f81d0838348f40dc80c90cd223840b1817f06ca188c0e082bd084207b624e81ed03a1070646d936103a106e615b858d04ee16820dbd0d90502431206ac623005e46a2064c2b7247a23840b1858d01aa03242b2842725ae43ec36a86dd23c247d4004810702fe04ec22281b70d3e47741268d8903b506de8e2857f0939041e254858d02c64b5c2b283610a8205e40dc81b681930354470816303820d841b293f9284a4b240648503091e0af2064c6490ad250949fc858d23c2041c2808767095e03248e24107a3ea0c3c2b4923d06460d6410b837f076a21c408341c181aa48f4470816302fe070499282d3057a11548f0859f06761b748fa8c3f06020c0c72c824d1b120e241c592830546076a169c2d306ae218428143578bba17f430d42d38b1a0b4c8f087cb067630fc8e385d485a7177428184ff0daa1754299813881ab03540b1858d02fa24cc27f85430a061b7436a90f9038210d447082d30afe4aa48e2813906fa17a48de87cd1452269a169c1630b1a10d424e85a081ab058c0be893321f22384324816306c224cc28186d501aa272c2c685a111c21274169857f238d0b4e4ae81d084bf26f453240c195420b4c0608a7f03860d5a060c0c10eb62a82060caa115860e44562825f1456030409a8a1909da2b1c3e780c7151e118c62b8abf057e4c8452c44ed8e9a2a821c8c75515410d5e3aa8ac485a71d6c5614283948a043c52440bd84e2188c01783d3235202f439a4249a30200bc124408d891626bc244941b08b6023404842718e3e00bc311417582ea295212fc1bf018105d63ad8a60815b02b40ba41df84be173c984414984b622f414b413d861e24943da410d8afa044206dc411225902f62fc8d6d0c35029e236804d20d24b2a041c2c5054901ce2b392da80d317e4311861f1646015c285405f84e2455a02ed0e9219a004476f402f80ba177c2ed8617056e00bc11e91e10a3100be2ed85dd0c2a4d840e886150c2e00bc02e805f0bb617742f080030bbe16cc2c790af01061f0432a80731ada47a403489748107087c887803b21ca4f3c8a940738506087c55a912725ea23d202ec05d00be0302034c37b1fc5017e30a805f0e9e15ea02fc5db0bba4d8430a853680bb00bc2f085df0bb6177430b85d3043e128424e84610ace017402f8073017a01a49b293d501063a7c7b080111ec5020e2da80db1da2020c07e80111e52421c6f2909f206e379c7fa80a70df24a0c0cf83172141036e2da8ecd010603f46f8908b207637bc85b8ff71e561bd4053819f25060c5c85c406980d2043484c4069843e01a41ab9094817b1274230821f23c202f403483571dc604047b940bd817a040478140bd9d4e3ddc1928f7e80e7185c2ed85dd00ba177c2d9823d25ea01cc85b802f0c2e017411e85db0bbe16cc97a807321161bd430a823d00be02f2039d09d05d242a202fc073047a036c02f40738c2e077c0a485b3061e0174039810d9d9a0c9485240738c2e12842ed85dd26c2177c24e856705a618540868073027a03640e841df8292185c02e85df0bb64264250849d0ace01cc0ef41498b66185c187805d0bbe176c0a4910306ae08f484e435786a23ba20a4c5b30c2e0c3c02e849d08c200bc2f085df0bb617742e9821f05d201a411e90a880d3004403482e909723b048df8ed680d3052403442d381560294246424780760fca056c0ad0ea2240a122cc910eaa31b20a4c1491dda0ba477b414986a200448834069a22e44cc1928f0680bb07e402e805f8c2e176c2ee802f0bc2091c2ef861500d205247b7805f1ad901a6250849d0ace01a40efc51f027905267b7829b0a5104f694391f7091902f6294805f8bb618542a881f680bb16cc30b81f9005e178412392f5093a11842ef85db0bba174c10f82c1050a017489791130cae41d202ec05d223e0ba48a0405d80ba440c8669057156a0b8c690405d85d212e483090db05c60e42017c5df0bb6177430b86150b6a087c122823b0ae60b4c2c9859b006200bc07f81011da234f47888e9b00be04f42cf93611e0612e4379936527aa029c26e88d525063aec68480a30e8204aa017c59b0b260b4c2b9823b048a17842ed85dd0c2e16cc10f936523ea4f542bb801500ba00bc2ed823b216900be10f86170bba176c2f08245047615cc16985930b364d949ea85770b6647d400a805d22be) (ReplayFast.packedGroup 6 0x426c865900f044e1f12072c17102ee00bc064850303f6005c0be81bf028e002407291970261051e04e8d9d00da04c62a781252136432c8078313166e1be454c80e31911049617484bb2036436416181310626429a00bc17102fa05dc26e80970126026c064831908c2063c1aa8025013e051c00b81a103da049437c90cb05d243620f6d1111fae087c0f6912c802f140c23084dd0dce031c3658017024a44441f791e700bd07b68739023021201943e28883216630bc2184125843e00bc09291012196403c08480650f8a426c617843107ae071417080370ec61f941ae4125843e00e417484bb203643642838837106a470c900865507e6256c13a8431046e429a017cfc705d23f3a00bc0c70dce140c0fd8461043e13740178243047a1bec330830b02f6005c09281ed047e3e947e48f9d1f623f04171847c847f0ba47e98fb31f4e2eec7cf41ed9f720ba47dd412583da10b425e8507106e470c9008269024a41020f6c1ed05a60ba425d823f20c507b60f68fe520260f5c171893a83db07b484f81cb206d07b603183131ba24bec2fb87a1209e441c9008124802f0c2c0f6801708be426480687c521fd005e21690471ffe27bc00b445f85a644cc81487c5216d0b4e17284bf124d07b61858fa11fba3ed47d58fbd07ae0c4c1718c2c828f026c0c78147063205f43e181ed2552232c1f293190e16165c0fb875b0e8e09261608bf283db232c3e183e526321c2c0e8418f8136024c04b8171031e1f0c8fa851505a5063e0498097013607b41aa8025063211e421385cb092e246c23680c902e205f42cd8281258245e42d9870d031e03bc38689a7049224042828518881b109c1b0414780420c6404d8171084e24640a384fe87fb0e6c62880e315050d560b8835487df4564174913886eb150c0a343558962051c0f9431983da026c24e42d98a4632ba106c7550ae107b604d81ec840b0ba489240d18e9a293a023c3270316466a010c42702f2011c21380210a260812010c2d901a2011c01085db041a0c641aa80ed09d10d563a78cae8633011c06882d90042176c10683190b2e03b422f4319808e034416c80210bb6083418c856b0e9e32ea18cc0d105fa04d416c80210bb622ac3a18b1f001e2c0217ec68f102620648b887b306e908366568aab197222ac3a18cd9182a03b415e402185b203440238021026a08348a8807f195a2aac58d81051971083621380470a26081416c80d1004211541d385e5081a103c2be814309f608346568aab0efe32e216cc0d1008e04d416c856b052a07a41df839f14021d5418c42d9808e165c02380ed02b71d5429b40d1808e06fc0688a330eb6289a068c23b02b606fc09a82d916ce2bb45b780d116ed0b6602381bf01da0996292824b8a422d9211dc42702f1051e21387c3028d08162b3820482b706fc21385670e5a09da023c23b0592092c11d80c7084e159c09a88af0a260d84193815b05fa01d433f893f0cd61ebc8c388170e82331c0238cb08497109c2b3824b047606fc5b280c719b60d8419381b9115632ea125c2c90477031c21385670b3107ee254859283db05c421388eb06c10086213802102f30c9c1b040ad884e4ae2010c17302f205f421380ad0ace031c010836906e2201c2bd857306aa1bfc22a94030aad02b62138567015906860e780d5121d02b60be842711c602b40e78e5508aa32dc2d68264815b238c0b9817d015a11541d385e5083a0a9c3208629034207b42d6851507fa0fbc94141ed8c8e0eb42f286410c5639e20d0c17d015a11542f292dd034205f4056845502f2137c2789403074e07b48e6824b06e502b6471817302f205f40df81350bb60b649b9864106ca0dac11d85c509be13c42b986e10cc603dc0fd8b7f015a152c37989631d5907ee060897114e2284453381fb14f116862ee80570e0d089e385870d056e089c30482188b3f330c5d58cbf069a032463342b7845a10c2052c0a5056d07ce0f982b6811b023415b407380e60ada034c069056d0d561aa82b68b3b471c15b459ba1f20ada048c091056d05ee0bd82b6810b021415b4593a6b20ada27ec4fd056d145e28b82b68393072415b40a981520ada077c0ef056d16468da82b68b1f270415b458da4be0ada15cc2b9056d15ee34382b682db05b415b45778b7a0ada2b9c5cd056d0d0e1a182b685bb0b7415b4487890e0ada2b5c5a5056d016e02d82b687b30f6415b4387870e0ada2b4c97f056d159e4a682b684df09bc15b428f851e0ada145c28b056d15963d382b68ab3207c15b43e587ca0ada2a9c829056d15462ac82b68a83248c15b4529a5aa0ada28fd361056d132626482b68a334f5c15b402180420ada285c7cf056d14063cd82b689ef203415b40ed81da0ada278d31f056d13b697282b68943312415b449b93c20ada247d265056d119e2dc82b688b34acc15b4451a56a0ada21fd1cb056d10d68ec82b6884f163415b43918b1e0ada1c5c591056d06fe0df82b686cf126c15b43618b420ada1acc59f056d0d5e2ce82b6869f15ac15b433b8ad20ada193c567056d0c8e761840b0535080e2fe820286070f4c1384301856e159c2fc8366824f049c15b42d38b664b020edc2b70b1a076c0e842bd801e0742156c06f26b90a8e2a98a4084ef10fc156423388a20af210bc37904463fe20f3c1e7056d073e311802f0c35))))) (q (q (q (ReplayFast.packedGroup 6 0xc4436d92d104c2027c62c830b006e13740038fe11f5a1bdc1718c5f0e9a3102003c0071fda41fc03281090dee1432003c2e1000e40b4033c6f7097a314a01bd0231fae41cc003c0650212071401b8006804f05c400b80010072009c002800102e2005c01c859b050205f4064831b211900160b88017000200e42cd8281008605f40028063105643c2031c171002e000401c8026800b018c2fb8067000a05c400b8001007207cc26e8095088e1ffc1fa80211016203c8fc87d708321b9c37b9377088e00e404885330b360a048168915011a0314083409580c600140008171002e00e42cd8281008605f40bb81bf09ba03246ce92d922f20c2c04a8fa31fda40b41708223123d025618581f906260254111837709823eb204ac3130f8a28fc5988b9b01c63d3a031c005000205c400b80390b360a040218177012a018c96c917920363f3c82f913b0446072a031c095000a00040b880170072166c14081f302ee111c3ff80212036027c22381c7012214cc2cd828109ba018c1898fcf02124bec28687a10dee1d8c89d8037122a023482f80c5156502560b88017000200e42cd83e902fa06da013c44709f1001600b8001000a009a01cc04300de10f404e40278086109c2c1809d128a01bc140912c800b00040b8840f0b360a04811800102e2103c2cd82810bee019c0bb84dd000a009c1fa92d91fae1f141119072804f0c4c40592b702a204247eb4005800205c4207859b050205f48734001802e05c40be80010162009c00280b70626047c8734005804e02c404a8005000205c40be817709ba110422581f30ffe027c01c90190626435a01cc1c700ce17dc1fa880900720c4c81140399f7a3ffc01c81090ec5009e04a802700020374000802702fa05c400b80de816302540138001002e05c40be80b101ba037e08f90b281bb112c85940b1812a00040b880b101ba112c81140dd800205c4058817d002e02de08f90228163071c002800102ee005c0b8817d037e137403180b701920494058811f01be2a448cb8b5301ba3e4a06fd1971f26037c0738a24824b3f5c08fc6231242168442e40b780c6071c04a8005000205c40bb84dd0882112c0f987ff013e3f5c058c039098502560108001228d00be03a8598804f05dc00b817102fa01b418d80c9004e00bc27c844303f6109c04a80c702321b3c22985670e1221c4352409590ce109c1b0923d067621c415e402f80da005c01388670c0a05dc0b8831b019207ec0be83590896084495391a723ce21c409c82bc804f05dc0b880170636059c06487ff013e10e41888005000205f426e8fdb21d6409c8a484410a0644c43048065007204240a887a1256e48143b1880b043616bc0e283f520ba08648994005800244540008005221600040bb8fc502e240340be90c9002e137419790ff004e4cac84c402782e2140c3008359002e06e418d4005800205c488588cb0a060004885860102e2232c048854306b2000400b800506ce12349489110800b05c4465809100020d64889830d2221000600b817102fa05dc26e8005005e03248e0809500023ee47fd9087004e0c743e190d2804f018c7f49041038a0424037809d007a3cb401392fb0f421d8c0508f6705fe433a000c095000a01bc00b802f013a00f401380c923823fa40bb81fb02e204d40df84dd024a000481b8fe51e46071c0318109062605443d0876301423d6c17f9058800306fc09a817702e2005c0fd802f019200147f491c100de027401e8095024a009c0be84dd05c2000459b818f07ce12f40a38af71726292c5d0811f06160e340588313062a3c7c80a80b5016e181c32e8b8511e22efa058c1c51fea3ca40a580b1016a1d7c3e08afa828f088c84d909f0bfa169a000c1fb1fd2470409280c70002088c98c909a80030b840a380011481051e40381c30e9a2e52092cf9d1f4a3ec41118313172e2bc45988a3f173a0e7c2ae83e703262e843d480c722e206545cd4095800a01bc00b802f013a00f406491c11fd205c40be8177026a02540a3812506b20dd40ed8d971b323e8c7db8fad2506088c18986f92425076e017800502ee005c0648095028e07ec0be84dd0976063c3e1870a831f167c0c783530692322a0c7cb9d06962f0a092c0c903f600842448003024a3f520a3d3190009049625d90af04460a0c5de8b9d15ea02dc1898f20812b001498c802f002e001406491c102ee07ec0b8817d21c642347078e111f7e40041ac837509764a0c38590f50dda0c74645402f800a110401084410886453a002c01702e205dc26e802f012a02640928147031e076c25d8039084620dc8e1920507e2174c2ec80052036417c0f68f24800b00e425d8423106e470c1f885d90ba6168c41a9255240a0fd40028065169a3fb40f6c2df03e9076e048853309ba3f3c7d186f900ca106441a925507ea17c42fb8fb713a606e64b592d103b6041a0c7c12502ee3f1c0a3802f024a005c0b884dd2202403c37c810900ca143418883130636426a0a3c02f024a05c40f987ff013e05f40bb84dd219643647df9001097600e4284810900ca20dc41d876d238616a41f8412582e200bc0488533084e112c1b0402f82e2140c00b8921005d0396102910c805f05c40488177005e03242a3850303f6005c0be81bf09ba03943658df7024904c610681b8824b465c2a781252202) (ReplayFast.packedGroup 6 0x2aac1a68a8a80bb1d545664059895619742c74055997a1d0465d40539a6e39840088e30809f116c22e834508420092019c427093d00c63998112805322fc276401386761c12006c1351435002e005800d00260d448a340138026002c893400d9dfa002e009833d00260c2400980330016003419c803106b20d5c09a8029039e03541f2859703a2471428f85c9042a0c843a482728053177c23681cf016e16fc06e8138801b4fb4006400ba7da00cc009800b001b3cfc1a88f4a8017002c37d800d0062177c2fd82a706ae014c37f8013225e0d64019817f0052101408a93f2805343a427881d70822040c1eb8aa2801b00c42ef800b0bf60a9c1ab805306b200cc01480130df6147c37f86e706a23f4486d914105ca05fc0df802d043e0034236854d022a100c02788ef2152016408181530ff1013e8a08fd121b60b94014830b20c2057c0cf80fd06223e0c026cd490a2d00368a090db0dce480c99f9223010a41843c78168801700cc009804d06ae44bc0278fd927da3d2c05186e70016480c91190750a02075c273902502e643a4170813504f602e2005c3591cce44bc051803108c211b42a6800b0a0213340eb870709ce05cc812400ba7da3d2c01492d9259641d4005800d03ae031c28193571f2a028407e805d21d208c402a877b0f12078405f405d8e02147c2cc400da596003400592d920ea4fb47a5912f0146177c26e84e7096a40942df865f26ae187c8af8f95043e175c07e81e105a1013e733805c809b029c026932520d61c1a026c03306a2004c053804f0146013428081d709ca407401888ef2152480c23681731fa2392c01890db0fce03bc8a040a780660d4400985df01ae029a02ec03100b9035e009803306a24184051804d1c9600c410f80d7267e11b402e84b70dce3f4407d839d228103ee725803101df0d5c26640d788061272026d3ed06a23cfc2ef840525b24b2c2369061009a035c8a0870121b60784077810307ae295206bcfd10dce0fb432d82e7043e029e7ae913e8067004c7798309067a3c0c2ef80a700661b9c38086ff1e22028c06b865b25b24b2c764804d1d6612f4173821f1eba3c3a019c013061203ec23080a7067a4fb474d8f031de6073c31180d50be217fc10f82410146035c7688ec909c24b2c135803303ae002c3c581a126ae3aaa07dc0a700260cf41848f031de6488c06b85fb0dfe073a06bc0a30a0213840eb40b9842a229405c40a79e1e12740188d3d00260c2419e835700a60d642ef8f5d27da3a6c779846d0a9a029c83c84c703ae104476f8eb31e220b9409a83d7162630e45518947016a2f9a053cedf1d36004c19e830925b24b2c764800b001206fc0798eab04f60f5c07f826b14a901761ab8053814e04fa009c0d707d20c7c9b284270bfa0c3c9ea87cb01ae0fa407d812506b2004c0e7849d02a21232009c7cb002604d4462401381ae03ec2fe830f0a5a04ac3e59365084e04941ac810127aa3aec8f08ed100a60fa4018846108e2004c27e81cf25061b9c05185f5028e178430f8285043e090402e848505be49220a3ced1063a17d478183e91d9217640a38f110d7612e442d91c3048d051e37380310e02170402e904b05be1faa092c361024a3bf400891d4824b0d3c19388c481f7035c092835901f6451a095cd3d0022399a092c7cb26ca109c2fe93d501ae0fa40e782dd06c212740a8848d00261662067c5750e8200fa009c00900264e2c95480ce81f7004477e40d7824a052406b91e101f604ac85d822923c242ec193803122ae453c23681470146053c20b81d709ca40aa0a7c5f500621374213854d09e640ac18e82fb0fa64adc41e944b0d763f7c9929164825703ec092814900624d943e58009259613f4236851281f7446c2fe93d520224d9426e80d723c2427402c8125064e052401881cf0dce054494180a3063a053c30f821f05f604ac07d87d30cb6483488f870112de43320a7c5e1029e415c32d822501f50546213811908b6506c02b8344824b05240188125093a443a092c959084e04940b6800b001247d42a485b3080a13342bb41499ce638dc2ef884081af3ba478485df0bfa052406b840882930c9c2ef8d3d00624d943e5842700124b0427e846d06c1051e193846d0abd049613c922c823f14ac89a41098bf2176c998800723cd039e2d98057039d03968f0814881bf17e40e740dd8e26133439140278612479c00bc01707b60ba401340b7817a0742058c33b2389027e3aa874d1a050256893912910ee4492048ccbd0e8e32e2002c00521b10236157808d09c2138c80a408d886e4022033c2b314750196031851312b1018e9118405098a101c2d980d7074d00de0729144804f0c947824017a2620f6c0088ef4800f0e441378302800b439c17490ca8003000400380370b06005c00081710072166c01b844703e61ffc0108063000e009c0028091095e151c2a282810a0605f40bb90a7063637f419892d104c23164185905f1f9e44ec170806680c72acca0180c500e500de0038005000205c400b80390b360a04064831b214d001e0138005000205c400b80390b360a04021817d02ee06fc0038fb700c6367496c9179061642cc7b2903d217a0b8425e83fc800f009c0b88017000200e404884af0a8e1514281859b050207cc021817d02ee1374165806d063637f4198809d004a)) (q (ReplayFast.packedGroup 6 0x5a401b8083185e01a414d403d8036000c96c821f0f5a2acc19383610722007200dc003043e006c3d692d9156611e423b83ad003a00d61c3827c803b1a6c0e8856d0fb9006e00180150106006c00e801680370054041801b0006087c0348233000205f400280350e1a1c2c2f586b71bad00d610f80750109006e00a80830006087c00d8069046601040be81eb0139006e1e6801b04660076617829a8037178491083928007087c00d800302fa00742ff80350c46168430f40358006006c00e847b037e087c0369391005e02641b385ff27260f340bb803304b622fc12e871b053a24642e3401d8006006c10f80830066096c00e8367087211240df802f053606ec14b8301070a066a017c0a522e50076034829b05320f448cb400380360c9c01a801d057210341c8803d11b200bc3d186ff02f602ac37f808300662344149800312aa1662001c22d000500be00d801d002a00d401e860d064e10340eb82b9072214fc0f381690bbe087c021802f02e601dc6bc870709b6012c02786a51c1200ca027c21f25521472025c2c5017500be10f80f1045a00cc25192a906d200ba021c01b003a00f446c82b90722087c05583690e0205ec017403d85720e440e892a90067087c28e8820803b087c00a801b006a00cc0eb802d003a05cc075401d8036005401a801d02d100ce0168169064e008401991db25e2122a01ac01b002a087c1b38069006a005a01cc74d159d00d61b3802988ee002a00ec21f0bbe187c2ff80aa8037005400d801d074e11e4119401d82e200040eb817d003600f400a821f003a01b404e8367033900761bc801d042e088c85984e3214d0076839905f09c63fb200dc029002a0d9c00e801a8053005400d817d043e00a4036809d00860adc0024029802a006c0be83e0803b05f40ce401b874e08cc23b8233043e09ec0388820802b012c303801b0c16087c01a8039002a106c0eb801d005236240b981488097005401a83f7043e00e400e802900360d9c193834508b6155c2458021081500d600a801d006a10fa014c5fd087610fc22c845b11b24dca00ec01506ce00a400d801d009e087c0b6855700f6182c09781068053005421d85fd00360d9c1938029068a45bc31986270096072415c404b8ab217f498c8367064e0ae4206838b123a0c8c0678288805310ec1b385db09d9007600a8367003a012c2fe80288097006c025804f82fa000420583e0809700740b38014803b087c01c801b0906005421d832706ce032c06283f708e60074205893c803b109c8d6841d054e1fba00dc21f00a2006c2418015009e0d9c8a7401b843e0144559801507ee0d9c00e841b083e006a00ec327068a22fc42c401b843e01445598015009e006c00e919900961eb41fc836723a2233c1b7817300a609b4037825d03620742037c0250af635ba029c327135e4b6c217802480a3087c00a8367009e050400d4047864e011a027c367064e17f421d85e1068a011e22d916f07fe164201ac53d0571006e00a801b00de10f400081bf08160ab4041829b014a03ca00dc01506ce115400d8e38802b00d4023801523c2087c7f48e38802b087c023801506de013c04192a905ba087c07283cd005d013e0f888e703dd005600a89b90105005610f80471fd200d400a80c900a6020c1b982ed05ea05cc047860702721b82023c03500f2000400a8035009e01e421391e1064e087c4378d8908aa1554041818f020213cc023854d08e201420c7c4550aaa0c9c303928308b611bc1a285ef01920dcc94982ef05ee04e60cd8106820303241b9808f884e4b5c193828b03a2165c4e3813907621d940804079a3c201e2027c03523c2013c03cd32320de105c0a481d6809f00040278603006a47841ad907c809f023c16e803523c20c9c10f92f523ea0c3c153834510de01e422d9283009e03e40dd833f0db200ba047c2dd23c216cc1878871009f0a6c0414035843e01a41018082802b087c133821f0072478400a8477031d00568b191e1043e00e400a85b5080217b42ab93170c0606b4327827b018e041a00ad2e90012005498b842723c2087c01c82632582013c83c808f1caa4fc401a4083843e020a0c7d0ad04523bea0b6cec7209208bc76e4169889e15ba098c18f026205a41c8850b018e0d0c0eb816d033e0db403182dd224600dc2b7841102fa05c423d86d11905067e28580c100ea04b41c88343018e0dc48c3870b0d8a199a0c7c18f0eaa067c0dbc1bf16b1067e09a81690262063c3aa8b110ac60eac28580c703ae030424e82c70eaa318c60d87b710da2e9c1b88db10cd61c720c7c0c1059232ba0b6cca70eaa33d20b4c29505b1059e1b3845482a7178c1d141518a3e1674110414f86fa0e1427b41499a8a0fac2728f0d217e0894840414795160534513413f88ca31dc9d5804682571d043a68cba81bf035406f83e4824b118c5118a3f149e0d7c51e411386de0dac311410386ce111c44e406588aa01941d341018a4e01d428e83cd03ca03941099291046503fe6858755198d03f62df8907023103ee65e8bf3163e26f465840ef81760d82050c1bf0141035e0df8a26817f104465c40b98a5644f205bcf43073247547c584e501fa3ada053cf411e720d4474b40239d4a3e447be80231f11028e213832a81432de45958cff19f228045724085810a0d4c1a48a98810b) (q (ReplayFast.packedGroup 6 0x1cc0278391004603e41c580f70e9a240c1ab8f8c80e701cc027c0230722013c25980a70a1e008c1c58391009e12cc05380f901ee0e441ab875b254a3402027c04f07160e4401183c90af215d40d587bb0ee601dc56790c30b324aa4060407787220e2c011813501f203dc03b8b2701562c0a03bc02300ee029e1c8838b01f203dc05b407780ee1b9c027838b0722008c1e485790aea06ac3dd87730f6e1eac6db80bf07220e2c2ba80f901ee109c0eb87551a0630ac0408367254901de373804f07160e4401183c90af215d40d587b70f5602d49548db7017d013e4d380238722008c02780bb00ee025615f8a6480ef0e4402780230b32165c0e18a89084e04d451081d70a620a843ef8d6b0ed2123c31a8ad50cd6315c0ff807701720db2027c3910046013c1648cbc809f0e4401182c9049204d41c8802305922c7c053825b0592038c21383910046075c2bc92a903a2336c062804f190a069c0ca83b902860da416d835700062ed4103862f012a04cc208404f884e04d41c88b1f0756075c3db87bb0f561dcc47e804f01010316164839100464aa466d81d104b6109c09a8b1f03ae15e429f8e09075a065463887b7029a0f143d58e65127e046c05782d7000646445da40bf99f604c40e18769116e313a05ac13507222c7c65e80bb2552029e17e8cb08047008c039c74d0175013e1b388fe8047008c039874d0256013c58680c51965013e09a80230e9a2c4c039812b017e2f9c05a85310a760314659868d09ae134c0bb80cf04b201ec23b804f0902029a067c68d230e0aec5d440c5884e04d4011874d162601cc09580bf17ce070c61c81d70a6226fc62b82bb0f5231945d4917106d20eca05fc1c31872109c09a8b1303ae14c43ef8769091e35ac1508635037a19ac0ff8c5706da319405cc60d025101ce1c8804b0e9a32e2011c073079634743de887f0f761dcc07185790e5e05c40114073879634743de887f0f761dcc071842703ae15e4397818506ae1aa420780ea80471aa42bc90c306ae109c0eb838b07221d340c28099081e138401183a701d645248ca93c510ee01ca05bcc19197a02ae1ab92a4814b002411c4099826202640768cb1014a1d1c65640a5826202640df8b5901da32c406081351622070c61b8ca505f21edc3d582c123fe2f943b48ca68133030404c82c7174d026624e8ca5014a075c2c08098814b3294060813502622c440df8b5901c6029402d80c7247a329c6568c63041e0b0461b8be5053e16740ea836b0d1218d40d886111af5029665883cb09d232b406081bf06e218643858b590d5207f417c4099813232c405580a518c502ae4d481b6814b329465880c1037e0d945ac83cb05f213a43de8cad10fe186471f4099994a026c0988391014a026411980b718c6142c23383e3093602aca3283fb02a102de09881bf16b204d458880b7194e315c2e184d4816f04c40df8b5918361ee43f087f7186e22ec3958cac8133030409881bf16b2038c19d8705025a32b40558c63034a076404c8ca6815704c41c8846707c6126c3288be50c960aa460540a58182329409881bf16b2038c0a784dd081e102c04e8c630aa60f3c1b283370889027660d87bb0ee6061202cc0590dc502663fb8c36811f127409680c7134e15441e9886904de0dfc345870d00de05f4042c3070465020e1da809b006714740198163147101ee004870c80e303a449a406f86761f7c28f858d28ca1142004c06f001201c40be83a680f3165453882b3154901c6004806f02fa01c424e405180a222ba038c23308ee0cf2033c52700cd0026038800906820dc41b4836f05ba4af424e85bf000606fc03a812480cf020c03382a4801301c4037834100f20dc41b4836f03ae115416e8417257a019421287b520de16fc2d9800900064b040df8125016e1204586880680f34c8c038c37100e101de545874d1539017e07f874d00bd01c6037889b0002031c21380fd00ca000c03a80d11481019624e806480df1bfc380837100e24d942fe806f2522127428f805280e31bfc1b8806907ca16dc1b481130e020d0402081d702e606fc0388003093a03aa038c807024a123c28e406f8af6109c484857280bf1d04662405380be0e442db805280bf01a42db873500a7000c40340518eaa14d2027c51126c901361c883e280971b9c3ad8090809307a458d40158dce0052023c71311b6239428f804388da00f2020c1730a0500f692585e90a9a13341ef40358eb632ea017ce611a6e0d44722400583ae08cc0be802f00be001438680350e150016017823302fa00141eb803d017e44b201ec02f00be08cc0be80050dde1bd408f915b006b00f48ac402f846605f40028171006a0db41cb83d7005e406c27280b90082017c02181532271010e313913880831c3426c8cc2805f0ba4017403d8c4e054a01bca15024629f201ac177046500be88084e3201d0076954859880370d9c11d40158e9e14da001c015043e000c00d8367037e00742268169008e178446c8439005e1dac041925d0535007604180030056087c3d68ab31c12006c1b38327043e01d416280ee8037000c0158015043e006c72480370f5a4b645598135075a06fc90b80f7022e00f41d3801d009211dc01a403da5b21eb40df813b1c92188c0898899009a05fa01bc21f046601a400b401b8006005410f801b007a) (ReplayFast.packedGroup 6 0x14e006800f018211d4513403d801a2a2c1e183ab0e1e003c06081bf144e051c08e858502de39943db87b904ae21b43f080531d3900e6011800f018200345568a15006e031c23183d30a320a2c137825b1546015c01c80af068e0c1c1d68a7d007a2a941a180c5093a0fec8478232807b1c3c2b08181133613aa01cc0c708c600345518581001e030422b83ab0e1e15840c0846927ca206425284a70f662a940cb80c50236163a01bc00d14aa04d450a8025801a003c06089bd1545003601b8025001a00e43a68ad501c219b403c40398e9a008c0128135006e1da42b3800f011e00f456740378b2e04d43ad81bf006e2b2a006c00d007204d400685970046003400780250ace070c24e8059016216342f1866b00ba0a3c31a860d02521d3451088c9151101763a6803d801e00f40604059804a003c06083b50e9a00f612f8a20801b06fc012800f001a04d4076849d006e031c096803d06f60dfc1da8451099218044d3826f0d1601bc0418084807b009400780ed093a023c2a8828f0d8a19dc0334037804a1d6c01b803d076a154201ec00f018228cc3a18a76801b06fc012875b145a2b2c0e1850b018e2a04548846318ae003201bc00f018228744de8174804b06fc09a84330156003c060856107421d542cc815b0a16031c54d846318361edc3d5819314ae4b8c08d8a63015e00dc0af83dd004a09bc52682ab14f100de49686a905160702012c02306e20eb40f183dd04fe0c1496e838523d1007601183b509520572007c01d0ab201a400e800f004a031c16e800901960012012c037003a01a4012400f864e00740078528804b00f4038815a801f008c01e8401080600dc00e806900e201740c58547071e0e240c487a5004a1ce4300800f015a05c40be817700da0cd42c7812300b1003e034801d001e269a056c023003a0e2401b8069007a01c41c1802f000e048202ec023064e11b401e8401003a01a40388715041213342a680f3094a118c0568117006e01a400e803d00e2037c003850b00121c1c1de86a9037e05fc05581430b0a30243dc877109de104402e40ad804611b400e803d01e6118c38a84cd08f211dc01b806900e24c8c08b8755051a2b3428d8a6280e3008c193823501da01c423b846d01b901c6038805b01a901c6075805b01ce008c0838232807b01a400e803700e200f406381a1015a04d406480db01da15044d3875b0522190c2978ad1143a2a642bf80e90bde073454240db803a00f406380da807b01a400e8037007a035414084930456147c07a40d580464c8c002817d01aa09c4065c5a1019500f60118069003a00f4083c38301ab0f4c4d3403d8046007403480bd0e2a0c9c1d3802f046611dc236803d0a3e045a05ec0d5020d01c6034801d017a105c0b88071020f0a2c4d340e7800e269a038c0230e2a0c9c08a807101ab035402b80cb84de269a05ec037003a01a406382bf02e901c603883a680d301a4089801d255200dc092850b018e118c3aa8acd15a62a6c2088107037e02aa021c023064e001403d802f008501a60118069003a04ac08980bc80d3008c095811301ce05949b2801d0e2a0c9c00483e505160bc439c8707021201a42fc80f707121cc412e845b1186133405d84ad0196009404983088257039c089812500121c2a092c0372552056a073d2a9006e056c073801d255200dc091c0c50241047e37d80d481cf044c00e92a9006e047c06a80e704de04863aa81c0823f044c9548117806e03d603d815a812b008c1938b21161a1a341ec92750ace0e04319807b001211bc94c85fb035d007607a8037003a025207ac74d006d036e0ad803681571d5451a403781b6165c01180f508c600dc06d8aaf057200245518411037e04d40558a150b321a040e18aa514fa0db40ff832d0cd638d207ac01b019200da06dc037247a008c23180370a160f3c5558aa3057202ce0118271072e0e0c06d4071846600bc9f9403781ae2a2c01b8aaf01ea0d9c03880c7155602cc5528201002902ce02d801480e32a8c2c483c508c6053460484110f761ee43b98771013a01c414586a90165041e1b6853881eb008c0bc4037820e2a2c3968037154a06fc51389a903ae121c2cc4037954606fc51381830b0e0f1c3968711026a28542ae859903864aa453e803714aa0b3c8ff83a50f5245c443a815923761cbc12a82530296051435883170d6606cc07a411380460ae2083c72d0b2d02ce208849109dd014e0c080b2805b00b402940b786ca02da072c0e50ec901c60d1807082030cec15840ff85fe04f207ec3cb12d903ce2d682ea81df176412340eb8b5a1052074c33b0931039619d87d481a30cec4fe40cf86760e52062c6ab0a3102fe19d82a081770c9c24640b3824202ca05bc33b076502d604d8250815702ac1e583bf155d02ae51383c1146d029e5898b1b0e9e1d1c58e8b1f014e2c042a883b505820ea2053c8230f7e029c15483a8814f0cec2338395161245b457540778046151404582a6809f1b2c303800480470e2c1c88023009e104a039c7690735013e02782c900e5007e0c084a7003e3722027c023084e04d41c58aeb072209dc0e18b49074a06045b3871116b601cc0eb804f16b2158422b89bd10be2ce43d48769138a0e6a027c07300460e2c1c8804f04ed01ce011838b072202ec3a68a36809f4aa41608b388047)))) (q (q (ReplayFast.packedGroup 6 0x34a00cc1bf04ed005e07c91308017044c00580058a16006c26e80a5001209bc14585190b4201ec2d58004801706fc2858007003a006c26e8113014a03dc019802d08223dfc1b68c67013a0e6a003c01d0036137408980a5001206fc01585a100161c1c0128017000e17cc00c802d801e303200cc03301ee006c2088f830c4e3e1200bc01d037e09dc0128055007a006c2c2813500a200ac08980090b42002c38385fb0c3e1aa426e801719b6158c01b8bf30756020440e88230f561efc0c98c8500ee069c08d83c902aa0bcc10384cf03be050c45f84451a9210a200bc06d109e03f2005c02b003a006c26e8113014a00bc00c802d0c1e1cc422d800b0176189c00b400b8032044c193801508fe002a019c03f0eaa030a00cc02f0d06000c0158113023e1a5425b801b09ba02942308171003203c404680ef0bb200ec402876f006e0772017c01d0056044c00485a10d06000c0178695064e005423693e900ae01ba017c715054e183c403402b803a006c26e8113014a0024193801500f600148f1870b0d221a542688403000600bc021817f0e2a00ac199824d100d00be19380150226006c26e80a5000a4fa423b846d00f600740b8802f06c601ba017c10d012600cc44c827a804f027c02a401da55200cc04a92a90226006c26e8327004e05c400a8713014a0072013c1bf012a49d4954801b09ba044c05280090066009c0bf809725820354002823d0c1e009401b86d917e62ce44d4844517b5009e00d84dd022602949548033012a1c4c193801502ee007602180bd0c1e1b641c08047004d006e0178135003601040898009003a49d40eb848703861c4c19d8044805f006c020811303ae0074000800924ea0cec0bf8161005e1f2c030811300124aa44d38033041615fc005402f8226002438584fb005e00e2022cc3f02d603040518543011e15f402280bb0c6615fc33086a3009d00e627d84f500710106012801b003a032c24e81d7008206fc00d806917ce00740eb80c7197a032c24e8b5b0796162c09a898f05761ea415188751c2619da034c01b03ae031c034807d026a03ea03ec01b03ae0074065849d008302fc31a828f1ad60344020406980360074065849d03ae01a4257807d017e18d41478d6b0083236420d86cb0082179a03ec1bf0132021c01b8b3880d3006c00e80cb093a075c04c808700d20a3c0df8b39137a10d2034c41b00d10076012801b003a0c9c00a81d70226032400480c7037e09dc03e803d01561eec3de877310fe02243a080fd030a00dc354840f17e21c1c281870b017201842ee816b02c2055c00186a5100e078c8c9860f071a03dc45f873a8113006c0eb80c7037e09dc00e8113019201f405587b710da1eac0048001026a014466d83ab0ac601645f9800b0e3a18f431b866b0cc21c1a03ec01b03ae031c02a401d8036075c06381bf04ee04d40288131004a035c02a401b803a006c09a80488037007403e802503a2024400d80df064e000400a800b08ee00dc1198bef0c7a18dc044409183a248f412281310122335c1d5805b197102460c6839f07761d54050401d83ae06fc053801d0043104c0488135004a026406b8b1a803b029c0a780ad017e0ed431a863b003a16342a888470112494c329810b284a000401080e500ca08cc05484a102e60c12053d2a901590246215809080ef075c13b8c1b00ee46ec638407784ee075c0a683af0e8231c2027c009009e1c2a02dc05b10ae02c201cc12700ee198422d8038801b029c0064023804604fa023c023008d00c6018800c81af0bf400640cf892a0032065c0230acd0316082800c80eb01d400640c18046046205cc02302c902c6347800c815f008c1a140ad83ee0032055c1950019023e0118110811736cc006408791560032042c8250019020e33d800c80df008c043406d85f20032034c0230115019e6db800c80c3008c594405da2da003202dc85f001901665f0800c80af01840064053804650c201ec0e3001900e6011854c806f0b0400640258592003200ac02306c1003e15a800d801a035c09a81a3001a00543968599001e28540128463006e00e452a899f05520aec3d48a6b148245c405b811c8073003400a872d0b2e16640e18a7d0ed2123c552866b043900de0128463001a285400a872d0b32165c00780c1154626f44d48a5515160a3c6b580bf0c6a02e2012c023001e03040068a150ac200542c583cb0e5a165c2cc81c314fa121c55291ff0f5221d45518e130351005601b800d155e2aac00a800d04022a94012805b03ad009601c800d1546285401e80cf004a295201ec00d142a289c0068201154a1fdc53e800f018226f40e98a5508ce2a2a01cc00d04022a943fb8a7d20da15a451383cf03a62a2a01bc00d155e00dc09a8038806f008c01b800d001e0304336828f019e2a8c53586c508d6289a01cc00d142a2ab401e8aa50072156c53e4039801a00e453580c708c6142c00780c100a6289c0a3813680a700f4006850b151600e453583c3142a2ab41d5870f006e031c06c884500460bc430083d5030e118c0068aa5094e29ac00780c10ac2060438a8aa31a364cc45d184570b02257c364862d059a1fd414382d506b242ba01ec023001a00e45358aad142a00dc06384630a16003c1a1803d14fa014c0c383d501b20bc43008387093a4cc409689930321) (ReplayFast.packedGroup 5 0x1c00280b303ad000e002875b0e8e04d400c8b1f00362c242a98017001a2c4400182a91601000e24d86d300062bcc026923d0e261adc009819901d2008c194400d800e002401e8589001a430a00dc005026a00643ad800900ba1eec3b9801b16224aa401b83a88037002401e858921850066002800703d2250200bc3b7076a0ea2004c009004a00dc5f3400b804a00dc5f94009800a009402580090aca0f4c0164009800a1d3c01a40078dce001609a8005000e012400481bf04ca002c0988085026a00140038049073e0eac66b400b8012001c00281bf04ca00f409a801b0b0201240e8811308220274122804d09361b4c0018081036a207441183650f561efc045923b034e335c60a814300b21adc1038bef088a1892004c007000a132a003c005000e009465c40078012005c1d2800b004a001a00bc005026a009458d4009800a029c004400b800a02b2004c005037e002401083b1000a15442a54009800a00946204007800a4aa402d8cac800b04d40128007000a005c6588009038631140058b1f074a016a00bc1bf0016009400481c3000e026400b80871691005e388801b001616040128009000e04d404c808715d6033c4de801f00e62ce2005c0250012070c00280070036329465e8c39037e2d6c09a8b130106003c3d48c0d22e246ec60d814318ca040405b8be705760a8a004c007000a04c40138009026a014403387a922e2022c00c4009800a002409a80508013001c0988005004e00241d5805a801300140038131004e336c0438018800b00241b880090016146432580b50009002e002800b230e0022005c50b00ea0014096800b0cee1bf481c809b049d002e0058371000a04b438586c5051e269a005c1bf06e2001404d800b000a04b407b8033049e0014096850b003613742058ded0c0a03340358233257e040a005c005025a142c00d84dd07ca036437e80f70066002c2058df300d6040c119400b800a026c1f286fd000a04b412740098a1601d2002c007093a001406580af00c604c4004910b021e01e2004c007093a02bc031801b09ba02940b4800506da06fc0b8803101ee01aa003c1bf0016001c00e81130012005c00280f7006600ac01783d71ed900be00d841106da003c60f402b802e00740898005006603dc005801b09ba029400483d71ed1005e005801d0226006c04f84110036137408980a5003a001c02f836d001600241eb90d68017001c00e801b09ba044c052800b00aa017c208836d037e44c400e800b234e000c40388710036137408980a500aa1044003805f06da005c7208581064e002413b803d1efe020490b8823096a1efc02980ab0b9e)) (q (ReplayFast.packedGroup 2 0x26b2004c001004a003c59f4003800e104c000c0050eb60014003874700060264089800103a24aa400540038006035c0044001800e000c00480df00020264032807f0189000600380050012037c01e800103ae00341cb81b11f2500061938015000200a4003800901be00f411980ff1d523e4c0088f78801b) (q (ReplayFast.packedGroup 1 0x40128b5b0016000c00483d3026a2bac95481d502262d24038800d073648f41078b4e8017001c000800300120f4c012813515d62d645ad824b0aca) (ReplayFast.packedGroup 0 0x37e00040038265000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34473 : (runProg 6 (evenMask 217) (s34473,get4 s34473 0) p34473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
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
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h24 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u64 (R u56 (R u24 Z2849 24) 56) 64)
  have u54 := (R u64 (R u56 (R u24 Z2855 24) 56) 64)
  have u52 := (R u64 (R u56 (R u24 Z2858 24) 56) 64)
  have u40 := (R u64 (R u56 (R u24 Z2860 24) 56) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z7347 u52 52),(R u1 Z3 1)⟩,⟨Z959,Z4704,Z959,Z959⟩,⟨Z1755,Z5480,Z1755,Z1755⟩,⟨(R u113 Z2612 113),Z6494,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z147,(R Z3978 u72 72),(R Z7555 u52 52),Z147⟩,⟨(R Z1147 u88 88),(R (R Z4830 u72 72) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z5671,Z1968,Z1968⟩,⟨Z2973,(R (R Z6674 u54 54) u55 55),Z2973,Z2973⟩⟩,⟨⟨(R u24 Z359 24),Z4218,(R Z7735 u52 52),(R u24 Z359 24)⟩,⟨Z1352,(R Z5104 u96 96),Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R Z5836 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,(R (R Z6863 u52 52) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4512,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5316 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2393 45),(R Z6150 u54 54),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3357,(R Z7139 u52 52),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7375 u40 40),(R u65 Z31 65)⟩,⟨(R u24 Z990 24),(R Z4767 u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1811,(R Z5563 u103 103),Z1811,Z1811⟩,⟨Z2678,Z6534,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4007 u72 72) u96 96),Z7595,(R u1 Z195 1)⟩,⟨Z1200,(R (R Z4850 u72 72) u96 96),Z1200,Z1200⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5715 u96 96),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2995,Z6738,Z2995,Z2995⟩⟩,⟨⟨Z476,Z4266,(R Z7761 u54 54),Z476⟩,⟨Z1383,Z5150,Z1383,Z1383⟩,⟨(R Z2266 u12 12),Z5978,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3202,(R Z6924 u40 40),Z3202,Z3202⟩⟩,⟨⟨Z722,(R Z4534 u96 96),Z722,Z722⟩,⟨(R u29 Z1504 29),Z5360,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6224,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3424,(R Z7181 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3737,Z7512,(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4788 u72 72) u96 96),Z1030,Z1030⟩,⟨Z1851,(R Z5605 u96 96),Z1851,Z1851⟩,⟨(R Z2781 u120 120),(R Z6574 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z281,(R Z4042 u72 72),(R Z7624 u54 54),Z281⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4871 u72 72),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2157,(R Z5733 u96 96),Z2157,Z2157⟩,⟨Z3028,Z6797,Z3028,Z3028⟩⟩,⟨⟨Z510,Z4336,(R Z7788 u54 54),Z510⟩,⟨Z1413,Z5228,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z6016 u55 55),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u56 Z3266 56) 64),(R (R Z7009 u40 40) u108 108),(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4568,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1557 29),Z5397,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6288,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,Z7248,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3856,(R Z7534 u54 54),(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),(R Z4810 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z5653 u96 96),Z1924,Z1924⟩,⟨(R u113 Z2928 113),(R (R Z6630 u52 52) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z308,(R Z4159 u103 103),(R (R Z7705 u40 40) u108 108),Z308⟩,⟨Z1321,(R Z4896 u72 72),Z1321,Z1321⟩,⟨Z2197,Z5768,Z2197,Z2197⟩,⟨Z3047,Z6836,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z547 76),(R Z4426 u96 96),(R (R Z7825 u54 54) u108 108),(R u76 Z547 76)⟩,⟨(R u76 Z1442 76),(R Z5263 u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2338 45),(R Z6080 u52 52),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3319,Z7097,Z3319,Z3319⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5448,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z6406,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,(R Z7280 u52 52),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,Z7353,(R u65 Z19 65)⟩,⟨Z968,Z4728,Z968,Z968⟩,⟨Z1761,(R Z5532 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R Z6502 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z163 u12 12),(R Z3986 u72 72),Z7579,(R Z163 u12 12)⟩,⟨Z1165,(R Z4837 u72 72),Z1165,Z1165⟩,⟨Z1973,(R Z5684 u103 103),Z1973,Z1973⟩,⟨Z2979,(R Z6682 u54 54),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z408 1),Z4226,Z7739,(R u1 Z408 1)⟩,⟨Z1356,(R Z5127 u96 96),Z1356,Z1356⟩,⟨Z2243,Z5850,Z2243,Z2243⟩,⟨(R Z3102 u108 108),(R (R Z6869 u52 52) u54 54),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4518 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),Z5328,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2397 45),Z6178,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3373,(R (R Z7145 u40 40) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R Z7380 u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z995 24),(R Z4774 u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1815,Z5585,Z1815,Z1815⟩,⟨(R u113 Z2713 113),(R Z6541 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4012 u72 72),(R Z7600 u54 54),(R u65 Z232 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z4854 u72 72) u96 96),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2110 109),(R Z5719 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2999,(R Z6742 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z486 76),Z4288,(R (R Z7772 u40 40) u55 55),(R u76 Z486 76)⟩,⟨Z1400,Z5173,Z1400,Z1400⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3208 u128 128),Z6961,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4543 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5365 u96 96) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2494 49),Z6250,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3451,(R Z7207 u40 40),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R Z7516 u52 52),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R Z4792 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨(R Z2786 u120 120),(R Z6582 u54 54),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z291,(R Z4047 u72 72),(R Z7690 u108 108),Z291⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z4878 u72 72) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2171,(R Z5738 u96 96),Z2171,Z2171⟩,⟨Z3032,(R Z6801 u54 54),Z3032,Z3032⟩⟩,⟨⟨Z528,Z4351,(R (R (R Z7799 u40 40) u55 55) u108 108),Z528⟩,⟨Z1418,(R Z5236 u96 96),Z1418,Z1418⟩,⟨(R u109 Z2325 109),Z6030,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3271 64),(R (R Z7016 u52 52) u108 108),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),Z5410,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6362,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,Z7254,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R (R Z7540 u40 40) u52 52),(R u65 Z115 65)⟩,⟨(R u24 Z1106 24),(R Z4814 u72 72),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5657 u96 96),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨Z2942,(R (R Z6638 u55 55) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z320,Z4184,(R (R Z7713 u54 54) u108 108),Z320⟩,⟨Z1328,(R Z4903 u72 72),Z1328,Z1328⟩,⟨Z2210,Z5780,Z2210,Z2210⟩,⟨Z3055,(R Z6843 u54 54),Z3055,Z3055⟩⟩,⟨⟨Z564,(R Z4470 u96 96),(R Z7840 u52 52),Z564⟩,⟨(R u76 Z1449 76),Z5271,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2358 109),Z6102,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,Z7119,Z3325,Z3325⟩⟩,⟨⟨Z925,Z4664,Z925,Z925⟩,⟨Z1712,(R Z5457 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z6414,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3586,(R Z7312 u40 40),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7357 u54 54),(R u65 Z23 65)⟩,⟨Z979,(R Z4754 u72 72),Z979,Z979⟩,⟨Z1770,(R Z5536 u96 96),Z1770,Z1770⟩,⟨Z2664,(R Z6512 u52 52),Z2664,Z2664⟩⟩,⟨⟨(R Z167 u12 12),(R Z3992 u72 72),Z7585,(R Z167 u12 12)⟩,⟨Z1192,(R (R Z4841 u72 72) u103 103),Z1192,Z1192⟩,⟨(R (R Z1998 u40 40) u55 55),Z5705,(R (R Z1998 u40 40) u55 55),(R (R Z1998 u40 40) u55 55)⟩,⟨Z2986,Z6704,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z4235,(R (R Z7748 u52 52) u108 108),(R u65 Z441 65)⟩,⟨Z1360,(R Z5139 u96 96),Z1360,Z1360⟩,⟨Z2248,Z5868,Z2248,Z2248⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6875 u54 54),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4523 u96 96) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),Z5345,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2412 109),Z6198,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3392,(R Z7150 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R Z7389 u54 54),(R u1 Z40 1)⟩,⟨Z1003,(R Z4779 u72 72),Z1003,Z1003⟩,⟨Z1822,Z5591,Z1822,Z1822⟩,⟨Z2731,(R Z6546 u52 52),Z2731,Z2731⟩⟩,⟨⟨Z249,(R Z4023 u72 72),(R (R Z7608 u40 40) u55 55),Z249⟩,⟨(R u24 Z1209 24),(R (R Z4860 u72 72) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2122 109),(R Z5724 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3012,(R Z6758 u52 52),Z3012,Z3012⟩⟩,⟨⟨(R u76 Z496 76),Z4316,(R (R Z7778 u55 55) u108 108),(R u76 Z496 76)⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨(R u109 Z2313 109),(R Z5998 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3254,Z6992,Z3254,Z3254⟩⟩,⟨⟨(R u80 Z758 80),(R Z4548 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),(R Z5370 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R Z6262 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,Z7217,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3773,(R Z7523 u40 40),Z87⟩,⟨(R Z1041 u88 88),(R Z4799 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5625 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2835 u120 120),Z6596,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4132,Z7694,(R Z295 u72 72)⟩,⟨(R u29 Z1266 29),(R Z4886 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2182,(R Z5744 u96 96),Z2182,Z2182⟩,⟨Z3037,(R Z6813 u54 54),Z3037,Z3037⟩⟩,⟨⟨(R Z536 u12 12),(R Z4380 u96 96),(R (R Z7805 u40 40) u52 52),(R Z536 u12 12)⟩,⟨Z1426,Z5248,Z1426,Z1426⟩,⟨(R u45 Z2330 45),Z6050,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3277 64),Z7059,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z883,(R Z4623 u103 103),Z883,Z883⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2521 113),(R Z6372 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3501,(R Z7260 u54 54),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3878,(R Z7544 u40 40),(R u65 Z125 65)⟩,⟨Z1138,(R Z4819 u72 72),Z1138,Z1138⟩,⟨Z1954,(R Z5662 u96 96),Z1954,Z1954⟩,⟨Z2958,(R (R Z6654 u52 52) u54 54),Z2958,Z2958⟩⟩,⟨⟨(R Z347 u72 72),Z4194,(R (R Z7718 u52 52) u54 54),(R Z347 u72 72)⟩,⟨Z1341,Z5076,Z1341,Z1341⟩,⟨Z2229,Z5788,Z2229,Z2229⟩,⟨Z3062,(R Z6850 u52 52),Z3062,Z3062⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4482 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1459 76),(R Z5285 u103 103),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2362 109),Z6126,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3333,Z7125,Z3333,Z3333⟩⟩,⟨⟨Z931,Z4675,Z931,Z931⟩,⟨Z1736,(R Z5462 u96 96),Z1736,Z1736⟩,⟨Z2575,(R Z6424 u108 108),Z2575,Z2575⟩,⟨Z3594,Z7318,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R Z7363 u108 108),(R u65 Z27 65)⟩,⟨Z985,(R Z4759 u72 72),Z985,Z985⟩,⟨Z1789,(R Z5541 u96 96),Z1789,Z1789⟩,⟨Z2674,(R Z6520 u55 55),Z2674,Z2674⟩⟩,⟨⟨(R u76 Z182 76),(R Z3998 u72 72),(R Z7590 u108 108),(R u76 Z182 76)⟩,⟨(R Z1196 u88 88),(R Z4846 u72 72),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2002 u40 40) u55 55),(R Z5710 u96 96),(R (R Z2002 u40 40) u55 55),(R (R Z2002 u40 40) u55 55)⟩,⟨Z2990,(R Z6724 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z455,Z4254,(R Z7752 u108 108),Z455⟩,⟨Z1374,(R Z5143 u96 96),Z1374,Z1374⟩,⟨Z2256,Z5962,Z2256,Z2256⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6893 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4528 u96 96),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1499 93),Z5353,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,(R Z6212 u52 52),Z2435,Z2435⟩,⟨Z3413,(R Z7156 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z7493 u40 40),(R u1 Z44 1)⟩,⟨Z1019,(R Z4784 u72 72),Z1019,Z1019⟩,⟨Z1845,(R (R Z5600 u96 96) u103 103),Z1845,Z1845⟩,⟨Z2777,(R Z6554 u55 55),Z2777,Z2777⟩⟩,⟨⟨Z263,(R Z4031 u72 72),(R Z7616 u108 108),Z263⟩,⟨(R u24 Z1213 24),(R Z4865 u72 72),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2150,(R (R Z5729 u96 96) u103 103),Z2150,Z2150⟩,⟨Z3022,(R Z6773 u52 52),Z3022,Z3022⟩⟩,⟨⟨(R u76 Z500 76),(R Z4328 u96 96),(R (R Z7783 u52 52) u55 55),(R u76 Z500 76)⟩,⟨Z1409,(R Z5211 u96 96),Z1409,Z1409⟩,⟨(R u109 Z2317 109),(R Z6008 u52 52),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3260 u128 128),(R Z7001 u40 40),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨Z1553,Z5377,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R Z6272 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,Z7238,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R Z7527 u55 55),(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),(R Z4804 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z1886 45),Z5644,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2839 u103 103),(R (R Z6610 u40 40) u54 54),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4147 u96 96),(R Z7699 u52 52),(R Z299 u72 72)⟩,⟨(R u93 Z1292 93),(R Z4891 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),(R Z5751 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3043,(R Z6831 u40 40),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z543 76),Z4384,(R (R (R Z7819 u52 52) u55 55) u108 108),(R u76 Z543 76)⟩,⟨(R Z1437 u12 12),(R Z5259 u96 96),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2334 45),(R Z6070 u40 40),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7082,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨Z904,(R Z4646 u103 103),Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5434,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R Z6382 u54 54),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,(R (R Z7273 u54 54) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3882,(R Z7550 u108 108),(R u65 Z129 65)⟩,⟨(R Z1143 u88 88),(R Z4824 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,Z5666,Z1963,Z1963⟩,⟨Z2965,(R Z6662 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4210 u96 96),(R Z7724 u54 54),(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,(R Z5091 u96 96),Z1347,Z1347⟩,⟨Z2233,Z5814,Z2233,Z2233⟩,⟨(R u64 Z3071 64),(R (R Z6856 u40 40) u108 108),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4503,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u29 Z1483 29),Z5310,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,(R Z6138 u40 40),Z2382,Z2382⟩,⟨Z3351,(R Z7131 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z936,Z4699,Z936,Z936⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R u113 Z2602 113),(R Z6434 u55 55),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,(R Z7326 u52 52),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7348 u54 54),(R u1 Z5 1)⟩,⟨Z960,Z4707,Z960,Z960⟩,⟨Z1756,(R Z5510 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6496,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z154,(R Z3979 u72 72),(R Z7558 u54 54),Z154⟩,⟨Z1148,(R Z4831 u72 72),Z1148,Z1148⟩,⟨Z1969,(R Z5672 u103 103),Z1969,Z1969⟩,⟨Z2975,(R Z6678 u54 54),Z2975,Z2975⟩⟩,⟨⟨(R u24 Z365 24),Z4219,(R Z7736 u54 54),(R u24 Z365 24)⟩,⟨Z1353,Z5114,Z1353,Z1353⟩,⟨(R Z2239 u108 108),(R Z5837 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6864 u54 54) u108 108),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4513 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),Z5317,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R Z6154 u55 55),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,(R Z7140 u54 54),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R (R Z7377 u52 52) u108 108),(R u65 Z32 65)⟩,⟨Z991,(R Z4768 u72 72),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z5564 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2679 u120 120),Z6535,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z218,(R (R Z4008 u72 72) u96 96),(R Z7597 u40 40),Z218⟩,⟨(R u24 Z1202 24),(R (R (R Z4851 u72 72) u96 96) u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5716 u96 96),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2996,Z6739,Z2996,Z2996⟩⟩,⟨⟨Z478,(R Z4270 u96 96),(R (R Z7769 u40 40) u108 108),Z478⟩,⟨Z1393,Z5162,Z1393,Z1393⟩,⟨(R Z2267 u12 12),Z5980,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3205 u128 128),Z6949,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z724,(R Z4535 u96 96),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5362,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,(R Z7182 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3738,Z7513,(R u65 Z65 65)⟩,⟨Z1031,(R Z4789 u72 72),Z1031,Z1031⟩,⟨Z1854,(R Z5606 u96 96),Z1854,Z1854⟩,⟨(R Z2782 u120 120),(R Z6576 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z282,(R Z4043 u72 72),(R Z7625 u54 54),Z282⟩,⟨(R u24 Z1218 24),(R Z4873 u72 72),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2158,(R Z5735 u96 96),Z2158,Z2158⟩,⟨Z3029,(R Z6798 u40 40),Z3029,Z3029⟩⟩,⟨⟨Z512,(R Z4338 u103 103),(R Z7789 u54 54),Z512⟩,⟨Z1414,Z5232,Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z6018,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3267 64),(R (R Z7010 u40 40) u52 52),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4584,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1564 29),Z5400,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7249 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3857,Z7536,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),(R Z4811 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1945 u40 40) u54 54),(R Z5654 u96 96),(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u113 Z2933 113),(R (R Z6632 u52 52) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z309,Z4171,(R (R Z7706 u40 40) u52 52),Z309⟩,⟨Z1322,(R Z4897 u72 72),Z1322,Z1322⟩,⟨Z2198,Z5769,Z2198,Z2198⟩,⟨Z3049,Z6839,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z548 76),(R Z4427 u96 96),(R (R (R Z7833 u52 52) u54 54) u55 55),(R u76 Z548 76)⟩,⟨Z1443,(R Z5265 u96 96),Z1443,Z1443⟩,⟨(R u45 Z2339 45),(R Z6082 u54 54),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3320,(R Z7100 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z920,Z4655,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5454 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),Z6408,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3581,(R Z7285 u54 54),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7354 u40 40),(R u65 Z20 65)⟩,⟨Z969,Z4731,Z969,Z969⟩,⟨Z1762,(R Z5533 u96 96),Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R Z6506 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z164,(R Z3988 u72 72),(R Z7581 u108 108),Z164⟩,⟨Z1186,(R (R Z4838 u72 72) u96 96),Z1186,Z1186⟩,⟨Z1974,Z5690,Z1974,Z1974⟩,⟨Z2983,(R Z6683 u54 54),Z2983,Z2983⟩⟩,⟨⟨Z429,Z4227,(R (R Z7741 u40 40) u108 108),Z429⟩,⟨Z1357,Z5128,Z1357,Z1357⟩,⟨Z2244,Z5852,Z2244,Z2244⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6871 u52 52),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4519 u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R Z5329 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6182,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,(R (R Z7146 u40 40) u52 52),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R (R Z7383 u52 52) u54 54),(R u1 Z37 1)⟩,⟨Z997,(R Z4775 u72 72),Z997,Z997⟩,⟨(R Z1817 u103 103),Z5586,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2714 113),(R Z6542 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4015 u72 72),(R (R Z7605 u40 40) u108 108),(R u65 Z233 65)⟩,⟨(R u24 Z1206 24),(R (R Z4856 u72 72) u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2115 109),(R Z5720 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3005,(R Z6743 u54 54),Z3005,Z3005⟩⟩,⟨⟨(R u76 Z488 76),Z4292,(R Z7774 u40 40),(R u76 Z488 76)⟩,⟨Z1401,Z5190,Z1401,Z1401⟩,⟨(R u45 Z2303 45),Z5992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3209,(R Z6964 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z748 u16 16),(R Z4544 u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1510 29),(R Z5366 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2496 49),Z6252,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3452,(R Z7208 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R Z7517 u54 54),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R Z4796 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1863,Z5615,Z1863,Z1863⟩,⟨Z2828,(R Z6584 u54 54),Z2828,Z2828⟩⟩,⟨⟨Z292,Z4122,(R Z7691 u52 52),Z292⟩,⟨(R u24 Z1222 24),(R (R Z4880 u72 72) u103 103),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2172,(R Z5740 u96 96),Z2172,Z2172⟩,⟨Z3033,Z6807,Z3033,Z3033⟩⟩,⟨⟨Z529,Z4363,(R (R Z7800 u40 40) u108 108),Z529⟩,⟨Z1420,Z5240,Z1420,Z1420⟩,⟨(R u109 Z2326 109),Z6034,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R Z7017 u54 54) u108 108),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4603,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),Z5415,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6366,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3496,(R Z7257 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R (R Z7541 u40 40) u54 54),(R u65 Z116 65)⟩,⟨(R u24 Z1107 24),(R (R Z4815 u72 72) u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5658 u96 96),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z2946,(R (R Z6640 u55 55) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z321,Z4186,(R (R Z7714 u55 55) u108 108),Z321⟩,⟨Z1330,(R Z5062 u96 96),Z1330,Z1330⟩,⟨Z2211,Z5781,Z2211,Z2211⟩,⟨Z3056,(R Z6844 u55 55),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4471 u96 96),(R (R Z7844 u54 54) u55 55),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1453 76),Z5274,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2359 109),Z6106,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,(R Z7120 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z926,Z4667,Z926,Z926⟩,⟨Z1723,(R Z5458 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z6416,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R Z7313 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,Z7359,(R u65 Z24 65)⟩,⟨Z980,(R Z4755 u72 72),Z980,Z980⟩,⟨Z1783,(R Z5537 u96 96),Z1783,Z1783⟩,⟨Z2668,(R Z6514 u54 54),Z2668,Z2668⟩⟩,⟨⟨(R u76 Z175 76),(R Z3994 u72 72),Z7586,(R u76 Z175 76)⟩,⟨Z1193,(R Z4842 u72 72),Z1193,Z1193⟩,⟨(R Z1999 u40 40),Z5706,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2987,Z6721,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),Z4243,(R (R Z7749 u54 54) u108 108),(R u65 Z446 65)⟩,⟨Z1368,(R (R Z5140 u96 96) u103 103),Z1368,Z1368⟩,⟨Z2250,Z5872,Z2250,Z2250⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6876 u54 54),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4524 u96 96) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z5349,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),(R Z6202 u40 40),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3393,(R (R Z7152 u52 52) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R Z7390 u54 54),(R u1 Z41 1)⟩,⟨(R u24 Z1006 24),(R Z4781 u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨Z2768,(R Z6548 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z250,(R Z4024 u72 72),(R (R Z7612 u52 52) u108 108),Z250⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z4861 u72 72),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u109 Z2128 109),(R (R Z5725 u96 96) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3017,(R Z6759 u54 54),Z3017,Z3017⟩⟩,⟨⟨(R u76 Z497 76),Z4322,(R Z7779 u108 108),(R u76 Z497 76)⟩,⟨Z1406,(R Z5197 u96 96),Z1406,Z1406⟩,⟨(R u109 Z2314 109),(R Z6002 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3255,(R Z6993 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u80 Z759 80),(R Z4550 u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1534 93),(R Z5371 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R Z6266 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7218,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z7524 u108 108),Z88⟩,⟨(R u29 Z1050 29),(R Z4800 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1869 u108 108),Z5635,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6602 u40 40) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4136,Z7695,(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4887 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z5745 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3038,Z6816,Z3038,Z3038⟩⟩,⟨⟨(R Z537 u12 12),Z4381,(R (R Z7809 u40 40) u54 54),(R Z537 u12 12)⟩,⟨Z1431,(R Z5250 u103 103),Z1431,Z1431⟩,⟨(R u45 Z2331 45),Z6058,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u56 Z3278 56) 64),(R Z7060 u40 40),(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨Z894,(R Z4627 u103 103),Z894,Z894⟩,⟨(R u93 Z1594 93),(R Z5420 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2522,(R Z6374 u108 108),Z2522,Z2522⟩,⟨Z3503,Z7262,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,(R (R Z7546 u52 52) u108 108),(R u65 Z126 65)⟩,⟨Z1140,(R Z4820 u72 72),Z1140,Z1140⟩,⟨Z1957,Z5663,Z1957,Z1957⟩,⟨Z2959,(R (R Z6656 u52 52) u54 54),Z2959,Z2959⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4195,(R Z7720 u52 52),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,(R Z5077 u96 96),Z1343,Z1343⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨(R u64 Z3064 64),(R Z6851 u54 54),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4486,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1461 u96 96),(R Z5289 u103 103),(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3335,Z7128,Z3335,Z3335⟩⟩,⟨⟨Z932,Z4676,Z932,Z932⟩,⟨Z1737,(R Z5463 u96 96),Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6426 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3595,Z7321,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7364 u52 52),(R u65 Z28 65)⟩,⟨Z986,(R (R Z4760 u72 72) u103 103),Z986,Z986⟩,⟨Z1799,Z5545,Z1799,Z1799⟩,⟨(R Z2675 u120 120),Z6524,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4002 u72 72),(R Z7591 u52 52),(R u76 Z187 76)⟩,⟨(R Z1197 u88 88),(R Z4847 u72 72),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2067,(R Z5711 u96 96),Z2067,Z2067⟩,⟨Z2991,(R Z6726 u54 54),Z2991,Z2991⟩⟩,⟨⟨Z459,Z4256,(R (R Z7754 u52 52) u54 54),Z459⟩,⟨Z1377,(R Z5145 u96 96),Z1377,Z1377⟩,⟨Z2259,Z5966,Z2259,Z2259⟩,⟨Z3158,(R Z6894 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z712 80),(R Z4530 u96 96),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1500,(R Z5355 u103 103),Z1500,Z1500⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6214 u54 54),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3417,(R Z7165 u54 54),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3732,(R Z7494 u108 108),(R u1 Z45 1)⟩,⟨Z1024,(R Z4785 u72 72),Z1024,Z1024⟩,⟨Z1847,(R Z5601 u96 96),Z1847,Z1847⟩,⟨Z2778,Z6560,Z2778,Z2778⟩⟩,⟨⟨Z267,(R Z4032 u72 72),(R (R Z7618 u52 52) u54 54),Z267⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4866 u72 72),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨Z2151,(R (R Z5730 u96 96) u103 103),Z2151,Z2151⟩,⟨Z3023,(R Z6774 u54 54),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z501 76),Z4330,(R Z7784 u52 52),(R u76 Z501 76)⟩,⟨Z1410,Z5212,Z1410,Z1410⟩,⟨(R u109 Z2318 109),(R Z6010 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3261 u128 128),(R Z7002 u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4560 u103 103),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1554 29),Z5380,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R Z6274 u54 54),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,Z7239,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3852,(R Z7531 u40 40),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R Z4806 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),Z5645,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),(R (R Z6612 u40 40) u54 54),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z300,(R Z4148 u96 96),(R Z7700 u54 54),Z300⟩,⟨(R u93 Z1293 93),(R Z4892 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u108 108),(R Z5752 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3044,(R Z6832 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z544 76),Z4388,(R (R Z7820 u52 52) u108 108),(R u76 Z544 76)⟩,⟨(R Z1438 u12 12),(R (R Z5260 u96 96) u103 103),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 Z2335 45),(R Z6071 u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u56 Z3282 56) 64),Z7085,(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z905,(R Z4647 u103 103),Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5443 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6386 u55 55),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3550,(R (R Z7274 u55 55) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R (R Z7552 u52 52) u54 54),(R u65 Z130 65)⟩,⟨(R Z1144 u88 88),(R Z4825 u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,Z5667,Z1964,Z1964⟩,⟨Z2969,(R Z6664 u52 52),Z2969,Z2969⟩⟩,⟨⟨(R Z352 u103 103),(R Z4211 u96 96),(R Z7725 u54 54),(R Z352 u103 103)⟩,⟨Z1348,Z5096,Z1348,Z1348⟩,⟨Z2235,Z5815,Z2235,Z2235⟩,⟨Z3080,(R (R Z6857 u40 40) u52 52),Z3080,Z3080⟩⟩,⟨⟨(R u76 Z605 76),Z4504,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1484 93),Z5311,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6142 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R Z7132 u54 54),Z3352,Z3352⟩⟩,⟨⟨Z953,Z4700,Z953,Z953⟩,⟨Z1752,Z5470,Z1752,Z1752⟩,⟨(R u113 Z2603 113),(R Z6436 u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7343,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3641,Z7350,(R u1 Z9 1)⟩,⟨Z962,Z4722,Z962,Z962⟩,⟨Z1759,Z5522,Z1759,Z1759⟩,⟨(R u113 Z2614 113),Z6498,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z160,(R Z3982 u72 72),(R Z7559 u54 54),Z160⟩,⟨(R u24 Z1154 24),(R Z4835 u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1971,Z5674,Z1971,Z1971⟩,⟨Z2976,(R Z6680 u54 54),Z2976,Z2976⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4222 u103 103),(R Z7737 u55 55),(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,Z5118,Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z5840,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3100 u128 128),(R (R Z6865 u55 55) u108 108),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4515 u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),Z5324,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z6156 u55 55),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3366,(R Z7141 u55 55),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R (R Z7378 u54 54) u108 108),(R u65 Z34 65)⟩,⟨Z992,(R Z4772 u72 72),Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z5565 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2680 u120 120),Z6536,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4009 u72 72),(R Z7598 u108 108),(R u65 Z221 65)⟩,⟨(R u24 Z1203 24),(R (R Z4852 u72 72) u96 96),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2083,(R (R Z5717 u96 96) u103 103),Z2083,Z2083⟩,⟨Z2997,(R Z6740 u40 40),Z2997,Z2997⟩⟩,⟨⟨(R Z481 u12 12),(R Z4272 u96 96),(R (R Z7770 u40 40) u52 52),(R Z481 u12 12)⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨(R Z2268 u12 12),Z5986,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R Z3206 u128 128),(R Z6951 u40 40),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4536 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5363 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2492 49),Z6242,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3428,Z7205,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R Z7514 u40 40),(R u65 Z66 65)⟩,⟨Z1035,(R Z4790 u72 72),Z1035,Z1035⟩,⟨Z1856,(R Z5607 u96 96),Z1856,Z1856⟩,⟨(R Z2783 u120 120),(R Z6578 u52 52),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z283,(R Z4044 u72 72),Z7688,Z283⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4874 u72 72),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2159,(R Z5736 u96 96),Z2159,Z2159⟩,⟨Z3030,(R Z6799 u108 108),Z3030,Z3030⟩⟩,⟨⟨Z524,(R Z4339 u103 103),(R (R (R Z7797 u40 40) u52 52) u108 108),Z524⟩,⟨Z1415,Z5233,Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z6022,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3268 64),(R (R Z7011 u40 40) u54 54),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4588,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5402,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6352,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7250 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,Z7537,(R u1 Z103 1)⟩,⟨Z1095,(R Z4812 u72 72),Z1095,Z1095⟩,⟨(R Z1946 u40 40),(R (R Z5655 u96 96) u103 103),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2934 113),(R (R Z6634 u54 54) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z310,Z4179,(R (R Z7707 u40 40) u54 54),Z310⟩,⟨Z1323,(R Z4901 u72 72),Z1323,Z1323⟩,⟨Z2199,Z5772,Z2199,Z2199⟩,⟨Z3051,(R Z6840 u40 40),Z3051,Z3051⟩⟩,⟨⟨Z551,Z4432,(R (R Z7834 u52 52) u54 54),Z551⟩,⟨(R u76 Z1447 76),(R Z5266 u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2356 109),(R Z6086 u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z7101 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z921,Z4656,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5455 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),Z6410,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3582,Z7310,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z7355 u108 108),(R u65 Z21 65)⟩,⟨Z970,Z4732,Z970,Z970⟩,⟨Z1763,(R (R Z5534 u96 96) u103 103),Z1763,Z1763⟩,⟨Z2662,(R Z6508 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R Z165 u12 12),(R Z3990 u72 72),(R Z7582 u52 52),(R Z165 u12 12)⟩,⟨Z1187,(R Z4839 u72 72),Z1187,Z1187⟩,⟨Z1975,Z5695,Z1975,Z1975⟩,⟨Z2984,(R Z6684 u54 54),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),Z4230,(R (R Z7742 u40 40) u52 52),(R u65 Z434 65)⟩,⟨Z1358,Z5132,Z1358,Z1358⟩,⟨Z2245,Z5866,Z2245,Z2245⟩,⟨(R (R Z3104 u108 108) u128 128),(R Z6872 u52 52),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z671,(R Z4520 u96 96),Z671,Z671⟩,⟨(R u93 Z1493 93),Z5330,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6190,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,(R (R Z7148 u40 40) u55 55),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7385 u52 52),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R (R Z4776 u72 72) u103 103),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1818,(R Z5587 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2719 113),(R Z6543 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,(R (R Z4019 u72 72) u103 103),(R (R Z7606 u40 40) u52 52),Z244⟩,⟨(R u24 Z1207 24),(R (R Z4857 u72 72) u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2116 109),(R Z5722 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3006,Z6745,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z489 76),Z4304,(R (R Z7776 u52 52) u108 108),(R u76 Z489 76)⟩,⟨Z1402,Z5192,Z1402,Z1402⟩,⟨(R u45 Z2306 45),Z5994,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6982,Z3211,Z3211⟩⟩,⟨⟨Z750,(R Z4546 u96 96),Z750,Z750⟩,⟨(R u93 Z1531 93),(R Z5367 u96 96),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2497 49),Z6258,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3454,(R Z7209 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,Z7519,(R u65 Z70 65)⟩,⟨Z1039,(R Z4797 u72 72),Z1039,Z1039⟩,⟨(R Z1865 u108 108),Z5616,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2831,(R Z6586 u55 55),Z2831,Z2831⟩⟩,⟨⟨Z293,Z4123,(R Z7692 u54 54),Z293⟩,⟨Z1254,(R (R Z4881 u72 72) u103 103),Z1254,Z1254⟩,⟨Z2179,(R Z5741 u96 96),Z2179,Z2179⟩,⟨Z3034,(R Z6811 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z531,(R Z4378 u96 96),(R (R Z7801 u40 40) u108 108),Z531⟩,⟨Z1422,Z5244,Z1422,Z1422⟩,⟨(R u109 Z2328 109),Z6038,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7029 u54 54),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4615,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5416,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6368,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3498,(R Z7258 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R (R Z7542 u40 40) u55 55),(R u65 Z117 65)⟩,⟨Z1128,(R Z4816 u72 72),Z1128,Z1128⟩,⟨Z1951,(R Z5660 u96 96),Z1951,Z1951⟩,⟨Z2953,(R Z6644 u108 108),Z2953,Z2953⟩⟩,⟨⟨Z340,Z4187,(R Z7715 u108 108),Z340⟩,⟨Z1335,Z5072,Z1335,Z1335⟩,⟨Z2212,Z5786,Z2212,Z2212⟩,⟨(R u64 Z3058 64),Z6845,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4472 u96 96),(R Z7846 u54 54),(R u76 Z593 76)⟩,⟨Z1454,Z5275,Z1454,Z1454⟩,⟨(R u109 Z2360 109),Z6114,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,(R Z7121 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z927,Z4668,Z927,Z927⟩,⟨Z1734,(R Z5459 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2558 113),(R Z6418 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,(R Z7314 u52 52),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,Z7360,(R u65 Z25 65)⟩,⟨Z981,(R (R Z4757 u72 72) u96 96),Z981,Z981⟩,⟨Z1787,(R Z5539 u96 96),Z1787,Z1787⟩,⟨Z2669,(R Z6516 u54 54),Z2669,Z2669⟩⟩,⟨⟨(R u76 Z176 76),(R Z3995 u72 72),Z7588,(R u76 Z176 76)⟩,⟨Z1194,(R Z4843 u72 72),Z1194,Z1194⟩,⟨(R (R Z2000 u40 40) u55 55),(R Z5708 u96 96),(R (R Z2000 u40 40) u55 55),(R (R Z2000 u40 40) u55 55)⟩,⟨Z2988,Z6722,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R (R Z7750 u55 55) u108 108),(R u65 Z447 65)⟩,⟨Z1369,(R Z5141 u96 96),Z1369,Z1369⟩,⟨Z2253,Z5954,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6890,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4526 u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z5351,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),(R Z6208 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3405,(R (R Z7153 u54 54) u108 108),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,Z7490,(R u1 Z42 1)⟩,⟨Z1017,(R Z4782 u72 72),Z1017,Z1017⟩,⟨Z1833,(R Z5598 u96 96),Z1833,Z1833⟩,⟨Z2769,(R Z6550 u54 54),Z2769,Z2769⟩⟩,⟨⟨Z261,(R Z4027 u72 72),(R (R Z7613 u54 54) u108 108),Z261⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z4862 u72 72),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2133,(R (R Z5726 u96 96) u103 103),Z2133,Z2133⟩,⟨Z3018,Z6766,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z498 76),(R Z4326 u96 96),(R Z7780 u108 108),(R u76 Z498 76)⟩,⟨Z1407,Z5201,Z1407,Z1407⟩,⟨(R u109 Z2315 109),(R Z6004 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),(R Z6994 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z767,(R Z4551 u96 96),Z767,Z767⟩,⟨(R u93 Z1535 93),(R Z5372 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z6268 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7220 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,(R Z7525 u52 52),(R u1 Z89 1)⟩,⟨(R u29 Z1051 29),(R (R Z4802 u72 72) u96 96),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1870 u108 108),Z5636,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6606 u40 40) u52 52),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4142,(R Z7697 u40 40),(R Z297 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4888 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),(R Z5746 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3041,Z6829,Z3041,Z3041⟩⟩,⟨⟨(R u76 Z541 76),Z4382,(R (R Z7810 u40 40) u54 54),(R u76 Z541 76)⟩,⟨(R Z1434 u12 12),Z5255,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2332 45),Z6062,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u56 Z3279 56) 64),(R Z7061 u108 108),(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨Z900,(R Z4639 u103 103),Z900,Z900⟩,⟨(R u93 Z1595 93),(R Z5432 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2530 49),(R Z6376 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3505,(R (R Z7266 u40 40) u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R (R Z7547 u54 54) u108 108),(R u65 Z127 65)⟩,⟨Z1141,(R Z4821 u72 72),Z1141,Z1141⟩,⟨Z1960,(R Z5664 u103 103),Z1960,Z1960⟩,⟨Z2962,(R (R Z6658 u52 52) u55 55),Z2962,Z2962⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4199,(R Z7721 u52 52),(R (R Z349 u72 72) u103 103)⟩,⟨Z1344,Z5081,Z1344,Z1344⟩,⟨Z2231,Z5800,Z2231,Z2231⟩,⟨(R u64 Z3065 64),(R Z6852 u55 55),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u76 Z599 76),Z4487,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1468 29),(R Z5290 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2364 109),Z6134,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3337,(R Z7129 u40 40),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4683,Z933,Z933⟩,⟨Z1749,Z5466,Z1749,Z1749⟩,⟨(R u49 Z2590 49),(R Z6428 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3596,Z7322,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R Z7365 u54 54),(R u65 Z29 65)⟩,⟨Z988,(R Z4765 u72 72),Z988,Z988⟩,⟨Z1800,Z5549,Z1800,Z1800⟩,⟨(R Z2676 u120 120),Z6526,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4003 u72 72),(R Z7592 u54 54),(R Z190 u72 72)⟩,⟨(R Z1198 u88 88),(R Z4848 u72 72),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5712 u96 96),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2993,Z6734,Z2993,Z2993⟩⟩,⟨⟨Z465,Z4260,(R Z7757 u52 52),Z465⟩,⟨Z1380,(R Z5146 u96 96),Z1380,Z1380⟩,⟨(R Z2264 u12 12),Z5974,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3183 u54 54),(R Z6909 u40 40),(R Z3183 u54 54),(R Z3183 u54 54)⟩⟩,⟨⟨Z714,(R Z4531 u96 96),Z714,Z714⟩,⟨(R u29 Z1501 29),Z5356,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2470 80),(R Z6218 u55 55),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3418,Z7178,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R Z7495 u52 52),(R u65 Z62 65)⟩,⟨Z1025,(R Z4786 u72 72),Z1025,Z1025⟩,⟨Z1848,(R Z5602 u96 96),Z1848,Z1848⟩,⟨Z2779,Z6564,Z2779,Z2779⟩⟩,⟨⟨Z269,(R Z4038 u72 72),(R Z7620 u52 52),Z269⟩,⟨(R u24 Z1215 24),(R Z4867 u72 72),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2152,(R (R Z5731 u96 96) u103 103),Z2152,Z2152⟩,⟨Z3024,Z6793,Z3024,Z3024⟩⟩,⟨⟨Z502,Z4332,(R Z7785 u52 52),Z502⟩,⟨Z1411,Z5223,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z6012 u54 54),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3263,(R Z7003 u52 52),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z807 80),Z4564,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1555 29),Z5383,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6278 u55 55),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7241 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R Z7532 u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R Z4807 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5646,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2921 113),(R (R Z6614 u40 40) u55 55),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z302,Z4152,Z7702,Z302⟩,⟨Z1304,(R Z4893 u72 72),Z1304,Z1304⟩,⟨Z2189,Z5758,Z2189,Z2189⟩,⟨Z3045,(R Z6833 u52 52),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z545 76),(R Z4391 u103 103),(R (R Z7821 u52 52) u108 108),(R u76 Z545 76)⟩,⟨(R Z1439 u12 12),(R Z5261 u96 96),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2336 45),(R Z6074 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7087 u40 40),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z906,Z4650,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5444,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z6390,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3566,(R Z7275 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z139,Z3884,(R (R Z7553 u52 52) u55 55),Z139⟩,⟨(R Z1145 u88 88),(R (R Z4827 u72 72) u96 96),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1965,Z5669,Z1965,Z1965⟩,⟨Z2970,(R Z6666 u52 52),Z2970,Z2970⟩⟩,⟨⟨Z354,Z4214,(R Z7733 u40 40),Z354⟩,⟨Z1349,Z5099,Z1349,Z1349⟩,⟨(R Z2236 u108 108),Z5816,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,(R (R Z6858 u40 40) u54 54),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4508,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1485 93),Z5312,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2384 45),(R Z6146 u52 52),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3353,(R Z7137 u40 40),Z3353,Z3353⟩⟩,⟨⟨Z954,Z4702,Z954,Z954⟩,⟨Z1753,Z5471,Z1753,Z1753⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7344,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3642,Z7351,(R u1 Z18 1)⟩,⟨Z967,Z4724,Z967,Z967⟩,⟨Z1760,(R Z5524 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2615 113),Z6500,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z162 u12 12),(R Z3983 u72 72),Z7578,(R Z162 u12 12)⟩,⟨Z1160,(R Z4836 u72 72),Z1160,Z1160⟩,⟨Z1972,(R Z5680 u103 103),Z1972,Z1972⟩,⟨Z2978,(R Z6681 u54 54),Z2978,Z2978⟩⟩,⟨⟨Z406,(R Z4223 u103 103),Z7738,Z406⟩,⟨Z1355,Z5120,Z1355,Z1355⟩,⟨Z2241,Z5841,Z2241,Z2241⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6866 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4516 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),Z5327,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z6170,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3372,Z7143,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3708,(R (R Z7379 u55 55) u108 108),Z35⟩,⟨(R u24 Z994 24),(R (R Z4773 u72 72) u96 96),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1814 u103 103),Z5580,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6538 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4010 u72 72),(R Z7599 u52 52),(R u65 Z227 65)⟩,⟨(R u24 Z1204 24),(R (R Z4853 u72 72) u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u45 Z2084 45),(R Z5718 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2998,(R Z6741 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),Z4276,(R (R Z7771 u40 40) u54 54),(R Z483 u12 12)⟩,⟨Z1395,(R Z5171 u103 103),Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z5988,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3207 u128 128),(R Z6954 u54 54),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4542 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5364 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z6244,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3430,Z7206,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R Z7515 u108 108),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R (R Z4791 u72 72) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1857,Z5610,Z1857,Z1857⟩,⟨(R Z2784 u120 120),(R Z6580 u52 52),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z290,(R Z4046 u72 72),(R Z7689 u40 40),Z290⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z4875 u72 72),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2170,(R Z5737 u96 96),Z2170,Z2170⟩,⟨Z3031,(R Z6800 u52 52),Z3031,Z3031⟩⟩,⟨⟨Z525,Z4346,(R (R (R Z7798 u40 40) u54 54) u108 108),Z525⟩,⟨Z1417,Z5234,Z1417,Z1417⟩,⟨(R u109 Z2324 109),Z6024,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7014 u40 40),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4591 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),Z5405,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6358,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R Z7251 u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,(R (R Z7539 u40 40) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),(R Z4813 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5656 u96 96),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u113 Z2939 113),(R (R Z6636 u54 54) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z315,Z4183,(R (R Z7712 u52 52) u108 108),Z315⟩,⟨Z1327,(R Z4902 u72 72),Z1327,Z1327⟩,⟨Z2209,Z5777,Z2209,Z2209⟩,⟨Z3052,(R Z6842 u52 52),Z3052,Z3052⟩⟩,⟨⟨Z554,Z4451,(R (R Z7835 u52 52) u54 54),Z554⟩,⟨Z1448,(R Z5267 u96 96),Z1448,Z1448⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,Z7118,Z3324,Z3324⟩⟩,⟨⟨Z922,Z4663,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5456 u96 96) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z6412,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3585,Z7311,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7356 u52 52),(R u65 Z22 65)⟩,⟨Z972,(R Z4753 u72 72),Z972,Z972⟩,⟨Z1765,(R Z5535 u96 96),Z1765,Z1765⟩,⟨Z2663,(R Z6510 u52 52),Z2663,Z2663⟩⟩,⟨⟨(R Z166 u12 12),(R Z3991 u72 72),(R Z7583 u54 54),(R Z166 u12 12)⟩,⟨Z1190,(R Z4840 u72 72),Z1190,Z1190⟩,⟨Z1976,Z5699,Z1976,Z1976⟩,⟨Z2985,(R Z6696 u55 55),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R (R Z7743 u40 40) u54 54),(R u65 Z440 65)⟩,⟨Z1359,(R Z5138 u96 96),Z1359,Z1359⟩,⟨Z2247,Z5867,Z2247,Z2247⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6874 u54 54) u55 55),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4522 u96 96) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1494 93),Z5333,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2411 109),Z6196,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3384,(R Z7149 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R Z7386 u52 52),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z4777 u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u113 Z2720 113),(R Z6544 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,(R Z4022 u72 72),(R (R Z7607 u40 40) u54 54),Z247⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R Z4858 u72 72) u96 96),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2121 109),(R Z5723 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3009,Z6755,Z3009,Z3009⟩⟩,⟨⟨Z491,Z4314,(R (R Z7777 u54 54) u108 108),Z491⟩,⟨Z1403,Z5193,Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z5996,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3237 u55 55),(R Z6984 u40 40),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4547 u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1532 93),(R Z5368 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2498 49),Z6260,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3455,(R Z7210 u54 54),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,Z7522,(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R Z4798 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1866 u108 108),Z5624,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6588 u55 55),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4130,(R Z7693 u55 55),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z4882 u72 72) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2180,(R Z5742 u96 96),Z2180,Z2180⟩,⟨Z3035,(R Z6812 u52 52),Z3035,Z3035⟩⟩,⟨⟨(R Z534 u12 12),(R Z4379 u96 96),(R (R (R Z7803 u40 40) u52 52) u54 54),(R Z534 u12 12)⟩,⟨Z1424,(R Z5247 u96 96),Z1424,Z1424⟩,⟨Z2329,Z6046,Z2329,Z2329⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7047 u52 52),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4616,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1592 93),Z5417,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2520 113),(R Z6370 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3500,(R Z7259 u52 52),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R Z7543 u40 40),(R u65 Z118 65)⟩,⟨Z1131,(R (R Z4818 u72 72) u103 103),Z1131,Z1131⟩,⟨Z1953,(R Z5661 u96 96),Z1953,Z1953⟩,⟨Z2956,(R Z6648 u108 108),Z2956,Z2956⟩⟩,⟨⟨Z343,Z4190,(R Z7716 u108 108),Z343⟩,⟨Z1337,Z5074,Z1337,Z1337⟩,⟨Z2215,Z5787,Z2215,Z2215⟩,⟨(R u64 Z3059 64),(R Z6848 u40 40),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4476,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1455 76),Z5284,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2361 109),Z6118,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3328,(R Z7122 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z930,Z4670,Z930,Z930⟩,⟨Z1735,(R Z5461 u96 96),Z1735,Z1735⟩,⟨Z2574,(R Z6422 u108 108),Z2574,Z2574⟩,⟨Z3593,(R Z7315 u54 54),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7362 u40 40),(R u65 Z26 65)⟩,⟨Z984,(R Z4758 u72 72),Z984,Z984⟩,⟨Z1788,(R Z5540 u96 96),Z1788,Z1788⟩,⟨Z2670,(R Z6518 u55 55),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z181 76),(R Z3996 u72 72),(R Z7589 u40 40),(R u76 Z181 76)⟩,⟨(R Z1195 u88 88),(R Z4844 u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2001 u40 40) u55 55),(R (R Z5709 u96 96) u103 103),(R (R Z2001 u40 40) u55 55),(R (R Z2001 u40 40) u55 55)⟩,⟨Z2989,(R Z6723 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z452 65),Z4251,(R Z7751 u108 108),(R u65 Z452 65)⟩,⟨Z1370,(R Z5142 u96 96),Z1370,Z1370⟩,⟨Z2254,Z5958,Z2254,Z2254⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6892,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z696,(R Z4527 u96 96),Z696,Z696⟩,⟨(R u93 Z1498 93),(R Z5352 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2424 109),(R Z6210 u52 52),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3412,(R Z7155 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,Z7491,(R u1 Z43 1)⟩,⟨Z1018,(R Z4783 u72 72),Z1018,Z1018⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5599 u96 96),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2770,(R Z6552 u54 54),Z2770,Z2770⟩⟩,⟨⟨Z262,(R Z4030 u72 72),(R Z7615 u108 108),Z262⟩,⟨(R u24 Z1212 24),(R Z4863 u72 72),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2136,(R (R Z5727 u96 96) u103 103),Z2136,Z2136⟩,⟨Z3020,(R Z6771 u40 40),Z3020,Z3020⟩⟩,⟨⟨(R u76 Z499 76),(R Z4327 u96 96),(R (R Z7782 u52 52) u54 54),(R u76 Z499 76)⟩,⟨Z1408,Z5205,Z1408,Z1408⟩,⟨(R u109 Z2316 109),(R Z6006 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3259 u128 128),(R Z6995 u52 52),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z768,(R Z4552 u96 96),Z768,Z768⟩,⟨(R u93 Z1536 93),Z5375,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2508 113),(R Z6270 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7221 u52 52),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R Z7526 u54 54),(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),(R Z4803 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u45 Z1873 45),Z5637,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6608 u40 40) u52 52),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z298,(R Z4146 u96 96),(R Z7698 u108 108),Z298⟩,⟨(R u93 Z1287 93),(R Z4889 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z5750 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3042,Z6830,Z3042,Z3042⟩⟩,⟨⟨(R u76 Z542 76),Z4383,(R (R (R Z7818 u52 52) u54 54) u108 108),(R u76 Z542 76)⟩,⟨(R Z1436 u12 12),(R Z5258 u96 96),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u45 Z2333 45),Z6066,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3280 64),Z7066,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z901,(R Z4643 u103 103),Z901,Z901⟩,⟨(R u64 (R u24 Z1624 24) 64),Z5433,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u49 Z2531 49),(R Z6378 u52 52),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3506,(R (R Z7272 u52 52) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R (R Z7548 u55 55) u108 108),(R u65 Z128 65)⟩,⟨(R Z1142 u88 88),(R Z4823 u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,Z5665,Z1962,Z1962⟩,⟨Z2964,(R (R Z6660 u52 52) u55 55),Z2964,Z2964⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4206,(R (R Z7723 u54 54) u55 55),(R (R Z350 u72 72) u103 103)⟩,⟨Z1346,Z5085,Z1346,Z1346⟩,⟨Z2232,Z5801,Z2232,Z2232⟩,⟨Z3068,Z6853,Z3068,Z3068⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4492,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1476 29),(R Z5291 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),Z6136,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3339,(R Z7130 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z934,Z4684,Z934,Z934⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨(R u49 Z2591 49),(R Z6430 u54 54),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3613,(R Z7325 u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R (R Z7370 u40 40) u108 108),(R u65 Z30 65)⟩,⟨Z989,(R Z4766 u72 72),Z989,Z989⟩,⟨Z1801,(R Z5559 u103 103),Z1801,Z1801⟩,⟨(R Z2677 u120 120),Z6528,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z194,(R (R Z4006 u72 72) u96 96),Z7594,Z194⟩,⟨(R Z1199 u88 88),(R (R Z4849 u72 72) u96 96),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5714 u96 96),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2994,Z6735,Z2994,Z2994⟩⟩,⟨⟨Z466,Z4262,(R Z7760 u54 54),Z466⟩,⟨Z1381,(R Z5147 u96 96),Z1381,Z1381⟩,⟨(R Z2265 u12 12),Z5976,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3201,Z6922,Z3201,Z3201⟩⟩,⟨⟨Z715,(R Z4532 u96 96),Z715,Z715⟩,⟨(R u29 Z1503 29),Z5357,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u80 Z2476 80),Z6222,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3422,Z7179,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R Z7496 u54 54),(R u65 Z63 65)⟩,⟨Z1029,(R Z4787 u72 72),Z1029,Z1029⟩,⟨Z1850,(R Z5603 u96 96),Z1850,Z1850⟩,⟨Z2780,(R Z6570 u40 40),Z2780,Z2780⟩⟩,⟨⟨Z270,(R Z4039 u72 72),(R Z7621 u52 52),Z270⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4869 u72 72),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,(R Z5732 u96 96),Z2156,Z2156⟩,⟨Z3026,Z6795,Z3026,Z3026⟩⟩,⟨⟨Z504,Z4334,(R (R Z7787 u54 54) u55 55),Z504⟩,⟨Z1412,(R Z5224 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R Z6014 u55 55),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 Z3265 64),(R Z7004 u54 54),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4566,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1556 29),Z5387,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6280 u55 55),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7242 u52 52),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3855,(R Z7533 u52 52),(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),(R Z4808 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1920 u103 103),Z5651,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z6616 u40 40) u55 55),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z304,Z4155,Z7703,Z304⟩,⟨Z1307,(R Z4895 u72 72),Z1307,Z1307⟩,⟨Z2191,(R Z5765 u103 103),Z2191,Z2191⟩,⟨Z3046,(R Z6834 u54 54),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z546 76),Z4395,(R (R Z7824 u54 54) u108 108),(R u76 Z546 76)⟩,⟨Z1441,(R Z5262 u96 96),Z1441,Z1441⟩,⟨(R u45 Z2337 45),(R Z6078 u52 52),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R Z7088 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z907,Z4651,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5447,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3570,(R (R Z7278 u52 52) u54 54),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7554 u52 52),Z141⟩,⟨Z1146,(R Z4829 u72 72),Z1146,Z1146⟩,⟨Z1966,Z5670,Z1966,Z1966⟩,⟨Z2972,(R Z6668 u52 52),Z2972,Z2972⟩⟩,⟨⟨(R u24 Z356 24),Z4216,(R Z7734 u108 108),(R u24 Z356 24)⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨(R Z2237 u108 108),(R Z5835 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R Z6861 u40 40),Z3087,Z3087⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4510,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1486 93),Z5313,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6148 u52 52),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3355,(R Z7138 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z957,Z4703,Z957,Z957⟩,⟨Z1754,Z5478,Z1754,Z1754⟩,⟨(R u113 Z2605 113),Z6444,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,(R Z7346 u108 108),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34473 ok34473)
