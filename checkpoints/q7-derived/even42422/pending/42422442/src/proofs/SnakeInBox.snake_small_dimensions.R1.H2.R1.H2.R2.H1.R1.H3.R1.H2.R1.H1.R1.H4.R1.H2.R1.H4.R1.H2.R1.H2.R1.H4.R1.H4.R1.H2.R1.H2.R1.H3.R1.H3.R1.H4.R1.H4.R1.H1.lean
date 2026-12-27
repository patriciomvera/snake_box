import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s36204 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539285) (lf 130852286480392) (lf 155655)) (node (lf 1071961176664260774) (lf 117660629778499) (lf 7305793449980110340134) (lf 1071961176664260774)) (node (lf 123159329734856) (lf 864791194616905758) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507192090799) (lf 8265105211006091182126) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112711552835717) (lf 819740898585133084) (lf 114359611818006) (lf 112711552835717)) (node (lf 1405189058262908968) (lf 1080980466318344259) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1827019) (lf 7527082322370501181480) (lf 1827019) (lf 1827019)) (node (lf 134706483601589) (lf 900825490804768822) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 918841537642201128) (lf 1130538760359821392) (lf 10551960965571011592206)) (node (lf 680003) (lf 9150341751067296202780) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 9298275998224501112872) (lf 1925351) (lf 1925351)) (node (lf 136905708437736) (lf 1008923977160851542) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3825541159) (lf 1080971124630487086) (lf 9076437672385918910476) (lf 3825541159)) (node (lf 44535388921925) (lf 1144000075715428380) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 8855446056262632734764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 1117015860944044110) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3514795) (lf 882782497342185484) (lf 1597587)) (node (lf 12282405043) (lf 139650862661699) (lf 9076734940747651481668) (lf 12282405043)) (node (lf 12544308438262509879316) (lf 9150485867354883948574) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7584211053) (lf 819754093462863924) (lf 7584211053) (lf 7584211053))) (node (node (lf 86871016292486) (lf 1080971123422527516) (lf 891803996086911014) (lf 86871016292486)) (node (lf 2056383) (lf 1135024762163740739) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 9371765736944066543656) (lf 6241820701) (lf 6241820701)) (node (lf 2023543) (lf 1008906378532208694) (lf 2023543) (lf 2023543))) (node (node (lf 303139) (lf 819749701120606252) (lf 76969572139016) (lf 303139)) (node (lf 8412670172896167502018) (lf 783712102304301084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 8264952087519248678956) (lf 7315693637) (lf 7315693637)) (node (lf 1139548160517701820) (lf 7896125307828606435400) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 11342758052) (lf 98961281540148) (lf 9076680866765797359628) (lf 11342758052)) (node (lf 130306155323589) (lf 9372026939125384740892) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 8855247898978539700270) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 9372026969911710318676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 747682759824424974) (lf 1006706695)) (node (lf 93091568025198314593337364) (lf 954875282128011340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711868629) (lf 9150539910550412492830) (lf 16711868629) (lf 16711868629)) (node (lf 132507192107217) (lf 7896107282434980642868) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 918823944785068062) (lf 138004682096696) (lf 1204243)) (node (lf 12953559213) (lf 1117024659922944112) (lf 12953559213) (lf 12953559213)) (node (lf 6510338127) (lf 8855337967672552390696) (lf 6510338127) (lf 6510338127)) (node (lf 136905775440087) (lf 9372062982216054931510) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905424130181) (lf 1008900880973979692) (lf 936838887815544840) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 7527091322972686172188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1008911881190768684) (lf 7449944167) (lf 7449944167)) (node (lf 8523751521) (lf 9372062992111659581512) (lf 8523751521) (lf 8523751521))) (node (node (lf 1417261) (lf 107215270101046) (lf 7674728318260832927758) (lf 1417261)) (node (lf 61028197556295) (lf 864785697058684958) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 954868685796442158) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277113) (lf 9298276029010826690656) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13624254603) (lf 3416479) (lf 1130537656418992142) (lf 13624254603)) (node (lf 93696104730989123407855638) (lf 117653516173379) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867253227720) (lf 9372062969021915398174) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16577880243) (lf 8265096207105371308084) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 1134996726899245086) (lf 1130517868967493702) (lf 1269787)) (node (lf 8523341855) (lf 1144052852273938499) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 8265096200508301541416) (lf 1843423) (lf 1843423)) (node (lf 2039929) (lf 1117004870659801164) (lf 2039929) (lf 2039929))) (node (node (lf 100617059377319) (lf 819750794189783086) (lf 1107993268392067080) (lf 100617059377319)) (node (lf 15638012103) (lf 1144019868938387484) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 9298077842039919706156) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 9150593979034708475980) (lf 3178761) (lf 3178761))) (node (node (lf 1062952877763674252) (lf 1116992771199623222) (lf 7674593222366639472676) (lf 1062952877763674252)) (node (lf 62128917192783) (lf 7895990176750040891422) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167084) (lf 8265060175009817395246) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293511) (lf 16844505096) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 135250333057032) (lf 1106053)) (node (lf 8781505959233624260750) (lf 123158390112352) (lf 936856480001851448) (lf 8781505959233624260750)) (node (lf 1728595) (lf 9371765731446508404766) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 9371909855430677545006) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 918828891447050372) (lf 918823944650850332) (lf 138004682096662) (lf 918828891447050372)) (node (lf 516147) (lf 1135023662652096579) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 9150395800859894513704) (lf 2056403) (lf 2056403)) (node (lf 136905641205973) (lf 963875885588070454) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14966579343) (lf 1008913530189774888) (lf 1130538761970434152) (lf 14966579343)) (node (lf 1728707) (lf 7527046286976412385308) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 6715398563727063498796) (lf 1990891) (lf 1990891)) (node (lf 1007731) (lf 1144031965982212182) (lf 1007731) (lf 1007731))) (node (node (lf 57728185999399) (lf 1135002774548742190) (lf 1098955282677137420) (lf 57728185999399)) (node (lf 59928820162573) (lf 9371900838335818137628) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 9150666019036560490540) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440927) (lf 1135039055815114830) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3342691) (lf 1130512367516958732) (lf 1409359877)) (node (lf 16308953267) (lf 109964249645128) (lf 9002947965552190685254) (lf 16308953267)) (node (lf 1098999269653364932) (lf 8855355976573503766558) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 925807) (lf 9371765743541136310324) (lf 925807) (lf 925807))) (node (node (lf 783713206178758790) (lf 1144000075715338268) (lf 1130517866820010022) (lf 783713206178758790)) (node (lf 1400987) (lf 1080987066810892384) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 954868685393788968) (lf 15101305037) (lf 15101305037)) (node (lf 66528440148023) (lf 8265105215404137693238) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 107215270019116) (lf 738668406630367240) (lf 1368227)) (node (lf 8412670172895966150788) (lf 8855220867485170778140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 9371756731943835041836) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 9371864833728054919240) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15570641062) (lf 963869282075697204) (lf 8707800028486463782924) (lf 15570641062)) (node (lf 130306960629957) (lf 6346436652957855711262) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 864791195690647598) (lf 16040943787) (lf 16040943787)) (node (lf 3244337) (lf 8855446079352376918102) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2617368583) (lf 3195253) (lf 1130511268139532302) (lf 2617368583)) (node (lf 103366241173668) (lf 1008918479804039244) (lf 103366241173668) (lf 103366241173668)) (node (lf 1761481) (lf 8855401012569777553438) (lf 1761481) (lf 1761481)) (node (lf 132507124990184) (lf 9371846808334429126708) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 29139004465171) (lf 954852741804097566) (lf 891820486613844036) (lf 29139004465171)) (node (lf 12685058205) (lf 1135039055815114819) (lf 12685058205) (lf 12685058205)) (node (lf 8523604055) (lf 7822338313941447966760) (lf 8523604055) (lf 8523604055)) (node (lf 140204310421687) (lf 954873085050912840) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526040113757855906) (lf 1116987276527599660) (lf 936839987327189000) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 9150404801462079504412) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1144019870012129324) (lf 7449927751) (lf 7449927751)) (node (lf 8121098337) (lf 1144026463994495052) (lf 8121098337) (lf 8121098337))) (node (node (lf 7315234853) (lf 107214598160438) (lf 8781587005880947834894) (lf 7315234853)) (node (lf 100948774286038799349235726) (lf 7822194193255813709854) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 1116998272382074926) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440955) (lf 9372063014101892137072) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155085) (lf 3359103) (lf 138001997414420) (lf 1155085)) (node (lf 104465887019174) (lf 131948912164931) (lf 104465887019174) (lf 104465887019174)) (node (lf 778323) (lf 7527046293573482151976) (lf 778323) (lf 778323)) (node (lf 68727597867093) (lf 9298122882434240004148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1302683) (lf 1144001175226966046) (lf 1071965573368102982) (lf 1302683)) (node (lf 17114341567) (lf 6420178592157042720796) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 8265105207707556298792) (lf 843877) (lf 843877)) (node (lf 8121147497) (lf 117660629778510) (lf 8121147497) (lf 8121147497))) (node (node (lf 127005875314855) (lf 900815593925050414) (lf 1107994367903711240) (lf 127005875314855)) (node (lf 15638077641) (lf 9298059818845317169180) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227529) (lf 1116987273641574444) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326217) (lf 9298239989218691383372) (lf 3326217) (lf 3326217))) (node (node (lf 3154468903) (lf 1144014371850010678) (lf 1098968476816965668) (lf 3154468903)) (node (lf 5436448841) (lf 9297942726354516951070) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 9371864819434403758126) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3440973) (lf 10402332680) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 85221546557452) (lf 1597573)) (node (lf 385065) (lf 136352327729187) (lf 1099005860212703288) (lf 385065)) (node (lf 14295916691) (lf 954868684722700318) (lf 14295916691) (lf 14295916691)) (node (lf 1080995317913796782) (lf 9371954891426951331886) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1171471) (lf 107212853329948) (lf 891802896575283236) (lf 1171471)) (node (lf 1564861) (lf 1144030866671910996) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 7379517376979811090472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664461493) (lf 1135012671428460598) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15100797085) (lf 1116999921246863400) (lf 1108015261108060268) (lf 15100797085)) (node (lf 46734412128261) (lf 8855211860285916020764) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990819) (lf 8264925065921484406828) (lf 1990819) (lf 1990819)) (node (lf 2056427) (lf 1144037463540351072) (lf 2056427) (lf 2056427))) (node (node (lf 31338833158153) (lf 1144009971319988270) (lf 9002749775282748817420) (lf 31338833158153)) (node (lf 100344827885064449117683724) (lf 9298122869240100470812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789159081) (lf 9372062976718496792620) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195173) (lf 1144052852273938510) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 1130531059214909452) (lf 4630618117)) (node (lf 31339638579221) (lf 1080973874818842696) (lf 9003074071839315427408) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 963857187447881758) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7584194665) (lf 954868686199095348) (lf 7584194665) (lf 7584194665))) (node (node (lf 122889) (lf 783715955963707422) (lf 1130534359494672422) (lf 122889)) (node (lf 1548349) (lf 1117015860944044099) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 1116998271979421736) (lf 16980353237) (lf 16980353237)) (node (lf 113039213253971786519593046) (lf 9371909859828724056118) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 29140078370853) (lf 918841537910636588) (lf 936826793187459080) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 864790094971043868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241445) (lf 8855256905078282829868) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443547838) (lf 1117002666804363336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7181033515) (lf 1080962874132160564) (lf 1098956382188765198) (lf 7181033515)) (node (lf 8117504253868195217548) (lf 756691604051656734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68726792478797) (lf 8264961095818015064110) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506485) (lf 9150666042126304673878) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3309943) (lf 936833944174329870) (lf 4765048839)) (node (lf 134153036538020) (lf 1117004870861127756) (lf 134153036538020) (lf 134153036538020)) (node (lf 1843413) (lf 8855446048566051340318) (lf 1843413) (lf 1843413)) (node (lf 132506990739664) (lf 8265060178308352278580) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10182836931262867980292) (lf 1008895937332641822) (lf 1130531062973005892) (lf 10182836931262867980292)) (node (lf 16980091037) (lf 1144046259834699888) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 9150503887250951602216) (lf 8523603999) (lf 8523603999)) (node (lf 140204310192311) (lf 1117002671636545608) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368103) (lf 1135001672419401772) (lf 114354578456584) (lf 1368103)) (node (lf 57729796874309) (lf 918839887569453084) (lf 57729796874309) (lf 57729796874309)) (node (lf 6912794663) (lf 8855337969871575646252) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 9150539935839179931724) (lf 3219847) (lf 3219847))) (node (node (lf 130303739125925) (lf 963877534855512118) (lf 936838887815544852) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 9150359766565317345310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 900815588220796974) (lf 139104396091597) (lf 139104396091597)) (node (lf 3178821) (lf 138005084799003) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5167620109) (lf 3506559) (lf 138004682096660) (lf 5167620109)) (node (lf 135252682399910) (lf 138546787237955) (lf 135252682399910) (lf 135252682399910)) (node (lf 680011) (lf 6715398561528040243240) (lf 680011) (lf 680011)) (node (lf 68727329169461) (lf 9298167918430513791028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 783718705078321192) (lf 1044949473161969744) (lf 10478164980977407000588)) (node (lf 12819226783) (lf 8264852999531353325596) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 9371909852132142661672) (lf 843843) (lf 843843)) (node (lf 8121131065) (lf 138551351017550) (lf 8121131065) (lf 8121131065))) (node (node (lf 8486285992611741450374) (lf 954858789453594670) (lf 1098992666072973320) (lf 8486285992611741450374)) (node (lf 7181279307) (lf 8265060165114212745244) (lf 7181279307) (lf 7181279307)) (node (lf 108807751488355205487820840) (lf 8855392013067104190508) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326229) (lf 9372081008709192351820) (lf 3326229) (lf 3326229))) (node (node (lf 7449468943) (lf 112163072270412) (lf 8707800041680603316260) (lf 7449468943)) (node (lf 62128917192777) (lf 810734799580200990) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856700463) (lf 1116988373153202222) (lf 62129856700463) (lf 62129856700463)) (node (lf 3408207) (lf 108862053597192) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 137998104707084) (lf 1597575)) (node (lf 925737) (lf 138551351337084) (lf 9076689904751377694788) (lf 925737)) (node (lf 46734814781461) (lf 1116998271308333086) (lf 46734814781461) (lf 46734814781461)) (node (lf 1974385) (lf 9298276001523035996206) (lf 1974385) (lf 1974385))) (node (node (lf 43433863667727) (lf 1008895937198424092) (lf 1071946881670430756) (lf 43433863667727)) (node (lf 2056381) (lf 1080981571400237142) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 8264961092519480180776) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618382004) (lf 8265060179407863906358) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1843357) (lf 1144021519011135528) (lf 1130538762373087342) (lf 1843357)) (node (lf 97926681115941660810297348) (lf 6641611578635998052380) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9371729710346070769708) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527069) (lf 1135043458425127032) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7046897705) (lf 878301994975412276) (lf 891789696731381772) (lf 7046897705)) (node (lf 130305886871749) (lf 9298167905236374257692) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855486620552901755048) (lf 7527082325669036064814) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326245) (lf 9150593983432754987092) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 1130537656284774412) (lf 11074117765)) (node (lf 64325255864341) (lf 1144024264971190339) (lf 9076870070726705397868) (lf 64325255864341)) (node (lf 16577650887) (lf 1134993975838097438) (lf 16577650887) (lf 16577650887)) (node (lf 925801) (lf 1116998272784728116) (lf 925801) (lf 925801))) (node (node (lf 5435924489) (lf 819744752982736926) (lf 108859906113592) (lf 5435924489)) (node (lf 4094009373) (lf 1135030264486920288) (lf 4094009373) (lf 4094009373)) (node (lf 16980353181) (lf 900812289685913640) (lf 16980353181) (lf 16980353181)) (node (lf 136905775538359) (lf 9371954895824997842998) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 95119098552453) (lf 954870334929666092) (lf 108856348950536) (lf 95119098552453)) (node (lf 1035945575462789314) (lf 9150395794262824747036) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 918839888643194924) (lf 16443547845) (lf 16443547845)) (node (lf 8523849841) (lf 9298167929425630068808) (lf 8523849841) (lf 8523849841))) (node (node (lf 15772000427) (lf 1144013272338382900) (lf 7674593210272011567118) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 9371702681051725103134) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722466349) (lf 9371765740242601426990) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424567) (lf 9372081014206750490710) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899282953) (lf 3187075) (lf 1130531059349127182) (lf 4899282953)) (node (lf 65424767508503) (lf 1144026463994478659) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711950537) (lf 9150666011339979096094) (lf 16711950537) (lf 16711950537)) (node (lf 16577896691) (lf 1008905279020580916) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984199) (lf 1080971123556745246) (lf 1130537660042870852) (lf 47832446984199)) (node (lf 4228309023) (lf 1144050655733727352) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1008898681950814248) (lf 17114587295) (lf 17114587295)) (node (lf 9372063017957968232630) (lf 954875284074168396) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 88859811120685952419553314) (lf 1144021519279570988) (lf 891820483057057800) (lf 88859811120685952419553314)) (node (lf 114912455614661) (lf 1008911880117026844) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 7896125292435443646508) (lf 15638257831) (lf 15638257831)) (node (lf 3482023) (lf 9150548943038434689100) (lf 3482023) (lf 3482023))) (node (node (lf 130303739076749) (lf 1080963977066709046) (lf 1107976775717404694) (lf 130303739076749)) (node (lf 62127843434573) (lf 864786796570329118) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590573) (lf 9298059828740921819182) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 137998238859272) (lf 3342661) (lf 3342661)))) (node (node (node (lf 112710479093899) (lf 774708756574732316) (lf 16844783638) (lf 112710479093899)) (node (lf 66524279136297) (lf 963886874261880899) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810635) (lf 8264925063722461151272) (lf 1810635) (lf 1810635)) (node (lf 136905641320661) (lf 9372026952319524274228) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832345229) (lf 105564391890984) (lf 1071971070926241872) (lf 14832345229)) (node (lf 12953567420) (lf 9371657643955939688476) (lf 12953567420) (lf 12953567420)) (node (lf 1925349) (lf 9371954888128416448552) (lf 1925349) (lf 1925349)) (node (lf 136905775554793) (lf 1080980471687282772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2751782949) (lf 1008901980485607470) (lf 6124958620587021942796) (lf 2751782949)) (node (lf 15772262603) (lf 9371864809538799108124) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205353373736) (lf 8855401020266358947884) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375389) (lf 1117010363385823310) (lf 3375389) (lf 3375389))) (node (node (lf 131403384971407) (lf 12885540931) (lf 9076861023945032040484) (lf 131403384971407)) (node (lf 101553901350691461298487368) (lf 8855247890182446678046) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826438094895) (lf 8855392014166615818286) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 127553751547912) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 548871) (lf 3359063) (lf 138004682096648) (lf 548871)) (node (lf 1071952929991475342) (lf 117660831973462) (lf 9076861025044543668262) (lf 1071952929991475342)) (node (lf 131955422757064) (lf 819741998834958366) (lf 131955422757064) (lf 131955422757064)) (node (lf 140203907735783) (lf 8855401021365870575662) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 112711552966797) (lf 105564056289308) (lf 138002668584982) (lf 112711552966797)) (node (lf 1405189058262892584) (lf 1117009266760155220) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 2056415) (lf 7822230227550390878248) (lf 2056415) (lf 2056415)) (node (lf 139104933028069) (lf 918839889314283574) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960982613777399830) (lf 107213658636328) (lf 1130533264412213352) (lf 10551960982613777399830)) (node (lf 1614019) (lf 9297915703657241051164) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 9372062974519473537064) (lf 1990887) (lf 1990887)) (node (lf 2056315) (lf 1080981571198910550) (lf 2056315) (lf 2056315))) (node (node (lf 2751782921) (lf 1116988376039227438) (lf 738667307118788620) (lf 2751782921)) (node (lf 59928551710733) (lf 8265096193911231774748) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835915945) (lf 9150593961442522431532) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522845) (lf 1135030259721961550) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 882790748511567884) (lf 7158066364012550996100)) (node (lf 12148170899) (lf 139651064529022) (lf 9076861041537218084932) (lf 12148170899)) (node (lf 102762974726246480931749908) (lf 9298059819944828796958) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584211049) (lf 8264961099116549947444) (lf 7584211049) (lf 7584211049))) (node (node (lf 95667109314694) (lf 1116978477548462108) (lf 891803993939427366) (lf 95667109314694)) (node (lf 1466539) (lf 1135024766928781398) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 900825489865244712) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511283) (lf 1116992771199713334) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 319523) (lf 878301994438541356) (lf 936825693675814920) (lf 319523)) (node (lf 7822338331541218279556) (lf 7822203199355556839452) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8855247897879028072492) (lf 7315693605) (lf 7315693605)) (node (lf 9335178535360133824700) (lf 8265060189303468556360) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127554691580068) (lf 107214463942708) (lf 7674737324360576057356) (lf 127554691580068)) (node (lf 114912724033677) (lf 9298275991627431346204) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 9150395804158429397038) (lf 16040960235) (lf 16040960235)) (node (lf 3326247) (lf 9298276022413756923988) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 85221681070094) (lf 1543577607)) (node (lf 93091568025196665124454420) (lf 954875276826345539) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761493) (lf 9298113863140357341214) (lf 1761493) (lf 1761493)) (node (lf 132507192074449) (lf 8265042163909842763828) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1543675923) (lf 918821190502998046) (lf 138005084799032) (lf 1543675923)) (node (lf 12953559197) (lf 1117024657037197379) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 9150485872852442087464) (lf 8523620447) (lf 8523620447)) (node (lf 136905775440055) (lf 9372080996614564446262) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517413499013) (lf 1008913530458210348) (lf 1098968476816801800) (lf 99517413499013)) (node (lf 1646665) (lf 819740899323330588) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1080969475228827692) (lf 7986815079) (lf 7986815079)) (node (lf 8389599345) (lf 9372081006510169096264) (lf 8389599345) (lf 8389599345))) (node (node (lf 3020251173) (lf 900827140072210486) (lf 9076680867865308987406) (lf 3020251173)) (node (lf 61029271330887) (lf 7379472335485979164702) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507057873101) (lf 963875885051199534) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309881) (lf 9372063005305799114848) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11476787339) (lf 3441021) (lf 16844505108) (lf 11476787339)) (node (lf 93696104730988573316399126) (lf 117660831105102) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 9372080983420424912926) (lf 778333) (lf 778333)) (node (lf 9224480056519836713138) (lf 8265105214304626065460) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 237595) (lf 1134993975838007326) (lf 1044943973456347206) (lf 237595)) (node (lf 12953575607) (lf 1144052856904466556) (lf 12953575607) (lf 12953575607)) (node (lf 1843421) (lf 8855392010868080934952) (lf 1843421) (lf 1843421)) (node (lf 8121147509) (lf 1135019269169315916) (lf 8121147509) (lf 8121147509))) (node (node (lf 96218610196615) (lf 105564794544174) (lf 936857579513495560) (lf 96218610196615)) (node (lf 14027399365) (lf 7527172387765978988572) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 9371864818334892130348) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 9298167931624653324364) (lf 3211529) (lf 3211529))) (node (node (lf 8707709974640019669132) (lf 1116999922186387510) (lf 8560036937906308562980) (lf 8707709974640019669132)) (node (lf 6510223439) (lf 8264925058224903012382) (lf 6510223439) (lf 6510223439)) (node (lf 8855504637150434525356) (lf 8855355985369596788782) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3342663) (lf 90170355646472) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 138005219033096) (lf 1138821)) (node (lf 3154485289) (lf 131954281570416) (lf 1098986069003108408) (lf 3154485289)) (node (lf 5839167571) (lf 900825489194156062) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 8855446057362144362542) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828892453707914) (lf 918820090991370268) (lf 138005219033110) (lf 918828892453707914)) (node (lf 1007679) (lf 1135023667417153620) (lf 1007679) (lf 1007679)) (node (lf 1728667) (lf 9297969753449839362088) (lf 1728667) (lf 1728667)) (node (lf 136905641205941) (lf 1008911881861857334) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 999903581552459918) (lf 1080956280485314600) (lf 1130534364192292972) (lf 999903581552459918)) (node (lf 1613893) (lf 774704903049543708) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 864786797509853228) (lf 1925315) (lf 1925315)) (node (lf 2072827) (lf 1080987068757049440) (lf 2072827) (lf 2072827))) (node (node (lf 57727112241161) (lf 1135002771931029550) (lf 7231862344203410636812) (lf 57727112241161)) (node (lf 59928551661581) (lf 8265105201110486532124) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 9298239971626505338924) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473695) (lf 1144046255204073550) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483101701) (lf 3178857) (lf 936825693675937804) (lf 2483101701)) (node (lf 16308920467) (lf 954873085252239432) (lf 9076734941847163109446) (lf 16308920467)) (node (lf 1761367) (lf 9150503881753393463326) (lf 1761367) (lf 1761367)) (node (lf 7584211025) (lf 900825490670551092) (lf 7584211025) (lf 7584211025))) (node (node (lf 1006739465) (lf 1144021518205829148) (lf 1130531060959739942) (lf 1006739465)) (node (lf 2056363) (lf 1080987063388209219) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 963875884648546344) (lf 16980386013) (lf 16980386013)) (node (lf 69826975260727) (lf 8855401025763917086774) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1400995) (lf 900827139401121836) (lf 747675606019325960) (lf 1400995)) (node (lf 1630279) (lf 9150368772665060474908) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 864791195556429868) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388959) (lf 963880277192065096) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15570641060) (lf 1008905283517022260) (lf 9076734909961325903884) (lf 15570641060)) (node (lf 121509793800333) (lf 6420223629252828135454) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 7527091332868290822190) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375413) (lf 9150593984532266614870) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3277173) (lf 891797947900542990) (lf 4764852231)) (node (lf 1098981675319574692) (lf 1080976068271767619) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040023) (lf 9150548917749667250206) (lf 2040023) (lf 2040023)) (node (lf 1085498367919587536) (lf 918833285265195060) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 46731190509587) (lf 954849988058832926) (lf 1130512371275055172) (lf 46731190509587)) (node (lf 16980091061) (lf 1135039060579942512) (lf 16980091061) (lf 16980091061)) (node (lf 6376054815) (lf 7896125290236420390952) (lf 6376054815) (lf 6376054815)) (node (lf 135805995245751) (lf 963880284305670216) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412490009117514285188) (lf 1116987273641484332) (lf 1044926379994693640) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 9297978754052024352796) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 7527172396562072010796) (lf 7449927719) (lf 7449927719)) (node (lf 1729451534465302640) (lf 7896161338824648720460) (lf 1729451534465302640) (lf 1729451534465302640))) (node (node (lf 7315234829) (lf 954863187500105782) (lf 9002947934765865107470) (lf 7315234829)) (node (lf 100949364581849158054887438) (lf 7895981169550786134046) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104396091621) (lf 1135012670891589678) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506491) (lf 9372081028500401651824) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1946263563) (lf 3383707) (lf 138002668584980) (lf 1946263563)) (node (lf 1107989974220161190) (lf 131954482479182) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778315) (lf 774711500119310376) (lf 778315) (lf 778315)) (node (lf 68727597867061) (lf 9371909858729212428340) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 1130534361642156102) (lf 1269907)) (node (lf 12819292335) (lf 864778000342958108) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 8855401018067335692328) (lf 876645) (lf 876645)) (node (lf 8121147449) (lf 123158187999310) (lf 8121147449) (lf 8121147449))) (node (node (lf 100617059360903) (lf 900827139535339566) (lf 1044949469739221000) (lf 100617059360903)) (node (lf 1044949476249747652) (lf 9371846795140289593372) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738633) (lf 1135001672419491884) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457297) (lf 9372026965513663807564) (lf 3457297) (lf 3457297))) (node (node (lf 7449468971) (lf 1144021519950659638) (lf 7674728330355460833316) (lf 7449468971)) (node (lf 62128917192781) (lf 9371729702649489375262) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 963865983540903982) (lf 1957999) (lf 1957999)) (node (lf 3457357) (lf 16844783624) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 76974068498444) (lf 1138823)) (node (lf 925743) (lf 136352328081528) (lf 1108015258624950328) (lf 925743)) (node (lf 16309215443) (lf 963875883977457694) (lf 16309215443) (lf 16309215443)) (node (lf 1144046262788374702) (lf 9150666020136072118318) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 3154370575) (lf 954852741669879836) (lf 891802894427799588) (lf 3154370575)) (node (lf 1548467) (lf 1008923970718318659) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 7527091329569755938856) (lf 1810525) (lf 1810525)) (node (lf 139104664330421) (lf 1144019870683217974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1581215) (lf 1134999476013858856) (lf 1108015258960576620) (lf 1581215)) (node (lf 97926681115943860034904130) (lf 9150359765465805717532) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 8855220876281263800364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2072701) (lf 1117024661869101168) (lf 2072701) (lf 2072701))) (node (node (lf 57728185999397) (lf 1144021519413788718) (lf 7231871351402665394188) (lf 57728185999397)) (node (lf 100344827939109294114947084) (lf 9371909845535072895004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835670185) (lf 9372080991117006307372) (lf 136904835670185) (lf 136904835670185)) (node (lf 3227941) (lf 8855401042256591503444) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 1130533258238197772) (lf 2483200005)) (node (lf 64324987412517) (lf 1117002671837872200) (lf 9076861048134287851600) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 1008893184392675358) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 925805) (lf 963875885453852724) (lf 925805) (lf 925805))) (node (node (lf 5435940873) (lf 878297595452440606) (lf 1130537658029604902) (lf 5435940873)) (node (lf 4094074925) (lf 1117015865977405536) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 1135012670488936488) (lf 14832803997) (lf 14832803997)) (node (lf 113038991888536552793096246) (lf 8855446061760190873654) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274378863047984037892) (lf 107213927071788) (lf 1098956382188716040) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 7527082315773431414812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 9150404810258172526636) (lf 16443613413) (lf 16443613413)) (node (lf 1148555359906676926) (lf 1135017065582280776) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 90068884478223274941366282) (lf 1116991674574110772) (lf 78069083848718) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 8264898036627138740254) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 8855256906177794457646) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522869) (lf 9298239994716249522262) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11208351879) (lf 3342711) (lf 936826796073680910) (lf 11208351879)) (node (lf 1499191) (lf 1135019264605519939) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 9150593953745941037086) (lf 16711852233) (lf 16711852233)) (node (lf 1990771) (lf 8855355988668131672116) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645083369476) (lf 1008893184392585246) (lf 1130533261996294212) (lf 10182981059645083369476)) (node (lf 9298023808193998979228) (lf 1135043456478969976) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 9298077839840896450600) (lf 17114603743) (lf 17114603743)) (node (lf 135805189939383) (lf 1135017070146060360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 30239724216359) (lf 1135014320024813612) (lf 127550328602632) (lf 30239724216359)) (node (lf 44535120437257) (lf 105563585888284) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 9298059827641410191404) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 9298113888429124780108) (lf 3293443) (lf 3293443))) (node (node (lf 130303739125901) (lf 1008906383028650038) (lf 1108015258624950292) (lf 130303739125901)) (node (lf 1712209) (lf 9297933719155262193694) (lf 1712209) (lf 1712209)) (node (lf 139104396091565) (lf 8265042160611307880494) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195205) (lf 85221546491912) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5167751181) (lf 3244417) (lf 138005084798996) (lf 5167751181)) (node (lf 1107989974220161190) (lf 138551552344142) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608356753915930) (lf 864786797241417768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 112434676557187077582389332) (lf 9371954894725486215220) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10478164998020038606868) (lf 878297596123529256) (lf 1130531063778312272) (lf 10478164998020038606868)) (node (lf 17114325167) (lf 8855148809891132719132) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 8855446054063609479208) (lf 942147) (lf 942147)) (node (lf 66528306077753) (lf 139650862661710) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8486322021408760414342) (lf 954870335063883822) (lf 1107999865461932040) (lf 8486322021408760414342)) (node (lf 5167996939) (lf 8855355975473992138780) (lf 5167996939) (lf 5167996939)) (node (lf 108807456308923179341512744) (lf 9298113870836938735660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162391) (lf 1080980466318344270) (lf 3162391) (lf 3162391))) (node (node (lf 61026049810471) (lf 112163071557699) (lf 8781587017975575740452) (lf 61026049810471)) (node (lf 6510223433) (lf 7822230222052832739358) (lf 6510223433) (lf 6510223433)) (node (lf 61030076637231) (lf 1135002771931119662) (lf 61030076637231) (lf 61030076637231)) (node (lf 3440975) (lf 138001997414408) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 747682759690207244) (lf 1204363)) (node (lf 1369155862459154472) (lf 138551351017539) (lf 8560226106682844512324) (lf 1369155862459154472)) (node (lf 64327135043605) (lf 1135012669817847838) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856946281) (lf 9372062977818008420398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 1008892084880957468) (lf 137999849816102) (lf 96217938911371)) (node (lf 1564851) (lf 1117010366271782998) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 8855256902879259574312) (lf 6510321693) (lf 6510321693)) (node (lf 9150688575524852891828) (lf 8855355989767643299894) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15101075613) (lf 783720904101576748) (lf 1130538762775740532) (lf 15101075613)) (node (lf 117111747322053) (lf 6715398554930970476572) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 864790096044785708) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 1144050657679884408) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7046766601) (lf 105565196410932) (lf 936825693676175372) (lf 7046766601)) (node (lf 112713566560397) (lf 9371954881531346681884) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150634525732254580904) (lf 810743595673223214) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162407) (lf 9298167936022699835476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 1130538755796418572) (lf 13221601413)) (node (lf 64324987297813) (lf 1144024269602144328) (lf 9076897092324469669996) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 1144001175227056158) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7584161873) (lf 1135012671294242868) (lf 7584161873) (lf 7584161873))) (node (node (lf 663565) (lf 105563720015902) (lf 138001997414456) (lf 663565)) (node (lf 8389107757) (lf 1144037461594194016) (lf 8389107757) (lf 8389107757)) (node (lf 9298167940976408625308) (lf 7822320299542938452008) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204444672231) (lf 9298239977124063477814) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905692598437) (lf 963864884029186092) (lf 114354578178056) (lf 125905692598437)) (node (lf 963880284776317062) (lf 9297969746852769595420) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 105564659630124) (lf 16443547813) (lf 16443547813)) (node (lf 8523849825) (lf 9371954905720602493000) (lf 8523849825) (lf 8523849825))) (node (node (lf 11745452171) (lf 1144013269854871604) (lf 936826793187803150) (lf 11745452171)) (node (lf 61028331806791) (lf 6420241643651337650206) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792233005) (lf 900825490267897902) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522871) (lf 9150666047623862812768) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740205152082650513412) (lf 3219847) (lf 1130533258372415502) (lf 9740205152082650513412)) (node (lf 65424633159703) (lf 1144026468625399884) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843401) (lf 9298239963929923944478) (lf 1843401) (lf 1843401)) (node (lf 16443662547) (lf 1080962874132250676) (lf 16443662547) (lf 16443662547))) (node (node (lf 10256632915856606773254) (lf 1116982328389730334) (lf 1107993270875504708) (lf 10256632915856606773254)) (node (lf 8523341879) (lf 1144050653250650179) (lf 8523341879) (lf 8523341879)) (node (lf 1144037465621446814) (lf 1116985074618318888) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9150697582724241866934) (lf 963882483328925772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88859811084653856798556166) (lf 810743601377476654) (lf 936856480001851400) (lf 88859811084653856798556166)) (node (lf 13490512069) (lf 1080969474155085852) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 8265060173910305767468) (lf 16577847527) (lf 16577847527)) (node (lf 3514795) (lf 9298122895628379537484) (lf 3514795) (lf 3514795))) (node (node (lf 846771849111306380) (lf 1080963973643788342) (lf 134148203675670) (lf 846771849111306380)) (node (lf 5436465229) (lf 7379481342685233922078) (lf 5436465229) (lf 5436465229)) (node (lf 130307497500845) (lf 9371846805035894243374) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162439) (lf 10402037768) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112711552835723) (lf 774704902311346204) (lf 107762541953046) (lf 112711552835723)) (node (lf 66524279119913) (lf 1008922875703066708) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056413) (lf 9371729708147047514152) (lf 2056413) (lf 2056413)) (node (lf 136905641320629) (lf 9298276004821570879540) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 990895282651873420) (lf 107215269986344) (lf 1130534362313244752) (lf 990895282651873420)) (node (lf 565315) (lf 6420223628153316507676) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 9150666016837537234984) (lf 1990885) (lf 1990885)) (node (lf 16712130805) (lf 1117009268706312276) (lf 16712130805) (lf 16712130805))) (node (node (lf 31338833174565) (lf 1008913530592428078) (lf 639588116658765836) (lf 31338833174565)) (node (lf 13758980235) (lf 1008892084881047580) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 9150548925446248644652) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 1135024762163740750) (lf 3391773) (lf 3391773))) (node (node (lf 105015105872015) (lf 13087801422) (lf 9076897052742051069988) (lf 105015105872015)) (node (lf 132505178579145) (lf 9150395795362336374814) (lf 132505178579145) (lf 132505178579145)) (node (lf 110621361578709332567834670) (lf 9150539919346505515054) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3391829) (lf 138004279394312) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286739) (lf 3408215) (lf 134150821412872) (lf 286739)) (node (lf 1071961176664260750) (lf 123158188548192) (lf 9076897053841562697766) (lf 1071961176664260750)) (node (lf 131956429430988) (lf 8264961087021922041886) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 9150548926545760272430) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774704907278172292) (lf 105563585798172) (lf 138004279394326) (lf 774704907278172292)) (node (lf 499763) (lf 1117009263874179139) (lf 499763) (lf 499763)) (node (lf 1826971) (lf 8264952085320225423400) (lf 1826971) (lf 1826971)) (node (lf 139104933028053) (lf 105565330718774) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10551960982613777399822) (lf 954870334661230632) (lf 1130534363923857512) (lf 10551960982613777399822)) (node (lf 1630403) (lf 9371702679952213475356) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9372080988917983051816) (lf 1892547) (lf 1892547)) (node (lf 1024123) (lf 1117010368217940054) (lf 1024123) (lf 1024123))) (node (node (lf 7046766631) (lf 1116988373153112110) (lf 76969572204556) (lf 7046766631)) (node (lf 59928820162629) (lf 8855392004271011168284) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803301) (lf 9298167914032467279916) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359007) (lf 1144037459110920270) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3195235) (lf 1130511268005314572) (lf 1089541)) (node (lf 16308936883) (lf 918844288233209928) (lf 8560226107782356140102) (lf 16308936883)) (node (lf 12544308438262509764628) (lf 9371846796239801221150) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 62129856913489) (lf 9150404814656219037748) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95668115988618) (lf 1134992876326379548) (lf 1130512369261789222) (lf 95668115988618)) (node (lf 1466523) (lf 1144031961552699459) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 918839888374759464) (lf 6241755165) (lf 6241755165)) (node (lf 69827109511255) (lf 1135007169977630774) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 352291) (lf 105564660326444) (lf 1098955282677071880) (lf 352291)) (node (lf 8412634141899923931268) (lf 7895990175650529263644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9150395803058917769260) (lf 7852564549) (lf 7852564549)) (node (lf 2089087) (lf 8855355999663247949896) (lf 2089087) (lf 2089087))) (node (node (lf 127554691580068) (lf 954862087988478004) (lf 9002902897670079692812) (lf 127554691580068)) (node (lf 130306960662733) (lf 9372062967922403770396) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726091) (lf 9297969756748374245422) (lf 15906726091) (lf 15906726091)) (node (lf 3326251) (lf 9372062998708729348180) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3359091) (lf 137998239203342) (lf 2617319431)) (node (lf 93091568025198314593222676) (lf 963882476215304259) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843415) (lf 9371900839435329765406) (lf 1843415) (lf 1843415)) (node (lf 132507057856721) (lf 9150485879449511854132) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161436819) (lf 86866653634590) (lf 138005219033144) (lf 14161436819)) (node (lf 16980123837) (lf 1117024662070427760) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 9298059825442386935848) (lf 6510338079) (lf 6510338079)) (node (lf 136905775308983) (lf 918844288031883336) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229502117) (lf 1080958476085649452) (lf 91263223513096) (lf 125906229502117)) (node (lf 44535120453701) (lf 8264961085922410414108) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 1116998272247857196) (lf 7047274567) (lf 7047274567)) (node (lf 8389599329) (lf 1080976068271784012) (lf 8389599329) (lf 8389599329))) (node (node (lf 7315234859) (lf 918834390481076278) (lf 7674737325460087685134) (lf 7315234859)) (node (lf 61028197523471) (lf 7527046288075924013086) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873069) (lf 1008911881324986414) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359035) (lf 9372081019704308629600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13624270987) (lf 3506557) (lf 16844783636) (lf 13624270987)) (node (lf 135801968418983) (lf 123151745400899) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 864785697729773608) (lf 761939) (lf 761939)) (node (lf 2007157) (lf 8855401024664405458996) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 1135014319085289502) (lf 1130531063107223622) (lf 253979)) (node (lf 12953575599) (lf 6198817663272125448220) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 9150539916047970631720) (lf 15101305041) (lf 15101305041)) (node (lf 66528440393833) (lf 1144026468424073292) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 127005338443943) (lf 105564793757742) (lf 1044943972181000200) (lf 127005338443943)) (node (lf 128107132035269) (lf 8265042150715703230492) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 963864884029276204) (lf 15503777959) (lf 15503777959)) (node (lf 3260681) (lf 9371954907919625748556) (lf 3260681) (lf 3260681))) (node (node (lf 1062952877763625100) (lf 1135007172595253302) (lf 936838887815708708) (lf 1062952877763625100)) (node (lf 7583965263) (lf 8855220868584682405918) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368015970476) (lf 9150503890549486485550) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3375437) (lf 91269867290632) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 698136016963354636) (lf 1204357)) (node (lf 385069) (lf 131954281152579) (lf 936857579513495608) (lf 385069)) (node (lf 14430150867) (lf 918839887703670814) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 9150593962542034059310) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 7527046286980775231620) (lf 918841536836894748) (lf 90170355810340) (lf 7527046286980775231620)) (node (lf 417835) (lf 1144030864524427348) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 9371756729744811786280) (lf 2056395) (lf 2056395)) (node (lf 136905641074869) (lf 1080969475899916342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302685) (lf 1080971124227833896) (lf 1130537662727225452) (lf 1302685)) (node (lf 46734412161093) (lf 7895981168451274506268) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 783720898397323308) (lf 1925283) (lf 1925283)) (node (lf 2089211) (lf 1117015865776078944) (lf 2089211) (lf 2089211))) (node (node (lf 3825541157) (lf 1135014320159031342) (lf 7305649320498383061004) (lf 3825541157)) (node (lf 100344827939109294114947140) (lf 8855401011470265925660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905372803273) (lf 9372026947921477763116) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490079) (lf 1135043453861691470) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3211625) (lf 936833944040112140) (lf 4630585349)) (node (lf 8929043885775664726162) (lf 963880284506996808) (lf 9076861042636729712710) (lf 8929043885775664726162)) (node (lf 47834326425623) (lf 9298077834343338311710) (lf 47834326425623) (lf 47834326425623)) (node (lf 7584194665) (lf 918839889180065844) (lf 7584194665) (lf 7584194665))) (node (node (lf 122893) (lf 878294296917508126) (lf 1130533259983028262) (lf 122893)) (node (lf 2056347) (lf 1080987068958376032) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 1008911880922333224) (lf 15101304989) (lf 15101304989)) (node (lf 65428660084791) (lf 9150548930943806783542) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1466531) (lf 918828892922937388) (lf 78069083783176) (lf 1466531)) (node (lf 47834058006599) (lf 9297942725255005323292) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 819749695416352812) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 1008916274136858696) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1400875) (lf 1008905279020490804) (lf 9076842996352382992396) (lf 1400875)) (node (lf 130305886822541) (lf 864783498035396638) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 819750794927980590) (lf 1941613) (lf 1941613)) (node (lf 3391797) (lf 9298167937122211463254) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 1130512367651176462) (lf 2617434119)) (node (lf 134153036538034) (lf 1080976073842098252) (lf 134153036538034) (lf 134153036538034)) (node (lf 15101239497) (lf 9298122870339612098590) (lf 15101239497) (lf 15101239497)) (node (lf 132507124990160) (lf 7822338320538517733428) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 46732801122323) (lf 963857187447791646) (lf 936856485035114564) (lf 46732801122323)) (node (lf 12684992669) (lf 1144046257687216240) (lf 12684992669) (lf 12684992669)) (node (lf 8523604047) (lf 8265060171711282511912) (lf 8523604047) (lf 8523604047)) (node (lf 140204310323415) (lf 1008916280579457096) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8412526037914533249156) (lf 1116999921515298860) (lf 1098969576328445960) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 9371765730346996776988) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 7896107278036934131756) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 8265096220299510841420) (lf 3187075) (lf 3187075))) (node (node (lf 59926403915789) (lf 954863182198366262) (lf 9076734911060837531662) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 8264916051025648255006) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 1144019870146347054) (lf 132507057823949) (lf 132507057823949)) (node (lf 3350935) (lf 9372081032898448162936) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1946263557) (lf 3408255) (lf 138004279394324) (lf 1946263557)) (node (lf 135252682399922) (lf 136347495546947) (lf 135252682399922) (lf 135252682399922)) (node (lf 1007711) (lf 7895981175048344272936) (lf 1007711) (lf 1007711)) (node (lf 66528305913909) (lf 8855446060660679245876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269899) (lf 774711505823563816) (lf 1130537660177088582) (lf 1269899)) (node (lf 12819292319) (lf 7526983236581629083676) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9150548923247225389096) (lf 942181) (lf 942181)) (node (lf 66528440295481) (lf 131954281152590) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 127005875364007) (lf 918829992434565166) (lf 1062963868517138440) (lf 127005875364007)) (node (lf 1663051) (lf 7822338307344378200092) (lf 1663051) (lf 1663051)) (node (lf 57731139051561) (lf 1144008871808450604) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195157) (lf 9298276018015710412876) (lf 3195157) (lf 3195157))) (node (node (lf 3154436111) (lf 109964048269379) (lf 7674737337554715590692) (lf 3154436111)) (node (lf 6510223437) (lf 864790095105261598) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574799) (lf 1008901980485697582) (lf 69826572574799) (lf 69826572574799)) (node (lf 3539277) (lf 107762541953032) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 137998104690700) (lf 1204359)) (node (lf 368681) (lf 136352327729219) (lf 7674737355146901635140) (lf 368681)) (node (lf 8929188018558074372242) (lf 1008911880251244574) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1144046262788341934) (lf 9298239972726016966702) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5301854223) (lf 954848888547205148) (lf 936838892849070116) (lf 5301854223)) (node (lf 1548459) (lf 1008923977362178134) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 7822239234749645635624) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513108) (lf 8265042165009354391606) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1843359) (lf 1135014319756378152) (lf 1130538762238869612) (lf 1843359)) (node (lf 97926090784102505085681668) (lf 9297933718055750565916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 9150368781461153497132) (lf 1876069) (lf 1876069)) (node (lf 8389566573) (lf 1135039060378615920) (lf 8389566573) (lf 8389566573))) (node (node (lf 57727112224777) (lf 819754099167117364) (lf 8560036924712169029644) (lf 57727112224777)) (node (lf 100344827939107644646129676) (lf 8855446047466539712540) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150666052579048063176) (lf 6715425586424339398702) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260709) (lf 9371909876321398472788) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 1130534357749841932) (lf 4630683653)) (node (lf 31339638464533) (lf 1135017065582231619) (lf 9076870055333542608976) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 1080950779504345118) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7584194641) (lf 1008911881727639604) (lf 7584194641) (lf 7584194641))) (node (node (lf 663567) (lf 810737553727979550) (lf 1130538757541249062) (lf 663567)) (node (lf 4094074909) (lf 1135030262339436640) (lf 4094074909) (lf 4094074909)) (node (lf 16980353229) (lf 1144019869743693864) (lf 16980353229) (lf 16980353229)) (node (lf 140204444672243) (lf 9150593966940080570422) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414891845003001860) (lf 954857689941966892) (lf 134148203380744) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 8264952078723155656732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 9297978762848117375020) (lf 15906676933) (lf 15906676933)) (node (lf 9408965512754617893054) (lf 1144024264971239496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745468587) (lf 1116991671687995444) (lf 7674584203072756809742) (lf 11745468587)) (node (lf 8707854109071898132620) (lf 9150341752166807830558) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930637) (lf 9150404811357684154414) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359031) (lf 9372026971011221946454) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 1130517865209397262) (lf 13355835527)) (node (lf 31339772698647) (lf 1135019269370642508) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745097) (lf 9298167906335885885470) (lf 1745097) (lf 1745097)) (node (lf 7986913395) (lf 9150503893848021368884) (lf 7986913395) (lf 7986913395))) (node (node (lf 47830836371475) (lf 1008913529518686238) (lf 1071964473856475204) (lf 47830836371475)) (node (lf 1564735) (lf 1135043453861691459) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 9371864816135868874792) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968363734) (lf 1144024269400817736) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724199943) (lf 1144008874291871788) (lf 129749620293640) (lf 30239724199943)) (node (lf 57729259970569) (lf 954868684588482588) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 9371846803936382615596) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 9371900864724097204300) (lf 3350935) (lf 3350935))) (node (node (lf 103915460010125) (lf 1008906378532118582) (lf 936838887815544854) (lf 103915460010125)) (node (lf 44535523156041) (lf 9371720695450234617886) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057627309) (lf 8855337970971087274030) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260741) (lf 137998104625160) (lf 3260741) (lf 3260741)))) (node (node (node (lf 42334217805837) (lf 734173611149213724) (lf 138005219033108) (lf 42334217805837)) (node (lf 31339772813353) (lf 139646433083459) (lf 31339772813353) (lf 31339772813353)) (node (lf 1827037) (lf 7379481348182792060968) (lf 1827037) (lf 1827037)) (node (lf 112434528969722038816768052) (lf 9150666023434607001652) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10478164998020038606860) (lf 819747502097350696) (lf 1062963871671484496) (lf 10478164998020038606860)) (node (lf 17114325151) (lf 9150296715071022415900) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 9150593959243499175976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121032761) (lf 963886881375436884) (lf 8121032761) (lf 8121032761))) (node (node (lf 8486322024707295297670) (lf 963865983540813870) (lf 1099005860212703240) (lf 8486322024707295297670)) (node (lf 7181295691) (lf 9150503880653881835548) (lf 7181295691) (lf 7181295691)) (node (lf 108807751456828358694338600) (lf 9371900847131911159852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3277079) (lf 1008923970718318670) (lf 3277079) (lf 3277079))) (node (node (lf 61026049777679) (lf 112163273834572) (lf 9002947946860493013028) (lf 61026049777679)) (node (lf 7583965257) (lf 7896017198347805163550) (lf 7583965257) (lf 7583965257)) (node (lf 69826438291503) (lf 1144009971320078382) (lf 69826438291503) (lf 69826438291503)) (node (lf 3457359) (lf 114359611817992) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 85221546852364) (lf 1335435)) (node (lf 1466419) (lf 138551552901244) (lf 8707800059272789360708) (lf 1466419)) (node (lf 12544308438262509879364) (lf 1144019869072605214) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 9372080992216517935150) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 1008913529384468508) (lf 882796796832153638) (lf 96217938911367)) (node (lf 1564843) (lf 1117010363385823299) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9150404808059149271080) (lf 6241820749) (lf 6241820749)) (node (lf 9298262528114529304756) (lf 9298077847537477845046) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1843393) (lf 878297596391964716) (lf 639588113840177160) (lf 1843393)) (node (lf 125907840344261) (lf 864786796436111388) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 7527082324569524437036) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 1144052856703139964) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 57728185999369) (lf 107215270084660) (lf 1098955282677432332) (lf 57728185999369)) (node (lf 130305886871693) (lf 9150666010240467468316) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579047833768) (lf 7896017207143898185774) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211559) (lf 9371954912317672259668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 85221680775182) (lf 13221798021)) (node (lf 93089501971846011145191444) (lf 112155421147203) (lf 9076897093423981297774) (lf 93089501971846011145191444)) (node (lf 15101255893) (lf 8265096195010743402526) (lf 15101255893) (lf 15101255893)) (node (lf 925777) (lf 1144019870549000244) (lf 925777) (lf 925777))) (node (node (lf 663561) (lf 107215269904414) (lf 138002668585016) (lf 663561)) (node (lf 8389107741) (lf 1144037459110920259) (lf 8389107741) (lf 8389107741)) (node (lf 1826911) (lf 7896107275837910876200) (lf 1826911) (lf 1826911)) (node (lf 140204444672215) (lf 9372026953419035902006) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517145063557) (lf 1008900880973791267) (lf 747687700647411720) (lf 99517145063557)) (node (lf 1035937878814244998) (lf 9371756723147742019612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 954868685662224428) (lf 15369543845) (lf 15369543845)) (node (lf 8523817073) (lf 9372026963314640552008) (lf 8523817073) (lf 8523817073))) (node (node (lf 15772016811) (lf 1144021519816441908) (lf 1098956382189060110) (lf 15772016811)) (node (lf 44535523106831) (lf 6641602572536254922782) (lf 44535523106831) (lf 44535523106831)) (node (lf 110016824881924623630630988) (lf 918839888777412654) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178809) (lf 9298240000213807661152) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1138699) (lf 3375485) (lf 1071941932995690510) (lf 1138699)) (node (lf 93694038668630720082395158) (lf 116553870327875) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040033) (lf 9372026940224896368670) (lf 2040033) (lf 2040033)) (node (lf 16443662515) (lf 1135006070466002996) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 1116979577060089886) (lf 1130538759554515012) (lf 10256777031044682629126)) (node (lf 4228243487) (lf 1144050657881211000) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1134999473396236328) (lf 1843297) (lf 1843297)) (node (lf 9372063017957162926262) (lf 1008918479602712652) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88859811120682653817520134) (lf 810743594935025710) (lf 1044942872669356040) (lf 88859811120682653817520134)) (node (lf 14027399367) (lf 1116998271174115356) (lf 14027399367) (lf 14027399367)) (node (lf 16040911047) (lf 8855355984270085161004) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 9371909871923351961676) (lf 3547567) (lf 3547567))) (node (node (lf 1062952877763674276) (lf 1080971125167358006) (lf 1108015258624950294) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 7527055295275178770462) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127393965) (lf 7822338317239982850094) (lf 139104127393965) (lf 139104127393965)) (node (lf 3227975) (lf 16844488712) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293049477) (lf 783715955829489692) (lf 138001863180310) (lf 95118293049477)) (node (lf 1405154423445291048) (lf 1008922871206674499) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810587) (lf 864790095776350248) (lf 1810587) (lf 1810587)) (node (lf 139104664576213) (lf 9372062981116543303732) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302559) (lf 900827139132686376) (lf 1130537660848177232) (lf 1302559)) (node (lf 581699) (lf 864783497901178908) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 9298239969427482083368) (lf 1876163) (lf 1876163)) (node (lf 16712130793) (lf 1135023667215827028) (lf 16712130793) (lf 16712130793))) (node (node (lf 22542605918217) (lf 1080959579020197934) (lf 7305550241306580729868) (lf 22542605918217)) (node (lf 1053954476615417994) (lf 1080949679992717340) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789404873) (lf 9298122878036193493036) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440925) (lf 1144031961552699470) (lf 3440925) (lf 3440925))) (node (node (lf 131403384938639) (lf 116561118134339) (lf 936839987327336486) (lf 131403384938639)) (node (lf 132506252353741) (lf 9297969747952281223198) (lf 132506252353741) (lf 132506252353741)) (node (lf 110620845065368920025317422) (lf 9298113871936450363438) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424597) (lf 129752774836232) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 138005084798984) (lf 77978150488493595035746308)) (node (lf 1071961176664227982) (lf 123158187999299) (lf 891820483057057848) (lf 1071961176664227982)) (node (lf 131956429430984) (lf 9297978755151535980574) (lf 131956429430984) (lf 131956429430984)) (node (lf 140203907735727) (lf 9298122879135705120814) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 918820095354028164) (lf 107215269888028) (lf 138004547862550) (lf 918820095354028164)) (node (lf 1007677) (lf 1135023665269669972) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 8855247895680004816936) (lf 1728715) (lf 1728715)) (node (lf 139104933028021) (lf 954868686333313078) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572064459407374) (lf 1008898686447255592) (lf 1130537662458789992) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 864785696924467228) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 6641611587432091074604) (lf 1892515) (lf 1892515)) (node (lf 1040507) (lf 1135024766727454806) (lf 1040507) (lf 1040507))) (node (node (lf 31338833174537) (lf 1116999921649516590) (lf 936825693675880460) (lf 31338833174537)) (node (lf 44535388872717) (lf 9298113862040845713436) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388489) (lf 9371954890327439704108) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408159) (lf 1117024657037197390) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3309923) (lf 891797947766325260) (lf 872488965)) (node (lf 12282388627) (lf 109962102161480) (lf 8707800060372300988486) (lf 12282388627)) (node (lf 16443416773) (lf 7822338308443889827870) (lf 16443416773) (lf 16443416773)) (node (lf 7584211049) (lf 9297978767246163886132) (lf 7584211049) (lf 7584211049))) (node (node (lf 95668115988614) (lf 1144003926019784732) (lf 936839992360697894) (lf 95668115988614)) (node (lf 2056371) (lf 1144031966183538774) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 105564391194664) (lf 8389369885) (lf 8389369885)) (node (lf 69827109511223) (lf 8265096208204882935862) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 105564659540012) (lf 1107962482066030600) (lf 1351843)) (node (lf 8412670170696942895236) (lf 8264925057125391384604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 9297969755648862617644) (lf 7852564517) (lf 7852564517)) (node (lf 8523800687) (lf 9298077857433082495048) (lf 8523800687) (lf 8523800687))) (node (node (lf 127554691580068) (lf 954862082686738484) (lf 8560226075896518934540) (lf 127554691580068)) (node (lf 130306155323533) (lf 9372080982320913285148) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 9371756733043346669614) (lf 16040943819) (lf 16040943819)) (node (lf 3457327) (lf 9372081013107238862932) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 882790748645785614) (lf 4764803079)) (node (lf 134702322573477) (lf 1008918473160097859) (lf 134702322573477) (lf 134702322573477)) (node (lf 16711868617) (lf 8265105202209998159902) (lf 16711868617) (lf 16711868617)) (node (lf 1085498367919587536) (lf 9298059832039456702516) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 115460667555987) (lf 107212987547678) (lf 891820488761327684) (lf 115460667555987)) (node (lf 12685058221) (lf 1135039058432458864) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 9371846801737359360040) (lf 6376054863) (lf 6376054863)) (node (lf 140204310421719) (lf 109964048318536) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 6641602578041397330052) (lf 1080971124496269356) (lf 891803990382395400) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 8855256896282189807644) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1135012670757371948) (lf 7047274535) (lf 7047274535)) (node (lf 8389533793) (lf 1117004865827618892) (lf 8389533793) (lf 8389533793))) (node (node (lf 59926403964965) (lf 100060793167926) (lf 8560226076996030562318) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 774706002561171486) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 1080969475363045422) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391803) (lf 9298276037806919712880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7453250302387237781643) (lf 3539325) (lf 138001863180308) (lf 7453250302387237781643)) (node (lf 135802505322663) (lf 123158389325902) (lf 135802505322663) (lf 135802505322663)) (node (lf 761931) (lf 7379472340983537303592) (lf 761931) (lf 761931)) (node (lf 68727329415221) (lf 9150548929844295155764) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1286299) (lf 1144003926154002462) (lf 1130533262130511942) (lf 1286299)) (node (lf 12953575583) (lf 6346391615862070296604) (lf 12953575583) (lf 12953575583)) (node (lf 1843409) (lf 9298113868637915480104) (lf 1843409) (lf 1843409)) (node (lf 66528440393785) (lf 116561118134350) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100616656707719) (lf 107215270035502) (lf 1098987168514752520) (lf 100616656707719)) (node (lf 15638012101) (lf 8855337961075482624028) (lf 15638012101) (lf 15638012101)) (node (lf 1908841) (lf 1008900880974069804) (lf 1908841) (lf 1908841)) (node (lf 3293449) (lf 9150666036628746534988) (lf 3293449) (lf 3293449))) (node (node (lf 1433647) (lf 1135007169977540662) (lf 1044925280483213348) (lf 1433647)) (node (lf 53331750395977) (lf 9150368773764572102686) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 9298077843139431333934) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3391821) (lf 137999849668616) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1130481581190922252) (lf 1335429)) (node (lf 7583686701) (lf 131954483134576) (lf 1098987168514752568) (lf 7583686701)) (node (lf 16309199059) (lf 105563720106014) (lf 16309199059) (lf 16309199059)) (node (lf 9372026984762366017710) (lf 9298167915131978907694) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 918828892453707908) (lf 85767142006812) (lf 882795697320525860) (lf 918828892453707908)) (node (lf 94905178124558540946620442) (lf 1144030862041055299) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 864791195287994408) (lf 1663131) (lf 1663131)) (node (lf 139104664461525) (lf 1116998272918945846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12953313437) (lf 1116985077504344104) (lf 1108015258624950299) (lf 12953313437)) (node (lf 55531042086981) (lf 8264916049926136627228) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 7895990184446622285868) (lf 1990851) (lf 1990851)) (node (lf 2056435) (lf 1135030264285593696) (lf 2056435) (lf 2056435))) (node (node (lf 2751766537) (lf 1144009973803499566) (lf 7674584201973245181964) (lf 2751766537)) (node (lf 100344237589254090412032012) (lf 9150548916650155622428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9298276000423524368428) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 1144050653250650190) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3228009) (lf 1130517865075179532) (lf 2483134469)) (node (lf 1482805) (lf 1008916280780783688) (lf 8707908152260916215888) (lf 1482805)) (node (lf 65426780905495) (lf 9371864810638310735902) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695761) (lf 105565196501044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435940877) (lf 774708756708950046) (lf 1071947981182058534) (lf 5435940877)) (node (lf 9224227824150015983770) (lf 1117015863829921888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832804045) (lf 1080969474960392232) (lf 14832804045) (lf 14832804045)) (node (lf 69826975031351) (lf 9298122883533751631926) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351717) (lf 918828887084392492) (lf 891790796242665480) (lf 1351717)) (node (lf 56630687948871) (lf 9371729701549977747484) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241477) (lf 8264961094718503436332) (lf 15638241477) (lf 15638241477)) (node (lf 1148555360443678910) (lf 1080973869248528456) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3154485291) (lf 1008913530995081268) (lf 9076861010750892507148) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 7527028273677414498334) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930667) (lf 7896026214343152943150) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424565) (lf 9371954913417183887446) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3277175) (lf 936826793187565582) (lf 4764917767)) (node (lf 134152566751396) (lf 1117004865827602499) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711950549) (lf 9371909846634584522782) (lf 16711950549) (lf 16711950549)) (node (lf 132507124957392) (lf 7896125296833490157620) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 46732801187861) (lf 963877533244899358) (lf 1130517868833275972) (lf 46732801187861)) (node (lf 16980091053) (lf 1144046255204073539) (lf 16980091053) (lf 16980091053)) (node (lf 6375989279) (lf 8855355982071061905448) (lf 6375989279) (lf 6375989279)) (node (lf 140204310323383) (lf 1080973874617516104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 1107976775717404680) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 900825489059938332) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 8265042159511796252716) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 8855392030659290234956) (lf 3195139) (lf 3195139))) (node (node (lf 95119232770189) (lf 963870381587324982) (lf 9076861011850404134926) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 8855211861385427648542) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823917) (lf 7527172397661583638574) (lf 132507057823917) (lf 132507057823917)) (node (lf 3547567) (lf 85221681618958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 3020136461) (lf 3473791) (lf 138004547862548) (lf 3020136461)) (node (lf 135252212596902) (lf 136352529055822) (lf 135252212596902) (lf 135252212596902)) (node (lf 778267) (lf 8264916056523206393896) (lf 778267) (lf 778267)) (node (lf 68727329300533) (lf 9150593965840568942644) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 878296496611885096) (lf 1130538759688732742) (lf 1286173)) (node (lf 17114325175) (lf 711654508266242076) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 9298122875837170237480) (lf 827459) (lf 827459)) (node (lf 8121131113) (lf 136352327729230) (lf 8121131113) (lf 8121131113))) (node (node (lf 8486322024707362447522) (lf 107214061289518) (lf 1071971067906097160) (lf 8486322024707362447522)) (node (lf 5302231115) (lf 7896125283639350624284) (lf 5302231115) (lf 5302231115)) (node (lf 108807751488355205487820872) (lf 8265096202707324796972) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3277077) (lf 9372062994310682837068) (lf 3277077) (lf 3277077))) (node (node (lf 7449468967) (lf 109964250579016) (lf 8560226089090658467876) (lf 7449468967)) (node (lf 7583965261) (lf 7527082316872943042590) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 1080959575597367342) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359055) (lf 138001863180296) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 85221546573836) (lf 1335431)) (node (lf 925741) (lf 136352529645688) (lf 8560181070686570725444) (lf 925741)) (node (lf 1744981) (lf 1080969474289303582) (lf 1744981) (lf 1744981)) (node (lf 1144045712696983726) (lf 9372026949020989390894) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5301985295) (lf 963856087936163868) (lf 1130517866685792292) (lf 5301985295)) (node (lf 1548443) (lf 1080981565829988419) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 7896026211044618059816) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 7896125297933001785398) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1581213) (lf 1144006675268616232) (lf 1130537662861443182) (lf 1581213)) (node (lf 97926681079912863791333380) (lf 9371720694350722990108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 9297942734051098345516) (lf 7315726437) (lf 7315726437)) (node (lf 114852565098911132447113276) (lf 1144046259633373296) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3825541129) (lf 819754092724666420) (lf 882782497342423052) (lf 3825541129)) (node (lf 100344827939109294114897932) (lf 9150593952646429409308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 864790096179003438) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3309861) (lf 8855446078252865290324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3195245) (lf 1098963530625744908) (lf 4630814725)) (node (lf 64325255864357) (lf 1135017070347386952) (lf 9076861061328427384936) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 1116979577060179998) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7584161873) (lf 1080969475765698612) (lf 7584161873) (lf 7584161873))) (node (node (lf 106505) (lf 810734798842003486) (lf 138001863180344) (lf 106505)) (node (lf 8389107765) (lf 1135030259721961539) (lf 8389107765) (lf 8389107765)) (node (lf 14832738461) (lf 7527172394363048755240) (lf 14832738461) (lf 14832738461)) (node (lf 136905775538391) (lf 9298167919530025418806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413531813) (lf 954857684640227372) (lf 91262015422472) (lf 99517413531813)) (node (lf 127008023060679) (lf 8855247889082935050268) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 900825490133680172) (lf 15906676901) (lf 15906676901)) (node (lf 8523849849) (lf 9150593976835685220424) (lf 8523849849) (lf 8523849849))) (node (node (lf 11611234443) (lf 1135006073083625524) (lf 747675607227482126) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 9297915704756752678942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930605) (lf 9297978763947629002798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408183) (lf 9372062999808240975958) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 1044920335231418382) (lf 13356032135)) (node (lf 65424767508519) (lf 1144026466477916236) (lf 65424767508519) (lf 65424767508519)) (node (lf 2040021) (lf 9371954882630858309662) (lf 2040021) (lf 2040021)) (node (lf 111830139851395719213236274) (lf 9371864822732938641460) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 47832447049751) (lf 1080950779504255006) (lf 1130534361507938372) (lf 47832447049751)) (node (lf 4228309039) (lf 1135043458626453624) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 963862685006020648) (lf 14967038111) (lf 14967038111)) (node (lf 9372063017957968363702) (lf 112163071574092) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 56628540203047) (lf 1144008871808360492) (lf 134148203675656) (lf 56628540203047)) (node (lf 57729796874249) (lf 963875883843239964) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 7822338316140471222316) (lf 15638257863) (lf 15638257863)) (node (lf 3449251) (lf 8265105227498765598796) (lf 3449251) (lf 3449251))) (node (node (lf 130304812884133) (lf 1008913531129298998) (lf 891803990382395414) (lf 130304812884133)) (node (lf 53331750412365) (lf 6641611579735509680158) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 9150485876150976970798) (lf 139104127590605) (lf 139104127590605)) (node (lf 3293509) (lf 85221680726024) (lf 3293509) (lf 3293509)))) (node (node (node (lf 95118293049483) (lf 711654507528044572) (lf 137999849668630) (lf 95118293049483)) (node (lf 66524279136309) (lf 139651063988302) (lf 66524279136309) (lf 66524279136309)) (node (lf 1810643) (lf 7895990182247599030312) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 9298239976024551850036) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663780156267462668) (lf 878301994170105896) (lf 1130533262801600592) (lf 85837127663780156267462668)) (node (lf 9371810785588483047582) (lf 9297870667660967264284) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 9298167911833444024360) (lf 1892581) (lf 1892581)) (node (lf 13872496543863466164280) (lf 1008922877649223764) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1384489) (lf 1008901984982138926) (lf 1108015258624950280) (lf 1384489)) (node (lf 5302214667) (lf 9298077833243826683932) (lf 5302214667) (lf 5302214667)) (node (lf 108807751488355205487591464) (lf 8265105209906579554348) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326231) (lf 1080981565829988430) (lf 3326231) (lf 3326231))) (node (node (lf 91277957943849737030778894) (lf 12886237262) (lf 9076734923155465437220) (lf 91277957943849737030778894)) (node (lf 7584096337) (lf 8264952079822667284510) (lf 7584096337) (lf 7584096337)) (node (lf 61029808201775) (lf 8265096203806836424750) (lf 61029808201775) (lf 61029808201775)) (node (lf 3244369) (lf 138002668584968) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 137998104985612) (lf 1597579)) (node (lf 3691421747) (lf 139650862964862) (lf 9002947964452679057476) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 8265042151815214858270) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 62129856946257) (lf 864791196093300788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783713206178758790) (lf 1080949679992627228) (lf 1130511269750145062) (lf 783713206178758790)) (node (lf 1564827) (lf 1135024764781297750) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 9297978760649094119464) (lf 8389369941) (lf 8389369941)) (node (lf 9298276040562678857908) (lf 9371864823832450269238) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 123158188507292) (lf 810742501865848876) (lf 738667307118723080) (lf 123158188507292)) (node (lf 125908377247941) (lf 7527055294175667142684) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 810742496161595436) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054572732) (lf 918844280381472840) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 128104447402149) (lf 918833285130903604) (lf 7674728317161321299980) (lf 128104447402149)) (node (lf 121510062301381) (lf 9298239962830412316700) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052578913616040) (lf 8264952088618760306734) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260711) (lf 9298239993616737894484) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3309935) (lf 738675560569667598) (lf 1105927)) (node (lf 93091568025198314593337380) (lf 112163272900684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150857) (lf 8855392005370522796062) (lf 14430150857) (lf 14430150857)) (node (lf 132507192107241) (lf 7822320306140008218676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023080049508360) (lf 900827138461597726) (lf 138004279394360) (lf 1225023080049508360)) (node (lf 12953559221) (lf 1144037463741677664) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 8265042157312772997160) (lf 6510338135) (lf 6510338135)) (node (lf 140204444672183) (lf 9298276005921082507318) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229469349) (lf 1008900885470511148) (lf 891802890870751240) (lf 125906229469349)) (node (lf 8486466154191170060422) (lf 864791194482688028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 963875884916981804) (lf 1892455) (lf 1892455)) (node (lf 8523817057) (lf 9298276015816687157320) (lf 8523817057) (lf 8523817057))) (node (node (lf 8633859947400709554314) (lf 105565330628662) (lf 1107963581578018830) (lf 8633859947400709554314)) (node (lf 61028331806735) (lf 6715389548831227346974) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 105564793847854) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211577) (lf 9372026976508780085344) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597722763) (lf 3391869) (lf 1130534357884059662) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 116561319460942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2040009) (lf 9298275992726942973982) (lf 2040009) (lf 2040009)) (node (lf 16577880275) (lf 1144013269854961716) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044238822162438) (lf 1116999920575774750) (lf 936857584546742342) (lf 10256777044238822162438)) (node (lf 8523341871) (lf 1144052854756982908) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1144006672785195048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9372058511608756486326) (lf 1080976073640771660) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88859811120685952352403462) (lf 819750800632234030) (lf 1098986069003108360) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 1135012669683630108) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 9150503889449974857772) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 8855446073854818779212) (lf 3383707) (lf 3383707))) (node (node (lf 1062944631225090188) (lf 1116992774085738550) (lf 747687701855387684) (lf 1062944631225090188)) (node (lf 5436465225) (lf 7822203200455068467230) (lf 5436465225) (lf 5436465225)) (node (lf 9298240007368016167116) (lf 7896125293534955274286) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3260743) (lf 10402054152) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479093893) (lf 819744752848519196) (lf 138001997414422) (lf 112710479093893)) (node (lf 11511308765289750364200) (lf 1008922877850550356) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827027) (lf 7379508369780556333096) (lf 1827027) (lf 1827027)) (node (lf 139104664576181) (lf 9372080995515052818484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551816850382935736334) (lf 918826688060915747) (lf 1107999867945271376) (lf 10551816850382935736334)) (node (lf 614467) (lf 8264898035527627112476) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 9372026945722454507560) (lf 1876131) (lf 1876131)) (node (lf 16712114409) (lf 1144030866470584404) (lf 16712114409) (lf 16712114409))) (node (node (lf 57727112241189) (lf 1080959575597277230) (lf 7674485122781442850828) (lf 57727112241189)) (node (lf 1679437) (lf 1134992876326469660) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 9371909854331165917228) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473693) (lf 1080987063388209230) (lf 3473693) (lf 3473693))) (node (node (lf 855780147877691534) (lf 116561320345684) (lf 1044926379994841126) (lf 855780147877691534)) (node (lf 132506252353737) (lf 9371756724247253647390) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735787) (lf 9371900848231422787630) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473749) (lf 138004547862536) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p36204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f432980db000a13d21d5c0b1016e46d4950918e8737017c094830300760c94193802307560e6c2089394a54304a42aa92a10c9a07f49c98174a72b124408480a0a54347948f88555212e4a8432c91f50de218cc38a8f131f8e0b1438e52a18252425c9c981750dae1b6c17981fd25414e4e02f816101454e4635a851284cf1974157426584ca099c157538f8c7e4df29c6c0c323a14e2e3e6885290a3205c4285389825205ca9c3c19723c94e160918045262b153c98a53838b46178a9c0c1ef0bf94dfe17d802d06314df62d18610a6f718fc2a98610a6df4d7c295827f045e4dbc8fa823923a14dbe32c936ea6a74d4c2ef5373a6be0bf4375937323ed4de63bd8786a6ef06f415753758aae0c141b0833ca6e71b8437891f504fa14b432c822f26df1a6c20b842726dd4dc6091855102b94dbe18c91eaa6db11cc407936b90c2206c26f5369a69247529b3c1ed02b54d2e9a587a2a673095437982390f364ce29b2c009003214e42138326a6c71f6c42c93618ec2016a9afc02923a14d7640b87a0a6b7145c2ba53598a12185a9abd2fb10554d560f7815aa6a7142434a53518472034a94cc05725314d3e32c85390a251dd69a4877501bd4d3612d9338a6971f3441a85708fbf0d0c1ad85750a3647aa3bac7750fbd4d262a6842f06654d1e419934580b609c640b876684df09bc14d8270a68714b437f859a8067048401953418d2a08942f4533982464ce299fc12304ae06240ae93030aed4cf63988616a6774c2402d53398a8e01340ae4339860a0ce299bc123018609540ae80df0f3e1dd641e877484a3015419e424f84a20a4c127527980ae49e299ac43906714cce23d847505de1cc234fc6bf25a5051e0938039028d1a6604a8097175517a634f84fb0d3117962f484f90bc94cc6335866d1df94cbe2a28574a65b14f40a7532b80be0212994c6590d2d4c9e03991a8a64b0bac13441cd87ca025c2f891c8826714d4933402f824200bc0e68132a647017c04f46dd80be022236cc6d90a061b72990c1290ac605d298fc2e525251ee642b87b8836f07740f281b7010d4c7602f8086a63703b40738086881f103c331484990b6212298cc05f01414c5e09581b700454c5612b815ca627005c28953118aa20cc617e8330a61f0bf40288332909720f4425530d84420aba985c1290abe144a984c6130ec1449e05d80bd224d1ea642687a8a60f15cc982c15b2607184c41553018fb621643b052c9802a4b2297fc35706963fca3fec8570ff94bf6289870f0cbe124242ac5530b2d1d5e3ab8854862f0bec18b52fb90b21f6a97cc12102651ef617d851b06a20c5a019c2350a3a00cc09a479b84fe1e6c42c87bca5ef1a4c38f52f586de125c1c744d789ae042a047c4d905ea1cca045c08b0016023a979c70d09aa1b4439852f181ca0b7404c8104a5df16341fd8650872f1a3c33e851287230e442338396a5db1c2c25886850e454bae38682e90e654ba621a92e7a4e61e227ddd2e71f761cdc7df52e78e721d0c7e152e598ae1ce462852e39e223c2c39c8f0e8e4312d439047518e161c7c39086590a66144a3a7c0070ea21d3a970c5a706f94b7e38686b50e6211fc33152dd90d2206296dc2f30e694b66298819f0b314b5e31385410aed4b5628e8132a5a70bbc39752d18aba4b3e1ae92b6a59b10e419f52cb89ba047a964c01b01414b1e11482aea58b088413552c3847247d239ac70d0e694b0641e87c089cb0c0c093803d00450e7e272839f080120ee42c883aa0bf417c82e8490a57f1e4441652bd8a7a00f419247d7902e1f5a3c8c85b0f211e662ab92b68eab1d543cc406781da019a95dc06501414ae6182833aa56f0c1419e52b58aca080294cc3052531354e39d8d52a5671d0c6c152b18e821cec6c552af848e14ec32e869ca55b04e401152ab894e126c6c252a9898a133c6b352a79b221d146c9529585ca0be23c2d2950f094a961e492a38eb21e2a923c2e5250d1fd692387f4a5431354399529f8e1a1cca94ec74718354a6e38681750abe158c39a52998aca0cf294bc12902e91fbe3f7929590d62062949c1b504094a461e4875f8fde1d7c40c84dea51f0c141a0528d8932137a945c1290aca05d2944c45f1e194a1e16082f8a50b06d42e981e08edf1dbc069528390d61fba940c83d0edd20e64268838a4ff196434a47b38f663ef42ea8d848f6717442ee8d808ebb1d743d94873909a21ca93ec70b0e4149ee42d87d2a4f315940b952779032200e4358802a4eb1dec40d47598eb21fd2939c757100d49b69368c1d022e2be2938c4b5076d49b6089926ca4df1ebc42b877ca4db04345b0472f8e1a1cba935c7d310b620b2934c0e901da0282933c5a30bc149960da8200a4c715542ca459f836a176c09d81dc8b3b167427b859ea4c31d6c432525f8ab61b5a104c2a304114976095812d055d496e0da81e0a4b31e6c42c87d0a4af0a5410052558e160b3c2ee87228ef721843bd5253826e0b1c0ed47ad90c21eb2928c30706121242927c40b084149362058434a4970884924c1b5058e0aba411c0e3094e03ca30ac21f04c1184e42c879a814f184c2808614814b029400980a68e9b1d3441184f4a48f210c43747a790861e9a42fc86110bd49164358784a48721c43c6c8210f1921a64358868a4830a4c135523f858e07723adc75b0f01) (ReplayFast.packedGroup 6 0x1c7a38ec70b0e391c6e385871a867f0c1419f422d825a08b220ac3090829042e074810a8e471c2c391432586060c92190c303064147b617792f2811f1c3404751eb80ae4a2a8f2c3032579478625a925499370e8c19241e585460a74135415d8a8e048c64d815c83bf077c14a81e486770c14215833aa36b06148da51d58aba4ada0bac53502e92086175924a8f031e0414788210f951e8e3e687a2864f066419351d1830a048c96b81ef26091f060c287c081bf1954217825b01bd46d609181ef0c4e4c1a8c7c7e1102e20cc8a0c6390ae5425e26a92da8eef156c2d1851281bf037c359938b0eed201e2398807086942560c486ed104a326e981857490b7188c2b848598ac24cd241ac81b0ff721843fd47c5805a016a3b8c0fd023d0c6617d83188ecf048c0ae441185960aba1cdc02900b50d060919354800b0d04225834108220e6c8a091d108be00a48f286e1060a00140cd856723aa010c3b3835523d61dc419f85610aca15748fb826f23e60964313864f19351d9e18280050336016c3b487670f9a205c41a87a125ae1f148f9855d067d1f16002805700aa478484a91b4868345040028341068610441cd819b23ca1f1421c91f723aa1bb412c8c9d253209ba3e2d141000a0d041aa91eb068610441cd819b23a24794182800523aa1dc419f85610aca47dc13786ed04b232723b8c00500ae4d948f0933923e90d068a0839b082247448f280050336216c8ea8029000a066c021805b0ed21f3441a834123ee1bb43b88cc2868300a4002819b0086016c18285610f8a478402b8340900f201c42b88108ee300140cd87708f8b00142a38767102e1e8442c87c4a12b151c93c485b889210e466186ed23ed216602a928e906f146c2a087df8c4e15ca3e2d27923691f0631c85768f7f4dac3fd4411882247b23cdc5190dde4cba208d141000a0d3c2a2819b08221da43e6883523ca1efc3cd4411808e00141a7819b08211efe31c80048f37001437a85768ee749ac9974771800a150c37487de873700142b381aa864f18c42b94283809a4cda002c32723c247948f79141073600148fb80450dfe0a0c8fa439b864e47848f29141008a47bc1cd852d23ea00148fb82838ee24742002c00523de0a0c2ab830506864cd21cdc283064e47bc2ab8005068606842cd433d830e01142a786e70ee50c9e8f782830aae0c14002834300ae0cf2140c19705010a0e8a0839b0506002400c91ed000a0d0c8f7834923d614bc22b832687370e6c8a0477184721b9c3b645fb90b620da1cdd1ed050621642fd428387361b848f691ef0dfa1bfc8a091f523ee4794002834323de011c1a4935f23d614bc8e8823905051db60c382570f362092141c19705061efc3e0885b107a1db43cf882523c202c405b8129236a1dc48c7439ba28247b41cd85fa8ee30c0c01d805f064e008c20b842701824b0c06945fba3ca00141a191ef069206848f5852f0b3615548fb85fb23a90e6e1cd92a08edf21ac3e2828e8bf710bc2a68005068647bc1a4935f23d60c0c297876f064e00ec2fd476f84b2109c3b791f50ee2195437387cd10a61aca1cdd1ef000a0d0c8a0834923d614bc1cd476f882e109c8e891f501864d421cdd097212a02dc1cd918e800b00143b78055254346d405891408edf00143b791eea4f3048c0c193669c8b196436a4e4181fa02921e2c549078a0cc23bac5090c211dbe8a091ed23aa39048f2803f26be0d9c22f844908aa47ac722935f23ca0bf401f855923a2030c3b791f7085e09643ba476fa3a2479495092790faa47d441e823908361dba950d1d124f247d4292841b063149e629686590d361a5436d822123e30b2c1244e41a3aa45048f691f123ca00fc9af8e411c8b47840c3805b26122142720d1e50ab24d0c8fa91d1049e08e472286fd089647dc2178e409c8b1bc472251f182ee47548a091e5007e4d7c02d8767102e1e8442891e110b3014c05891b490a309549b84005800a4502420c12924f11dce41286550d664e2c3d1451f86060c9a0b9c8590ee500168f7937502e6001428a86ff23ea147c29291f123d60d9c0ba85fb816e463a0bac303007605d2276c4ef09da13a4217934904b21f8442886b282e74e1c8f68005016202dc8da918f00be011c274935f00b61da43b085fb0f9a21648f087e30ee605cc8fb80a1014603f40fe91d51082094c9c680da908313bc27483330856425c04786d8800b4e1c002482582464c52399c1ef18f5001641280050dfa1cca002d387000a20969ba91ec8fb7141428380228bf7048c3b388170f4217ea3e9c2fd04b64d249b887c3a6ba1f82002c0050e6747dc02381730fb621643b0935f0ca7011c02d417385fa4da2002c00502e518863e9885b03f71d8c02d4175875a0c92002d35f0c42479405b918f016246d4002804700b604a402382fd0aaa425c3b487cd0fc6194c0ba81fb03fa47cc2a4833308564c6436c81090e65194e3b388170f861d8c42d87d305fa094c9b9936e800b05cc0028621a3c24d7c02291e526764dc412a91d48bf7056c1d5c1e7014500160028173a3da0c142aa83612599001609491f10aaa011c1d5817102e6094c8ea800508234d7c02d400583ce011c17e85550ec61da43b0885b0f9a216441287e310821dcc05880b7236a463c0fe91f30b4218842a485fb06661c9421593190daa)) (q (ReplayFast.packedGroup 6 0x116c02d8c99005a0f8c9118363246509fe060939910c2480c02a922d23ba00248bb93870a6205341179213102a09543cf92c104fe1b8442a8643017a48ca430c05310c14e3612a827c8eeb140c3ba53638072052a06ec53d01b948ee3219232a473067c0a651f58dfe16528e7c65d0459444e4028430864700ec191483b8c724a6a3efc53d007a0ca2310c06123e917f6149826c89d716a40df435fa2ee0d0c1a4938d0b3104d628484f90d35030606091af016e45da06ec03d0a3d034e935831681830d7c91b938722ee03041a18357069e0d54919922d244600ec1d1911523ca0c8c28a853923f2105c91d802b23a6477411d80c301a604d2060d177269e0d7c91b80c123f2147488792390a824e1c8bb805b04e220cc3ef40c1a21e4e1c8bb80c1239e010402d80c1239e1884916923906be48dc2a093870ec209c441d88330c4e4a6c2b9922309d614542fe9115077e48ca060c039024e443c310922d060a0d7c91b938722ee017c02a802301824c6407e92f500b61d843098173222610ac06e91dca5eb4d3c8bb511380aa45dc051928f03ce1594889511586b220a2889c3b92405444628d939ea21f4e6c8bb4621a2ee4e6c31092232222443c9195111a2ee011c91c835f246e15049c383bb26c60cc2887c36309ce0e8c2004621a4720d7c91b8541270e146c310927b105a1f7a310c35f246e146c8bb804700d248e42a09387221e444c02d876125f60cc419983c107860eec9cf435fa2ee02f4919836922ee02f491980b7235e0d94911802d27320d7c9169351270e444401c91f90a52188418b837f09ce1002310d177005a4d440238620a22345dc05e9233016e46bc1b29223005a4e641af922d26a2011c9c3805b22ee02f491980b7235e0d94911802d27320d7c9169351008e017c9c39239222a44443b1876124f61e4430983412406014c2a591f90a524bd21b2c52f06ca20a601d8828a73f0c6418b849d08164e761c987eb0f954d3e02191dc8a97067c9a743418a960d029ccd399239d4e6e01491d28a4f08dc2935399816245da9cbc529062d0d7e2ab835e8a4f149c09a437986f216aa3cac22104d9034e3ca80d2a6a345dc9a883490076488a9cac4e7080d4dbe309936f23b94e4e0a8921323ba09bc12a8c90a71b14bc911435f86be09429c5c56502e14d468bb8343069a0d249a85387a426065c8bb53738c760d2c2b95371806a08d409a536f809a09543b3536b88421ff440653698a7605329b3c22105d609b295bc4f7256d4d7e163925aa6bb1e444168572a6ab1f643aa8134a6a348cc911852f10514d3e2ac8531271205c40a6882102954d2629e814ca67f0a740f0533b8a7a052a3cad2810f294ce637a8574a5eb4be418b81c125e94b0e2a392c28773151c0c5815a87670ecc23c83b89937154402881ef0776326a1d5c55100a2184c1d5815a8ee7146c3b991d0a66f07f42af929690c307f443052cda59a474206dc0c301b54cd633b851290631e0c07a481185c60be2359c6b3102220c2996c229081d4c560de8512a623031c01145fd83e217f2984d26b0add4c1e0c08814a60b0e143de530385de0aba97bc4ab0e354b0e024863b25854bd61bf8088a5e712a41d752f18a321bcc2ba51d180624742292c52506314b8693583129c7f08e420d8e3ea483095492051df8aaa1be47224579830a477a2bbc78f08e513a62bc84e90aed213e376884ea5b3136408552d58dfe10a2966d26b25354b0e981929aa57b4a6c28d8035105a49ec18c52a18a8a0cc2024c04903da151c0ad529b8a3615ca945c55d067d49068fb87c38f8649528f1d24105f147461c387bc9937326c8fb51b58a321bcc2bc50958b161bf437f86630a25326e3f187a302b521ae0c091e290c3157c0b848578aca0cfa428c557067d213e2a3933e909b151c8da43278a2e0c9a422c54723a11f062a387c09087151c84a476d808a1db2276c04f09d920f6094929a90530c0c64d433d84ae0cf2413c303269d1f4e02887d2902f0bf49a4481580a22142409c12125a91f3e38592f68f9b0f5c97a40f381c603ca07fc0e501fd041607281048e2f1c1438b4135824204d207ac0e301e903de07180f681e3038c078431385f60c4a18ac2fb0629041e072810682070394081410181ca04020afc12302bd0cce17e833282b7048c0ad415982460562394c7070e510cd617e83348f771f3c3dd478f8f9e1e3a3c1c7cf0f0506ce3e681b28ed31f343b44007902e001a3f0c8170fc11fae42187ea8ed7210c3b547af90ae1eba3e3c8610f8d1d4e43087528fcf21843f3465790d6195a3e4c86b0f911ed643587b4902320f442747f7909a1fda32bc8450cad13d641484f4901f209c27a4473902a11ca406c81108e51f2e40984728f93203423947c7901e11ca147c7cb051d1e963e4828e8ea71f1c14741b38f4a06ca003c753000d49e62ae8338878b012c1e2525580a24dc2128c30504a1492e093932c881f1c3c207402f8a4600ba8fbc0512621135e07484d6a3eb0c1c97047218e161c828f9c4cf25e100ce0c98032a3df156496c40c781d6031a331c70f0cc506fe09581be8e5b1c3439647318e1a1cc20b8c12902e105be094816e86fb0c1c1be40fb81ce03ea0a7c127029d0536093814c8293049c0a4414b824e052a191c30306450ca618183288b571c442d5471f8e16) (q (ReplayFast.packedGroup 6 0x39c80dc0e9023d405e295801700320a94245855321291e7e3cf80ad01623f4a3cfd411289a3f4c806805500a6409c80d901703064074983879f0f424b04138901d007e40449c680290472016c81b834306924d94811544d816e02eca168ff4a8972f8404b8c308d8b1b14136537b8b464deaa1fc2a9053e50faa24c1a10b31511e29585a30c7e154ca1e85e0a88b49a482f54438cee198a84ed0a706a6427286ad0f906a64352a20c6770e3d50fe1009414a11b063c0cb908ca87b0a5c23e9422a877154c306543984ae2702a18c34323aa50dc1aa834f286150de7f883471fd950d60589050a86750cc1aa8357219950ce7fa83511fd94ad6154829f01da03a405492b504a150c696890c6a85f49a481f542d852e039c14f80e92857139c17c811ea853011c19954278b464c2aa12c53506c60e841925423a3ea1c7aa10c6850e3d1f6e07580ed0fb5425631f85a30b2a42542cc5411a8223f4c93480ad1fad506e0c68fe8a3eb14b48fa5411816e5042850d04b28364282a0fc7451abd507607680e9283707f4054541981420812a0bc43904d942bea0b81f103da42baa0bc48f090a11f4245904103de417aa0ac0ed01d202a2a09d26903fd24b6038892ca6bb4d74409541181da03a405880a120191f3e25882cb0f9d503e0b18165251d503603a80f4a81705840d454098b861734289427f87ae125c03a80f504fe4feaa03c2d109724f9493e867727f1501638894038b4e1242a00c12b025207fa9ffc4c30e0e038c24d87c6a7fb0c0c18383aea7f7125c9d753f98b96170428953f78cfe1a4428953f5897e130c78453f38a0613dc34d53f18ba20eda9f7c49b24354fb629c851f27d701fc07d521b857201bc07a516ba43645ac1a49224a70719049c153e989661a149f253e782c2080a9f2c2d10e3d18863108490a76b12e49da53e382ce06821c0c4710702107a9f0c2f327bf1af4103c4d50e61080e103829d04054f762e883aea7b7102c3e453d982c209ba9ebc60727a107960b081e504014f56298814ea7a7134c9e8c2f3253d3d0e39f87451e854f3e29d814aa79b158c0b753cb8ce209029d4c2c524f9490e26882e10d5e490a431d3a910c54f263d7823ea78f135497553c58a6e052a9e1c65f0829490e06b87292486041a0a4c53702914f0635f8730872701cc1c953bf82c208029dec21f04ee08fa9ddc53b0a6e1c8a9dcc5c10ea14ede2dd84a30e2d4ed6168927ca767181c34f53b18b1e06aa9d7c36f07254eb6343871ea75714cc9c153a98ffa10829d3c16b26494e96003880ea7371b2436793998b9e1714289523389560b3c26982ef24fa1cc494f85c924654c061679300a72b04dc12453878ab216529b7c22104994d8624083b4900309043aec75d10014d46255871ea69f132c06b86a924994cde3dc8788a60312ac8e952f58abe05ba91bc60705e608040298204a467156c3a8522d825e44da911c7831001484e0ed92038a6e05328fcc15304bd47761b783cca3af014c01141e983d2097a8e9c5d324f946be95183cc8f63158419c40f7856e19c406782410f621ebc3ad886301ee1c5c03491778b5a07820d9c1b309e9451e15181dca2730a740ee513780d2077a887c7fd08393906266832d0d5e205620584308f4f1abc06b8260846708cc3b7474f843e1dba208c2b3093a01d41d5c0cf01ed0d7e0a8820084ff1fac3bf427d82c207fa092c7590791036e298814881ab035406d8051009e44da06dc0d5228e013489c40d58086011402391d68183016c980833280bb474c909805d01b604bc88780c127324bd413f938722ee08d402d8765258209f412980d5034101760609399024a2154916805d22ee0d3491986432729036e0609399024a2154916805d22ee036c9a880b7235d036e02e827f23f2484c0609399024a2154916819f2406443c97a938701b64d82092c05d06ce04920fbc55102b505ce34d869504421042092d177244600b49cc835f245a0494029920323ba05cc3b08613260e484a092d22306be48b48bb802d273202dc8d7805f02e61d849c39399024a03020b9c34325ea4d82092c3ab014607f490140db8ec215449b7405da2ee4d3c02e922d018215749cc8055251e112442a405da2ee4e6c8bb9237069e4e6406093610ec2184c0b991dd00ba0ee490181fd01aa094c9cc91d31c82036a02ed177246e0d3c9b0876123ba184c9c393990182017412980d52406205490940d580a64cda02ed177246e0d3c9b0876125f615148ee861306660cc40b9876305fa4e1c9cc80c10bd64954901805300ba036c8e9405d83ce024407e91f301aa0b74054878b00ba1e9c3a7812503ed4e86205841ca6c34e1c02d917684ff03049cc827f10aa0d7e1af835d24650d7e05e917684ff0d7c8bb827f23f200ac060939910c2480c022938727424d829d1c2f509b21cc29d0d22d01824e6443092030aa24e1c9b79212a477134c398435fa73203048bb834310aa48b41a7835f246d215602a91d486bf03042a99177069a48ec1af427f818245dc13f885506864754916834f069a48dc91985530a624e7e321859890ab09fc0608855245a15748ea8449251d149620d852484ff4e6402a922d22ee09fc91b834f10a94e4e3ac87caa48314f41b1882890ab03049cc8861240647748bb8045270e484c1379393102a095492087a104e2) (ReplayFast.packedGroup 6 0x4234152848f0aa63ff42d1802b06ce3fb41b48ff50f3e0d0c84680e701da149c27284028a4f1e7c29586ff0b2e068409381d90072053c2f0852727ed0a96015804106ce3fb43cf83431ffa423482082a50806115482b4527852e0a7c17c863d141d100e7f48fe3006e401429387970fae14947ed42a5805640247fe879f20820da47fa908d054a3fa414b829f05f218f43758f12854b3fa47f183691fea0a5c15285930dfe092c802863d046e321a020cffd0a5600ac14b8485053e0a9442c80410ab247bc2ca943d23ea1bf412590051fc63fa439882f9046e38dc71e87391c75010642c8ffd0a5601042018009007e00ac8468ffd01ce03b43cf90011fca05d41a08fed091e1e741d38791011a07040ec8fe30fb700dc29492f8880742340158ffd282205d43ed8403091d1f6e7fe941102ea2164295802b211a50543ed943d0bbe0e9c24748599ffa18fc322802b10b250440ba8297053e3fc47fa90011fda0eec1a282f91d8d21667fe8009078a1e7a247cff11fea40047f68fe5068a326a1e2c0e701da02141e1c5d5010d01062a99017288e16641e2941080573ff4015804106860f0c82f81750f3d0f0e7fe83c3091d01063cf80410747015407040419ffa0c141e1930700820aa414f81ff07460c141e19307215e0a7c15481ff00560d0c7fe8175090a0a947e7909d21aa216439a827320220d4c823907b21b60efc12d8daca023420487f825b0e4e36e27e7cffd0786513a247d44f0f3d00ae1e1802b091e1e7a015c02b1f9e02f486f4fcf8f3e3f3c07090429f9f015482143a38aae4e3a015cfcf004e00a48088ffd07863f3c015802d207a0e8c847503d9ffa0f0c0fdc0e701da07ea7e7c3c31ffa1e7ca278fcf0f3e40f482180e92097014c98c5041833e506a81ec2a9053e03a410080a520853f3e3cf8ffd008214ac2d1863f1f9e177c2f083a703b240f47fe83a70aa618fc2d1861103ce41040fe9043817a50d2820cffd074e0dfc023908d017a429ca2f81f724b24e5a81ec0bd00093f3e7fe879f0786039c07680870bba0212426c0192625122e0b181fe878b07640d043c38012504401c803b004a01048468ffd091640f4848945d2082011c82183c3109a016c7e7876125f60f12821c0b120853f3e7e793450f2d4106058904aa07b01048208559001250447fe852b0b4618fc81e5041a0ba0024a088ffd008214ac8508009287e02c4820505d89160024a088ffd008214ac846909108064174850c5a30c7e154c81ed03d0b46003c008829708fa5164306505d82a20024a1f80b12096414464d905c88070024a08836908054246004941100760d0c201905fa0be0d241a990dea0bf431c1a690cc880719141d38402a0af14ac14b82a50cb21be4124869aa07b177c04085e09f9f14a49b8481386fe0704045479980121e62245c04100124dd2020cffd0f3e01041a1817509160d3c1aa9433218e123c0049431256a21323aac1270072008a020c0410917122c3cf44e583b200e4042448b81d2122c00480b12632415a245cffd017a513c87843c180760e8e1d6931a808302f4020879f07460f04245875507820c14983941d00762132245c79f008202f41d183c1060a122c983803b1f9d122e3cf8041017a0e8c1e08ffd01d603b47e784e51026001487c90a70a3a122a7e7d269109b02c482348138a6a44521e0cffd28be002498d43a3817a01043cf8ffd0746002402a944f28690e8e1e080bd00820e8c3aac75524d250d23aacffd05520a7ca09945a87470f0428d83a2891f513c7fe43a3a4d202c482083a30917011442643c1817a0104182879f260e00e424580570781122e02b941d25a250d21e1c0b120790f06154829f24d208140d58fd28747123c242847d09165112070c0e9263101063cf80e10082009401680bd28c23ff2020d08d1ffa039c0768041017a021ca278085078207040ec87d9074600121e0c37f207e517a0fdc1d9010901067fe908d001207ec1e0837f008249ec81f80bd28bd07ee01c8009211a07040208791102602c4a17404183f603b40748047008a010485043c181ce022a1d1c755102503863cf8ffd091e121423e848b016202f41d180e120be43e4a2e944e81c315148468ffd01ce189c070945f2636022c012803b00720704847851d26b903862a2804700d2423407080e9005a20dc28d882d105649ec97d831706620ccc1bf83c307824c6c888800926323f3a1d1d08d1ffa039c87490df074e513c1d1808b004a00e486381c1212220dc95f8812a8c34c6ca2fc3a7075a4332a2ec00924d151663a88485053e1cc284cc37f207f146c18b43c5a07e0f1484c435986b25162a2dc5a30aba1904308545987424792846d08d1ff9514637e859aa11b42340bb879f283700e4a28508da11a506c7f154579f161cfc7c3545588be101aa29c3690dfe1672a28c53703b2052aa27c3a72635505607580ed0a16143401150f58ab618427fecffd285a43d21d1c03b07464c6a9c6c2a9052e039c0768087011600e40ee538b86920cc29b2c4270d354c1e07580ed0252015c01151d183ba123c073847d01da022c042803b075d3ff605e8ffca12b1344082503780aa5052813c517031615ca811c56f24d64742806c485053e4a7a7e9c057271502ce80680b3015602bc7fa40b39fa602cc816500d9fae403405c9050a03b)))) (q (q (ReplayFast.packedGroup 6 0x52160b087bca1230b2c09b85d32121520e2e88720a90317540ee547f87d20c341c8547da8121002a3dd24528f344447c254778b1e1922a3ac1b505e6181c1df92e90ac649929b0c47526c12196432875b078951ce38881b9055d51c616381450d16092aa37c5f916f551b68949094a8d71cdc6c1525789a2495aa34cd8120f62e52a33caf101262c9a8dbc153236d519609b81a0a8c70514345824ea8c316b438b545fa8a20cb42388436a8bb43348f98f74a8b7307c619832d188d5166688907b164d50b6a168d2ea8a30f7c19683c8a89f192432785d508015126200864ca88f04dc0d1428d851a07cc12f544585ba0412a1fc0971dd503ae075822324914e3e04e938ea87b050c12754379e161d0c78654359a8208346e250cd81260b7486647bb8f76219aa19ccad286308446e2542f81220e82a16d07b168950ae5a283c51d31507659383c51bc14c8e0a1931c8c434c8c00486dc839f0b1c07cc1cf0491020e07c80830c41505634a824ca827028c1d0540da2222dea9fdc5ad075d4fc62c89042a7db1fac86a53e58b22502a9e7c2c90e1203ec124807f279d4ee625185bb21b52ab6179870d127e250c6ad8aad28124e4485753b78b46077241ec83d00a60e829cbc0690ea94b666978d7725b22f329c8c2a3052a0aa4966538f8136008a9c5c49f0e2d4dd66b3809517994dce1128662955b24fc4a1851295532aa45568512a6e3089433d92dea6bb4d1408f53558946129c5b850978d7a425a9a9c22300454d161639081896e420299dc0e7023d4c96296824ea6430b1c924925d044a144a98ad0d51dd54c4e9228104a60f181c32750df8d9e437a97cc08f023d4ba6100929304094b6606b8102a59b497498a82aea5873a8404a8c04a57f00e499552b58b221922949c05327114a2e1799292a4b3089415752578126041207fc0d701fd49365c183c51e99492e27d84f70db548e625980fa8f2716fc41c8792a3eb0abc92e81b90a2544a68948ded012a2f8a8ebce0d1f0247cc6295141999a0f1457f51298126025c61946998d32336288ac03b0651197e32f8512837f018c0df5111812a133c08250ffa74643d404750f98bd643c626c82f50e6943a63058512a1bf1b2428950db80e643561ed93aea19b132c08250c7859a020c0f050af8c120de2853c5eb011d42863038648a13b04dc848c7990491423e06b84cb0205420604180faa0f7129c90d505fa06e192282ec513208e05b413550578546078a823c6b90d86144a821c137035541061638145207b06d40ee50378c02181428947db85ca1f6a813c547204d0e06233838084ff0ae413f477386961dca80bc3512599321e29c8c86a02312fc9265009808e4e2a800c3d727f53fe625a93f08e130b2412646578e12195a7fac2b91fb51e76165879c8eab0af43aa41f780a207da292c0350a493fc615d93b69fdb14c491c4049830a012240bc04f102d0e6629b83989fd300f499d4fe589724f9242bc05710ad3f8e01e924a8eef0ba497587770e613f7e179860b02ca49927edc4a5281906960b381a49faf05849924fcf89a60bbc3984c87864212dc9f64b678942486a1e2c4a50789289e4b485130e1e0894924496982ca181493248598c0e023a409d2e902051f6e92b82f884fb0bac13e47d786de127423947bd85da09a23cec6870e391e661518293026e07723cbc201040a017c8eb4791858e451c1254755894e03d22a1c29d0522149e2ea81e089cb19ac11f448f80a64c82201c5dd0e410f1603880f487833b4c3a28ed0877f0bcc303872e8773133c398872d05aa17ac8d7810487531aec9c843a385ea136404787310c064e421d0c2f525b10e6601c81d9029d0d861cc83a909210d6e2999426854b01141dc423b8aaa51420fdd12b02f244a20aec0eb01da1d520adc55d0c1903862999352809b117c5b3404184aa0572019c3a10bbd00ae0208305005642347fe80e70f3e00cc1a1835d06c20d6c7fa8ff91fda18ec28d804d260e009401c8fdb1fc608ec802853301c220b441b85732002150c2d1930b0cb24022070d27b0f221ef440987da809b0d6c7f683611ff20d747fa863b06863f942a392c325363f5c4158613206e079c0ad804d1fbd00ce019802b0f3e3ff40ba804101c23fe4a16943281c31e7c182852b0aae1e6498383c503f65122019c02b0f3e01047fe80331ff20e8c3cc8fd7285a3fd418282a901d60a7c07693071fca07fc0f689690046405c80083bf1ba100ce0158ffd0f3e50b47fa81751fda010484685670c76038428d8009006620b441b85732002150c9458439201103863cf8305211a3ff4983840280830a5c073829f01d250ac01582a507823ff43cf8175286e3fb428d8ff10a8a01048468ff50c764dcc416882b25f60384019c79100723f6c7f180331fd10386015879f211a3ff4070803f06620ef47eb805308070f140fd81a51981038620183bd01c23f5a201c0eb01da289c5148022878301040158ff8854b01040158ffd0f3e3fc47fc82a507820daa152c54500561e7c1a18363054a3fb211dc52504764d52152c51b1ffa0e9c84680e7289e022c01c81c11fc61f6c3c8882d22810106015908d1ffa0a5c242829f08fa01041b483671fe23fd4152863f0afa16442c6929f2002123c1dd81291206337c66d87270e6e40249dc8cdc854b00ac020836706d2) (ReplayFast.packedGroup 6 0x1e640e7501b839e04dc04d8687049d20e6a8d8cac8e331c64a904247907220ba0ecd2491e19073e13c8a05141250ac04d870b03b203ac0da951f1e1a073ca55943d023e406c9c7820503fe4c84a8b9248839f09e404d942b03b2547c7868a0514121c2c07581b5058e1a4412380e7097253540e780fb0f2e174ca549249aa223c2a123c279140a06d404d870b058e047c80d9249048e07742e985c90e323c2ca90d5132a21547e65694c52a37086478541d9a85609e404d82c705360bc40ec41cf858e546c0e7951d8546091c0ee551b858e03eaa89c70b2746023c26c855b2919076608f84b901f609240ec93b4aa231cf4788542ba86609e6163827928560be2a84c5d3227344e417c550786521f7c01d81da84f30b1c94a8278a9ab0b1c0a194d4aa071414285860c944f289c705427982260b1c13c94e185d20be2a6dc2c70d22176438e4a278e7a38322cbc5590b2d09e613c8bb304222f8a13cc279058e0be41718db10422326213cc09b05b209e463c8cf924ae13443c688712a06241c48482c70ba65314a4182f90e3a4ea467a829d0cfe1a4423c86a70e5217ac51351bf8ba6192213cc09b04f246faa61c2f905360932a4acb950bde2c9a078c07101e146fe10882191c1509e608b8253058e174ca62872124fa0be438e8479053a19fc34881dd03c2049c0a18087263a007c1088e0d04f2289c92f91be944f193432485ab0a2615f4200409b8136289c17282f1023e026c51382e51dd6536c04d8a2705ca0bc49a28edd09460a6c38482f31e22305426880e505aa1c14888836f0f0e1f1c39b8f0d0d1a3bdc20594e8a89f0af41e2544d832e066c0c191fea86302547754a2781360a6c16393950136289c1748cad0136289c1749430944f026c513942b858e0a6c9ca4a27944e50ca9aec2bd1045464e038830d2325289e04d829b058e4e54513809b05360b1c9ca809b29b60b1c17382d5053a045c9ae821117664a2667c94c32511494e5a282bd0eaa494ca15535d9c222f8c99d93538ef24914a36533b964e0af43aa925328394a2657f82bd0eaa4504929c0690a4d289ea6d950329e5026e04d9507140a2824a8492890e1a289c0b594e0944f541ca6d950901364a245138c151d160b6492985eb0c0e3c2c7758095099e0f94888878b0eb20f341b7935d1db9494ea6d95092a0e026c9448a27036a0814029872f2632158c92992e8944f1c345028a0901d2545c9248a27044a1e647858743011e3c34a319426a513026ca838a0514125424944816b02da546c82092e2a513541c7458f112512305426882e129b61cdc786844b08ae3c0477b86af29294a26a838f11140a2824a8494db01d24a24a5f94e6a51303a4a838f11013628145049509036a536c99d8a2726424ba42ac87372512513a99dd50725c5027626a93d08137541c5049509036a536c93281ff0bd6024404d8c15013a3c2c971870d2a223bac26783e529ca3a2c16c951d0f0e1e2c3bd8759079a0dbc76e934516b2544c3aa944d295102769328a0514124cec990409baa1206d40ff92652a0e281450482c701d2027404d951f0e1a52a40a281dd0a664d4aa8fd50714122814a84926501d24c84971551da2223baa513c1b5058e04dc0ee85ad0056289aa8dd4e10e1e1c4428955198ac64ba2a8bc0e9036a1c34a43882125260e82a8ac34722c5544e0048013058e05140ee81db0bb6021aa88c1b5058e1c3405092692632007c0ed814529515436a868e0caa1f219c38b550d8e6e38421e1c3c303b55426a839509286604dc6e28a0514120b1c12481ab044a1e642ac93992a17084c7855509a8ca50cca83c2c705f154167f581991ff546fe70886a7225246faa81c213042233caa80c57f0a2553fe2aa8734a6a70b1c127824d02864d4aa7ec77b0ea953ee2b1805302e153d6a7a8e0aa9f3314c3a18c50a9e753cc70554f1a9e23acaa77d4ef19e553de39c8abea9eb1d0c70654f38e723842a78c7391d7153be39c8cf8a9db035ca7454eb8d5e53a62258f00a9cf1cdc7864865894e0af42d685d50e2e219476e406780ce12040855405882a5012a72c22104d1536ea6d8cf71e1e0b1c17c82e529c7084470754e1904203ac076802b0f3e008c2d6808127194f3697a93cd0e5d4c8682086010c0a40dc3879320a9bf02547c154dda66e098aa6dc1371e1e0b1c17c829b049153660ee82af0e1e4e62513d0410b8a289aa54c2f32951535e35f93a2a083173c82054d580fa076aa5fc22128e2208438794bea9a702440a88202a9a305942bf81a8a99f49148888f80a99b2f3492b8d10a9570b2ca5541cf81ce073c15754cb878a486c6ad54c98442529aa63c2cb290553162e9879ca9874de492b54c18ba61e62a5fc22110420bac388905ca97b170c1bc54bb88be1002a5cc12f035552de2d6905ea96b059410054b396ce3e6aa58c55b0dbd52be35085eb0e51415e1639057049152b609b81dea95712e412780fb03b21c8aa54c60b0c124c82a53c687294b0b2c12654a38d7e4ccc38f54a185de1afc136549f8bd61a7aa4ec6871fc9526e09b824ea9331a2c09f824e8747023c2ff83a2a92f4444a2e8deca5b335dc26592d8a92b102c06b8812a92749148888deca923174c9da548fa6f20f12a46d2510ea1522e9bc9110a91304f4124548785e6182c100856321e120f617a84d91079)) (q (ReplayFast.packedGroup 6 0x367aab9c2151a5d55c604d8c8518de31e467b8c9915fe55be10f81af057641ec16b87052a2155b604d8d9f041a3482ab5c75500d20ecaab4c4571ded559e74582751c6949be9378240aacb006c00a9412aa77026c73987391cd954863448512aa1f129c15e950f0ea953be0f081dd00724da2a68d4ef19ed52de00e800f010d464e01c8248a1d354846c05091a6f23fd22e1c60921d1123e2af860c8137559404d953b140a28242e1848f276a3f9433f94b729a24fe204dd53b296e123cab2953b013635045ac806f023e170c16587cf29063bdc76e919309421dfc3f5956721221c72ab3c2cb29063b743e78ef714120bc438580e924ba19fc3488eeb06de0f6c86a838f0b5a0c3482f85911d995596a9d809b2aad558e00980090111558600f801101091a4e165869309621c8a84ac2e12129121e25783b7090e10a2aafc2d927a21354aac555da00e1c547ff5469811203ea7bfcf7f28d14c962989324aab73f1439e8fbcaab354dc8478f74aa4f549c78755578e123502aaac0951f01554628485010db554f66c1821519e953b66c2821519ed170eaa885c3091e026c6a08215195a08847eb45c38b865544a5bc09b279f350410b8f0a8b8755442e18f0e8e13085465645c38e120894151812d296e5544a9e848f021a2824a76860704024f3caa986070b854f3e24782a30c0e08047458c1505b2026c6a08225279e554e9e8872f09aa53fe2b186daa79f181c9e784bd27a153b6aa88e8b2a7a043460a82d9013635043848225054604b4a5b848f1e221344a7693cf29fe17ac7758095248653a2a7fca090b87080422f924925d252642e152498af649222e1c51325d2163c324864f0b8610029e7c2250546087409693cea9db5544a9653cf8cca039415d8a090e0a1a343458ef7206e127c1028091020a1e1c42f8753038a1c5a384d5511e1e54f4aa894b7279e53b4247809b0e120b24a91860727a21cbc26a86590db61a54a689362a9db0b24073870d24ba123c9bb93710e122824a7f53cfaaa254b4aa8953d021a123c04d8e8b182a3c4416c93cea96f5544a9e848f05360b5417882f3182a4b8c787809b1e22123ca9693cfa96e1e1c42f93cea96f134474594ed02054f3e384868d1dee127c6a082bb0cca28145048ff1296e3b7425b93ceaaa354f41649295091d553e095812904014d8e16493632471553699b825ca09708148258200a8030284a00554b8492548c0a5554982ca06a2a93cf0d0e86549c42c8f0aaa8f21647888eeb05b61334aa2c6af0e51550e14a824ca0bb0884345867b20b94dde38893769eff1de492295371efd550604a8b7aaa7f54dc6b3553d891e026ca9d811f1a822d6410a8cad2a7a3a2c1109484aa7b026c6a08f0f20f61de440182171e16123c42c952d1e22117c22b844b1d9a3bdc7808e411dd552de2c786650d1619eca5b8716aa77123ca9cc2bf252954de16c9110a4b31c3c92c55358072093aa99cb97168a1a9c5cd5531aa6231bc10b8cf2aa63085410c8d80aa5f0b2c9d65437a86e3c3a275c06309d554b6a938f0eaa57497425c80e7276a544c2d1808eaa5312d439085c72a254fae25b82c927d5549ea738f10a9130b24a445363aa464d8c12455259b0a0834707550daa1a383a9e0c2ef2781548e124853b049946b6a7a9256891f123c8d6552187ca359aa8fd2e518a953d63c6828ea98721c439454b398a61cdc62b448f822e123aa36c2171c15055e2c881a882ab055c0aa93a4891f026c2479434a5674acc6c05459a9ea383a9a9cd851b061cdc6c3448f891e0afca61448f891e46b2955d07b296546b604d9434a32b08346a051818e6e2e5a247c1132556123c1069180a3270ae45b3924ca303123c34982bf1bee53845938b670ef249145f18e1105c251b2247c09b1a2251ac04d8b0f057e520c04594e101360afca418d5b0d2635bc6888bcd05ba024c3438d830cfe361c26892570f0e1e243c6877b0f7221c41e2828526a60be414d82e3049234bc3ef86a70e5207bc6c38d831a5e1a9c038825f0dea46048c9848f033e46b28c9c071232646542c88d4ea30346048bc85630dad4aae08992aa8eb71d6c43852ab8cca026c955946b28b1546e6c387391b0151ae109820d1b014aae15f94e110224d4ca8d866525554c862c78650a557026c99095172a3e083404d8d851b0e2c3c5e692ab299a0af43c3885f0e2e51ac2d6858f0c9217ac921844b1aed547e049820d1799546e15f809b05f20b8ca4554599c1e2c9c6888e0b28b2129c15e85b72a1f1e0ca87551785ba0b7c62b513d8a6614b43234193a28a44f40c9914aaa23038c3c054ff8d16144c1d494c18c061cbaa5ec5ff2979522e7078db117c651646f6942d85b2522a13cce1117c60b8413c53538136073a989ceb7285a3014750877905ba133c98953219d6e50b475c8c050e331de416f924524ad09e67078e1117c64d4ca2c41cf839e08341088c6e839f31e410a8d108137026c38c8fe501360b1c0e78137264240f42e485d30d2219fc3438279141228147868f0b0a263f7ca8854ab89b24942a15c55329fd4c8604d81cf026e09e41638dc504925304a8552498ac61c0238cc1cf026e1c6412750918b5a4c5280dc6a91027102c3ccc4cb10251c6613c811f01d2026c80d8f0d140a073c16390911e161e642e487188f33073c09b82c70492) (q (ReplayFast.packedGroup 6 0x4dd46b390e925b235dc3c3878b0ef6217c3a987590eaa01ac3148633079a0f3c38b8375065e19bc0d9402f89d6071c5e6828f1a5e344413c86190126026c690821f05b20af425380e30e0a4aa408287870ef61eb442f87530eaa0f14a7181b11ade115c6c1866b04ee1c5c11f802f0a461e4a147c1c7039e3504aba84eb038e2f3404d8d21057a129c07187051a22024c16e8ea929c247b41498d772552359c052949729421e1c3c5878d1b061dec42f87590cd61d5441194e329961c5c0348d6f0b5a12bc05b80bb225a08c414781eb079a0f3c1b6832d076e0c6c6a74ea9979a344416e809b1a42361c9a9957b29990aee2f5864884f351ac68841c7a0f61de492284eb039e09e40e382bb1d52305474595371dd53aa683d8779248a01bc04d82e91d66181c1df92eb09aa3dfc929955f1c463ad47508ea90cd6543c2d68649252a1f6c2c882952aa6503c74a904b0cb20cb48d25253a0f61df43d7806f057a026c5fb8c53180a087c33582772a1e072411f4f7f85d2181caa783bf0b1e1aec35a86490c9e4a543ed829502c60814050845f003e51f2759d48b22524c4cab7956c8577071c9e782bb29f23acc10b8f7e85770ba483d8779248a4f7c15d8eb305b25562759c2171d650aee10b8c50838f546483d94b30efa1ebc03782bd24a6555475c8fc3043e0b6433582770576543c0e3823eaaab1de492290950e6e5552a8cd07b0ef2494cab892c31d72087c22b95191f394b0e922909505c24b0c2259558aae3301410f8457187a546633880cf2a3151b6847844b1c0151762f591e38b5a19226f0cfa90e723eba13cd07b0ef2491427581cf04f20bbc8f18de1182a47b4a2e8dc50c0e51660b0820123af0a8c7eb4de185de41ec3bf87eb0ef24a0c922806f013653848f6957505260a5489494a123ae08345f18d9f12ee25ec7008ded0cd6132c9dc950f1bc216b4a5e826d21be1624328864907a60fec2f583cf065a374a8f1d3cf05de478c106957128b1478e17786bf041a51b40b091e284f341ec3bc924509d609e460a8f112862425213cc1cf05c613ac10682f905263f5c13c557585d655c617c953d85263f5a275c4eb02263c3a275c113039e13ac5ac953d2a4e50d2a9ec09b1c6a55c4a9e8d4120f61e0c43382bd094e3c4474582db043e0aec0e287172ae719c4ab4557190b250d2a9fc2271fad54f62c7940b286913ae08993ce83f307e427541c383861dba15dc2bb0e0a038c3c0907aaa3301bca87907b0efa1ebc15d81c9048552e6a5c824284bf097c39481510bd61f6a484c7371cdd073e48481cf023d24260899556839f0a2407b8cf7047a2bfc637907b0efe1fac3bc924505c60be414a81cf2a622ecc484890705c6546467c8607077e4bac82586cf0d92336423a848127723334a5e9409076e437c2978648aa330b848888cd88513044c14454ed82d607faa67c1b524b64f2e0ee92bb80724a26298814c955b08a433c840e85130a2407b82e305f20b04a98428981ee0a2417182f9058253b2144c0f705c655c407b9289299e0b8c17c8295058254641718607040a48dc050801f2576412c10a8bcd0c0e4bac23a83bf0d921b3c171954f0d3e0af4253809b042a54f4690866b0512513ca6594e3155a50241db831f1add0a261718607040a024497584bd08ea11fcaa783bf057a129c3bc877d0f0649143d78867020a1c5c14485ad279619242d58d6f21be14bc2968428aa3303dc17182f9058254fca8c907b26a5551e9bc9094aa7f0b8c17c82c12a7d533e04d94cf29c2181c160869f2a8d533e17194cf2ae30be41609572a81b0b84a065547842a54f413d8d20a99f0b8c17c82c124a609eca9f8d8318a63f0c83d82e1299e1de2a9fd2532a7e54663bc92452a3208549ba5519aa32425410a8d86aa3308545e65253813634845fb8e7320f60b8492987788367199c0d954eb83c206b43a95289839e03dc11ec2e3250d03de11e8cad047a2bfc67b80f7058231bc83d8779248a3264ab89288847b546411e8e8a8d1328245028edd1dee0ea418f8689090d4f2e06793ca847b55f4aba9519023e03dc04d82d3107251d45ac952d107251d4788809b2ace55dc10f82b105221de43be88690f6a1ebca75815102f2499411e85eb019e551c77b84431e0153ae16d94eb04bd55f6a8c9579813638d2a8cc0f7058253b407b82c12a3255ce10a8b0eaa3303dc16095192ae554fe83d950caa3303dc14882952aea0b04abc95312a32044c16082152a7e2f32a8cc3bf0c0e54643ed553f842a0b049a9953f2af71e1c3bd950da9c65432abcc09b1a4241ec3bc92450136388c0898bf72a6e3962abad575286555dea719568aaeb03dc16081ceaae354dc66c54e3856a128406780f2a9a304bc2d681dca11f0b648475253a48a444472c40f781ee494c94a8caca513044c5d95253a866044c07b8c799766326463c82d72ae233dc17c829d05d24a24a6840f7a9c63c3ca71955729c6494c0da809b2ace20e4a3a8e3516b23a2c788821f094e03dc77b873708ae3c32a71d29524a7494ca195349807a4d22929d4e324a6073aa86c4571add494ea869252a37b02948de52539b620be414e82d505d20b9c75c94f1180a495c9bc9252a66f035c2658261266e040aa86d57504222c9c253809b1b3e087c17c94e1053a543407b84571bed55d604d82750422) (ReplayFast.packedGroup 6 0x8c610e802f013608c459a8e711c6a2fdc6cf82bd05820b7492b953b0f0e0be43bd83c50eaa394412fc0690a8508c610e802f046237147078be3058243a46d894f305f20a7499d8779248a51b2118c25f023e545c1188b99168a2bc4a3392570e721e1c5ca885f0b1e0cbc2f586490b5a17549aa835e865f490c1974231856a545c118846329c6115c926446385820be414e82b50ef21df43c192450f5e219c92b8c55180a129c10f8457187a19c406784258e2e5344121423185820be415a84250462163c2a185d50ca2192403483d30bd61d5407a91291f0631542338463235e4252118c23104263ef2118d4e310da545ca8f92570f0e1c1c11884410f4d208e2d686650e2d08c642f82b5094e208c118823928c121b67cd87391f2d1e9ea8b951f24ae1e243dc80930f4e3adc7de8fad0bde490a3d3d4f11bc2087c3d34425aa2e1de4922928324ae3154972858f0baa194432492ef07a617ac8948c33099a0f3c225945a84bf08f408f421d822650cc089802f10da08749a9809b16b238d47458f0d043e09dc04d8e35056a0b3c0ec84030ba63b7438e927d078a1994258877d1dee09163d7893c843b044c6e281131e22044c017935310da2d6404d8e35056a097c167840301363b741e287790efa21a43d787fd059e100c76e84a51e1a282415a82ed0e1603a492e81d90ba649f438e84b10cca4fcc77b80cf043a1bac210842508d20c3439482419d9a17ac95a421d8cca0904122821d025e09b4a3981b70cb2144c2c49314a6a721b4089952c90db044c4368dc49c831a148f0486d82263c444368113005e390416784032a16174c2c793529c83026c71a8e8b043e2d6415a8f0f25c6163c9e48e8b013638d42ea92ef1d9a3bac22b8ef729c61de44018e4129d14f2676e944f0efa1ebc22b8ef70ce2033ca5c5353a6a6192299ac2cf080521b60898dc510da00bc1678403266a174c9bac58f297619429a9c5eb01362d6471a8edd056a0f147758779012e133494192c2a66b044ca85486d822621b47885315827206aa123c2470b7d21b6089802f262a21b46e2486f824e04a40d1486d8b1e112c12f82ed0136282450293350ca219241e985eb26a61a845ac8f0f1e023bac26480970e5221b4437877b0eb2513c1e78edd065a4bbc76653538e0209bc136845702d208a434e84f90c2d08c607182b70ef61d544118069046253aa99ac5c50b9e411c380826d08ae08a434e531582264b8a989c4b128414b0e1b783db079949be067926ea1d308f40174fdb8146042a6c0c22704d91e967dd955a805f00bc8748d40851f174438d41098b724fb43bf402f805e43a4aab402fa1d22d64874828f021200bc08f806f0572038c04d93cf10b238d476e8e8b1e22087c7ed84a50e0e0b6c3bc877f0ede1fac0e29314805f43a408f802f096a042415c80e321d20a3c04d82f11b02520c2e88859052a1c6c33292c3262638d47458f0d1e22087c13b870705b61a9c02e81c503924f243d253138cb21b5c92f94b4a5873fe425a85d10e36163c3ad86770c92180498592aa9ff30c0c18395611ff1360687493ce8eb712d46c041738eb61ca2084d0e9023e0a3c87492c3279e022c3cf8161005e4aac17581610e161ef49ec812d05260a8c114827d040204243008605291a12c40d485890c7e05cc38e52c3851e43a4961802ea5b30a5482552c3a79e54f4a4152b387f6164432852ab8b1e06a2954d4311829494e75c82771f85475e32c86d6a1d30a3c0178f7f858a4a523d9c4a521a913ae258871e851f00bc275828f161e2f343d98d87023e3ace16294e08f67344416e809b1a420ad438992570f0e1dec1e294e31ab635bc25a8eb30f664ea46a04eb38e7a360c3428d411d530b1438f428f89d60a3c08f4d818bae2dee341871a8e4312d4390871f0b8e175c99a428f851e00bc1628b7b290613ac15c820d17c650743bc9245102236c4a9b8dec96f7085ca358e0a927b033c1204793819e19b412045238aae144a275c11328690dd6342871a86370024051427985da135a12fc2df1e21073e10f87811fb5071e258869a805f073c275802f038e047c04d8e7118aa36145cc952505ca097c30392eb0e5e55d426a86a11d6e3eb416c821f2abe035c3c487b904f2098a12fcc551f8a134417081b31d6e097ca6f909484bf026c738821f0f0e1e243c6877b0f7221c495584571f821a9c13b825e84f305443ed41c7805e361410b8fbc83670b8426882e502c206cc3c6887105f20a4c14a826b295e0802017c4eb039e00bc13c8b5901362cd415b8af101ca2c3c382828f05ca071c30392eb0e5e55d426a86a1168a2e2c16c821f2abe035c3c387890ea61ee418d41c7961e0a3c5cd9575168a2bc439b81c7172d0d7e15b87170ce2115c5c141c7a81a1e2493987b90f161d64aa0809b166a087c5bd81c7065f112c5c541c785c2134406b86af038d0a3e1068b2684f300bc58782171729071e131945f02a22d942c981a88367425404891d704f900be38284eb01c60af40e38bcd051e34bc01781b304f2350430382f30136348410f82d925d60efcaaf84d50d421e1c3c48d770ea61ee406b831b835a0d7c1314279a6a62f346c3809b1a424b0c3bc950c8367071c959802f038e13ac5e6828f1a5e546c1798d8103ce026c690821f05b2250449e82bd094e038c38293df2552))))) (q (q (q (ReplayFast.packedGroup 6 0x16240d542318b1e0e8c09d81aa82c7122c08f848b02c6019c017809b1c6a139415a8edd078a1de46e280e30cba50fc9d1808f0ab617ac74582d7013638d410f82f501d24a0c38682131e1617fc2e98eeb04624b0c0d6846d08dd19769d18dc51d160b5c71a821f05ea03a43868f0f0e0a1dbc0d682af0cc21972344c5370bbd139604d8e35056a3b741e2877925063714a1f808f23da17ac7808eeb098e4b0a0b1c48b023e122c033802f0806058a212c2b50f4d058e04d8e3502c63a2c10f8dc505ae3c3c21284e51ded10962538705056a038c33894e3019e1de43be87830ede1ebc43381ad084913960b1809b09ca115c11544e5882e4e8c047855b1e1e1c146e281631d160b5c04d8e35043e0bd4074837f056a038c38681a50baa17fc11881ad0ede1de43d5875500d2077c344812f09ca3c320d2d50b1b89058e201807ba9ae50dc04d8e351e1e535c786866b2746023c5028a0902c617fc86f813b0b12077c03d81a528251e9e93794e28f4b01941be474f8b92176486f45dd85ea1c34074925d0bba49f234cd1cf002b006c00a80a28cbb55941164601a9ae50da2cfc021036a521c04793a30c121984289822d0b3e04ec00d800d010e076a2eec5c92a25122e033835f005d11be941876f08de4b0a1ccc66d1f350d7e16094e0865f0b5c3a74245843e1e02118d25d055e077401086610276144a033c067048a3c4210ec5d329de1c72033c21d005e019c923811e80cf019c0898cac80cf0914033811e845738d478682771d15075e114826a83ab087c11f416390ca3c3a09cc16105d64992033c02f04560b3c122952d005e08ac1af81d50272049c10e81b505260bc412281d703fe058c1788a0900ce042c011847f018d075e118858f03520874017822b04620d7c2c781d7065d0d7e017822b059e0914a9693b104610cbe0fe8648846300bc11582cf048a4b8a115c22b043a0bc4074802f036a026c197870b055e08c4115824503b10cbe11582452a5908ae10e8245005e2d6419782f101d206d404d822b0e164c4c20182af24ba00841cc925b03b638d474587a70ef221a41af43998456100c989832f013638d43d3877f0fd60e62010c50f004208b21afc5d90b920b6c178835f24ca17ac23194e886bf05940cf85130cee0d7a1ccc0e905e206d438582af080601a41cc85ad091608b400d800d010d122e33b871f09263bac86a8edc8733100c81e871d0272473c00d808684570cbc17880e9036a4b8c5048a0512d2163c115925b27321c3c24582ae8457163c0da82f112d203a404d822b27320e64a6c848b8cc21974380422b8b1e08ac17880e9036a40f4324813b027240dc043870f00360abc8e7835f8cc21c02115c2f101d206d42cf85d524b6417c040807b0e1e0abc115938f0916008a197c2f101d206d40b0827d24ca0cbc3858403055e497411381a102724e3c98e92852a050cbe178816124ca4b8c5048a050b1e18040d1813b208e4f62122c21d248e00ba118c5d3038f40f438e927d027619740e3421d843a08c467c8cad15fe026c64282b517661a6484a87870ef6450401782c1080600bc160823d18f108c610e811f048a384410e8b9b013639cc15a802f04620b3c197835f1eca0f143be87af04263efc2e993a90e3a204425886651d72494c7ce821f12790d7e017933504610cbe7088c572a2e026c7398b9b059e100c989835f0f4d09160178231059e08741978245164e2bc4a8b92570f1a21c45ac84d1102254cca378728848b0cbc01782310bba371404d8d9f056a38341678a270ba6204420193a90e3a36c4a0e84b10cca087c13b877d048a37da2eec32f04620874017809b2a2e17743d28e3524ae1e1c3bd82b5078a4cd476e47a5aa2e495c3c688710f0e1dec2688093059e026c3d285d327521c74408840309621e9c9f98e6f1ca2388c73091d70d4e1ca4a8482f90bd604e43ef829d237e07842c8931d1c860c348e147a5aa2e495c3c3877b01364cd43d283c5056a084c73647a59ec21cf47af45dd843a047c10e809b17ee0ad41978c53005e08c416785dd0ba64ea438e8811080612c43328c05187a1e9c10f827724dd177610e87a4865f08c410e802f0bba047c5789467059e20445a2886d0b1e46fc2f5832e90db525419745dd805e08c410e809b0bba2fdc6cf82dd24ae1e2c3ac84d10126026c16784031ca2084c736858f237e17ac9618e588bbb00bc118821d10da2f8c1708909056a0b3ca0e94e30bba4bb46fb4909a9261de2436d51710da0ad460a92570f0e1dec1e294e31dba390477b486daa2e0ad4167881108064c4c3d387790efa49143d79257180a30f43d2821f019e54242e9812f0e3a199412147a7856a538c92647a584263142231c4c92a8908c610e802f04621e9c5cd811f1f8a026c73982b51f860b0443687870ef60f143aa8f6500d2118c3d2486d9c22545ca3c8c568f4f1e9c70687371c1d1e9e3d3809b121239c23d3c7a723022e623d3d51701c60ad43d38f0f1f82315416084d124ae1e1c3c4878d0f7221c443688111d6d21b6383821f04ee1a9c3a9828d0e511e9ea7382b52a2e0b047dd94b324ae1e1c3bd83c50eaa1cdc7b0806908c7150c17c4231843a00bc04d8231173638447398f1118ae3f1415a95170582118c17c94790f0e1dec1e2875504be3d92231ce1104263efa1afd47b0ef1) (ReplayFast.packedGroup 6 0x15d43769118a997442c41b90d2a36b14dc29d94b90a8e42b48598631236952e619392f1221952d687290d106923feaa59c51b0a324362997c51b068e4cba19ac04f085e0cd2a57c6f9265152a638694a8a75b0b2c25593aca92f0ba43985495805a148418c530f805a06742a29347253515462a8930e9f431cec7d05493857e452417c5139858244e2a47d27509bd20561968814a91b0b1438e548b8ba20dd2a43c2c5290551f6179872e86f3171c1bc547b813246baa3cc4dd0ee145e615a80f2a25745e405b912a81e31294078546f8e76539a730c2cf1cc103fe16c80fea15f06f4857535589324d52a36c2a9005616b414b81e08f2f553c3cb40df80a2037aa35c2d905c236e2a33c221049a0a44136540d85725032a30c45f08960cfaa2dcff51a55513626184c5097e313aa22c427049951060499444a247364ca278b16815b02c405680b5224550fe05e80bb223950860098009010950762b285128af302ec05a80bd22390c9601d8324875b0eb42bc541585961c8aa09c20d1a91452614d82910495063e00d800d011105e60bc818f22914f3e09393cea6470b1c0ee932303c1503e25c8722a81b0af46a34b6387da0fcc5b15401801a088caa55239859248e28a3c0870286451c8c946938ba61a4a9f6d505032e066c85f53cf825607729e4c497092a3b62545c499092a2a2a9d5c5370bcd4d4e2d6802aa6772c1c1068b1ca66f06340c79150a62b14b4298824a8a3f14bc28f53038932125477e52fd8d4e1abc78252ed96c201c47724b6d8936125c24a8b6ca5cb448405d9150a2a70b1ca8e514b85964fdc3915145a89a452c0c281992289452ea26914b0302454a88ac12722294b2616e8c72a56b126424d849716ed4aa66de83c51639027e0058009013d3b161f68ec4a3eb0b1c8fa4b878932126c24a8b86a3cf3a448478f06a22b04a40d0486b8a6a0c822bcc5352229064e17786c903ad040e3c2810283231c34110930282fb492c93f417b82f605f42bc817f032a064a0bec17b033a06240c9417b90d605f40bd8191032521ae43591e6a4df05142968790a4af014ca72525390064202926c071160d48b61068dc2a3ff126424b8ee29e4f0fcc79351f9978208345ec51d7a3ae08441068c64a3af342c10a8c72a39f140c27b8694a3872eb410a8bc09b9f0fcc1f68dcea3730b5c8fc4f538932125c24a8f52a303093432c9141aa46505289ac8030861420625f84309f7b143c28286da9f2f538c9bc908e8cf319e4a9048398a1e13f434d460185ea18021bac4b106e91cae7f293ab2769071e25883970e3d041e3368424804300847de8838818b087c3ef406782d609ba017c52b0a661c02010c09b038e3ef40d282f3005e4f3c1668f97182a44d401087310e5e12f426a85eb1d163bac9548f0105b2035c083878b0eb24b0c8408edc80431c340d282f301ce4f3c16681b5055e008400b86611c160314964928b0e56019a89ac1c705de00bc89a81a502c209bc0e382ef005e44d49e782cd034a06d409c860904fa3e5c00b91410276282486f5141a7c64c640ed513585860be2894d2c91c1543a62959266a18f182c36d4e418a761a5a1ccce41073239c2720c66b1c813efe8e691bb04ae46e27dec117005d020eab38cac80cf170c04180669f770bd4073870d05a254aa7cbc10d005d3e0e00a8e0a81ef19c40679134805f00bc0bb80f710710c6e005831a9ebf002c00480a08cbf494432f849082fb47fc0be91529cc3176472cc6830e39390e9c790f48c0303a4386925d2a5103de0e382e9144e03da144c2d904ea087c99b40f78512047c72180f7051218040e34e4382ee00ba705c6610459378616c9336851300bc0bb82888b3f133404b859e99e712c493e43ab856a12841d547d781c6039457844038d1a09320e3c1c7080633e410c8fbe8807026c2018e6d1bc238d404d82c104264a546cf4403838e100c679883888c71f5c77542db85b6118a679c117043200ba628c2df24ad100e2018f0a972b4a8c9614403822e37841608b95056a33cc2018f5f078a1de4922811318a20b846288de10582495c94a8e0a99e7071c1448cf29c8319a47304de1838e54c263cc2c51021289e16282f892d30b1498941c782ee071a49ec56125f924262c7940a90db0b34840486585b20b8475c47df835e0acc3a947ab8baa431a2cfc5f92585162e15b871689cb14dc0d5423f8a064d620e3c02f047e071c0ec8a0514124ed47f285330cee06949e785c90a26160caa4448b89b6124211fd2e3038f045c017c48b195a122c017811e82c7523c888407b859e510200bc01d002e5002033c13b03b500be04d802f00ce122c03d8163038d08c616782ae838f4e8c07482f3036a1c345048a051e1e0b3c157859f29ae1d3c0e34163805e019c03d808f2746122c5048a050e261824a9383a90276162c0d5407b80f6122ca19407b8fbe122c08f848b013638d40b18067005e122c03d41e98276077a03dc29109b21cc435080e3059e0ac404d8dc514122814787870500f6139476e8e8b078a087c3bc81a5046208ac0f4407b859e3c3c3828a051412371414884d90e621a8407182b1013601ec745821f034a17541188f0d045619ac0f487790f561d54916823e83d30b5c3da81e90edd058e0b187df89162d623d3c58f107a197609d81a288df1624a80446d8276)) (q (ReplayFast.packedGroup 6 0x145429b853b027604fc7ff90070c621bcc274882d0bf649ec019900325a23fdc1d78385062600f4aae85bc807b1c2c01e94611ed900f633885b31a3900ce7fd8fff0c623fbc246847b0e1617ac9678ff70c960ebc1c28e531ed219c41894027806603540cf80271ff615140bb803d1fde146c8c780271fc207f401980d5033e009c7fd85450e221c3c14c82a10e1a049c027881725420ccc805842b0ac61b7c28982f902c2509451189670bf2400a0fec0d5033e009c7fd803d1fde00cc2a28feb02ee14dc29d9007297220b493d85251fb900f601980d5033e009c7fd8feb02ee14f48da90550ac6402c37684e910564bec40b8fe080530a641538363005100ce06a819f004e3fec1958299054e0d0c1a392ff1fde3fdc014c03301b9009e19580d5033e0a64153802700520d0c1a694b501ba43cc019c427049a00f2014c0d5033e009c02380330fc61da40fe802920d900ce01380d5033e00cc8da85632212030640b9084806700cc06a819f004e011c868802d03fa1d843b280c125f64b0485f870f0e1a421440b91090ac60a04129844b0dbd07f60bb805a81831d8497d80c1221204f4882829905421c3417c87271e3504f6388870d0abe185c0fe80b120b10306388870f0e1a158ca7586d708560584a1485490c2e4412019c0d5033e009c388870f0e1a1b84019853f0a9a152488491050dae058430b40338dc203540cf8027217e011c0bb80330a7614f488390d10dce00b406040338dc203540cf8027217e011c0bb803321a200b409e91070dce030688494eb0856030209ec02d01aa067c0bb87110e1e1c2c7208695026e105c02d876324f6525418a910306fe179a019c6e101aa067c85f870f0e1646d42b189eb2211009e02380d502ee1c443878545069e04f4181853d236a4c2c2b1833d004e4bc401986ed268e446a019c7110e164d6c27486190c764b5c87d80332215009e06a813d236a158c0bb834f10564bec4198271017a011c02d80270f3640ec40b90188f371e6c40b924122011e6e9209082867b035409e91b50ac61c44387853d06064c2c1a78545008e05dc86090c50c4e5344274882b25f60cc41dd90bd248202dc80f413d869e15140bb833d0f3642dc86190a5027a04dc41d903f805a20b493d903f06fe02dc058901f0dba41123cdc79b069e011c31c930ea14b14ec387870b1c821a743708417265e49ac1a0479b869e15140238177214a1e6ca1450a58fc61da402d802920cd1e6e19e90d901aa0d3c83e842b0e1e1c3440b90dd0df653a219ec34f0a8a03540bb870f0e1a1e6c85b92f110564beca14842b016e4094058904900a6017c051907d02c2059440b833c8f3705dc1a78047214a1e6aa75c70f0e1a53a62b186d4a84b1c443868616a0ab1c4438586190c7618c47fb80331ffd21562b084390da90d0628d835526fd0126024834110a900f601e8fe290ab43ec870885520a900f601e82ab05325092a73c5170a32443487e835921d9537e38882ab05421c342ae885503fe185aa12d241284a0782a6cc2f90c791f0e3e185508a471c4438783050a454e16388848d055a120c23d90dd21960c1449e53478a7a1c3c385842701ba1a541b186e1220241d431b8029268e13a29a5c6ed26964e12a68c70b0dc21b948618427239d53366ed85ed1ba950e63869502a14b20cc13887c4a117511406e433b87160c5a141c00920da0cec14150718dd61db24f5c6e7220e109c34a49dda152427c8528359215927460228842904b158441247c586aa1f12020c045060a1c44387870d024e46d428985150a7627444ee88252116446c379804093bb1c3c38689dc93a31c3c38689d113bb209488449d18e1e1c341aa90dd104b10e436f47a1869e0d54865433d8dbe437219ac5170c3615c206ac2a7054209a40bb82ab09061c2c38684890352536419e853f0b0615fc2a98557040210ec06a90c5216a422c88c825503de36d46db87371b71035606a82a1054e09a44e1833505560a84100870d214a43ac12b89dc866b0aac15082010e1a0cd483b90b104b210bc4e88eb10bde3aaa19ac70d104a095c3d087e1066a42244eec1ef13a336d46d786a51b710cd612b870d085e0cd47588eab050617b483849c385560a8410082a704d2426c83c90bb2182096c21794cc8c7b095c3758e8e8b270a6415082f9054e09a4a6890ba867b049c15382a104d206a429894d90e221c3c14c8483091246d42898305087618f437f859305f2270c3e989e3067a50e485d433d93a20d2483e90b721b210bc19e49d19fd63f8412b842f13a118f60d4848309120c1421d82a7054209a431e89c30fa627744f1d00b21de0d2486e49dd8e1a277412b825b20f11f4e7f390a50692427a31ec305054e0a84134817705320d0c1b485910fa60be431e9077216a09644e0463d89061224182843b0e1a18f412b89dd93d6274435289e28c7b422c88082550c7a27723e9d09b20f242ec3e990c49387120c244830508760a9c15082690e1a270c5168a3b0d5e431485a825521155366387870d0aaa1bf436b54d185560a8410090a520fe43ac12a81ef1b5153360f78daea36b1c443878127060614f4289415b8e221c348da909b216e151c41b929b218218640ad51b5860a1c44246870f055a120c23d8127236a24f4289853f0aba533486b90dd0dda4b5aa66c51b106e) (q (ReplayFast.packedGroup 6 0x514a01ec53100520004388870f0e161c340938643200600f480585550a26015c8ef86f90b3610fc34a40578e1655741b48a36807b00a4393829905421c347f582f90dd63b542c68f1a8053000414c82a1054e0d0c01480570a62030c8f2823b13c605040fa80d5007a15643e980df2006091c7ff81fd200e1bfc13594d91fd5091e388870b0c8a177a0fec7270c3a07f206fc343018647940a08057005207d4000853101aa08ec4f1829905420be406f41fd8e161c3437187151f9615ec7e641f583ea0d341a490ce83eb3fdc1a28fee807b0d0c06191e5028200a402b80010a624d0c093870f0e22144c11d89e305320a8438580d5007a0be406f955d143905061a180c323ca00a402b80010a6208ec4f187110e1e1c2c38681271fe6432c1a990e101aa43ac39381410ab2144c9a1803d15c643b438a90e682830d0c06191e50052015c00085310476278c7f990cb06a6438406a90eb0e4e1f4c87582ab05421c3410081830e65037e386834921ae42dc3938197196903562a9939e8187015c0148343028203740008531047605dc27381f50dfe1b844f187110e1e0a641538127049a4a2495d801101aa144c8f7853f0aa61f4c2c980c3069202dc81240c39fba3f8480380c301bd07d62418489087611820bbc001091a11ec1d8941b075d050602b8531068600040a0859d0b36154c06a941b02ee0d94326417780ae00041a18141053214c42cd85530aaa156401482a1054e1f4c4f1826b05f2110c31e89c281ab0004246847b01aa3fa41d88645076d050602b800108f612240a0934925a9050614c82a70805035615582990a4d015e02b80290686000414c82a7296a422c9a4405780520d0c00080572692037402b8299054e511202bc7a11fe60d1c7f7403d8c8a1662014c0d5007a034c18280010e221234156848308f6049c01490d10a7a4d2409f893d215644241179071217d00a601e834306ae050402b8029033a062c0bb9299213d05de093853d027e426a02bc05701ba1ba42418305024e11ec388848d055a14f449e84270dde446a02bc6e10e1e1c34024885521b9012637690b680530c1419580010e221234156848308f6049c0148fe90a7a4d248da91e501ba070409f893d045e14fc2ae837f082e015c0249119084e445c32a8675108e184c0afd34d211101268da853f10b601148f2837f00023fa40e0882d105617ec30980490b42186c2df4049865601242418305024e11ec388848d055a14f449e835900ba4d34843405793ba42c42d0861b048e0cd2014c00102be4364014909f1082015c42b825323aa10ac21c90d721ba150442d86550d6500a60a88547008a537c86b885b1056184c3b38253005241f412d90dc82bf0c1419587110e1e049c29d813f0a264e1485b909f29be14fc9a5862321ad050601e830506560d0c0008711091a0ab414c8483054211ec15381270a2a15b428b813f127a27740a0938504d642dc17c8257191d050606e842729cd035601e80d3068600047fd8fef1fd24d248f280dd01aa15b428b85190ad215ac7ff90070baa1a3467d40d5824e00f47f7853d027e3f9c8da855d2006120c182847b0e221234156893d20160d0c0698ffb028203547fb41418686037420b91b50a7e00049a4822f0c4a109c80386e50caa19d4424882d030a15c206ac0011fd214f4155829906b220a40f0403d807a0d5409380d5027e3f9c3878711060a144c2ae9003090611ec24682ad127a402c00082a1054e3f84139825b028206247f541418e1a1c9c65040d1a0063f9c15582a10402061406840d5807a0d541a1803f8a7614dc27b851b05f60a841538251256e00fc02b8fe11fce3ffc8038fd90a8e537c80185a103ea0354805826900510356091865504b613d43d1815e807b034c01e8ffa81a7049c298852281a307bc638403d868600ce85f80010e1e0a84385870d054e421401390ab04d2061c12a8ca1005244242a7828300661b8437386a5220e325c29d84430d2900ce0c3870b0002327c64e876d08ae08bc64a93690ce2441a014c70f0e1a2092013c841282e215a000c0d500020d0c94c8001004e03540cf8ff321ca0d5c1aa90e10052432a000c03d004e050487080d5033e439401987110e1602dc81480010c3218c48738537074e177a000c141004e0354019819f21ca42ec0fe817701a6000482180d109d220cc138833d20fd0346387870b0dc21bcc72090ec80030504013803301aa02dc8148039016241340fe819f21ca146c0168177029e4cac36e822f01de0dfc83483170faa1f64940876901a200043e240d38282009c01980d5016e40a401c80b1209a07f40cf90e50a3642ec01681770a7604ec87686dd0de60dfc06984e8828307f401e803301aa067c0bb82a70912049c182856500ae04fc29b853b0276050418980b7016240c4140905886270c1418980b7016216f42d98315217916f6153848920720a0483045b38de613a4416883324f609c42929063067b010c3e243138c321c443868312862b40fc41b92d121810c4e31886270c1a442a0fec1fd0066009c06a81272196015c09f8141060a0a9c24480b701624094824828180be4c420fec03d004e0354093853d027e00a4870413f8e221c3c182941c807b02f4019c02701aa067c0bb8711091a1c3c23d81271ff63fac7f983050aca015c8da85131fde) (ReplayFast.packedGroup 6 0xe14669890111fe335418b8ccf0b5e144c3e8861f0a7e184c882874d2616156c85591090d56495212ac1f500ae00b40bb800104aa0e143178cce84ab15140fa8057008e00b401480010e1e0a64150870b0e1a18c466092bd082e106c87e869508b2096a0fac0570b5a061e016865080af011c016817700520004388870f05320a84385870d024e015c87b85370bbe186405c90f30a8a4af420b841b21fa1a54370818681731c44387870b0e1a07d42c6857d0a26245448c87371221015e023802d02ee0a0c1528255017200041c38cc90836015c88342558a8a095431d901684ab011c016817705060a942a280290002095420d8cc907de4af2152c70f0e1614ec34a86e10052000414c82a10e161c340c34283808e00b40bb8029000211ec244842905060c4c1528315196e114c6684315800200a418982a5064e0f5c18a4327864e330c2278cbe864f114c2268cf4862b336c2298cb8862710fc21e8cb7197e0f5c65c42a58dc200a4000870d054a0c4c18a8cbd089a33a41eb8cd6862b1c343528cc7089a33e41eb8cde862733543528cca854b00a400082a528360c4c05d903a86271c3c38691df29d61b54855855b19364412152c70d2206477c02e4283882e151431b92bc84e71514317929a84ab0004886941b207102e600080b9283602f47ff425199a6240466485130cd21604668418b8e161c54662403180620cea0c3c2f9027b05046518459196102e605e8fd480af430c00089010e221c3c15082a7024e14c428985590aaa09ac859911b04ae324a023c047005a41ac09e81770052000423d8489082e10a429d80b920da015c832413d80020e141c3906f2836405205cc6ff0e1a32dc6688cd5087e332c8ef86a520e9015e388870b0a8a015c80a90170c3218bc2ef906e80af146c0148001283641bc1c292e1064d011e016817720d6011c000870f05320a8438580570d2a1b8437f906d0c6e1dcc80a941b05f219446574057805a41ac0008299054e09340a680391fba02e480a404780020a6423d870b054e122429b853b2a4641bc8398429070a33246698671190100f60cd8ffe805b00b402380010e161c3412a803d04a21bbc6818d010e761ce467a83ff19f500f601e93ed04aa11640008272805b011c01e90d100ae00b202dd27709bd015e014845f217e199414c82a708ae093471f906c805b015c01e910921a21c3c150870d054e061c27b86d50dae10ac84282691ff6013c014802d27da016c3b092fb0666152409e9104830f015c01e9109008e42fc868866500021c44387829908f60a9c2448127049a10a4836814d0472106c0088c830a263fec2b181872155011e02b803d008e42fc883910903160a0c85581871ff50a0e385853b0e1e0c4a0c5c047007a441c385853b0e1e015c88486fb0d2a00040148299054209cc17c844d1945011e02b800105320a84023851b2966437485b81990df60be437a8cb0808f015c0148703054a20b4415883324f64bec138804721863f4486c8283200e1514016937f067a50a480483170816131c1b7849d100d011e02b802903160c548338fef008e0e6a0fbd2fb0c261c44387870d11fa331c28985630ab6427c86b91f70bf207da18ac53b00521c3c38583150d2a105c18c8341006a3f7218ac6fb066a402a152c54500520004385870d054a062c2b983150ae90cd602387c4862b1d0c39e8d04831714ec2a2805700521c3c3858315218a42dc83286fb006a1a5420b83190fa24bec0c594eb20f210ac02783328317426c0c58fea862b06740c48fe70a761c3c385900b06271bec34a844329d50a9601490c326720a0e0ce90068503331465d867118fd015e02b800104a209541ff827385320a84385870d04b70be40a0c14119690956128802900020a6415082f91945094601e93ec828332b439d8cb2818306747f7405780ae00f40a09105007a434406091030e221c34128848f21550946319803d00520004385870d048e33fc67e8cc10e6e117c67d424783063fea060c02900021c44385941b0a6e177c818837f0062091c0608316848f00a485f86eb09da4212060c0290fa24bec060414180ae153401480010e221c2c374814121ae146c123910b283614dc2ef903506fe00c431c9309062d091e28d86e90a9a00a4316856f10564bec40b908882831ba42a680290e221c34053860d03ce157c0a0882b048e427c28d86390add091e37480290f81050601492fb102e050428d907c828300a497d88170c2641dc0288843054a3faa02bc72705320a8438682f90c523c5a01ec369007a0504000853101aa00a415582a10e161c3412391ef04020944108805684a3331c66085ef18e9091e000853100521c44387870b0e1a049c0fa82470ab2060c0cb909a848f14c401487110e1e0a6415081270a260be44f74141800214c406a803d00521c44387870b0e1a049c0a081f503fb065c86041f5998e23f466285130e6e15ec66141418052000415582a123de0804858818318ea084c66040c3818617c42fc8f3c81873cd42f78f2e807b00f432283690a6200a400082ab05421c2c38680d523de400c7f3820103de015e6ed8dd50e72376201ecfff00023fbc290803d00ae030c1b4859c8187030c37e900a8187401c7f780290caa030c7ee40df8b02144a061c6e1200e149420d87d51096557433940578002)))) (q (q (ReplayFast.packedGroup 6 0x1162b285612162274488c403f8ace4fb40008031004a186c2b385ad05320a8415d82f9195d0096016802521ce0004a0d9029016e3fca012c00101a60094881941b206202dc7fd4025804a00f61ae8035a532537a012c127004a00d409f8537007900d60c2819a804b011401a8001004a442ca0d9035016e400a012c029106e20b4419927b04e20094000804702960d7401f833d210d011e01c8fff016e40ca012c02900024f140608025213101160168029024e434c86b8537027e4e1484f8049108a01147f740358052049c01a94cb0a6e04fc0ad40359056184c1828711091a0ab4241847b024e00d48858537027e24f4858815f223100d601480010c4e00d41ae8cc0806b20b493d851b060a00a40008711091a1c3c156848308f61c2c09380350ac224f49cc853b028a44347ff937f082e0d7414040358c4e20bc3d481c1008e00d485a81ef0435011e1ae9298806b00a4000870d0e4e0d746634031805a00a400087110556123438782ad09060a8423d870b0e1a049c0bb90e1219e0c1406990f3006200d487b85370bbe4e6409f893d0a7e15748548201220243ec0c281ef106e31ec63a882b066e184c63b86af02b100d601690e101a643cc318802d21c2034c87990bd006a011c87e80b9219e00a4274882d24f614948354047805a438406990f3060a433c388848d0e1e0ab4241847b024e14ec09f893d0a2614fc2ae90fb0c364404854851b217a06249a58ff68063433c01690e101a643cc28d8177005200043858127009640bc06090f7071600c493d882d01be43f429d8047027e334c63490a90b6e409c7fb40dfa19e0e2c85e87150e1600d466940c18e221c2c9d540b98de642f2025c0010072052c0a38299054e548a023d0bd006b06747fb402d808e00d401690bd032e3fda023c04b006a00b40bb802900021c44387870d024e02e402385310aa6144c0c3860d0e161c34060838501bd03060608861215a060c7ff40c18e161c3482d83bd0181061e388870b0c7e177a023c04b0002011c1c28387030e440ca0d9030830f02e40258047070e00040fe8187283602d480741878096011c1c2803d0069011e0168177065600a402381f70316440c31a81868317011c0168177065600a431b818786d63c92023c0b9009600b40bb8029000218640c58187283640c4023900f03fb00d4000886103fa066e0cd8fe683fb061401a40478a36151438683bd008e3d243ee87e10fee20cc1fc873f0add062e01686510096186405780b9005200040c581fd048e416443090aa848f091c01a41fd8a8a146c811418b805a05dc29b80b9006a062c0fe818303fa00d40c28ffa83fb42ac37a909a83171c3c385870d284e296c39b8a54817300d405c81fd2005037e5128a5b14aa163439b8a50817300b40bb804b065602e41dd80df0052062c0fb91030c4a0dac79741f78e221c2c34440df805a05dc02580b901be012c000941b03ea00d40fb83870332407a0fbc3bb005a05dc195802906d63c7a0fac0bb2061037e01681770096191c05cc3bb00521c44387870b0e1a049c29880b90a2603043158a6a817314c41dd87110e16156405c85df03160aac150820101bd062e1c2861f1e89037e856862b03de37ba05cc0290e161c342be857b1e663cd402bc7371e61012e016817700521c44387870b0e1a049c867805721a214c405c90d30bbe18fc86b83bb0182144c2aa857d00964372060ca731452030453b40b980ae434401690cf0e221c3405c86190c3e50ec86b40b9805a433c05c90d7077602e486b85490052037c41f87e10662013c83e40b981720004430909f006a060485b40df80ae43442988029024e037c29f85530ab2435c84f85a12701037e388870f0e161c342898a73145229dc53580c18b1a1cdc53740b9805a433c05a904880af00d406090b680971c9c79a404780960ef49504035805a00d48678001008e434ca0d80bb2049011e0168035219e05dc01480010e221c3c385870d024e16b402390d10a8a145c3178573105602e447e8cc5196e33042dd8c670c96037c0fb930b21ba015c84f40df8052000423d870b091214ec0a284290502436205cc047005a0cac1b54057a5f6184c17e812324aa154435686af0e9a34142d88cd4808f00d4016817700520004388870f0e16049c29880570172011c86e85550a26245448085b51219015e86787110e1e23f4289855321ae0eec65c40478a6200b401a90cf00520004388870f024e02e402b80470c3e435c2a994390a25015e0938001005200b401a85310172433c38686e10c6a33fc2cb86a70d4a1f0c84f4047808e243406f8cfa808f16342be89110a2500d6016817705fa00a400087110e1e1c2c3868127008e00d402b852103ea14c40c58385196e334c48088ff19aa0c5c28987d10a7e16042a985550afa3344667861f0b5e4464351874c831707d429880570a42011c01a802d02ee00a400081270316094420b83190fb21da43298ff684a31c3c38586ff0d29062e388870f08f61c2c244842921fa062c20d825119ce24142da85130afa338a0fac057008e00d401681770052000423d870b091207d429d842904aa151413990fd0836339c66485b5257909ce982926b04e509568799107070a106c66441f580ae14840238035005a05dc17e802900021c44387870b0e1a049c0fa825521e6) (ReplayFast.packedGroup 6 0xc1420bc32d012a4712020c01f0032028422f817109ba101c18288bd11b2010446388bf065a47143a3809711ca3dfc4594403860a0c0c90a80d324490ffe26f83f98fd6207a1dec32d078d09ce179827287770b3c18a85d319e620e2193c0e9064d0e1617a93de86c729bc46f91f3130d0c26922908e83f70d948f941718032007c184838501420d8c0b888ad071608444594171803e0064050838b02e2240c0fd94e082e3006400f80a1012a05c21c5c2e904e60a54a7041fb8582060e10a8211123905c608b82e90a0a13f400c801129c20a54160814b2ac209cc0b8912b0662060c0fd4331866223ba1b1c385003e0064050830911f608444b38607251608544944331841a23ca184c3630032007c18489fb09820e1445e80a10662491440c84df0932126c24b8a1d110e0c644fa43858032007c26c82f510b23f6a198d1f32a6e259c4e0860727cd0c2627e801129c20b0415f814f061216440d54309a9c20afc16284fd09ba0b0c00882c1029e0e14184801f00320e2c0519561060a0c0c0d58643066202b41d3d1c122620e6e1a491c4861347b417484fd06060c24975872f0d3e11d499481ab0b2210a4230438b8c0e05843ed4385a9c20afc00884fd0582053c9d894e105820afc00884fd029e141400c83850c0e0e1e94b81a0870b0ba4975872f09aa3ef21b4c4c1098a231a1b3c09725850d963c284de86c70d041a1836307c60fcc22f8a2886c7521c123874507c629ba1aec2ef0d7e0d662fe881086870f8c4fd434187da0f8c51f433d8936125c446433b8e92253219bc74113250cd64c3874913010cc6495820d12d50176353805c86570bb43ca43278e1a52aa18cc5d127690c5e250866d249d0c5616785d30e390c4e16791d2854f4cd47fc41f5896a07d2152c2d1276a520c2e982d10972004400f94688507538c911842080932824024811711390a061ec93ae848b4de4a714237896208d62e993a880930a0455c82c5046e25ec02489af056a08d412280210ba64ea4249828301e5091611b897b1286091428784fd0a0a142c1078aa8848b08dc4bd81af05022ae41628049135e0ad4071948729c20be45248abf05aa0b8c7fa8707048a275a141c779248a538417c8abf05ce314446a428194ce08dc4bd823526ba1de492291f302262352139c607040908de1728049135e0ad4077823509fa004417c82c505822ae44a1814f2ac2129c9ae806f0f06219c8c29183046e072438b42718ba640f2135c2e927bd0126117804884ab12d4a9742518442528211aca0909fa004412a8ab3022e044c128804911aa29fc1178455088628bc54a825b13ae0b8c11a9287029d08d644e8049060a0c0c94389432ac209ac03782352316447c1a4918c84d72274182830312865584037919722420d248cc425b843e09dc3548de084ab115c53f8251822e22740678048848f0f8c539421ba5864a0c3bc41fd92e6083449c41f787c629aa0fac30706064f720cec01900224c6ca08419b81ce12b401e419791b2024c4c0418b831629342dd8946831716d42db8930830f1cec50e418593ea0c344ff4177a26a20620afc9bd1156033c8bc40df81be283a0adc2bf29c10566285850509fa143c09f8aa929ee2ae209fc13f0e821cec565413f95a21d1c571413d8a16141427e850f155229242da8ab881bf1d0451140d589524ff2069c3552a29034611082c72729030620c87c88173025484a40518fd60e32025c3db14d5012604d89ae808f011c51f83eb14d5011e1eb83e11499011652883d714dd01061f188c6807f138c01ec70d09a6494201ac4f70a02178a019c51d0ae500c61d680fa805b12ac75440298e763402012cf410e763cfa000c001004a4d2414c82a700520d8c8454029806200a401690f280630004012934905320a9c1b3908a805b00a4018802d21f900c601490bd004a14f4000870f05320a84385870d084e1a547fb80dd08b2067412d402d804a00049a48299054e19941264029805200948da853d06060004388848d055a120c150847b054e049c05e8ff31fd6034c09f893d0aba3fec7f3826b2016095c0684029817a0f4c388802506061c3c29e8029261646d42b185591ff6400c805863b0776193c386802c805300948da853d005202f482a862b1ff6154c8014029805200948da8031017a0aac1508fe71ff6154c1009003077607bc6e8857d1bdd00c60148031017a3f9c8018185193500c605e8025236a156c0148fe7201601444278fea805b1c9c7c5402787da3d9a012c027017a0092013c02d006200b47f9802507a605dc0008127004e00cc7ff8fef283614dc0fb803d1faa04fc30c8541006a3f9a01ec305004a0f4c0bb80010e221c3c093941b0a6e07dc09f85130c3214fc2ae9035216200d60c290168067009c01280012206506c0fa40278b5a00941e9817700023fec7f7862f070a4fb43288cce804b00b401380251ff600c60698ff2804b009c018802d006643942988025005a00a4000812721761c44387870d06d208ec06a90ef21d61bac393861d14763d0479e857b0a2500ce013803101a60d740194027807e00c4013802d1fe600f48014027804e00b485d819d217600a4000829905421c2c38682f90dea04f2013c03f0062009428b835d006a0d742b3802900020a8415390c1033a01140138269211242c464882590081)) (q (ReplayFast.packedGroup 6 0x48bc1a3833d944a24ac008801f01124c9a0c5c2a1007a16b40c5864708060cf20c5c5ad007a19342d682a10a0a13f40c585950dfe523219ec92b144a16e451842a1860a0c0c1b5850b09fa0d5c2f182a1023a00f41b482c5276a52349d486ff08ea12c4975929506790da6024842702b10d8e39f891886af0c14181836b023a117c02481710b220d2c1f2873f042a24421a5c9590e7e253219ec11d0092044c0fec33d06d2137c40c881b248a1dec1b1873f03fa22ac5b38958868300f428584fd0c9a4a5416285e6854304741a0804882f300f432740d58556120a022c34b06ae456201fc179000900f601f8049023200fc024803d060e0c0c02283fd095203541d885d52ac1067650e8a230e6e285a022c045007e01240ce84e309c24944123c2a105320be2022c011003e27d444380870089061651185050a1e0c0c22e844508a2116c50b8a030daa061435291a0808b01c401f804913f60f6c022404b87021f22022c4e7205a40bc27184e124a100fe01f8247008a012c01e8171074e007c0088087060627d44438071233e0a7c22f845703090e9e025803d02e20a9615281868097012c7bf83a68097044c025803f0bd61cec2618a5514e623941708095172a44420c2c18513dd0116025803f0e7e13b422f804489db0fb41f98a24891f0fb44fa442f8d0e524a025c03d02e200fc52d8011003e123c21780ef00e2021c025442f82e2045c455404b807a00fc123842f0c7e05c452d83ed060a0c0c8d1919f234e0d1c51d84ed0096117c56e44ed807a00fc217848f0b5a05c452d81170ba622ac4ac827f14ed123e0b88a22885f00f40b8803f14b60fb41238011003e10bc0c3829f276a1e741ba88ab010e26f45488071019e461a217c03d02e200fc52d8011003e045c455808700e210bc4ac82c1091b078422cc29d05f110be1818247007a05c401f8a5b07da467c8d485bb15c64ea42588a91061a28ec328859107cb085448c4247807a00fc0b88247053e1374a5d43a7807a05c428585050c2d0a7e511873f142d091e01e81710a16141430b8f7f007a05c41d3803f09ba10020fac9190e76245201fc03d02e2142c282803f0c86190430b81f5053e061c1238915042a491c4a9429fa76a0a9a123c4fd0022091a0fac17109fa0044389873b030e07d4123d29505820afc0a781aa83eb246410a924712b100fe01e8171060a0c0c0fa804b007e091c2c6836a848f0f9401e817103ea012c01f824707de0a7c48a84fd060a112c551840300b208ec8b19173085e44ea14fc03d02e207d41f7829f009600fc12383030e761264455844b154e12fc26f8403103618fc3bd956a87cb00f40b881f5009600fc123858f07ca100c1f7415f8e76057c54843ef946e1cec51d43e582e20e9e025845f007d0a7e01e817103ea045c0c34247807a0f4c0fa829f0e76091a14fc03d02e20a7a0c3c18714450a7e1f18a76833700fc025c73f0e8a2b8a01fcadd0e762b5a01ed503007e00f41d38048807b00fc1e99503009612a406a93530079012e01f819b009629320cdc3e507de28fa01fc29f007e540c008801f08b2066c246808509e9123625584ed052e49f222cc459091e540a21cc88712523fd44fa429faa0600fc28584fd0bc210e42468041053e134c024448daa061164246819b08520122246c03f0a1613f42f18517091a012228bc459085110e628584fd0872178a22cd503022e00fc75984588a2b130426f433b8676251a22cd56108b213d638684d309c6142c27e85e1060e0c0c92883b71ffa062e0c58acb12a616e452a44ad8e922442246c4e7089911660248427808204f621384ad159500fe01f81170279109e3a3874515890c9e22c88e4827b540c01f819b091d02ce26284de807f142c28286112a06004400f848d010e13a427a803f084e012201fc0b3007e540a059c48d0a1613f427a85df2a061414308801f0022021c274801908fa49a47fe8327027a139c05944f5aa06123427a819d09d913d6a81850b0a0a1844246801f0022021c274848e89db12ac01e44e9836a0bcc28584fd0582078451385de891f01240208428864f540c19392ca891b123499a9503091e012402084ad8e8e1d2456b448f860e0c0c254803d0056139c9fd448daa06142c28288a1091a012424d8041158a1d1456582cf0c2229ac26084df10361f9c99a81b51142004400f8087149a01c48bb90d4891b540c5358019003e138c19380a1064e00f446c809509ce4142241c00103b911ee26184c511d5116655190cd1319011e02384de889f16e413f444d8a1613f418383032ac20ec41d98439896a1782214ca0f0e92285a213ca0f0e8e287220dc2bf05f110664cc88f70262248a1d3c17103ef0fdc0fb4343a91e538a14fc70d24a20a7c14b87310df61c7a020c45f02e213742038041074e044c1a189ef08070c14181840322d60d1c20bc34f22b50e9e37e93a28083117c0b884dd080e112c18280190606007c05080411532298c4678a2d07c202541d34041803e0064050836908be05c426e840708ae1c34020841714d627ec52f83f7022e125444884df1032206c922877b211e4334a7193ef139225bc4d1893327821214410441788be05c41828419146207dc20b44198e8e0f84072845f08ae10645158a37092a102c04a84df20a6085c40c892b0f924cd41b78a248833) (q (ReplayFast.packedGroup 6 0x4f5a256c2150422249448d82e5002d12a635d86b503160dd2247c5c1091e4a7c23a848124fa0a542d5448f85220a7493e84790b55123615292d289071b341f243d987b2477223dc6070e6902b6056943f226202dc8bf41ff840a07f40ff446f87ee0f8c61a4087840a553c19a401380260024043444d81ae09dc35482d90c29086e10d83c48873131c1ef832d079d0de60de83788853045c74644278d76182ca3e4419872e1cc2203c6cd0d8e04f2201c4c528810fc616884b901f50fbe20584df106a10821f2c4d50e590eee165871e875f134c2558731072e4a7a1d4d47b23e50a0e25080cf05050e9e38f847508fa1cc492e8246874b32b4657874719650e8e167807b1cc249f42e4813c872f156c93e85a302950e1e35f8fce8703015495c437d8b46157409e4369a6260dd4149829125be1cbc301818a86c7102c25f84328207131408184de86b71b6c0c886d4865300ec1d683290a721c8a030c5a500c20df2008c01123e90d5e008914a8697004472141c78022071a1a3c0110cf10d06008874e867b0044390433b8022417219bc0110b850cd6008938e86630044a54432780224b32183c01127210c1600883a2854f0044a5f42a58022437a150c01127350a7e0088796848f00441d441fd8022509a0fbc01106b507d6008939883df004481b41cd8022417a0cec011208d066e0088776832f0044a03418b80224fe20c3c0112811061600893f683070044919417180224c5a0afc011261505760088396829700443a8413d8022144a011c0110045048626a86bd0e59037e008911508dd00ce2a280328187030ca668dd080bf00440f081dd00be4ab2050c01105d606d4110882101d603b4a3691930046495ca76404985460a5412440418bca14d41d8403d80220574a0840379dca1cfc770401f824214a401b93a480331ff43f440118032004408c804900820a9406f4011803200f40088a230082012422e844509a604f2008c019110e004400f87250142021c4fa815f00e2061422b814b00910286392801902e2012422e80a1142e0a9c39e8a0e82e3006406f82a7030d057e00c888713fe12843928011003e021c4fa8071030a01240a580df030e123c26184df10361deca718439298a2672020c0190082052a0acc4d30e59052e2148171053d04f694f872d05de3ef2054c2ef253d028600c819c807f13649754019822602a40a5811d0092045c00c8041007e057c08e8049007e07dc01f8117023a012400c80410426236416e847b032e041492288191142011e24d84de80330474024803f031604740248047027a00fc56280a9007a0064008801f266a021c0508a6f080a13a40e68158808f045c023417b8b5a40020afc3371301011e05485050032011c0fe823d252d011e01e80a902be1b8408e8049022605643a4803f0152047402488a111b2065c24d8745098a0b740828acb248a4cd440c804682bf0b949324159807e047419a8048829b48f40f79204829700f400c801f05424c7a01fc0a90582007c01f81170ba6521c0a583bb228e12320a5c03f290e02a42e9803d237e045c16084fd002253142c7814d036d00fe08e804902e202a4160850509fa0064008813d102207f417c929705360cf40fa814b07de45141f986ff049a053489c8645007d052e08e804908be04f2054c0a903360474024814b02b2085419d817106950566488890d02e20d8a0a5c0a9033604740248219095902a605482c5252a066c0c183308153056408e80a907a6045c08980490082004427e819b029600f4282801927121f6c22b844b08be07d4545830502f6137c9a188191036093c922877b02be0c9a0acc11d0152045c089819b048e0b8c40882930d8a09b400c9561282201240208159007a13f426d9251060e0fec1d2823b0c910c1e22b84ba8337045c0cd4305898612fc553419b83fa0474282801903360ba41719297060a0c1c19ed2ab02b10c1e08e813d00910c1600c850503fa066c1719297023a012417480a9060a062c153815708010c1608e80a908be101c22f82a70801066e513819b023a012402084fd00220be415f814f276205620cdc11d00920be4162813d827a05c40cd430381ca1c1c17091ac8543044c05041fd85ca00f400c801f252a0a5408994188317062c562874115b9062e3a4818a827f0ba439740a981520a841ab813e83171cfc568413f831604fc0fe8a308543045c22641fd823a01243a487411466010451d413f8152062c08e80490a0a13f40fe859500820a8425a813e854302a40c581fd0a1613f41838303075e178416282a083fb07f420142a18a0a508a0fec11d00920f741f88a6a8317062c08e804907e605c40549487033613f400881fd08060afc2c7814f03ea4cdc00241fd823a01241f981710152521c0cd84030b1e07d494a81828317047402481710152521c1f740a9823a012415084ed015105e684890948153062c0548305244e0c0c90e82a122da0d2419e40a982f20474024850b09fa00442f385e3058a05c408b80a90b1e0be41a0834705ce053c3e781fc868f142c27e85e30a0a179c16280a9102200641a0838681530a840bc850b09fa178c2f381170022007c04682c50a0a00640a5823b2686001463c94932712106417c834105ce02a40568fbe82f3142c27e834702f2178a1a3c18b05420c141819227243a) (ReplayFast.packedGroup 6 0x145428b4519858e064228ac0e7058604b2289c2f1025102360468a1e8a2304ec81e450f9ee20f145d3450d8c9e168c328450b80a611ea019c34f0065141e35c822904d913fe25080cf084113f6168940e895314b4295871a86d31d0c657435189521a141b441c385b2070a18bc0cf062d034e1a880d288f700042a544298c7e43a21cec2f308f50aae29694ae85330a74155415588522d1a030c39d00c1035614c80d48247048c0aa44f5898e517a19dc2eb0675139629584e489db0b3ca8444eb898e5142146c2d7051913a6295926e860f0b3c2ee42ab85560c1a26dc4d525b60de420344ad89aa101c398443d8e921cfc67f441999f61d04681441189aa0a3e16282e9046509c61148662846710649754231836a1eaa0f1c49909362c0c08b8cb2825b04ac096870d05d20aba094c70b0461031617982ae80bb04a409580c4803b0b3c1384005800a08cc08b84f4800b017400e82cf000a04ac093828f0ba6078c9da84f480bb0074167800500ba10f417482f3023e4ed42e98410887b0074167870b09d2497427a879e8823258c1098a0a851f008450f8741141507b615a83c4803b445400788f9042a2492002c11909ea007408e888309ea10f414789f1260224947fa877f0fd612940f6841113ee139c1ed81270392001221ec12d024e47c2208d0d513ed07b60f684fc851f117425584ff0a2217441fe83b326ca1c6a00ec12b024e08cc00e82cf03b508ce0958127058a076c00740c585e603120f6c06f1259073e205828280bb03a402e41c381ae406a0a6c4b5051d03163038200811b1cec50c405d8e1a0bd492e402d87c6145200eca0b042e249200bc7471415003e0078017052204b40938248801f005c17282e3003a003c490895f041623d2007c01d002e0b94174800f011a2552007c4ff0a22003c389805d0d2e005c17482e30a0e1b5c00e802d05ca049c062891b12b6260c47881310d4e47ea062c4ff0a221c4c34b850f0252054c902820b0d4e252202ec00f002e0ba422e8519003a005c17282e900ba02364c7820b122d0176007845d002e0b940e1820b08ba0074289800e803b005c17282e3003a24844af805d09da083c4ec405d802e0b8c00e82e913d2003c39b89de803b003c00b82e500ba13b400e808d0e6e260a046c01d001e01742768737041a252200ec01705ca0ba400e405d801e1c4c016801705ca0b8c174850d0a0e13fc288860f011a1b5c34b805d12aa263c1078acc80bb143427f87130bc2031448d897d130616dc02e40c5825205343538949041e2b02046c00f002e0ba422e808d0189070e39d8976818b2aec3a38acc811b143428384ff0a221cec39c8aa8801f005c173800f05ca22c445788b5035e0acc17188b905aa087c17488e70e0e047408b88d110ea038c3c093ee801f005c17282e9001e00764aa898f0416445448b400f802e039417182d5001e007408e80c5011a314410f87070f0e1f7c275401d81ca003c00b82e3022e031400e820d12410316106891e803b1c1c072821f095a005c17182d5018a1f7c4b481ec801f005c172801d0e0e0b8c16a800f024e246c4c4895b12be0acc10f81cf12d2045c4b8887d010a2d9c03780cf0385073e17289830e7e04744bb40c593ca253c06289b6811b277c39f89d2805b005c17282e305d20b9c16a808d005a253c56f89b711c2279426d8988805b00b400b82e505c60ba416a8705039e039411989b912aa27a44c782b7035e087c3a98787080508ce39d802c839f00b400b82e905ce1cec473402d811a00b422e801705ca0b8c17482e705aa24fc55d88d113a625dc4d58ab5035e087c15b80e50e0e1dbc3bc907b022e2262046c665005a3f94007801d002e0a4438f84b5011a25a417282e305d20b9c16a81ed039e26e44f488e7131e295c4538a8d0566087c07281af082201d4067877920261dba0e7c1cf041a256a0e7c7070566073c46088c9117222c443a8411043e06bca8841cf85661c1c0728233112625c44e58a41035e073a119c0e505661c1c093843d12be271443f81af082201d406787790466460a21ec0e505661c1c093821f09b621f44b694e3019e01d40e1c7790386460a0f6c01705ca0ba41738955123e22bc48d893510f21c64a71402d8cca005c17481ed005a10f44aa84eb92921cfc49f443d83da005c17482e305ca0b9c16a843d13662b6446d89df1306136e38380e5043e1f7c256c78718a110f6332802d05d20a4421e871f09621cfc4dc866d151910f633289ab0cda13ac53d41ed802e0b9417182e905ce0b5426d84ad03da2b7c56989b711c227944c48707043e03943ef87b70e7e1134285843d153d07b617482e305ca0b9c0f6866b0a3507b629080e50a461c1425685110a0e1b5c16a812913662b644c1821f0fbe1e1c28e850b087a2a6c06b86af01fe07b48ec452393be19ac4ca452191b619ac45a451d8e8a1cec56c451b8e6e26e228cc9550e7624fa28bc9170a271cec483450f8e6e243a0e5c1cb03924642256c4ad15a626dc3368a86895b12b44d28669136512b633586711505005e88a8017022612b200bc8ed041a23c408980168a172abc4d5866b15690f0e160800f0256049c00e83c3279d14163578de089fb21e4039888889eb003c00e8085266a52da276c58f10dd13a6073870b05a2497226dc949123e19ac4a744bb89a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc17d800309e20bf435e93df02420bcc1ab81f726f6486490092170d62214c90387a304ae06243b3457386fe14d417d830105fe4ed49f48fe502ba16b42c986650b6610743ff87eb071a15cc5498529157916ce53c8529151d15ce1f383d714c214a42238a388a53180c090439f910a14d444d888f09820b8c44b82fb06020bf417f839f11521354975852904d60ba42f588a30e621d143a486cd0d8e229444f814b058a08cc2f3871d1116225433283d7083a15cc1e3439f8a6a226c44784c105c6225c17d830105fe1c1c39f873b0e82228c452889f12d20b14a43889516da222c1eb85b3083a199438f83150e3a21ec04585ad00e64e748159021088e0e7a2d9c5350f7e226a2a6c2fd05fe0f841e345298a6a226c2498499051e22921acc2f509ad0b8e294888505c6044c43b42e38a5222142a68535113612fc07285b711521c1c2d9857d01ae1a8444082e306b116de0728529110a153429a889b097e0c0417e853f1102179435086bf210215f445192730e0a1d2440e88a5113e137ca4385b68bcb14a444282e90a9a14d444d84bf0e5e17ac44785bf87c618322a6c5290a6a226c24c88a5092a225424b888b0bca2212294c5350c1e1534294811713e514a62a684bf0a5215061f6849705f60bfc2df83f08a53150408b8529097e17bc38289f307da0c0417f810d09be22ec40c80e50f9114a62a085ef0a6a291c29a810d0bf6026c469861501ca132c25985288bf714d438282fb06020bfc08688d301ca132c3e587eb0bf60e3a30ac53500d201cc07d82cd128117ee29a83db14c915065298535156e125c25f83ed05f60bfc2fd84df10361f9c1c7807312a20b3407d84b3021a2a242a088e28bf714d455b8497097e0fb417d82ff0b7d17be29a84990946291a2c9c5350b2629f424e8a468b27125424b8a428a5314d453e8529135915362fd8613097e15342c985ef01ca0bfc18084990e0a1f1c40d811709be0fcc22a89ec8bdf045c50d454d8a9a164e08b810d11751536309854d1512150624a80e5097e164c14585ef0a8220622f7c5ef09bd164e24a84bf05f60c0417f87c70afa1f2440d87f909be10741f986e3146a117c56a454d81ca12fc38284990a9a15f406b86a10b26045c4fe85291335164e07282ff06021c1424c84730f1e045c4df84030b25184e29a860f822e281a294c70505f60c0417f849f0ce214a22fdc5350632008425f8fe50cca045c18c85e108ae27f418082fb092a10743fd881b0bf6137a306c2fd05fe1d7c1e3454785ba025c1f185468bfb520c56145fb87ee0f8c53445ef87c629c22f3c4b1051d1796a438969113e1d2445145e3959e1d2456d45e1942a1d2450645df87c227e22eec60702710ca616884b906520fc22e1c8e3021e286a2dfc06907fe0e3a2dec53511a60f5c46245b791160f5c44745b585fa0bfc1f18097252114d608e853480330bec18082ff003116be53894871479164e9b389648a6b045445d85b50a6a128407185af0b2516d608e845113f915f618082fd0af916ce38384c90a99006624e838f0032107a2d8c2fb05fe01c4252838e8b5f116c4f683df13f1169616e856e8b2727e4092c30105fa0bfc2c98095099e0a2c09245a1822623a22a6c30105fa15322ccd42b0b29165e33b818a8aeb0ce43d885748b2702542a345818d4210c22bec4ad222515d630181588ae74a0c3fc456f8132151a2b6c2f3067915aea4188d68ad3199414145518cda0a0a2a7c77b272d153625688050865152e3f583948a931fe420e454785fa0bfc26792a502091506922911114e1049609287ca8a7f0c0417e80d70866202c3c7908e8a6b046408e88848a53443c406452785961a1ca5145258a4a025c0498c348a4b37bc04a8be48a3b54b428e8f190e7e3c72291ccb30422372a290c247021503e691c82c901f24d8a28ec73b0e8a3c6a28dc1b50526089c0ee925b0072008a28bcf271ec5145611094a489b706d40c5947729dd12b617f83010f8d079617581e4891b01544284399873239bc7cc86711f8110462c18137247e13a43c881b90cf60172203c4c3098a31121e1d1370ea90d462e9864c84670ba416284b50465082614d8208800b00141a84233800a08ca147c005051d0ebe0028410874700142564397800a136a1bec00509190d5e002837c869700142034347800a0e5a1a0c00507450cf600283ae81430014050405f800a017a19dc00506ad0cde002834a866b001432f41c7800a071a182c005068d0a9e0028340854b001419e42a1800a0cea133c005066d091e002833483eb001418241ef800a0a9a0e6c0050549067600282a0833700141234197800a07d20c5c00503dd061e00281cc830b00140ce4183800a066a0aec005032d052e002818a827b00140c3412d800a0612095c0050305049e0028826823700140ae408d800a052a02ec0050279008e0028022802f099c38f400f86de13aa002c005002e003c160811b279e16b4846812d023a045c1e18516802f005c08d82190422282c4b1805d0a29005e08d8127011a017400b41278422258a08dd115000a23e4489812b024e003c16081dd0b5a00ac096811b0786244c48b87391215005e01080171431145e28b80208a2b286422e8514811b023450245178a2e2b7c3a08ac68a2f1d1c39d8acc8a2b284c39b8a1e85a70434169411b8236) (ReplayFast.packedGroup 6 0x43c24d82fb060214e41db84df083a0e2452142718e021614138805c8b6f0c143808585155a01722dac3d1137e09ac4e789c70006043c24d82ff06021c1407184bf0f922064293c3e309bd0f461e889bf13ce276c4b4839f139a0e544cb43d185fa0bfc35f93c129ae1a7c25e85eb07a2149c5648a71077e262c2d9d1f3013216ca293c6bf2666000c18085270ad228344d88ea912d219941418a808ad31afc9e0847f0a964ccc34f86030bfe052c5bd805c8a9708a4a2143d1917631e447143b1a7be0bcc1488385073e520c1ca810f134222dc4ae899f07ae15ba1d6ca79072a26a21cfc70b2a5e1e74165868708ee11d42e585c1074e066c14d86630e5a180c0a54395821e000ca7180cf0efa1ff41cf428f80060c0454783ad12ae0a3c52c84b50ba254bc1ca871a875b000c1808315298a0e56332828313750a3e001810f09360bec17f80751fea1dfc3be87eb0ffa0e541cf85ad019e1e744dd413392ae01d47fa854b0efd048636086b700b9043e29a8a070a6a0a3c53e8133157a000c08784a7094a2adc0908a46821f14d417f830102662af4383800301c6043c239878f02260eb4469410f8a6a04cc0878abc851f14d40998abd0e0e000c071830105fe128404d89ad29c61de408787c8826714d404d8535026627541478a7d07622a4c00189ad29c63e5c532877907a2234a099c5350b6a2ac40998ab7140e0b141478a7d00060c0429394a30ad226b22dac535051e29f40018301013615444d6444d806a4df2147c53502662adc1478ab112d2281a207c4b10e3e1c6c14985d70b8e07341be840f04cd0a3e29a8133156e12c450382c50e3e1f3c33e89ad004214d40998ab7051e136446982c50e3e4ea429985ad07622a4c00182fb05fe521c11a85c10296291c4a08603094a01d41be839513aa1f943da844c87a3131c18082fd05fe4a0c40183a10862024435090f907a115de209937287630ec426a85350e620ba450343b18a6a1b444ea86bd15621b340998ab700060bec17f83b114fa12842bb85b5069616dc4d682cb29b604b41a389410e3a12d415c85ad148e01d41ca88310fd916de00184a1056a087c3368277019e20042114107843e09dc08345b58a6a17fc01045778a6a13549758a06876b17fc24743b18a6a04cc55b84d50bce281a099c535140e000c25387130e0a038c29a830105fa0bfc2bb8ab104d62a4c2da88d309961f243e587c70ef21d643c38a650eaa423c8f9806913aa25e49e086bf0d3e4ccc92383bf090217ac4a083c71fea0f4c52383b102660ed22dac5350aee2ac41358a93011e17ac5328003094e1c14071830105fa0bfc26387cb0eb250bc1e845778a6a15dc5498003094e1c14071830105fe044c46984cb0f921f1c3bc8787243643344a0924712f1108e00182fb0602033c211457789aa000c253870501c614d418082ff0226234c3a18aab27ae29944bc91f3099e15da2d9d2a307a115ce133947c886f035c84792e7086d01fe1a583a307ca0bcc2ae861080a30b44643805107e101e603c807f0045151e8ad80b12381150617a93df14c112ce8f98964883f1cfc3a08ac2873f0bec1808495083d0b8e3a08a0c8007000c259839f05c61cfc08b8a0108962852259c613073d0eb605c8a64824325a4a438ab10e7a2aaa087c4cd14c901461d684fc80070e7c1718535000601440878ab715262af429a84b9075e281a087c39f00060144090810f15aa2b6c25c83af1429120e133898514da0f842d2410f82420e7c00180510e9215cc08784d50906170c56493d714e2151c4c5448389660ebc24185e0821f2b845108acf021e521c4748a59098a15022b9c749073e000c02882fb06020bfc2b98ae114422a3c56793b51fca1254a4385ad0cca296420e87ff0fd6164e1f6838c8ae704841cf800300a213542b98a891436125497585eb14e213042df457382421354001839f05f60c0425c8fe5075e3eec33285e113fa22ec9eb8495083a25943fc924523e627e2241d3b51fca170408d81258c06120a090c2e3073e000c0288aa515422a741cf82d105c63eec4668a6101ca0f8c0928497148a520c3a48a9680a3184c3a281171429000e1cf82e30a6a000c02884f302422a4c1358a0682431c1424c81210ae61d1c54b457386020bfc53084c107c616d426f8975103221643e480e51199048624c870506020bf417f84d50d7a09ac3a38a0d27ae04849d189f912ca17ac45d84c1013203949c983d089e72a841358a1a86ff13041abc3d70c190ca6534825785fa0bfc0c4c4c1078d01461cf8117144100c626285770805000e01882d10a6a0bec18093b51fca4c4c3328003157a296454784950ba2107456787fb103628841fb810f016623a2001c2d1262600c429a83570006014424a85931526095c503405185a24c4c1ab8fe50cca14d417d8301083a1fe49418051024209ac0c485eb140e13042a640519fca199418082fb05a24c4c1ab841d0ff6206c7dd853515260fdc02840038062000c54b83191489000e16893131fca4ed4001826b0652520c5064357948629e44fe825789aa08ca0c4c26b13f1014605988cc80630b4425c853505f60c0417f837f0ae64ed47f293130b5a199401885930312000c5498a7900a22a5a0c4c37f0b2614d417d830105fe2af45478acf00a310741f580510ffd000e33b85330dc2)) (q (ReplayFast.packedGroup 6 0x2b541f18188838f01040e382e9021e0eb4211801900621d141ca85eb0bfe181c1d1898504ae0a3a1cac10f0e8a1c140e384230982010401880030936038c975813f09aa1a842be8a9c851f071c0878423098200c43828745153a10dc46e4257821e130417e82ff0b65071e018810f038e2b5439f8ae0838f00c408787450e762b6a0c1c2c5038d00660188003021e126c071830105fe095c00c8183084613040c48ad50e0a4db20c4c10f08461304001849b06020bf439f874515c2062447185a509be262c40c83bf27ae200c35084d521022a820c4c10f0e8a1cfc57084c10006126c04785eb0c19060e00c825709f213dc0208003021e126c16285cb0306071c9d48665025a11d4147873f03122a3c9758a5d0bd60ca6260860c8313043c39f80410006126c17d830105fa0bfc20e87f925060e544dd92eb134217ac0c4428f80620ca4542401989f213dc0208031075a0b140e3828f150a0064a46838d825a0ca61ca89b4803313e41d684f700820b140e38031051e2a1412b80030bb214dc2eb85331296293c03a8019019e093c4da428f875a010412b8003021e126c17d82ff0e7e1d24567828f07623aa4a4684750b5a4bac1c685eb0fca4a0c19443b189f20eb427b8041058a071c0878749150204b41ca89b0875b0eb40874257821e0ec412b83ad875a1d143a48ac8875b00c40878ad50e8e2b0a12bc3b1008200c408782c5075a2b0c1f58257149d0eb61d883ad021e1d2453443b1821e0fb41d84423884629c21d8c3ad0762108e018810f0e8a29b21d8c5af00810eb61f1810e851f0104018810f1586292c3a28ac9058a095e25a85d724f9060e2e5948c808300c408785e10082285439f87451442286c4fc84c103064a7c047872f091e135445d86a11402016c1c483d307ae26fc4f981cd227a05320c1c031021e178450a873f144227e43a28a1b0006180c2ff81830962046c0bf8313029a16b4493827f13e5060e018810f0bc228542f589f90e8a286c4fe810f0982000c24d83950c1a266c1eb82cb290627ca0bfc4b102361c6a020c2910062043c2f08a150e7e1d145108a1b05ea0bcc45d8965021e520c4f983ed0b4a27e2018c04102fe060c1478ae10e0a000c087849b01c60c0417f803112ae41ec12b87788063000c087849b01c60c0417f8113248e23a40188990851f060c087817f00060c0417f873b27fe0b8c3c3878327de2544089924711c6100c4c5425784ae1f220c1c17f0082000c087849b058a25a40c1877f0efa1e0c3f587fd05c62a3c14783ad14b212d4a97871f1376199421143ad8006043c1f585b0851f05fc4b4804103061e0c171828f159d0b8e001810f0936038c18082ff0e0e130c239418382fe25a40208003021e060c54787411502521c5218ff5126e53140f689a6830705fc0208003021e126c17d82ff29c6060c4dd879d2a5e16b425a8a591fea255c2e98acf07d60e343f3881b0006043c24d84df04af13142d041838006538c087849b01c60bec18082ff0e0e130c3a087c90fca060c4d8879d2a5e16b425a85931495060e0bf94870006043c24d82ff0602130c07187070f921fe49ff881b05f6137c20e8665062a060c90d892e83070fb4087417f8082000c087849b01c60c0417f8a210e0e130c39d82e30f92286c3bc844b1402060c4fe817f0afa1abc4df4183800612c4a45831313e63fd4493417f8006043c24d82ff0602038c3e487f90ef20beca71841d1336199428a4041808205fc13593df04ae0b5417983b112ca15bc4fc417f821e01043a384b305d205fc2798969075a54bc3ce868726e211d40c18537049d05fe020810f0e8e12cc087817f07d60f845388969147a297425a83952a5e26820bfc4b3095a05fc001810f0936016c26f86a1103204fca4b92830bd611fc23a854d09de29c44e3854b27523aa40fb826e896712b400180ef0a6a047a256c17f27461a840898a0100b60ec62ef810e80b7000c087849b06020bf402d908082ff05fc087425784d60e1445d4041821e01040bfc4bf098a13042a088bb04d62332020c2570082094c0bf84b3095a0a2c382842b04d613cc00283b113f912b6020825704a605fc2598705095a14fc45d88e312d20e7c4658395116d12b60018a01095a2a843c38969073e1dec2df44ef94c214fc46244b38006043c24d80e306020bfc239878f09de09ac9ef88bb13f20bcc25944ef8006038c087849b05fe0c04239878f0f922064256908f0a4e2312256c8cd2a6e29820bfc7250dc2000c087849b01c60bf417f83852746023c42c81f50d7617ac41e86fd07a205fc25687f1086e15041f183c6886f000c071810f09364e8c350857c82ff0bec27884ef05fa1c143a58873105e4324871853d0ae2428c0bf909287a34a3c02a83a084af0104506826b152e095c35083890226235a1c4c10f097e0c0417e843684af043c506826b152e12fc02093a30a7e235a020c003021e126c071830105fe0f443828713057a16d435f93c129ae1a7c9998481097a17ac3e48473095a1de43c787f101ea01a41c48a0d11ae29a48f9825707ae25fc1e98a4b248e4d84020926687134f0425e848108fe1afc999869f05de180c2ff8003021e126c15e82ff06021c1407187c90ef203d442e88190ff216dc13886650e2e0e24283805c8b7f29e4a7189a8871316b433280690006) (q (ReplayFast.packedGroup 6 0xefc05982730fb61a7c32786bb0b1e4a4a06ac2fb04be145428d8527022e03543a392951af23ddc624829327de1de492295371fae3aaa293c52718da085c6754527843208546bc451b82260bea28ac5151aee08347004515822e145408981890a361d1439d85271a1e382470293ef0ef237ac922953706ba36ba293c499041a100c92288190a4e359228acb0d041a2c9225ec2ff1c06085c68742ff842608346bc40d581aa2e3212fc2fb05820bfc12f8b8b097a4a5470044bd8582084c7d4811329c2311c7d78c5101361e1c731877b03da14d47ab425f85f6491c12f432186423822147ce05042233b212fc2fb05820a3c17f81130e764a1ca708e091726313c20187870ef6513c3aa825f1eb90a3ea70828e871b0e3463b82191c050e36109821119d50bfe08b82fb871a12f428a82ff1e020bec3038f011a7e304c774821519561d141df8f050d761afc35a858f1d121924a9b813d0f0e3b6c3f393b884cb099433094fe85ff0bfc28ac38d1e0214546e1438d897a164c1c68f008b2748b469f8f011b86084465582fb1e021d149d18f050d7e15f63d381f48ae3130415e90a7043515be10b8f028ad7370c1098f0289073ee408984831899158615a80f48a9b100c9228819098a152e24b82fc8a933c142a0c7371e110f461e88f02871f0c341c744878b12502a18fc31f00d2121a29fd46303e913ce04a8f748167117c0598400889f13142794007800e113a29ecb8d0e822e4a29cc4c11dd10bfe17f8f008a6f087c18145358582175408b82f929c22e2c14e8faf086f078421b8c508a3713140c4416f82de140c27b869d249114566098403248a206426284990a4e3ba2279c4c118610ec61d8944a89e35104277d37927dd12f61c48f0089671c64a2744ad895a01cc0388b0c895b35640378b6e891313141b28402890b1d1c010448381723dea23cc70f258d11ce0e693a2803f0b1c0f040038006007a091c0030245113e001880e800f000c00344378a9e1e1a211c4cf0435107e75895371ef9103624f86710b15035610b8b0c810f167c774408185e203a42ea82c7036a41049af925901aa02040c580eb010d0fae39c8f0887a31d0c78243b1812602546f543ad8a5616621cac1331dd1031e0da82cd05e203a4820925929aa062c04380eb0446122406342ff85f60bfc1c4438d90b20bea1c4c7471e050dfe10f91b886af49641ad4329a8e6042c00a822c8643084467842578e76095a180cd7f0e8235e2147c73b051d07c60f880be85ff0bcc3039265036a1d141df8f050ac61ad435f92e9032e163c85042fd87da137a17dc73b1e110b8e6248741189d0a9e2678f74851f1d1c7da42578e8a3eda0e3c5d525dd06265e5820d17c1060e0cb851a82bf12e411a4133899e02662f8809923e64a8c1ec410f89860f5c1b791f3013217e48d740b385d2181c1df869f05f21aec35a8295027a51dc97440af8b0a191a02dc1b505e6181c1df9265209619842b1819724b501061799286807f15841e8403189aa1034258870b0e3649f43478291052e0e8ca01929e80330b3c99a832110d614e438e40038006043c24d82ff060200c402d801915b6130c07187070f921fe41718783008206241479487149e0bec153401980b600fc2f5804103120b140188003021e126c00c85fd149e0dfc536401980820ba402d803f03120064018810f015e237426284830a0614240c183a3150a2a741c6853f1d5227840e6933280b7043c39f803f0bd6062402080030936016c147948714b20dfc53a405b80b602be089804080b7016c020810f0e9200fc2f58189058a000c24d856b118623142de832880b70104174810f0e9200fc2f5801900b60e8c2ff860914d2095c4bf405b821e13143a4803f0bd6062402080030936016c54b9487148a0d5c530405b821e13143a4803f0bd614fc02d86a1015e276c4e3860704ae2582057c03f03120104174873108ea4ea42d18485058a1c2c00c80af002e057c13740af854609b202dc10f098a000c24d80e306020bf402d857d21020a2c143880510161dec3c780f5015e041201fc019008200c408781c701660a3c174803f027e0e8c1be86a102661d2446b8a970712276a099c8dd153a0e244f040b383120104018810f0006521c05992eb08ea08d49d485ad0266293c536827f129504ce02080b3027e071c0c482c525d611d404685610aaa4ea42d682350d4212f400c82e90746521c001810f0936038c17e81330afa438c37a90b88267043c001893b148a09fc53040b380820624a438003021e126c17d8301072a1cfc52c8133291a4ea433284b1151e107408987fb0c9a23a440d83d301650e560188003021e126c071830105fe2b6c38384c305c61f243c187f900820624a438031149e000c087849b05f60c04153cff5129608d418a84b10cca107454241338006043c24d82fb05fe16b42e98132838f06240208031021e000c0e3828f25d604fc23a84d52aa24ea415385ad0b8e0e543a48a4f14da113c4a54395821e000c5258a6904fe2512147c28f0062178c087428f8062107c08741c78a0214240c48041021e521c0a5848f291a4ea43328479096216ac0dc81c7098600c4001810f0936038c17d830105fe071c383873f0f92152454241c78006043c24d82fb060229645478957083a488c7fa41898062043c1d68423038e) (ReplayFast.packedGroup 6 0x1e92013c3f7004d164e2018dbf2a6e36a22bac137247d15ce2b98e391e3219c477d4573a66238ec3348e308adf0fdc1f68ede8adb0bd42e285cf074515ae30b86488a931b4c365884c8a831a1c8f0453d8422373229acef3012e3732293c3f707c60fb47a24417a2d6034c20b92148a430fcc1f18f348a370fcc1f68f288a2b0f8c1f68f4889e70bc4290422d845a51ca26dc3f307c60fb478f44d187e63b1203ec3f71ca501de03b807c895b176434d41db836a076a252c3e307da3b5a245c495092e309a241c3e307da3d1a217caf90e7e2bd220fcc1d0e76306a190c607212d0b8e1718c5f0e92316a171c7470e8a3162147c28f18ba1d1c631428f8e761d0462d4235846a31843a28c62846b1cec39f8c5e833f1d143a48c1b2922305a0bcc0d502120b1494a81790916067c190873f051d05e60cf80d5021205e411a84b10ba6108c99a82fb058a2044943829d05d2077409b848305c63a5c7278f59020e3d2a171c3ed083e137c2618fb71f2a3ac40838e6a833f03540bc83150212174c99a84dd058a531417c829d26ea53ba0bcc17905c6067a1c6c2b502c50b8e1af810882f3035408482c5252a042421180d50916123c29e82e302f225a47c98e03071a100c3c3877b29c6399409b842e82f3084c0bc448f82260422245c0d51d660422241cb8f0e7e2e4a20fc81b0ef607b420f8e6a8847045c08443b1814a02b2030c06109150c9e0e683be8497066c301813e839712e4193419f833e3ec43a08fb6833f1d2439f8fb482f3380c3a08e0882130354043810902f2117425593010ba20c6438d948305960a441fe8451033e092c328864d097632ac25491df0316072c0ebc16103ad072e5ab8e3309063c120bcc0d5010e042498084230762072c6098ee9012a3b6c69f8b57182605e478443b181aa021c0849301084612b404584bb03960ec405284e722fe116c2ba911d22fa0d3479083db1e55072e08a80868213042406a93350395120e74481071de9108e08c808682230b3c9894109810e03547818edb0ad604246098ee9012a044478484d30ada4f4415882d10bd6108c5ab4111812a133c05c85ed172904262b58f031db6021c06a811116ae04247848ee909061cf47824483894a01c425593ad1c6607b43bf87eb21aa16b42dc927d059e34fa084c11116ae129403884ab0ada0c1c1588d3f1dd204241e24087810e3c0204cc2cf0ba60c54730867709b5021e04c80d5010e4cd4a41831905220a54241819f16ae34fc6098ee927de1de4922824b017254dc6558f091d12181c9df448389062164a4182b106324cd45ab8d3f27ea3ba424d806f01ea0f8ca474483a66a067a23dc607091e4f5c23a83bf0d761ad41f5814b16f511b623d820287a339840cd4087813211b408f8edb013211b45ab83ed05f603542418f0927ea1cfc782808707a234fa043c2cf0ba60c54a628e610cee38cc26d81ed1b861de49418086890721640478ee91b8617ac30185ff0982083404b8d3f04360c5415a812d1c650e4624b830d09be0fe41c8446d81aa4ed42e085cb0b5a12e41898edb1a7e01cc0868c13098a3ba480080950fca491494180b92a6e4b0c7848e890bd60df220fc73f1ccd0fae0cd947c80fb01f401140998042026412f43d1a91e4fba04cc0990ad63c0c3a48f0507a2085c69f43d181aa047c1e1ce61011e0f0c9d1432787b20bcc16880e70e1652741e88fe5276a19dc341803504ce0c9c34f822d031e0fc21e8c2d11fca1d6c152867707a10f66730834100f60f4613386bb28f9026606a810d1e06304c26287491fca4ed478286770d06072c99a85c91db6066c77480990ae6370a1e1c6b504cd0bee24d849716dd09ce2ec85c900b9097e78187411e11089626080970be20f6206ac0d5044a097c6be8273041a381c10a8cef022e2e4410b8fb327de1de4922848310b2181c7bd8c4d0fb654dc0b08eae84bf035411292471c0e084c1088fb319de097c139c11d1f59097e7038113189a0b04a708fb909a2100c3c392450ef6206408b82f91722126c12f8f5b0baa150c89c8069026e03d415a8e6884bf126c17e422581aa3c1a09dcfdf0c0e0bcc2c790a10e5e1ad40cb40d581aa04ec08e845d033e08940e542579e124bf4744424b842a34fa0e5c56f1a7d067e9168d3e8277035408e81cb033e035409d82258976152209dc19f01aa0f4478181151826089408c8b5707d60af417983871dd23a249e9923b099e0254a9b85eb0c12086c3c3819b1db61dec2ed813b0785089665582191e05067e0e58f050a8203542b584d3033e08941778fcf253e17fc23681cc844b072c12b8b5701aa11447828e890ad6134c0cf8ef5020e38cc1638137044a06ac2749341049108961638137049645243c88225253e180c0cb4257823203520e5c45d01a9067e65582111b85035617d825f0a2a0b9406a8d77042e08547d48ce9022e2e2c03782571f56044c04d8e630cd6543c39b85ad1f5e4a5430383bf052a19243ed904b0556067c0e5425781aa0bec12f85151aee045c5c582171f5202cc0898faf20f6311c279954681ab0bec12f851501aa045c13982570226181c3a28b8f189635ec7bc93ef042a1de467692452a6e1f6c0b08eac84e70bec12f851501aa045c089929505261cec0598c4f172635fc9f782150ef233c49228fd7083d02ce94a82950c0e)))) (q (q (ReplayFast.packedGroup 6 0x4c1cd86310a8e13dc192443f8e7e1d142448e1c879310fc1e4461d80e21582307cc590e8231822afc55f1c3510962128093012a1cfc6f84419814a137420c84050a4e08fc8e486290422385c39f8e128abf1cec70c44db891251ac081443d887a194a21fc73b042238621e4c2111c3500a61e4873f00510f2668187451a0908fe2928741084905d662e874918c1029e00b827280ff01fc00881130149009e1fb83ed004e1cfc7b5407f889600441608113102201fc2a9937b047e029c33986170c8613e40dc81dd022e05d4224859a82eb16442ba84db23ca14842a3844316da05d439f86eb084a473211fc35f002105d63178175047e12246fd830d1bc908fe6308af50c1e31020bacdd70912308203fc0110582204403f92f509ba08fc17c914529c20a740ba8449080105d6328861d015a173c2e9855d087e05d211fc2c129c2029a03fc2c110220be408b829d05d2029c11f807f0352157c0fe83c9252d05d626d8175082e183233acbb70e8a2ed2339d25f0ab64d62331c73b1ed9197e7c7873b1f19197639f8e16873702c41cd465583724eda21fc36b087e541a21ec7450e92385220cc43d0831081e05390f5040d194e70c87471c25060e93e871d09624fca0b5c16b030600f4157451580561e7c2d6938c830708a40b681828907145439f84828c9702c48e5463d8e7e37d231dc3e307e632e2290d1bb0162454202bc3e307e6148402b8f328c6f10040564557a532155a31ac3e307da392a318d29702e1155e0b885318aae06a20b8c1a90a62068202fc17100bd18be6d1848917f518b61f183f30a4218ae39d8f32884b18ac04984248c5730ec04b8bea89af005426b4627a7960782312c3e307ee188e7c4873b1f1516862d08fa11f3d187e02981a8863b0c741b5461d8c9e143430b461b97d61cec5f44615984a1cec61146139bb61cec6ec46119bfa1cec6ff460d998e1cec66245bd8e8e3b0a2d0c7470e823e9a2b6d13122de18a42924425812a37d20cfc499092e379a00fc3f707da378a008c4dd0022067c9a2811f09ba007c2258011266a14740cf93450b2613041f184d527ae16f48f6808f274620f4363834b08862e1c26f881b0ef610943a2801d0a4510963018f1916ba0af407a80690b41067e26e819f023e067c2258011266a170c00f84dd0a3a16f48f684d527ae4e8c41e834b088615cc21287451d222d7c0838efc884b3a3c5ae8efb043e109413a801d1961067e4368010803b162432e40118896007c00e80110ba60c5418994db0f9e4ed433f847d092609f401b856d066e067a2b6c3ed0e7e2d8477f8ef30982137c40c881b0ef61f9c060419f87da3c6c6e48eef09861d7c2cf401189ba067c08f844b09ba147426a801f27ae067c386801d274615b400845fb9dc61d1477043e598321d1460d427d876a0d2c02e860307c90076225801f0bf60b3c2e9831506264ed4258860d036a11b400e928529de00dc01c83ed263a09f4309460d8bf6112c252860d003e174c9da83150cca0c4c25886108c1b112c00f85fb062a0c4c25881350ba64ed416784dd0c191846308873f16c23bfc71e828308d2169a309c6110e7e2d8477f8e3d020e3a4a308ce3916ba3bec78d860f8986169a306c11f27460d641a581b7863614ec0db45fb8896007c26e851d09aa4f5c2e185ed0b26067c04b85fd0bf617ac97c45fd856e0ad45af45fb898217ec3a28ee304362d7a2fdcee104362d720cfc443033d164e77787451de1067e26e844b0a3a47b400f84d527ae04340cf8593248a206426284a51ea6137a2f6cdcb0e8a37220cfc19f1831170e71c87451c75169e24d83428ad7523c0f644fd9dc61cec77244ad8b1e197221dce3d0e7638ea03fc5cf09f213dc288856a803f007c99a85ef0be213741c2801f10da047a00fc44309ba112c2f385f100fe536c21d801f023d10ee2f894db0bce13549e4852701ce3eec9da85c90b860d2c2d885ed0e923bbc77085fd183101fe22585e723da17c49e4807f0bf61d247778efb1dc238e42d38b5d07561dfc3f5863321a901fe25684d5276a13f42ec807f069610ea00fc0e9011e0cc400f45fd86de0ee22fdce371e263be45ad81071d1917c62f887490e8e3c622f8cf130e8a3c522f7c5ef0e761d0478a45ef9e2e1d1c78e45ed982e178c26283648bcf179c39f87411e25179e78b87491e3517965b08f1d25da1d5219bc18b0285007e0478359066e0c6c98e81b90b46007a2f1cdc70806305a2f0c3c51d05177e1f183f31d8d176e0608ef28b8b0f8c1fb8eec8b6317142d88c0e8b8b025404b8bd888db13549eb4143836a0b1c9af81dd26461924009814308d9170e26a85c90bb20cc41a592da8b7f1a040cb45bd837252f20a2c2c72139004680e811f058e0d6417a86c70d9a0c6c99181b70546051400843c98026078219bc3592746023c00a831b066d0cee1fb83ed16e50a1e25a833a81e313041b783d70791030624d80e309820f14038836f01e20a1c06087cc8b6f099c1cb45b58932126c5af45b3893612545aa45b1812636fa2d7c0dd03bd12b6167847708261c7c256927c8a6314c42ca4513836a144a2d3cee100e22d722d2c5d306e916860cb805d028a415a062c70d036a0312284c2cd00ee03ea055d1ab22e602ac8e6422d8a1208b499e45098a06142499e44fd8b9204d427e45998b4e) (ReplayFast.packedGroup 6 0x4b2153c4cb054d073625a834706f20732337c2f30eb619bc15282930ce6099c1bc805c8ce719dc96f466f8a02182c1f546678b8e175c0e644778bae0a1a20cc2d109724eec20c43d9a69e4b9c07f43bd85b61fd41de43d1876a0efc9eb8475011909761b783d482370ed40bf811b0b9620c40a54125824a11da11cc3b50dbe4ccc367867283fb0ad43c941b185e60f6423a93d10e6218241e841239cc20b3c9e086bf0d3e11d43ba927d03fa09ba064c2bd0e0a087c0648667047219bc3a9825d0362048a418c1cd26591276205855087570eac91184fe87ab131c9ed438f893a0dbc1ea838e867b0b2c19e46278af6065c31346bb8c0e0efc35d92e8877b131c1b783d5077920be9bc9440840b17ac932820528ee19242bd92929003200484742838ce20a0a416c1cd1f9d20ae33f814a83a3074419c4505843e14123a8c7510f0d20a68a994ee8a230b3c2ec851083a30e042ae9299040501260e88048904f039c16680c4904b161402e482387ee3a6a410c3e309111b7e1da86df103b13dc40e46738d9207340a58672903b180c1be48179ea2357c5b38b749027486c6b047f78e7630b23d2cc2b0e7e30ba34cc3b506260c5473083d108ea1fda1e1cb5b0e8e2d7a173c08f2746156c26c82c505ce03a4a6b83a707a20f0c9be9473291a1a64085475f8f4a1d7a407d29d182d0e261c48f06901b2e743a28b9e900f1abc409480597421cec5cf46238c461d043a38f908fcb0fb424447a79d0a0cb474047039b6e1d146da46538fca37ca1ebcea50e8a3a8a0fdc3d703f50d463d3873b0e0508b63298b6080af2fb457581cf1821003611e83150cee0264a62831308fa11d416785d30e160d4499086512962087402b8553053a003411648018f1a21c416d47518ef6217c3a847ff8e321cfc73d47f9876a0c9c2e5927c8fef19dc396860300b904ee303813b0d3e51d23f6c2171a891fa66a190db1dd9016e02d80c48fcb1d146f847e3a11e34aa3f0cd470e8e350a1d3c2c70e1a1a1c3ce8e610b920e9a3eec315076a4e8c047855b02591f66305904a8f8306ec3e042ad84420bb407482c728e60ab23eac2a32a851e566878ff516490ab6a3881850f2907be97e86a51d1d02860f782ad01411ac63588ee28fa7486c6ae47d18e7e1d047b346e58dca0e142f847cd9a921cec6a3460f8982130c77944138826510a0bac60f02e91f2e5e8873f17a91f1e6a487411a851e8e6a4873f1a8916f63a085bc8ecf137495887668ed31da439f87411b11030e3d180c28f8b4de490d47c3a54e1cec39f8d8e8f830bac98647bf8e823a4a0b5c4b9276a00d436f4001800205aa3dbcc170e8230723d5cb5f0e762d823d4cba70e822e7a307c7250e7e183a3d3cba70e7e2e8a3d2c73f0e822e723d1c73f0e761d047e347a196521d24595479f97ca1d245f3479b97d21d145f347978f2e38743a38e168f2f1cec3a08e148f2337a439f8de48cbb1e443a4865c8f23384c3a08e1a8abf157c3a2873f1c391e0e5bc873f16e91e066b1873f1abd1dde72a87491ca51dcea0f8d608edf2f3c3a48bd08edb30e43a28c368ed336343a48d908ecf364c2428d8c8ecb13046b64763841a2c5a3b0cb730e922dd23afcba10e922e923a8c2bd0eaa01a4126882303c11d3e3a78d8b0e92363a3a7c7470e8a3622061c0c31f921d1c7e6474d87ae523a3a5cbd30e8a2f4239acb150e8a2c4a399cb490e8a2d2a397cec30e8a3b02391cd250e8a349a390cd350e8a34ca38cce7d0e8a39fa381cba50e8a2e9a37cc0e30f02486a37ac0e324360ae43c046f387ce0f5c79946ef841a2f4a376d2b512d22db2374c7451f211b9e1078c5c87df08341098d8c849712fc1f741cb88f6072a0ebc5010495065617581d681f30a8c07c4033832a00ca2f8c5f1286d1b962f792e28133531404c44858c3212120bcc01102f10fbe24a83ee81430b1c05046e38d262cca23bc3b505961b7c09684770e3a172c0a5834b26e51b7e165812d0e3d1b5e24b84951e9d1b4e76a873b1da51b46749873b1d211b2e779873b1de10c4674887451d1d0c3e24d8497163d001e188830f000d1b1626084c5181d1b063408dc88d7b0c348e046b9a8b62cfa359cdcb0e763732358c7471dbd1aae77f873b1df91a9e3a28d468d473bf43a28efa8d3b2d7c3a28b5c8d2f1a146e446958e82371a346cb5b0e822d82344c7411dfd1a1639f8dcc8d031d246e34679841a3512339c2cb0d221c7232aceef0e923bb2329c73f16b9190e76f87491dc118c676f87411dc918be3178dc7042e342a317c2130adb08346a145579a1601cc6de45479dbe085c69c443fa8263732212ceef0e7e3bca20cc14f00720fc21e4d40d01e905ae0da816a873709d48db40578ca219342bd92890caa185a008c011248e015a053c70b276a12e40534325965e1cfc59540259e86009211fc3e307ee3e243a28f8681871d2439f87451f95015e224805680ff1754959405780220b0403f93350896045c17c82e90226015c16a8235098a109408292451032110c5c384de80ff004403f93c70896044c08b80c30892106424184dd080219342e992b5005208d421f83c881871124225807f00224f1c08982c11022045c06184dd250e0b5424184010c9a174c95a8235098a10941b281048187120c05284dd080a08fc8e4844901860294056856d0aae)) (q (ReplayFast.packedGroup 6 0x131415f86c10f9e521c29f815b0f221e541f684df1032206c922877b0f091e5629f84c50e7e2cbc1f684df10361dec7fa8d19102205e46dc82d901ae070c08183ed1bb91e1641d881102f2423c6da46c19d66197234acbe717d2045c57486c117c212fc3cf948717ba0fb4023881b0ef64fbc5dd835f0d291b065f3879f024a1a5639f8bea8d031b04003868117b217b46e487cf0e7e370c6e08dcd038608e46d446858f2a377a340c6c10bda372409286848a7f126c24a8b2288232cac3a28b2c862f04043c2802c837f0f8c6df4007800e06fc0898d96837f044c0df8dcd062e104439d8dcb298a1a52208c317037e37342088dbd1a16155c0868b1d0e763fd46e5877f0f3a1f3c3f585ad1b82117ca3f8dba862f1a5c0dfc1bf0d020c5c29f87299b961d1c6e34681837e1ca46e5839f0c5d06fe0868b1d082236f41f68dc9037e05e425f804710361deca278dcb0fba1a020dfcdc90e92371c0df85ec8823044c423884b08223732425c84709ba09546e587290a7e12146e347298e8e1ca46e34847909a17b241dcb2b27de345238cd27527dd104612a873b1b95066e26c80e903350ca63a487471cf5001e38c8011000e20ec20881132746137433c8e3729ae1ad42428e3b059e0ca2208c0070e32004441d810d02f212fc04785eb02262cc4717849b1096170c167884708220dbc716484b800e1c6408980111076535c0fa883d095a084463e483b9076044c71e843b27ea4cd4a488e2d16620fb402388192506167c717483b82261ffe71b87411c791fbe694873f1a491ef659c873f16791c6600381130ae101f61f6807c8d270dbc208432989b20bd4074832921fd19e671c87491c6d16fe59c8745167515c61068d1a8adb2cec3a38b368a4738f439f8e38874f1c6439d87fe874b0fdc425432b9cf21cec73b42ad842620ea0dcce490e76391a0c8cb3d0e762cea031cd270e7634a2003c1130322001c03182ad0d260b1c0dc42ad84a20c5c41e84dd055a08441d24063800e1a4c0848191058e14fc0868063107a0e9c17a84d90a461f741958745042232ca291c137288e0514127942b0b7d0cae25f8eef16ba0f8c04b804710324a0c40184551da20cb421c84eb0bd611c419543a7858e018c086853f0fba1a4c08483a70e8a4e8c291924b24fe526a1d3c5b30fba12fc7778b5d1e320f8c04b857109be3b8440d85d50ef61d5403494ad042232c2195c58121e1064608980070fde0e9c33c406381d2088419581910f7a0e8403194fb02ce028a1d3c3a706e21d1c2b647ef800e1ca408681bf0be91ca60fa949923ad1a4e00881130d260e1433cc6790e9215b2353c74916b91a4e1c281130022195e09285f58cf21d141b845e5901a1d245d145db99ba1d1466d441186e61fbc016437387c6025c1e643579ad21d146b541b985ea03a404793a321ea156c0dc835686e308346a342df8d4e3512156c1370346023c9bd8410850b1d1c74842579dda1d1c77840cb83de095a027c5ef096a213a003c2ad0226179c429849b09ba001c027801127ea147499a8693006e3bfc1f684df1032206c3bd87e70bb5013ea09800790a6126c07184dd0e0e130c16f854100220b1c0bc85e50a3a1cfc18a88470d26284433280371df60fb420580470496206440d80cb10d2200c3e4877b0ff61ca4808908106e60dc41e2841d0bea013c1428657000d1796350832b03dd150610687a2855b044c156854104263c5a2a0c853098618bc2f787410f9e1e742a08ef90b5a18c42b7807107220ef622f8ece855b214c1569413298a3c7424d80ef1de600b440d877b0eaa179403485d5295a084465a42ad90a60b7c261873b089604241de82ad298a3a4436586af0bf20f8c39492dd008d0ef622581090e7621542fc820d1a8e0b2ca4194c908be34e469583bd1a6d21561068d3a90a7044c429810d0459214e0868b610f561d045ad94c526752146165933504aa520c3b4477587e6137a0cdc4b508ae1d6c04793a303361dd4a02484faa5e17ba226c4c309822e021d3c2cb05ea1a1c1d3844c909b0b2c423444d8e3a023c300844c837f0b2ca4181be90970f8c72d484987ee0f8c5be41bfa746023c17a808b059603a411c83b5024a492c3018357025a06fc38e938301591d962618764908f1804a4185e6908b35ac9f78b7e8e9b1d347fa484389364fbc3bd881b107f00b46cd483b841a348a41cc819065a494a41bc02d0fb71fbc21c431785ea0e9a017c02f24cd0aae30387da8403216428e419385d6181c0c982990401052615593290a66192206dc14901b619220a3c147062d20d617786bf1b0120ce10f8153211e035caa64831856e19c424f88310816218a418c671271509a614e82a304d1201e3f3838e8feb12c4189479381ae201a3aec3bf0c0e0f442b182028dbf12d42e8871b0cee520c148875b076a066ca60805c8ce712c438d864d0d1e19f40c545d7995a4f9476645b7a27a0df21d9d3610766049c3984577876a4e8c047855b02fd04862e085cb02960484209411b876a207408d440f81ae53748474397872e103c2e385d70cfa099c1be43179fc605241db41cd8442529416582f30d2207320fec3170eba07f21cbd0af081e05fc34783478c160df2143c2870b8e175c2db834b0cfe15da143c4b5282a42bc14386910c160e5a0e6c67f039a099c962837902da) (q (ReplayFast.packedGroup 6 0x1c143a3867107aa350c42e8ff08d131a2477c404f809e1ffa3dfc7bf1d1921ce04e86090745213e1109522901b20345f548298e7e307240ec2cf0ba6060c1e846e3892e4ad43718b6c86eb00141ba45e7892a1dd21b9c4c106e5032e39280ca809f013c2f346b7909e179a100c2010be1133e151882883df10ac0f743a9899e0ea2053c2cd014d0996a75826483b3179c0ec42a7898a0a9a280c5011039144e074851288271adc20941d789ee075a438c0751b3d06261178188843b0b3c10e40a781ce029a132c2a304c9005e387801690df2c540f68d2690cf0fb41f98d4a90c7126c24b8b088b0311c42c04861889603522a4c54904dd13fe23484fe90b702540074855897e1314609485397da304c33893a0909b0acc098827503a9211e14892d890870b8416e8dcc8f531ea477e483f80ea538c6e0482f97f21d045ff47c1843e53d484746f3841e372a295c607260e1f0429583ea81e703cc69e94e31a3503ce7fa80f31db2033c71646b98d723a0a28bc4dd0de6145a40bc5d10aed204e580874516050dd604790ff0b460dd2406c1131b9905ee3f3817a8df3087c16b86f8900f2de45c0838f16d516ae10a8b0483fb087c0fe4539897e14e20fec27703f90a6614c85aa900b196486347e3900e206a3eed49d023d1d763ee8b8689df13bc86640ed9e0e035c748402385920884a9f80ed274e522401146dd87e21b743ae42a18592039c11082eb05424dba3eec11726051f4e0e18e8c8fa31f8c69f47c18c0e19323d4c7471df11e4e24c849b162919ee98a859a81db03b43e044db8cf6136a38cc34908391b767af86dc8d170fcc2a5444f897e113a23bc4f709f211da340c6a51941152e38c804689b71a2c133808e85434ddc15040f38572126c07943ef87ee0f8ca2b43e78ac6391217fcc090e76301a17dcebb0e763af2128cd430e923512119cc170e9230620c4c17905fe08cc1288075000e035408b948705f6056ca26818928821e1c922877b10320f9c9f78d7f0eea1cfc6a6845f1af50f9e1068b0c85ff05e403a82ff0467094411983e7000e01d42a6801108960fbc39f854a87df0fbc008868087df004413581250cad0f9e128823300ea0f9c00883ef09b608343b343ef9d66110c08b84c507de1d843cf879d0b5a08346b880710722117c6a843ef8e820fba3b0c20d16210f9e1288075000e0f9c225817487cf09ac008820d0edd08ce1f384c504a201d4119801102b61d843c98117256a13c439d8b7728824de440944f189e22de23c9c011098a045c3e7844b0f0613c439f882f102d13c626284f11ac51d8608b8011290e112c262835109e21f0a374c7d11ed61d247b74233802208cc37481170f26126c37687608f271e4c26294410f0e1dec9f787d30e82358a3cfc20d0ed11e4e5b9874116f11ba6119801104d6045c22186e90ef2491420146e98ec2126c40b87490fa508ce00884c5022e08cc37494410ece1e1c3bd93ef0e5f1ea43a388048dd30834428465f8e5e1cfc39d8ebe87bb1ba432f4365898a47cc1ee83648ea31d443a2873b1f491d467d3873f1f45179640687470bc91ba639f86e88467135411984db84d60044106874e87cf094403a800707ce004426d801104d60954377873b0d0308345ea43e78022136c1f38011290e195e37787450a9708345e843e780220f9c26dc20d17890f9e0ba84d504660b8a128c1090896094403a80110cae15021cac3f309110e2624c849b15ed094603a800704a20e242258f028713112c1c48c1304aa0e5476d4317893212547cf425184a23c0c3a48f0484a300443174123893612545c24075800e01d45eb84c504a2048c2a58d988247094403a8d970246521c6d28499107d094603a8d97062e36740038bd71032206c922877b211e365411e81171a0e4fbc58c412380ea0c5c6ce82511b2e001c5eb84c51b421d1c3a08da51b4e25a408b8b190a7e0fdc26f8819103649143bd908f27de36540918d06862f112c128c0751b4609446838d970e7e0d7c6d3425180ea09444218b1884a301d408b8d9680eb1a040038251057e1e7c03a8317298a08f420d8179022e0a6c14e82d508ae14fc1f3873b17d636e45978751211d0f9e5f48e1d1b6e1e4c6fe4317862e01d41f3849b09b61f740bc82e10f2e1d0442381032992035c6d944db87ce126c5f58e1d04aa112c6f48e0929920fb46dc80d709b50f9e1f387970e82527459443e79c3a5274597407580ea0f9c39d8d1887cf01d41f3884d098a1264389907b0ef6206c3ba861388be184a426c1170d0b1cec59743e78e26186a18bc7130f2d01d603a831709360f9c68b8e1d24361de492280b91be50f9e18b8117098a1e744b48255089653242d6845f07ce0b8424d84c51b9e040c023881b0ef64fbc34280d71a110c5e08b8b2d293a112ca648b2f062e2c9458d884b85c21e4a423c01f07ee095470a407597d22eec5f5949d0f3a25a412a84c315d216b45ef8bdd00ea0e4422f8bda8fbb1d045f2479f82b609423cac3e30d830b6434ac0d702050c5e59689691645094634080070d2a126439d8bd91b9a112c6e1825117b213142d883171b7d094606b82511b510f9e68c8dff1bd2376c03a839187ce0e4234ac00709ba047c340949d1b951a063408695057e1c4c3ca4695800e1a0434a86c1057e1e56a70855e8f0b1cfc6ff46c1822e) (ReplayFast.packedGroup 6 0xc642d68557200236f200ec6c50326000c11784dd033a0074001822f0326054c0bf881d02f6075424b81bf0d7200b20dfc193000608bc0a9817f103a05ec0ea842b276a16b40df41d59dc2096c74141bf87c6125c1b784df1032206c92287e707261f420bdc3e3181a2f0424b874d00e6137c575881b02f64ed20bfcdc917b2096c6d441538d8a064c0018153021205e40bf83190ba200c420994410f0e1dec106884a82ff054c0bc810903ce129422193c9091247e20a9c00309ba00741178193033a079c362800309ba05fc0a994410f0e1f9c08f93b50b5a0fc4034820d200234e20ceceef10ee303a0bfc19300060ed41179491059e174c189818302fe124c13884128327000c090847b0d3200142b486df0212064c25293c91131064e252810902df4f240fd8153841a2f020a3c13108c103d62ad84d901d20ed438684b10aee0cd43208599015901fe18a85d30cb2060c36d401d8632047a001c003003a21649d1808f0bda164c35085eb012e03d403f80d507820cb421c87f30eb249cc40f908108ca00b207ac0110be901fe001801d01ea21642f68593011e17ac0a384990982083401682df103201fc94183670bf5051e2c984c106e201fc2fd91ff0d2503d642c85ed042203d2098c58707f60c7207accb10e8a32ca00ec0030b2600741df846d0d4203d406680d98a020362066c0d507ca0f8c18882d9019a1b0207ac00307ca007423680d5077e1a8411781310e8a03d4658413180060f9400e846d01aa0efc350822f196603d6144831101ea085416f40f58c0e0efc17981b525160674932904b1ebe19247f681de81b305842438192803b000c2c983e5098a17b4a209245103200741e085e70d46110c1e084c528821e2c3ac809501b2035200ec003003903661b2846709d500762f6859307c60f9422a93030911000e26e80f50006005617983bf0c0e109ca3b86b5027a52ec295400381ea112c001822f29ae20f404781f5003a0bd49d180e90e1a0e8400a81f91c160b4c15740cd88ca12640768798800703540018457028e1a7a001c0d502a6117c22b93030006177c2444003a60603540a984bf045e300460d8c0f1816304415b85b10bbe04c4016832d081619c412585f70be6206440d80cd2506200c3d687fb09d60d8c218885306ee036412c86ad000607520a9c1bf1b5103d622580d501ea115c9d9869f29ae051e2f5845f260604c625f85b10bbe137c40c9283026212246df84391b7504c66078439181503d60a980d5097e04c49658859011e17ac22f80f50c762bf46398ca71946025c3ed804681eb21642da85fd01aa03d41088da881eb4e8c35081f50b9a216425f80f503ea13dc27d84df07a6209207ac4f909ee206440d87b50ef60dfc58e883f01ea0c1418f413182a6035411784b7021a078c09d83bf0c0e4f5c21386a10d6a120409e81470532161432383d307f61ec4098816f191d04c60fb82891a561e9c740813100b244fa0fbcc0f18162f0402c832d026244fa0f1c10d01aa11fc0fb81e3175a4b2465380d707c6040a23fcc011b523a447428499104107de10881bf97b2372c0df82d901ae1264081415383ee054c06a84bf259621649d186a1256a17f425284df1032206c3da877b255211fc1bf8afd078a329223fc5e1167d0dfe13a837e84e312940fd41f788ae4f0423f86bf0a021a7c2ff827105de4ecc0fb91d687d712fc26f8819248a03942d88489020a37046df8dbd051609720a9c0d502a6216409d83bf0d4212941f58d2b042a323a1f5c21f02de09d46f091c282df2eb416c83ea82a7035408684a51136225c16b815307d608bc26e8275112a115c0b7489b833e22660fd8bd8912f3004244849709323a721f5c1e30d2a2eb20a9c4bf02a6078c26f8819248a423c5d64299884e0a641f54895a97647f2449cbf90e922fea2decbb90e7e2ed22dccbeb0e7e2f9a17dc5bd05f514a65ea873b17a5104e6008aeb1822041c60c4281892e1d042dc82811de509f658385a71a79048629493df05360a4420981211cb209f2425cb0729c634f23dfcf170d12212c3df48918b6612fc57586b909bd0f862d98747097e10ac407887504ae0f8426f8819248a479c35f9366911f126c1a184328e9b126c3a6488986863bf2195c32b0e8e1d0473f432986522222446cb370e922ce2107cb9d041e2c4a445cb0315ee1aec5a548899cea1d1473b46bb84ea1aea142c2851d19221e5ff873f17f5221664487451915220e5fe874517f51c5e57a874515ed0326064871691032be439d8af690ff2d3439d8b4a90672ffc39d8bfc904b04f441246bb85ba20ca295d3b3260e14ac0de858f0d7513960d581a909ca053c43ec009252d209632686510bfe2092414c829183107be0f78f1b0d523a4a43dceff0e7e3bea141c40b050521e66e0849d00e921de742825b1c5d16de17783b5253e16dc1be84750b961c6a405c03f27450d961b283c083f712fc26f8819248a423c7418da903f63a1235cc819103649143bd908f0d7107de137850704da07dc14982a3255e0772404c7050ce24daa238cecf0e8e3b4a0fdc49703f510ce77d87491df10f1e25f842b1da60cb4238846708ca10cc404880b0eb21e3c1e3949f23cd11c625f810309be0b6440c8e912506200c34f84330bd611c41e3487590ea38ea1eac36f07a921d63a38e3687ab))))) (q (q (q (ReplayFast.packedGroup 6 0x676759819c837f1254016405792d214fc02b419d803a09ac06a84bf09ba06741fb848503be078c1fb8457170e06fc3608b4a83bf0fdc25f845703be078e57b854b17a5077e5c3869f0bd606fc5bf8095106e075e22f8b68837f0fdc0db82171ae5067600e826b01aa12fc00181bf009a075c579819d179d075e24c845703be075c42486c102a901360df845703be01345798283187d077e6b882831621013634f85eb0932075c5be8095106e01320ebc4bf0506051c7b941bf973e3e2424d83e3036e115c7cf41b7897e0d0a0cac4570039029e07287c0803b00740ca8179014e1d243f640a7814e1374001801d0be23eec0ca817f02f2126c6a193ef0ef6206c0168eec832b000c00e84dd0be2029c7dd817f097e065425f8003003a13742f880a71f7605fc15a808f0bd60bd426c8eed036e4cd4321810b0122086a0dbc003003a12fc26e85f1014e3eec0bf81b71e2506561fb8749111e12c418387ec83270fb42b540a789ba000c00e85f103263f949da8533037e0bcc05388730211029e0df82f309ba000c00e85f1032606540eb81df0fda06d43ec80a683bf13741f885f083af0654001801d1e2506560df82f309ba000c00e85f103263f949da8533046608bc3a4825b1d1a06540da85c9068e029a0cac5c509ba17c49da85ad046613140ca8643092e0ffc3f441959a8613742f88fe5276a14cc1cb86670d3606540eac215195d06fe001801d046613742f881bf266a190c1f6849703aa12246e441d58e9212246e341bf803a000c31741b78e9217142a58d4283270074965417f8d4e2d6a00ec113003903c604a80931be100761749287003a3dfc078800302fe045c10787a082ff03c43a4800302fe045c588417f822e08343d040f181e23dfc00e40f181e20074001822f032612f4227817f0ede0676237854a83270ba41d793c70962081c09a85a3291905fe24d800302fe064c1fb8489042e34520c9cd89041a384a0bfc74904b636cc2778d3082430fdc1f68c2881e331e400ec003003a491c11f82e3098a10f420180f10203491440c804681eb1e642328102803b000c00e80f1822e179200ec0030e9e0074171407f9ebe4f5200ec4c5047e152a001c01d0226000a00ec0031d66007202bc6c11635010693a802c8063538c6ab401d80060074018804123da0354227823d00ae0e2c0488f5f10224cac15582b1052a058403f80f50936048407893ef0ef6206c10a802d0bb503c624d80e506ae1dcc0b1836f03da0a2c3bc924525061f24080842d01e104869eb848108ea0efc36486070a0204f4a5e8649076e14bc1be40f58e6a0854409407f8e96085433a4057800600740188041047a015c8f6844f01aa01fc09083e302fe152c07a8d1482ff0f8c24d848882430d5c277865280ff08f4090841080af195c3cd404180ae1314018801d000601fc1df846d00821a8406a82ab02a2049c1eb87330e42051e1f1854a824f087c16c840e8243083439a407f80ae1314018801d00fe0484a209245103208341ab87930059048638184110ca654dc3c3877b10764fbc07ac7451a2d01fe1af800280af00c4001876d09820f8c00e871706be152c3a5403180620d7400140318006075c17484dd0062181ca708295002a4ba2018c00304d6113c06a81d7003a08bc1af803100ae163c272865107a6115c5c3848909be206440d92450ef6423c58d93ef1a11015e018800306be029413580d5003a015c03f80f5012a048410a8c708243035c84787870ef64fbc57d8275236503d66f98dad164212643e2908e80ff03543c98d090f2a343202bc26b089e510492288190f0e0b74072835f00ae13bc445870509321f7c10f802d1685015ea20924510321e4c0168c6b0d7634b2018c00306be09ac22781d7003a0ba411780310b1e0be42728651056219241e985eb00ae2ba42a58bba80af0e2422780d50dde1c1402b8097106e08345738bc304360fec5e2405795de2f1c60181af0df100c600e800306be029417493cd00622eec10a8baa8063113c018809700ae0f8c2a5821115c9015e5df839b175100c65e3820b1761007608b8003845e000c00e88591f76048404793a30ab601fc08491ed0d8e052c01880571b82372458e81071b51015e1178003003a01fc084808f2746156c363814b00623eec1ac817910b20c6c99591ed107a0ed41a581210bd60bd402b814d0766049c296853b07a649c41b680f510324a0c0d0914506e6329a02bc22f094a015c07ac5b309be00b42348eef1dce15445a9407f90b23eec090808f274610ac03f811b0962205c9258313011603d203fc8591f76048403f8dc910f22c7203fcfbb08562164090880b011e4e8c2ad83b509ba01fc079814d0cb2051c02e40f388561294079407f9f7610ac42c812127460ed499a82cf062a174c03f8473036e0e82090c1210d32001436f8539094a03cc0a9cdbf163a342c3a68dbc81e716cc29c84df00af206c3bd80f3041a2c1a00ec01d00060ed402b860727ae0c9c23a85cb0952192202bc01d23da064c001811b089e04240a985b300ae05fc6e08dc9093a2c720bfd44109121e1c25283e30ef64cd469d93ef16a5015e1178c1900ae19b46084153803a47b4001811b02120c64a4884a527920fac8fc401d82a6000c00e810902f211b46858bd91b5236fca9b87870ef61f9c9f78b1d276a) (ReplayFast.packedGroup 6 0x2d740e7887a80f32d840e78efe80d7015c018800300d601e4436810d09fa107c08786ca80f301ac01880031e3a1264077926d10421b2a035c0310006015c0bc84bf0f5616d4035819309f901ae01880030f56137428e805702f212fc035873b02be01e41f980ec82bf13740188105800603c622b851c80d7015c2ea80310b6a000c26e851d02f21b2c29a853d25de0504369858f057620da033c4bf0a95015e001803100d61acc02b8dcd0986019c9f48319276a37042ab8dbd0b5a0e4422f8dba80cf000c018806b1a162c746e684c300ce36f43a68dbe80cf000c018806b0d66015c0a6948b0cca019c6e0406b800600c410687cd00d6015c9f483191a720fb49e48489021a2f02076c45f0da501b6086841e80d701ac2618031041a2c1c24d806d032634e2036c031041a2c1c00187cd00ae0534a45866500ce34f2035c003006210fa02bc03100061a5c00185410063000c26e80ed00d601b40188011046e057c18a81790cca00340018325039e1e146fd4031822e01ac078896900da03b418782c50006044c408810507da112ca2684df10361dec0188ae900ae2c92082cb1f1bba2f746d58f970896377a078c06d00060c94001806d022616e4262806b058a0be416a80ed0f2207b41c68779248a041431e80f080db01ac076800309ba01b4008823702be0c54332819b001b52ec006419b82f212fc5b680030336044c1f6948f03da1224217406d80d603b408b82c51022000c089806d12d2067c0d7820d162e2b9c0878b0a835f2c245bc8aed16820acc0d78536833f00c41068779248a4a0c2018bc517aa167c5e3406d8006067c106806c833f000c106878103da1de492284030f95067622c821c8337000c3c181cf1ea21cfc7aa403183da4fbc0184153842216f2064c497091101b6589873f162d01ae00180ed00d6157c0cf81130c3601b40bc9287047a0b5422f80c91b9e1a52036c00300d6157c225800300d6157c07681170336067c0a9921b0ef6206c03680d4819336dc39d8db880db04a4309406b822e044c07692b50006075c1608179250e204414e82d503c6117c035888101921cec611806d185903266178c2500db07b493a812880d705e495a800308061e1c3c492450ef61ee440c812903be067406b821f0ef6039415a856122f201a4036806b03c216b4064850f10021abc079830281930ad442f80c883bf000c43f81df03da1cec74e41e3800608d41a8865f0806096c3c3877b03da198c7b741dfa56a000c43f861d1d3d075e076820d000614a4001822f08061e1c3bd81d70e7621bc6b041d788061e1c3bd912309e1054e68c873b1a2d03b608b811301da521c0a98860837f486ca718d72832b486ca718d7482a7521c0018153032a066e3428b2c832b521c001815301da126c0ca8611036e0fcc309415381da521c0018195170e054c44090cd248a2064094819b038e06765b4873b16d5066ea4380030ec61cec0eb4153a90e2e1c0018153097e000c0cd873b033a2f4c34581de833b13bc86682451ae5066e0cd84ef18c60a0c622419b9aea0a0c6c9419588ae03b20a9c2c1250e071c2ea829d03c201a42b087790ef6491440d84030c2a04a625f877481e707cc09340eda90e000c1a8855f01da044c11a40ed8006100c3c3877b29c61d4424d800308aa0e54012404b8816012c26f4067839e00be2258108803b146c39d85168007000c00e819d005e019c0d881cb0cde4f8408484bf01da03cc081c1b1039619bc045852709ba10149d186fd042e18e42a38b0700e2469a079c08f0bd63bb46a18b5b1dbe0acca17821a81db00740ce802f00ce072c9654067805e067400e8003045e01341c2810929ae3eec17a808f2746136407490ff06ea16a403380ed02523e0c08540ed897e03cc0a94067870a55940cd404d89ba01341fb85b1014a047c25c94550c5e0d0410c8639042631cc2c191c6809b178c92288191dda4b2c9f481bf1df100be001819d005e019c08683c302f212fc02683f70e8e065403cc49b11110136001819d005e05e41e1804d050606543d44067805e05e425f8011033a000c00e880f00f2078c1fb874704ae040c03391e701da491440c84df078e11549814103833a000c0f183f7003a00bc0bc83c30b6a06dc08141e380f20674001880f005e05e400e8f150b8a12640f183c300ce079e360828480cf4f0435f883500ce11d428441e3833a000c78a801d005e05e4141810388ae1ea203cc19d000601e4109872880f30674001804d0932178c9228819005a095a026c19d00063c52017c19d000600bc08685c509ba1b9424784bf0fc2152c1e1402f8006067400e880f098a00bc1fb8747009a0a1416c807927c204248f380ed04ae1e2c04a875901ea1a84a3e85eb079a119c08140798fc21d1c379404d901e47b434f8257021217ac22b8095260620dc22f8470805f0674001880f098a00740178285009a4f84084908f248a206478a85c525190136001819d0c5d00be026819d0006203c072801d23da1a7c9e086bf106a042423a8481005e18bc22b80670f520c5c2058f150ce2095c01683d510361ac43fd8079083a0c2c1db404d833a000c40787e1003a0f0c9f78779248a100c0268285211e03549f08dc6809b0674001801d23da0134084419d8226045c0ce40f585b2035c07a419d86be06720efc45f1845)) (q (ReplayFast.packedGroup 6 0x15e20192451032131424480470dc6218a018c15b0062137400f82e9250e000c059807500ae1e4c68f88211779015e00184dd006202cc025c20d00e900c60ad80030b7e00c41af80030e4500c6001801f11064fbc3bc9245080601d423680d5211e00c471287451c4d00c600182ab02c20854442401f8006216400340038062000c00f85ef00ae1d0402587c70022097c25f84dd03b2044434493350c620fb42d38b61276a16b41f88069031d015e0188003003e17bc02587c70022097c25f84dd03b2044402b93350ade169c5ad84b900f64ed478b86d71cc2137c40c810d07e249143db85e303a642543df82eb012207fa025c2170062000c00f804b0f6e03c49f7877b1036048426180030062137400f81d9017e000c01884dd003e115c0ec40f1821a2d6a05fc0570bce0ef2025c217098a000c01884dd003e07642f7804b05a23f949da93130a6616b402b80bf01e218c40398391077903c6001803109ba007c0ec85ef2626171c15280f10f7e00ba090c0030062007c78b40f182d203be0c2826e817f00c400f81d480af007c01880030d11012e07e84dd023e007e08b801e808305b4361826e803f007c7bf8040803f01040188003003e1d7c4b481130096125402b833b017e1d04594848915e502fe24a8b2f09122be202bc0410062007c99a80570e821d845944057808200c4001875f12d2012c24a811317422cbc57c83f70911012e0188003170a1d045c4401f808200c400180e30936015c4b4811301de03c405f80cf29c61de43be877b0ffa206c090870709861d0400f8bcf1852012c0bc401fa9c61de4922849b0806007c0ba8d128243538c3bd881b0936066c0908bd50022513426f419ba9c61de4922849b0806007c68c8175836e05e205fc0310006101c05f817503da1de49229441187e1d0462241758062000c7a787411ea903c6018800301e205d43a0820d17c905d6373880c81e34fbc3bc92450062100c07887410a4a4252078c0310006085c70b40ef8082015c4b482c50062000c99a84b50e3e199407780f1039e112c18040f18062000c6b887411ae903be02082c5096a1c7c332805712d208349f7877d0ef61ff440d80bf039e03bc27f85e681df00c400180ef0e8237542238e0281df376c2238e08817f00c40018df90e8237fa02bc0410062000c32e80570dd207b43bc9245080601b6089817480af00c400193350f3d010608b803100061cbc0898041248e1d9c9f78779248a0a3c02b82fb2a6e188a02bc031000601049238767051e188c9f78779248a02e41728217042a0be4a9e8cfe808300c4001828f098a030c3cb94410f0e1deca7184570b4100c60368057006202fc04c80ef00824ed42d683191a7234ec1f88069005901060188057017e026403680ef01e2218c69c8b071a7601040f64195a49a34e2078c00301de00c402b80bf01321d9403685d1029a522c3ad867703160de402e857b0c8e0f4c13e40ef8006015c05f80ef00620434078418f9de600b477240f181324fa418c93b51fca19dc25c80e70e16018626e83f1031e112c03040ef817e03c4036819501de130c0cd8b5316a22d54039819f08be2d3a0cfc7e30bcd03be0788195000602fc0cd8b8916f201cc22f844d100e2dac3f380ee833701b405f80f1094a019c017419588ae02fa078c03100ae02fc076c5d1029a1d6c33b818b06f201742bd8648817f01b402b8003017e1e8c0bc83150ba60c4c33293b5096203b205fc00300da02fc01b807300ae03c49da85ad000601b40afc425005b125c80083f9005903c6001806d017e03c20a0c4b10ce61c6c200868f0cfa16440c340f1806e125c03cc079045902fe036800300ae0c64116849b00f34fbc3bd881b005a1092030c41500c101b60188f7f00af137400180790a3a117c001805700f21aac01886d301e202fc03686d3092a1b2c01688191006491426084dd0a3a54dc36893d908961a8440a8108817f000c03c84dd017e0502082d08f0da102fe03c800300ae1aac36980f10d9601b4001807900ae1aac24a802d103e1dac40d885f1032491402c803101e20fcc04a80b9017e3c740348215081a1f342d682cd24b503c600183f30f56169c26086ca80f301e422f807910c203c40188113252a0b0c14982e5250e015c5c380030c5a04147eb819b02be025440c881b248a1dec07f819510fd03c603c80f110c1065600181bf0e7606520afc4bf09bd03c603c8113022e057c02b845f020a0f8c078819b800622040cd80670325066e25f85a70d162f22082cb8700060414094881b0ef6211439d8195170103c65c38003012a00b440c881b248a1dec84a81950b562c5a077c81b0bcd01e6001807902f200c408b811301dd01e6001811706a2057c3e1807900cd015e26e800301e2045c02b41939aa63552082c62b1e69015e02b815f09ba04120afd2470061015e02b844301a903be1a887c3046a0f7424d921b0ef24914a9b865f042a2044a9e802880f30f8c1ee406b8d5e049a02bc00300ae115c1a8405788ae126c00187c324361dec40d812908aa0092018c0030062015c0bc806b0d2e1acca4885a5062a199458e81cf1b8101ae02b8179097e00c4001806b062a174c18993350cca4ed424984b100f203bc0e78b5105fa2064941859f16a503be5aa8ed903da1de4941859f1dcd03b600180790e7e) (q (ReplayFast.packedGroup 6 0x11e002801d0022137428e8861004b004400180050876137428e84c50a961eac15084570da21d74360401d8022000c21d84c500ea100c9228819003a1f349a280470f550076001804a800b004400e8025077e109c35a800507a601b409e84a480db4f5c24083bf0d6a181c0578298800b009400e83bf0d424ecc00880050896042422b839f098a117c07a875d1d0e1e9c26f840b02ed00c6001848900e90096012801d0022117c2ef4025800601d4002801d08ae0e7c0184005803a000c012847b000a1b7c03a86350912125c24a8e4c804b00740088003004a03540bc83210ae201d2012c02507c6018e00880031c5d009600e8003004a04ec03a803100060074012813b00ea100c92288190022000c71d84990252114c7154025803a000c0128075077e4ecc3508011000603d470f40258912000c24c820d1a4d0076001801d076a018c18983150ba64cd423a849327ae01d4012812d0c061cb42aa864707a61222012c7e50049018e00e801100c6531c252806d003a018c16583bf08da08e43e794c70d4203f436e8011021201f407a8d2a80fb004408484c501fa00442a5889080c70044036846d02124f5c23a83bf0d420074001802300c6009431a8073004e0b449da87f90b5a03d40168e2080c7008c008806d08da0424303801d00060c6403d93ef0ef24914847806307a60f8c2db8e2080c7007418c807b00c6008a03dc01100062cc2036c01d0022000c03a805b0f9e08e40c4820d1a8a34f40e18d2a80b7000c03a820d0045009600880031c59008e00880031a35007607e80110006170c00e82c70046181c806805a80470074008800300ea009400884030006170c26281010d3a4d1406485fa803b000c00885c30e1a03f400e83bf0c0e4f5c23682f3201a11d401382c901f6008cab1931900da0abc0dd9193011101b613282088047007423680110006170c2c9802727ae11d416480fb077e1a8417986070e1a4fac01182c923020a8c111829e8047004401380030b864fac07e807b004601b203dc011019901b600180110b86009c164940101f20a7a013c01128f100961f18592803b000c03a85f50023007403d801100da095401381130f3a16b4a4e802500fa1d04617926d00e200b461d407d8b5a2bcc6148071005a30d2036c027004a00740364027802254e4008807b004e54bc2498255098a00943e7801d0006062403a84030f1249cca64848907ee0fb47b58f4f1046102c06b86af0869009e012801100f61f3c00e8003022e02cc3b48851248e009c03a821300f902ce00e802507de0074012811700c61d7a03ec123091101ee00e802500f6044c147407b8022007401280c308ae1d74001953900ea189424440318eba1222014c819103649143bd908f02aa4fbc698402585d2106c008c01d005202cc001801d0062009499a807d002200a426e807b12d206c4173848b00ea02945f8844f080a2fe45f98bf517de025c1b782250816413c82993928167044c001882e80f700a400e80030226224a014c01d00060094162802900624cd403e811700061bb4244929500e900c601282c5252a000c00e82ad00e900a60189247022e00740148003111a0e94031c4c50a9500c6012801d000601d401893350a9a1dda018c00300ea100c3c3877b003a00a49f78117111900a60018d230e923492012c01d00060cac1af801d004a0074001832b065209ac06a81170ada0e9403340258006348c3a38d26803b007416280250052529c14d82f880530074a438029004a000ca9c8007022e062425f807500621e941f6842f0a961f2c276813702a50096031801d290e00c426e80250052000c0898bbd003a000c16280b280c700a401880030226221a014c01d290e000c01487cf2a72062403a811716da018ca62845f09122d8c277886680c70074a4380290f9e54e408b8b6d000601d40188483091100a600e948700621374014802500060074162929500ea521c018820d1a3a34a40878d1e80530074a438031000600a4923831300ea124c24483ed1cae1cfc72a4029822e00c4014801d00061ef49f78779248a100c03d402980061fba012c01100190076018800300c60afc00e95390312001c03a823508ae1d74014841b047a0a6c14e82ff022e220405f8025097e0fcc09488191036207c43488030ef61fec3b5875518c6310c16d86af081609340f884310cca1c6205fc06900e207842ea87f7185d00a600180632a72001c00e8031022e14a4018800300c654e4003801d110208d422b875d03124fbc3bd881b0252009622f8614803b045c0148063057e000c94a80bf00ea03c402b80f1004a00c422f801c81e3018c012841b053a000c15f929500ea100c9228819031200c422b875d0252071c2ea857504221832014c063004a00c400182bf252a01d420192451032062422b875d025202fc22f8192804b02fc0018063057e4a5403a8403248a20640c480310f86045c1a8849b025200949f88211005102fe0018063057e02ce94a804a80c700c40318113000620ca031c03100060e9c059806302f2491c08b80750322100c24d9245103204a422f81b8816700c400180b3022e0642059c03100064fbc3bc9245080601d494a829300064fbc3bc9245080601d40598e5f2a6e38a410a8fd7191902ce001873b01723972018c1171d6600c203dcf7f00e9) (ReplayFast.packedGroup 6 0xb443fc80208053000c7458f0d04b63052007c119022e000c0079578804f000c71a40238006026a00ec1171c69003e0868119022e000c0078c1500460072012c49f081620241c188308047000c6e29195000655a4001840b0996371438290cd0f1e008c00180e508c500760018f0d000637148ca8003001e19ac6e28c150126132c00e886d1dba433425187870f16217c3ac858b0b5a3bac961885b048250ca011c86d1db9007608c8010801f045c001801d001e000c18c81190349007e0018f848023000c010400f801e045c0018011003b046478740118006046460a8edd1b8a04cc78594912329003e0018119022e3baa000c1b505d611e4932816d0002065c0ee4007859a01dc92d4005836a0bcc303904a800713740018011001e00742f781d9000a52743ff40058006003c0028011003a1edc00382f10bde1c2c26e81d90ffe1adc3438475003e03aca1e84f2803f0044007801d0d1a000c027863100e217bc26e81d90ffe1e742d6849b0f8e486c13f877f0fd60a04776401d800a0044001801d003e008c7dd949d17d9008e00e800f000a0044086880e803f003c002801109ba17c47dd8232803b004400e801f004a008c12a879d0b5a009c0d88d3b1a7206540164027804a007400780110006001c02640238046009600f801d0e1a003c0028011000621d440787e1000e136c17880eb287a091c1d0401f801e004400f821716b5007e00f801d001e009400880348047007400780050022000c71b8bed0206001a00fc00f000a004426e880f07861b9408485c500cd007600780050022000c26e85f10cf208cc0bf82cb000e023c30086090c16190c09680710e3a16b401680110caa003e007810d004d003e00e801f0046009c018800f298e1f3c00880290f3a16b401b81951a72352469e84c308be0e4469b4037803a007c014879d0b5a003ca6387cf002200dc5a88b6116aa01cc261845f07222d3a01bc01d003e531c00780110896117c9fa84d10a9500a600e801f0046009c018800f002200a43d14031862a174c8a985128053003c008801d003e1f3ca6393c900f1009e0028011001e007400f94c710523034a62949d08960fb45e0802915d5008e00f8189097e000c003801d298e003c002801110523034a62949d07da2f042a58aea803f018c0078003003e001c00e80110a460264013810d00f638b471e84c30e9a008a013c003001e0044291801d003e001c04c80230ba205343ad8677031651dc10a8c7c803f0014008800317d900760078011003e13f4001843b000a107c00382f101d21b2c01382c7036a410406392590f56062c038801d0285009e008800f0d96183c00f84fd000a107c3e6810d0e9a1eaa00fc0110006003c21d8005083e001c040810d0f9a1eac30781470d9500762d6802c801f007c002801100062fb400794c7024a0b2c42a801d077e181c17983d10ac6303c932817a803b000c03a8011003e00145f6800f024a04243e794c7181a0fb411c848b10aa137ca47881910360074a48816e803b1f9c002801100062fb43e78c1115d60304607400f803e001400883e5001e04ec5e08c1b003a30342dd8073005a303a00ec011003e00140078c0f08da04241f283bf0d6a1a842138c1b093204f4036845707f63044605840b107204a2007c01f000a004400783e3181d003e00f80050022000c5f6818907ca12fc60d8499003a009c60684df10324a0c60785b1001e117c6054027803e0014008800317da4d148fc401d803e004496540058006001400e80110ffe13740ec85ef293a1dc2012c3f70022000c2b782551c6d007600280110b8a00dc00e80fd002213743ee8037004a0074002801123fe009c01893e10542079c0844037800a00440018875003a03f402681cb004d00960128011000a007412a8003006e4d143f0820d00ea4f8422b82a102121d740f34037804a03f40088005003a09542628003078616d401b87e102f2122426f80751032115c1f09245211e028474640378022007401ac003041a01d49f0802980ce0422012c01d000a03f4008800310ea19bc026401d800a00442e28011000a0094321849709ba17c4001867901fa009c0738fe5276a1a441f88029003a074c244807505e60cc4825402989ba001400885f1000619e47f2867f276a039c16581c1041a05ac395803500ea06f404e835b28f9009626e8005002217c40018679059612d438f867f08ee4cd43e784c50866125400e820d00ea0a1c0e68267021251f426f86a1005203d43a48e8e803b004412840058022001400e83e307da00940318037298e117c2684037800a00741f180110d950096008800309ba147429194c7006d007607e801109ba007401287dd003a0094a6380050022000c01b8497008e1e8c18a85d30626536c33f93b508fa122419b8074808f007401393b50b5a0094a638005002200dc039815e804b007401393b50006001400885231fca19dc02393e90972039c01280990e1603f40304047800a000c0088523003a03b4012c003003a01d4012805b0382524402b4025803a004400193350ae10076002801109ba14744308047000a004400e84fd092e000c21d84dd0a3a131401284df0f9a206492280a10209011e0028011003a13f424b8030803b004400180050876137428e801d008e1f340bc934508ae2e1c05086c10da1)))) (q (q (ReplayFast.packedGroup 6 0x33245d783d919a104f61548297005616b48e84131810e102c0139335006219c4210411b88be011a02dc59f01cd009622b8025036100fe1609480806705d40ff81f30046009c01981210416016c8f68087093a06c415a82230d921b3c098803f00221fc408d85ff0ef600c423983c520f61d540bb814300d204f40f4413183fe023c105403f83fe07cc01180330242082c1d091ed010e083c0488027056a17ac00885ff01ce00fc23984390436011c0988176844707fc9d1820a841f07cc0ff820f23da0422107c4c701cd082e0118033023d07fe0ff802300b507fe0ff81f3804607ca0ffc01103fe081c104c2eb02c252141348229277e121c0c5420783f6047a0ffc1fb00460484063804d015e009c15a80e7012e13342fc821b02ee4cd428e41fb804601420fcc33910ae14c20b6ce37023a05b2001c003073107de00187d683eb000c43241f3800608aa0f8c0031a21079e0018be283c7000c70741df80063f020eec0031731076e0018f6083b3000c6d841d780062d120eac0031c45074e0018e98839b000c74a41cb80063a2a0e3c0031d6906fe0018eb6837b000c75c41bb80063d320dcc003187906de0018ea68363000c77b41af800637da0d3c0031f3106960018f9a8347000c7ce419f800635da0cdc003171506560018fac8327000c7d741918006307a0c7c00315e106260018c0482ff000c5fb417b800630520bcc00318a505de0018edc82eb000c7864171800634820b7c0031ca105b60018e6c82d7000c7374167800639c20afc0031ce505760018d2e82b7000c6c2415580062f320a9c0031acd051e0018d5a8287000c6a0413b800635ba09cc0031b0504ce0018c84825b000c637412980062eca093c003193104960018cf68247000c587412180062d62088c0031735043e0018b64820b000c5b8410380062cd2080c003170503fe0018b9681f7000c67c40f98006338207ac00315fd03ce0018ccc81e3000c65f40ed800633d2075c0031d41039e0018eea81cb000c66c40d780062c9a066c0031c0103260018dec818f000c6e240c580063832061c003186503060018f80817f000c62a40b380063ce2057c0031e21029e0018c568143000c7b2409d80063f1204dc0031f8502360018e108113000c6c3408380063cea040c0031e5901f60018f2280f7000c79b40798006374a03bc0031a9d008639b8ed0801f173c0f440078042003c00340758e1e1c4402e406d85e648ea033c1710b39018e148933e8053000c014802c80c31abc16e80a701e62002012c40b0ce2033c07180250755014600084230896013e08c803280871fb47894033805a0004211801100661474236804c8067000c01980110002108c2248443021a00b425c82d107e201447f293b5063204d49f9863f0c8a558c04693430086079411593190095010e310804e8067000c00886190002108c2248443005a01842f4839900c63f8c019846d0a3900ce00183990bd200b4000842323ae069c033921123b6455c8f4851d008647b48f5920f069e151419993570065018e001806300cf08ac8f6851c80c7000c908915724160d547664061805a10640d5805680b7000c7868e3504f632b202bc0032aad013e0018ef71b8a30547668edd01260fa435e404d800650d2025c521016a02f4896404780063b32016c117005901060208ce70cd6320a020c6690cda322a01bc003286500b600084230896046401b851d006e00b408682cd0002108c07380c509aa47b42f88607073a44a49454037805a000421184b9276a0c4c2ec85c903b20bcc1d14035a7c6059c29d8548805b21b401a810d0002108c28e800323da08ac26a8dc51c6a3c3c76e8c151d16024c38282b701ca0b7410f8eeb06de0f6c88883b907521e1c3c486a10ea61ee4146400180060004014c1190135000608c800080433c6478987391e35007665a87371965003e3a187371e2d002e1b48cb2800f3c7439e8f14800b198430286d48003000c00e81170006008400095730006001c745800f000200146a08011021a305406b8eeb012a03fc3c3878b0f121eb43ac9273109a32b400a8f110d5e13d400584531d99002e0018eeb09923bdc22f840b1d9a0cb421c87270861001e001800f000200146a0801112121c22002c0030002008400782cd021a3054008813b04623c4476e84a3000a3a2c00595730006035c357821f05c2001c2c794cf010616b413087bb0b15002e00185eb2862490a003c0d7043e19242d6858b10ba49143da80ff29a6098a002c00300420004ab98003059a039c00781b505d611e401080010022001431382311dba3bac0868c15012a04ec78884cb0172128c3c3878b10be1d642c5945d2585001609c8161095a062a000c0210e261474000810d005100060018011001e00046a080d90e110006007860701ce0b340da810d104e17740008005044e48dc003800b2406076a010c10d00063c3c01b802d182a01047458021083200440ae857b00061abc2828127010605440d1402180063c3c0168021001d01060018f0f005a003c008804102b900de0168037001d008604c8020806f000c78781cb1e2100b6086802d006200a40018035001e305400182e10042350477591110f161d6418c8edd10b608542eb40358972000c18980208063000c787402d821a000c788802900063c3c001800f0972) (q (ReplayFast.packedGroup 6 0x36c8c840ef822e03ba05cc0b9181503be08c804680ef007c03b40e588ba01ea066c5d502790086392807b0e7a008469b93011d9d032605c808080f73b4408e807a813309743bc40518e26014422e800c80a3117463c80992992014204cc11f0132174c2e085cb05da03bc283814b02d2015a050c13301ea073c07c4099813231e432686490b1a163c05080570132192437f92f681434c0499a840081331c4c22e800d0ad25324050857b0b1e31e402b8099043a16a430b40a181421944389845d001a31e42e585c1030a174c38080c90099028638980a109ce0032050c4e7014252eca41829305221bec13640a18c82117c05040c98d06165a050c14d25ee100204dc10f023a2d3a04bc0dd0491024e740811d03990236175945880c7018c0ec801f03e2045c06480d7094e044c06b81e7285a486a031c11303ce018c17491ed0192024c06682a7003e045c40881f101ae0a4c83d849d0ef206bc941880308aa01e4136832d0b0213aa031c6e1012d018608181d7031e096c07f401f803e0042016d21300c5007e08b82c129c2026c01682c11022044c00f8105252a0184046409b805a0b04408800d02260d7c04d8189037a314425992870f0e04a40e9409b82260b04408835f003e00b400680a1013605e462884b3250e1e1c09481da81430d7c011802d058220440068113250e03940bf815f18a202843c381298a9e150a072c02d02260394053844b03263e5c22b81a281cb00b4030c45701c900b60118061005a0d7c08840618e4a0b04408800d0e0a044c011802d003e063c0eb810301fe0adc94a80d700c2112c0cd40e5858220440068113004604bc094817f252a4a1c0728870825f044c1608811001a06e494a9287035e039614e80e5086d04a61608811001a0af408994e30186033c33887790efa16b492287af252a44e40978243043e062462881d8820b491c06240e58582204400681130b5a175401180a1018606e425981ba814305fc259816e807f1b8400f800d0e26044c28e401f803e00fc088401f803e00fc053401f803e06f401fc7370019007e0fa81f70dc2008c008800d0e0a1c4c15e87370466147410f866b003e44440b1878701421dec3d6875320f64ef40d68089025e00fa061d4e324c2103204bc08d0e6e0312006c17b0022003404b802301860b3c0ce80e481e70764062822710e10396008817b001a025c01180c3006e06d410e40df804e0ad409040c380ae008c061814702e2045c091815d0226055416c838d02a5030e10a8023025a03cc082811701ea049c099811302520b641c680e4812f00440bd800d290e4cd402b400d82f6004400680c30046055c08680970ba2521c0a682250cfa1a3c0c3818b06f2037a04bc09702af521c99a804c818700440bd800d290e081a04bc5d10b1e1d6c0a68677030d01ce049809703cd0036011800d009f045c028400d802205ec0278023023e0b147bf8eb305f20a7403982370ba6078418a8013001a060c09a92970c2e055ca24400d9d66112c0064073814a022c039819508be18da04bc09701850656052811b032a024c8bd419582aa08340f34141819a08340cf411b823608340ae817104ee04e208dc1d9018a09dc438404f802205ec089804f08ae008c028817701ce04840d8807100b61dfc3f5838f0235013e0898195045e013c0bb80e7047a0484038805b0ef21dfc94187eb0f6616b42bb80af0b3e050406341958226083a0bdc03102f6077c0df8113017e045c01181dd02ce041c12d81a5088606520bdc17b022600c20bdc023017e08e408b81dd037e008c0b3844b032a3e5c0e0414381ce025c0634073845601cc0a340938126025406440c182721cdc044401f81821cdc00f408f90b2004202dc02303da009a012d28300b5003e0fd801108ea00c409082bd001e072c0118027004a147404793d723da02a40d880e7018e021c2f584af012e131c11f402583d611d400781cb278202bc0118031024213240a181b1095e00940bb4143804e050c090408f82ea147424e91ed010d00960118025004d003e008800f023e04840188023011e05ec0f5c44b010d05ee0d8802702870a0c018408f8286124c23a84af011e05da0a1c0e7098e13340438385015d023e0478441010d023e09080e7057a0f143bf87eb0ef221a40388023004e094c071870521aa4ee404785ad0286031c9eb81b505e202bc10282da811f4a0c19781eb06cd003e129803102420af400884750a3a4f5c06382d703fa021c11e84af02ee003c0bd816301cd003e008847527ae4e8c0478359009a1b3436385ff0636017498e800f006d08f6011822483fb05d4090823d048212bc0d881fd041d090600884750a3a4f5c06380e7012e131c04785eb00620af411fc21b02ed08f60bd825b041d08e6028811e846b06ac9c381a080831c4c0208ce50ce23222119c15f0e6e05aa0e0c457034904160e0805680e701cc0378104846301bc5a840219da6008476a422d84263702115c07100e6048a113c107035d08960138121039606c40838174841f008c013400b801632c2069d335000d0116107841701a60112111c6a90d01083e20b820f06a60d148b2420fa2ba0d3490b420b9da22d3c7648ecb093a38aa0ffc4ab0775032e06581ef1e1107ce43585ae82472c1c08e8122827b0ff4328403da82200f409e41e99926) (ReplayFast.packedGroup 6 0x11140848025005200ac00481650aa6080c27b801708ba003c03f823480530584a0580670aaa154c0f24025805200b4109822d004a12746cb402d82da2d6c24e8ef88057005c222810902321174228800f003200ac109822d1b2e009424e80288057005c22e84510012007427384e100561444167859527e64d42015c0f10ae617a4319800724620bcc1d6401d802e002c0044019982e3be43e98f128017111422884e7035206ac42b8098801300ac00c8017088a042422e84510012003c27380b9049e037401680bd016200c40058cb1195e007437884bb014a472a018c04b241203bc1c0920c805b1f5405c8ca9175a32c465981c30cd21cdc6479005196a146401b402b8032005c222810900120084015802d09ce01e48a880b9049e506c07e91550e2a3bc2016c181088a1144273824f01ba00b401a9144805b114412780dd09ce1174992823b0b36519c0408553229e05640f7402ba00a139c8b89157049e02ec05a8199030244948999175229a54d42854019802e046422e844508a2002400c802b0042139c8b89157017606640c6912522ea4aec8a1402b98fa00640848ca9039e2bf200cc01918fa32a43368cb0803315cc10c8215003200ac3368d1b260205b2015cd4526023c4a00cc21502164c0469e40098012005e00782068013003c228844508ba046408484e709c6138401880330db2012400493f3239e005c9808019266a16740858045010215748a28203009e02440f48101008e488200bc6d909ce015c06594c70116449c04991aa801300cc9a1800900ae193c328850d0b5a14cc02e9279005601d432d81070089002636c8109036a013400480c9002e03940228841067e451402a8013009e15e40554017a66a17a4163809703a20112004c0d30b5a00ac07280e1008a0b3c139833f0cfe005c004801300590136026864e809301648eb82f7260217a48e782c72686194406681970092145492c4033806e00cc02c9301239e05f49a18159009b1944066927910d60112019c06d100a4f4a018c45d08a200c47e78033006f015c25d91d6806704ac2f4927f058e213a018c45d088a11440198037058e0884018809700b24c048c0810504de3f4c0224037a7e617a49a18e45003209bc01ac857008900ce02b91d705d600c49f985e926863914328826d0452052a018c2eb26ce0f9ca724005811a4f640028fd6805f34f41068dc0801f045400740299b92084c789402596b6084c58e400f8022044c007802f009a00dc01294d70af90096007802f009a008c0138029006602bc01284570242014401884a7021d0096017804d005204840bb805b004a1de2019c02f018d003e0178113018e00bc08980110046009c0868037009a05d40908035021212740d8805f00e211540898175006219ac00780330286039c03e80fd098e0bd426c870d0e624a7c35085eb01661fcc939875708621bdc20485670742019430f80a280e3174c2bb405f82ea042424e81b10fea147201ac12102ea008c06f814301ce01c401f80af05da09e426685f909ae0c6c10d81770baa51bc01882cf0886478402f8135006901c68f6802308860892031c0c500c621c2017c02f022a004202bc057043208546a14057995e085c632402f822a00ba027c223193a1abc681402f822600bc027820900ed013e01781130046015c0da808f043a1472017c85900a2044c011804f024202bc013803100e208240e584570362030ca7185ad0ef251dc43485eb05b600ba043c1c50de901c60898023009e047c22b817700a2048403880e30896021a08fc11300ae01440188023009e0484253802708ae043e0d880cf29c61df43fe844b0261042e77c8219195103b6076821502ea007c09c410786c221aa082d1410a0619ea053c179017e1cdc0a4813f014d020e608811d0371016602c8083042631ca02cc083195d00b614e82910059008602c802082030fa401040fd87be0082078c3f5004103be1a4802081d30d14010400b8c32002a072c32303e5032614984ce817307fc01140b3879e11ac1e5409b893e129c080409981ba0112043c121006205dc073808703621c149aa80990ea901e603c92e4812708ac08e8231023a34e2041c2190422371a040c5650ab2011203ec32d0041018e03181e280f7457c05e921e80f302f405b919a80ef0034389820080cb03a42488065021501161b580450041011e186802180ee01e403b80811da6011c077809b1d8e02cc3aa8779248a0084049908f00f9008603b80811da6008476a8047070e045403d8c0b23e636ec25d8082816701dc02380b300423b541c382ef0856020426980ef0136114410582210e6201bc8c082c71a6d02ce03b8047012602cc2288ec9038601f2059c07701ca011a041c7431d9d020603b804708a201dc0238ec9010638ac04080e4810701dc02380211daa0cf49d682ef05ea01ec0498c0b03861114765408180ee008476a80ef0136041c24e809323da3b2a010c077008e114403b8047004201f608a8c0a80f33b2c2228046804301dc07e80210f0e02e4763402180ee3b24077809b0942011c3bd921b004201dc22e804680ef0474008811d01de026c03b806f057201e43c3877b0eaa0f14059948700f901e608e810501e2044c0c880c901060204a9b91f30126036403c40c9823a044c0648190820b047410a807681b7))) (q (ReplayFast.packedGroup 5 0x2400580050e260b14408800c800b004400f801301aa0004011800f000a05c40aa813902461cdc12d866b01120574a7082e90a020a4c0a9833904da01f404a801503e20294866912f0f0e02dca7e401581b2181c09681490042459a002c01f002603540008023001e083410a8063000a0184037907b0ef2491400a8017211e05e401f866b04ee538430380a7108e467200bc0d50046071c093803f0cd653841df860701d607e4423814900fa469200ac17f211e0752002c215003e004c0008023001e0014076813301ea1cdc335806f01f6543ca7083bf0c0e0724423814901b5004e06a8023001e077c0b3815b017e096c1068215037e00440f18125000b0364002400b800200240118007003e003c22b801100a20354005820d042a004c092800d1212078a009c0230136004c099817f10e2040c955921b02c21de418481d48027004c07a80d7031e4aac00a815102c2044403581d6802741ec3bc9245050603e404181af2556423c0b081b6801705c409d815b0506048a004c11d000d00060008422800f005c08c845d088a1144004800f000e006427384e309c2002c2c4857f00ea00740128013034200a499d91f9005e1284015808b00d2508401c803d029e0214a63801b06f616c41e492f309221de421493c3248a056484a843e8057139c1d84029801e4c04a3280a50055004e94b8053015a004ca1093010baa0514015402581ba147c43e81a0803b002400b800b09ce0064003845d088a114400784bb0db2032c0fc801d0a3e00ec7af80ac803b007405e916101d245a200ed221245603bc8b94019802e00240058009000e005c222810902321174228800f0b120094014802d267647e401784e709c2006421f8843003a17ac32680a5015a00ac2e8808a805b003c0048017000e0094014844508ba114498085e909ce00ac246809f0a3e15cc03d802d017a03bc914402da2ce03a48b8402b8bd215cc0159171016a44ca015c0bd0c9500a622e8445005100962bf8589088a042408c845d08a2003c0688025005312ec0024025a67647e401784e709c20064421843f003a17ac3268025005208346a287371a8d00a66e487371b95009641580b8803b132c00e820d18a235143c686a5298500766858dc916ce1a940b94019905a17fc0544007802e11740048007003200a43178137208613a411a40198012001c00b84450212046422e8451001e007401284e7264a165411a85530ab204dc317804304064afc03c86eb0032449c3149234804b492c9314007802e00240058009002e11742288119088a042401280290056165492584e300da12a4003402b8012005c22e84510232) (q (ReplayFast.packedGroup 3 0x11247bf80d48007085400284490002003c22d802308be115400f801100064f9463c812500820282001c21500c2003403787130016000c30380a12a1e16448f14007893a05c2002c00900220014221844b0012008c003801f001e004c08b91ed18f2000c2f4801b0182083410a8063002e006400a82328037056c106821503c63dfc05f809d0366049200cc0f9010606cc0d1401781ea063c0d98110802b01bc06780f7231202c4a1093192361004e0028443089600240118007003e003c0068713000617a408b800b08da046c03991bc8017026c3828023007e03fc09c81a702d605e40e380c303ea087c0434005800e) (ReplayFast.packedGroup 2 0x1422d845f08aa112400080030212008c013812102ea12740d84003800a1124000845508be116c00f80030282008c004820d000d0026011806301ae31e4079400380120014224800108b6008c00f845508be000c003c13b0272001c0914009800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36204 : (runProg 6 (evenMask 217) (s36204,get4 s36204 0) p36204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h24 h32 h64 h72 h76 h80 h103 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36204 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R Z6014 u68 68),(R u1 Z9 1)⟩,⟨(R Z1196 u88 88),(R Z4531 u32 32),Z7588,(R Z1196 u88 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5247 u32 32),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2817,Z5572,Z2817,Z2817⟩⟩,⟨⟨Z292,Z4143,(R Z6262 u75 75),Z292⟩,⟨(R (R Z1438 u12 12) u32 32),Z4659,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 Z2319 109),Z5343,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2982,(R Z5653 u32 32),Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),Z4280,Z6624,(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5085,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z5415,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z5738 u32 32),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u24 Z994 24),Z4408,Z6899,(R u24 Z994 24)⟩,⟨Z1925,(R Z5171 u103 103),Z1925,Z1925⟩,⟨Z2662,Z5499,Z2662,Z2662⟩,⟨Z3456,(R Z5829 u103 103),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z6061,(R u65 Z32 65)⟩,⟨(R u93 Z1281 93),(R Z4551 u32 32),Z7746,(R u93 Z1281 93)⟩,⟨(R Z2159 u44 44),Z5274,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u24 Z2844 24),(R Z5590 u103 103),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4176,Z6414,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z4687,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),Z5362,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2999,(R Z5682 u103 103),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4322,(R (R Z6720 u68 68) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1759,(R Z5107 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z5438,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3208 u128 128),Z5755,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),(R Z4439 u103 103),Z6999,(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1962,Z5189,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z5517,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3505,Z5849,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,Z6118,(R u1 Z89 1)⟩,⟨Z1330,Z4594,Z1330,Z1330⟩,⟨(R u108 Z2271 108),Z5295,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2869,Z5611,Z2869,Z2869⟩⟩,⟨⟨Z406,Z4218,(R Z6520 u92 92),Z406⟩,⟨(R u93 Z1528 93),Z4710,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2384 45),Z5378,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3033,Z5706,Z3033,Z3033⟩⟩,⟨⟨Z925,Z4351,(R Z6798 u68 68),Z925⟩,⟨(R Z1817 u103 103),Z5129,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R Z5459 u32 32),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u64 Z3272 64),Z5787,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1095,(R Z4472 u32 32),Z7129,Z1095⟩,⟨Z1989,(R Z5211 u32 32),Z1989,Z1989⟩,⟨Z2762,(R Z5535 u32 32),Z2762,Z2762⟩,⟨Z3585,Z5866,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3875,Z6160,(R u65 Z227 65)⟩,⟨Z1383,(R Z4627 u103 103),Z1383,Z1383⟩,⟨(R u108 Z2289 108),Z5311,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨(R u113 Z2934 113),Z5633,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4246,Z6572,Z618⟩,⟨(R u29 Z1569 29),Z4731,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5398,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3052,(R Z5722 u32 32),Z3052,Z3052⟩⟩,⟨⟨Z967,Z4375,(R Z6846 u68 68),Z967⟩,⟨(R u108 Z1852 108),(R Z5147 u32 32),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2615 113),Z5479,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3351,Z5808,Z3351,Z3351⟩⟩,⟨⟨(R Z1145 u88 88),Z4503,Z7493,(R Z1145 u88 88)⟩,⟨Z2038,Z5229,Z2038,Z2038⟩,⟨Z2782,Z5554,Z2782,Z2782⟩,⟨Z3649,(R (R Z5968 u68 68) u75 75),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R Z6022 u68 68),(R u65 Z19 65)⟩,⟨Z1200,(R Z4536 u32 32),(R Z7689 u92 92),Z1200⟩,⟨Z2083,Z5257,Z2083,Z2083⟩,⟨Z2828,Z5576,Z2828,Z2828⟩⟩,⟨⟨(R Z296 u72 72),Z4154,(R Z6280 u75 75),(R Z296 u72 72)⟩,⟨(R u29 Z1473 29),Z4667,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z5349,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2986,(R Z5657 u32 32),Z2986,Z2986⟩⟩,⟨⟨(R u80 Z759 80),Z4296,Z6668,(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5093,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z5419,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z5742 u32 32),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z998,Z4414,(R Z6914 u74 74),Z998⟩,⟨Z1940,Z5177,Z1940,Z1940⟩,⟨Z2667,Z5503,Z2667,Z2667⟩,⟨Z3463,(R Z5833 u103 103),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3774,Z6068,(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),(R Z4560 u103 103),Z7773,(R u93 Z1293 93)⟩,⟨(R Z2187 u74 74),Z5281,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u64 (R u24 Z2849 24) 64),Z5597,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R Z352 u103 103),Z4187,Z6420,(R Z352 u103 103)⟩,⟨(R u93 Z1496 93),Z4694,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R Z5366 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3009,Z5693,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4328 u32 32),(R Z6734 u68 68),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,Z5111,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z5442,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,Z5760,Z3237,Z3237⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4447,Z7011,(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1967,Z5193,Z1967,Z1967⟩,⟨(R u113 Z2720 113),(R Z5521 u32 32),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3547,Z5853,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3843,Z6132,(R u1 Z100 1)⟩,⟨(R (R Z1354 u74 74) u92 92),Z4604,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5299,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R (R Z2888 u88 88) u128 128),Z5616,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z465,Z4226,Z6535,Z465⟩,⟨(R u93 Z1532 93),Z4715,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2394 45),Z5383,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3038,(R Z5710 u32 32),Z3038,Z3038⟩⟩,⟨⟨Z931,Z4358,(R Z6810 u68 68),Z931⟩,⟨Z1822,Z5135,Z1822,Z1822⟩,⟨(R u49 Z2587 49),(R Z5463 u32 32),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u64 Z3281 64),(R Z5795 u103 103),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4484 u103 103),Z7148,(R u24 Z1108 24)⟩,⟨Z1999,Z5215,Z1999,Z1999⟩,⟨Z2769,(R Z5539 u32 32),Z2769,Z2769⟩,⟨Z3593,Z5870,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z247,Z3880,(R Z6200 u74 74),Z247⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z4635 u103 103),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2302 45),Z5318,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2958,Z5641,Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4251,Z6586,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1583 93),Z5059,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5403,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3057 64),(R (R Z5726 u32 32) u103 103),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z971,Z4382,(R Z6854 u68 68),Z971⟩,⟨(R u108 Z1861 108),Z5155,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2640,(R Z5485 u103 103),Z2640,Z2640⟩,⟨Z3359,Z5812,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1149 24),Z4510,(R Z7519 u92 92),(R u24 Z1149 24)⟩,⟨(R u8 Z2043 8),Z5233,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2786,Z5558,Z2786,Z2786⟩,⟨Z3674,(R (R Z5986 u68 68) u92 92),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R Z6034 u74 74),(R u65 Z23 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R Z4541 u32 32),(R Z7720 u92 92),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2116 109),(R Z5261 u32 32),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2836 u103 103),Z5580,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z300,(R Z4160 u103 103),Z6366,Z300⟩,⟨(R u93 Z1484 93),Z4672,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z5353,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2990,(R Z5661 u32 32),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z807 80),Z4304,Z6682,(R u80 Z807 80)⟩,⟨Z1730,Z5098,Z1730,Z1730⟩,⟨(R u113 Z2519 113),Z5426,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z5746 u32 32),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1003,Z4419,Z6956,Z1003⟩,⟨Z1947,Z5181,Z1947,Z1947⟩,⟨Z2673,Z5507,Z2673,Z2673⟩,⟨Z3489,(R Z5837 u103 103),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,Z6080,(R u1 Z42 1)⟩,⟨Z1310,Z4576,Z7809,Z1310⟩,⟨(R Z2210 u44 44),(R Z5286 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u24 Z2853 24),(R Z5601 u32 32),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4198,Z6436,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1500,Z4699,Z1500,Z1500⟩,⟨(R u109 Z2361 109),(R Z5370 u32 32),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3020,Z5697,Z3020,Z3020⟩⟩,⟨⟨Z894,Z4336,(R Z6740 u68 68),Z894⟩,⟨Z1788,(R Z5116 u32 32),Z1788,Z1788⟩,⟨(R u113 Z2552 113),Z5450,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3260 u128 128),(R Z5765 u103 103),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u29 Z1057 29),Z4455,(R Z7050 u74 74),(R u29 Z1057 29)⟩,⟨Z1972,(R Z5200 u103 103),Z1972,Z1972⟩,⟨Z2742,Z5527,Z2742,Z2742⟩,⟨Z3569,Z5857,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3856,Z6138,(R u1 Z104 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z4612,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5303,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z5620,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z480 u12 12),Z4234,Z6548,(R Z480 u12 12)⟩,⟨(R u93 Z1536 93),Z4720,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),Z5387,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3044,(R Z5714 u32 32),Z3044,Z3044⟩⟩,⟨⟨Z936,Z4363,(R (R Z6831 u68 68) u92 92),Z936⟩,⟨Z1830,(R Z5139 u32 32),Z1830,Z1830⟩,⟨(R u49 Z2591 49),Z5469,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,Z5799,Z3320,Z3320⟩⟩,⟨⟨Z1128,Z4492,(R Z7207 u74 74),Z1128⟩,⟨Z2003,Z5219,Z2003,Z2003⟩,⟨Z2774,(R Z5543 u103 103),Z2774,Z2774⟩,⟨Z3632,Z5942,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3885,(R Z6220 u74 74),(R u8 Z262 8)⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4643 u103 103),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u45 Z2306 45),Z5328,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2965,Z5645,Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),Z4258,Z6606,(R Z693 u16 16)⟩,⟨(R u93 Z1593 93),Z5068,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),Z5407,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 Z3065 64),(R (R Z5730 u32 32) u103 103),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z985,Z4394,(R Z6860 u68 68),Z985⟩,⟨(R u45 Z1879 45),Z5160,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2650,Z5490,Z2650,Z2650⟩,⟨Z3420,Z5816,Z3420,Z3420⟩⟩,⟨⟨(R u24 Z1158 24),(R Z4518 u32 32),Z7541,(R u24 Z1158 24)⟩,⟨Z2047,(R Z5239 u103 103),Z2047,Z2047⟩,⟨Z2797,(R Z5563 u103 103),Z2797,Z2797⟩,⟨Z3682,(R Z5994 u68 68),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R Z6040 u75 75),(R u65 Z27 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R Z4546 u32 32),Z7739,(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2145,(R Z5265 u32 32),Z2145,Z2145⟩,⟨Z2840,Z5584,Z2840,Z2840⟩⟩,⟨⟨Z320,Z4170,Z6386,Z320⟩,⟨(R u93 Z1488 93),Z4680,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),Z5358,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2995,Z5675,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4312,Z6696,(R u80 (R u76 Z816 76) 80)⟩,⟨Z1736,Z5102,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z5430,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3201,(R Z5750 u32 32),Z3201,Z3201⟩⟩,⟨⟨(R u24 Z1007 24),Z4424,(R Z6983 u92 92),(R u24 Z1007 24)⟩,⟨Z1956,Z5185,Z1956,Z1956⟩,⟨Z2677,Z5512,Z2677,Z2677⟩,⟨Z3496,Z5844,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,Z6092,(R u65 Z67 65)⟩,⟨Z1323,Z4587,Z7844,Z1323⟩,⟨(R u108 Z2223 108),(R Z5290 u103 103),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u64 (R u24 Z2858 24) 64),(R Z5605 u32 32),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u8 Z366 8),Z4206,(R Z6499 u92 92),(R u8 Z366 8)⟩,⟨(R u29 Z1508 29),Z4704,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2365 109),(R Z5374 u103 103),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3029,Z5701,Z3029,Z3029⟩⟩,⟨⟨Z921,Z4344,(R (R Z6770 u68 68) u75 75),Z921⟩,⟨(R Z1812 u103 103),Z5124,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),(R Z5455 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u64 Z3266 64),Z5781,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4466,Z7099,(R u93 Z1077 93)⟩,⟨Z1976,Z5207,Z1976,Z1976⟩,⟨Z2750,Z5531,Z2750,Z2750⟩,⟨Z3575,Z5862,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3866,Z6148,(R u8 Z160 8)⟩,⟨Z1370,Z4619,Z1370,Z1370⟩,⟨(R u108 Z2285 108),Z5307,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u113 Z2921 113),(R Z5627 u103 103),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z532,Z4240,Z6560,Z532⟩,⟨(R u29 Z1565 29),Z4726,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),(R Z5392 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3048,(R Z5718 u32 32),Z3048,Z3048⟩⟩,⟨⟨Z958,Z4368,(R Z6839 u68 68),Z958⟩,⟨Z1845,(R Z5143 u32 32),Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z5475,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3335,Z5804,Z3335,Z3335⟩⟩,⟨⟨Z1140,Z4498,(R Z7330 u75 75),Z1140⟩,⟨Z2033,(R Z5224 u32 32),Z2033,Z2033⟩,⟨Z2778,Z5549,Z2778,Z2778⟩,⟨Z3641,(R Z5960 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z282,Z4130,(R (R Z6252 u75 75) u92 92),Z282⟩,⟨Z1422,Z4651,Z1422,Z1422⟩,⟨(R u109 Z2315 109),Z5335,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2975,Z5649,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z712 80),(R Z4270 u32 32),Z6614,(R u80 Z712 80)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5072,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2507 113),Z5411,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3080,(R Z5734 u32 32),Z3080,Z3080⟩⟩,⟨⟨(R u24 Z990 24),Z4403,Z6888,(R u24 Z990 24)⟩,⟨(R u109 Z1905 109),Z5164,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2654,Z5495,Z2654,Z2654⟩,⟨Z3451,(R Z5825 u103 103),Z3451,Z3451⟩⟩,⟨⟨Z1190,(R (R Z4523 u32 32) u103 103),Z7559,Z1190⟩,⟨Z2051,Z5243,Z2051,Z2051⟩,⟨Z2807,Z5568,Z2807,Z2807⟩,⟨Z3707,(R Z6006 u68 68),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3716,(R Z6016 u68 68),(R u1 Z11 1)⟩,⟨(R Z1197 u88 88),(R Z4532 u32 32),Z7625,(R Z1197 u88 88)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5250 u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2818,Z5573,Z2818,Z2818⟩⟩,⟨⟨Z293,(R Z4146 u32 32),(R Z6264 u75 75),Z293⟩,⟨(R (R Z1439 u12 12) u32 32),Z4662,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u109 Z2320 109),Z5345,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2983,(R Z5654 u32 32),Z2983,Z2983⟩⟩,⟨⟨(R Z747 u16 16),(R Z4284 u103 103),Z6656,(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5086,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z5416,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3105,(R Z5739 u32 32),Z3105,Z3105⟩⟩,⟨⟨(R u24 Z995 24),Z4410,(R Z6903 u74 74),(R u24 Z995 24)⟩,⟨Z1934,Z5173,Z1934,Z1934⟩,⟨Z2663,Z5500,Z2663,Z2663⟩,⟨Z3458,(R Z5830 u103 103),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,Z6062,(R u65 Z34 65)⟩,⟨(R u93 Z1286 93),(R Z4552 u32 32),Z7761,(R u93 Z1286 93)⟩,⟨Z2161,Z5275,Z2161,Z2161⟩,⟨(R u64 Z2845 64),Z5593,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4179,Z6415,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1493 93),Z4688,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z5363 u32 32),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3000,(R Z5684 u103 103),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4324,(R Z6723 u68 68),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1760,Z5108,Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z5439,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3209,Z5756,Z3209,Z3209⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4440 u103 103),Z7001,(R (R Z1037 u88 88) u92 92)⟩,⟨Z1963,Z5190,Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z5518,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3506,Z5850,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R Z6126 u92 92),(R u1 Z90 1)⟩,⟨Z1332,Z4595,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5296,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2872,Z5612,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z408 1),Z4219,(R Z6524 u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1529 93),Z4711,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5379,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3034,Z5707,Z3034,Z3034⟩⟩,⟨⟨Z926,Z4352,(R Z6803 u68 68),Z926⟩,⟨Z1818,(R Z5130 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z5460 u32 32),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u64 Z3275 64),Z5788,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u24 Z1096 24),Z4476,Z7135,(R u24 Z1096 24)⟩,⟨Z1994,Z5212,Z1994,Z1994⟩,⟨Z2763,(R Z5536 u32 32),Z2763,Z2763⟩,⟨Z3586,Z5867,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3876,(R (R Z6172 u74 74) u75 75),(R u65 Z232 65)⟩,⟨Z1386,(R Z4628 u103 103),Z1386,Z1386⟩,⟨(R u45 Z2297 45),Z5312,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2942,Z5638,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4247,Z6579,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1580 93),Z4732,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5399,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u64 Z3053 64),(R Z5723 u32 32),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z968,(R Z4378 u32 32),(R Z6848 u68 68),Z968⟩,⟨(R u108 Z1855 108),Z5148,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2616 113),Z5480,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3352,Z5809,Z3352,Z3352⟩⟩,⟨⟨Z1146,Z4504,Z7495,Z1146⟩,⟨(R u8 Z2039 8),Z5230,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2783,Z5555,Z2783,Z2783⟩,⟨Z3651,(R Z5974 u68 68),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z6024 u68 68),(R u65 Z20 65)⟩,⟨(R u24 Z1202 24),(R Z4538 u32 32),(R Z7694 u92 92),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R Z5258 u32 32),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z5577,Z2831,Z2831⟩⟩,⟨⟨(R Z297 u72 72),Z4155,(R Z6288 u75 75),(R Z297 u72 72)⟩,⟨(R u29 Z1476 29),Z4668,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2324 109),Z5350,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2987,(R Z5658 u32 32),Z2987,Z2987⟩⟩,⟨⟨(R Z776 u75 75),Z4298,Z6676,(R Z776 u75 75)⟩,⟨Z1712,(R Z5094 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R Z5420 u32 32),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z5743 u32 32),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z999,Z4415,Z6949,Z999⟩,⟨Z1943,Z5178,Z1943,Z1943⟩,⟨Z2669,Z5504,Z2669,Z2669⟩,⟨Z3464,(R Z5834 u103 103),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3793,Z6069,(R u1 Z38 1)⟩,⟨(R u93 Z1299 93),Z4564,Z7774,(R u93 Z1299 93)⟩,⟨Z2189,Z5282,Z2189,Z2189⟩,⟨(R u24 Z2850 24),(R Z5598 u32 32),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u8 Z354 8),Z4188,Z6428,(R u8 Z354 8)⟩,⟨(R u93 Z1497 93),Z4695,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z5367 u32 32),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3012,Z5694,Z3012,Z3012⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4332,(R Z6735 u68 68),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5112,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z5443 u32 32),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3254,(R Z5762 u103 103),Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4450,Z7014,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1968,Z5194,Z1968,Z1968⟩,⟨Z2731,Z5523,Z2731,Z2731⟩,⟨Z3563,Z5854,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3847,Z6134,(R u1 Z101 1)⟩,⟨(R Z1355 u92 92),Z4607,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5300,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R Z2889 u88 88),(R Z5617 u103 103),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z466,Z4227,Z6536,Z466⟩,⟨(R u93 Z1533 93),Z4716,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2395 45),Z5384,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3041,(R Z5711 u32 32),Z3041,Z3041⟩⟩,⟨⟨Z932,Z4359,(R Z6812 u68 68),Z932⟩,⟨Z1824,Z5136,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z5464,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R u64 (R Z3286 u32 32) 64),Z5796,(R u64 (R Z3286 u32 32) 64),(R u64 (R Z3286 u32 32) 64)⟩⟩,⟨⟨(R u24 Z1111 24),Z4486,Z7149,(R u24 Z1111 24)⟩,⟨Z2000,Z5216,Z2000,Z2000⟩,⟨Z2771,(R Z5540 u32 32),Z2771,Z2771⟩,⟨Z3595,Z5871,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),Z3881,(R Z6204 u74 74),(R u8 Z249 8)⟩,⟨(R Z1408 u92 92),(R Z4636 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2303 45),(R Z5319 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2959,Z5642,Z2959,Z2959⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4252,Z6588,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),(R Z5062 u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z5404,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 Z3059 64),(R (R Z5727 u32 32) u103 103),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z979,Z4384,(R Z6857 u68 68),Z979⟩,⟨(R Z1867 u68 68),Z5156,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2642,(R Z5486 u103 103),Z2642,Z2642⟩,⟨Z3395,Z5813,Z3395,Z3395⟩⟩,⟨⟨(R u24 Z1152 24),Z4512,Z7523,(R u24 Z1152 24)⟩,⟨Z2044,Z5234,Z2044,Z2044⟩,⟨Z2787,(R Z5560 u103 103),Z2787,Z2787⟩,⟨Z3675,(R (R Z5988 u68 68) u92 92),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z6035 u74 74),(R u65 Z24 65)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R Z4542 u32 32),(R Z7725 u92 92),(R u24 (R u8 Z1211 8) 24)⟩,⟨(R u109 Z2121 109),(R Z5262 u32 32),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2837 u103 103),Z5581,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u8 Z308 8),Z4162,Z6367,(R u8 Z308 8)⟩,⟨(R u93 Z1485 93),Z4675,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5354,Z2329,Z2329⟩,⟨Z2991,(R Z5662 u32 32),Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4306,Z6683,(R u80 (R u76 Z809 76) 80)⟩,⟨Z1733,Z5099,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z5427,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3158,(R Z5747 u32 32),Z3158,Z3158⟩⟩,⟨⟨Z1004,Z4420,Z6961,Z1004⟩,⟨Z1948,Z5182,Z1948,Z1948⟩,⟨Z2674,Z5508,Z2674,Z2674⟩,⟨Z3491,Z5839,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z6084,(R u1 Z43 1)⟩,⟨Z1316,Z4580,Z7810,Z1316⟩,⟨(R Z2211 u44 44),(R Z5287 u103 103),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 (R u24 Z2855 24) 64),(R Z5602 u32 32),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u8 Z360 8),Z4200,Z6440,(R u8 Z360 8)⟩,⟨(R u29 Z1505 29),Z4700,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R Z5371 u32 32),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3023,Z5698,Z3023,Z3023⟩⟩,⟨⟨Z906,(R Z4340 u103 103),(R Z6745 u68 68),Z906⟩,⟨Z1789,Z5118,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z5451,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3261 u128 128),(R Z5766 u103 103),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1065,Z4458,(R (R Z7057 u75 75) u92 92),Z1065⟩,⟨Z1973,Z5203,Z1973,Z1973⟩,⟨Z2743,Z5528,Z2743,Z2743⟩,⟨Z3570,Z5858,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,Z6139,(R u65 Z126 65)⟩,⟨Z1360,Z4615,Z1360,Z1360⟩,⟨(R u108 Z2282 108),Z5304,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2893,Z5621,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u12 12),Z4235,Z6552,(R Z483 u12 12)⟩,⟨Z1552,Z4722,Z1552,Z1552⟩,⟨(R u109 Z2411 109),Z5388,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3045,(R Z5715 u32 32),Z3045,Z3045⟩⟩,⟨⟨Z941,Z4364,(R (R Z6833 u68 68) u92 92),Z941⟩,⟨Z1831,(R (R Z5140 u32 32) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2602 113),Z5471,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,Z5800,Z3325,Z3325⟩⟩,⟨⟨Z1131,Z4494,(R Z7285 u74 74),Z1131⟩,⟨Z2030,Z5220,Z2030,Z2030⟩,⟨Z2775,Z5546,Z2775,Z2775⟩,⟨Z3633,(R Z5954 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3889,(R Z6224 u74 74),(R u8 Z263 8)⟩,⟨(R Z1412 u75 75),(R Z4644 u103 103),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2312 45),(R Z5329 u32 32),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2967,Z5646,Z2967,Z2967⟩⟩,⟨⟨(R Z694 u16 16),Z4260,Z6608,(R Z694 u16 16)⟩,⟨(R u93 Z1594 93),Z5069,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),Z5408,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3067,(R (R Z5731 u32 32) u103 103),Z3067,Z3067⟩⟩,⟨⟨Z986,Z4396,(R Z6861 u68 68),Z986⟩,⟨(R u45 Z1880 45),Z5161,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2651,Z5492,Z2651,Z2651⟩,⟨Z3422,(R Z5819 u103 103),Z3422,Z3422⟩⟩,⟨⟨Z1161,(R Z4519 u32 32),Z7542,Z1161⟩,⟨(R u8 Z2048 8),Z5240,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2803,(R Z5564 u103 103),Z2803,Z2803⟩,⟨Z3683,(R Z5996 u68 68),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z6050,(R u65 Z28 65)⟩,⟨(R (R u24 Z1223 24) u32 32),(R Z4547 u32 32),Z7742,(R (R u24 Z1223 24) u32 32)⟩,⟨Z2156,(R Z5266 u32 32),Z2156,Z2156⟩,⟨Z2841,Z5585,Z2841,Z2841⟩⟩,⟨⟨Z340,Z4171,(R Z6408 u92 92),Z340⟩,⟨(R u93 Z1489 93),Z4682,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),Z5359,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2996,Z5676,Z2996,Z2996⟩⟩,⟨⟨(R u80 Z819 80),Z4314,Z6704,(R u80 Z819 80)⟩,⟨Z1749,Z5103,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R Z5432 u32 32),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3205 u128 128),(R Z5751 u32 32),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u24 Z1008 24),(R Z4427 u32 32),(R Z6984 u92 92),(R u24 Z1008 24)⟩,⟨Z1957,Z5186,Z1957,Z1957⟩,⟨Z2678,(R Z5513 u103 103),Z2678,Z2678⟩,⟨Z3498,Z5845,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,Z6096,(R u65 Z68 65)⟩,⟨Z1327,Z4588,Z7846,Z1327⟩,⟨(R Z2241 u75 75),(R Z5291 u103 103),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u24 Z2859 24),(R Z5606 u32 32),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4211 u32 32),(R Z6500 u92 92),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u29 Z1509 29),Z4706,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2381,Z5375,Z2381,Z2381⟩,⟨Z3030,Z5703,Z3030,Z3030⟩⟩,⟨⟨Z922,Z4347,(R (R Z6771 u68 68) u75 75),Z922⟩,⟨(R Z1813 u103 103),Z5125,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5456 u32 32) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u64 Z3267 64),Z5782,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4467,(R Z7120 u92 92),(R u93 Z1082 93)⟩,⟨Z1983,Z5208,Z1983,Z1983⟩,⟨Z2754,(R Z5532 u32 32),Z2754,Z2754⟩,⟨Z3579,Z5863,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3868,Z6152,(R Z165 u12 12)⟩,⟨Z1380,Z4620,Z1380,Z1380⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5308,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨(R u113 Z2927 113),(R Z5628 u103 103),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4242,Z6562,(R Z533 u12 12)⟩,⟨(R u29 Z1566 29),Z4727,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2433 u103 103),(R Z5394 u103 103),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3049,(R Z5719 u32 32),Z3049,Z3049⟩⟩,⟨⟨Z959,Z4370,(R Z6840 u68 68),Z959⟩,⟨(R u108 Z1846 108),(R Z5144 u32 32),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),Z5476,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3337,Z5805,Z3337,Z3337⟩⟩,⟨⟨(R Z1142 u88 88),Z4499,(R (R Z7350 u75 75) u92 92),(R Z1142 u88 88)⟩,⟨(R u8 Z2034 8),Z5225,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2779,Z5550,Z2779,Z2779⟩,⟨Z3642,(R (R Z5962 u68 68) u74 74),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z283,Z4131,(R Z6254 u75 75),Z283⟩,⟨Z1428,Z4654,Z1428,Z1428⟩,⟨(R u109 Z2316 109),Z5339,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2976,Z5650,Z2976,Z2976⟩⟩,⟨⟨(R Z722 u74 74),(R Z4272 u32 32),Z6616,(R Z722 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5074,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z5412,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u108 Z3081 108),(R Z5735 u32 32),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z991,Z4404,(R Z6890 u92 92),Z991⟩,⟨(R u109 Z1906 109),(R Z5167 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2659,Z5496,Z2659,Z2659⟩,⟨Z3452,(R Z5826 u103 103),Z3452,Z3452⟩⟩,⟨⟨Z1191,(R (R Z4524 u32 32) u103 103),Z7564,Z1191⟩,⟨Z2068,Z5244,Z2068,Z2068⟩,⟨Z2809,Z5569,Z2809,Z2809⟩,⟨Z3708,(R Z6008 u68 68),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3718,(R Z6018 u68 68),(R u1 Z15 1)⟩,⟨(R Z1198 u88 88),(R Z4534 u32 32),Z7630,(R Z1198 u88 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5253,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2820,Z5574,Z2820,Z2820⟩⟩,⟨⟨(R Z294 u72 72),(R Z4147 u32 32),(R Z6272 u75 75),(R Z294 u72 72)⟩,⟨(R u29 Z1469 29),Z4663,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2321 109),Z5347,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2984,(R (R Z5655 u32 32) u103 103),Z2984,Z2984⟩⟩,⟨⟨(R Z748 u16 16),Z4288,Z6660,(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5087,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z5417,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z5740 u32 32),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u24 Z996 24),Z4411,(R (R Z6906 u74 74) u92 92),(R u24 Z996 24)⟩,⟨Z1936,Z5174,Z1936,Z1936⟩,⟨Z2665,Z5501,Z2665,Z2665⟩,⟨Z3460,(R Z5831 u103 103),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3767,Z6064,Z35⟩,⟨(R u93 Z1287 93),Z4556,Z7770,(R u93 Z1287 93)⟩,⟨(R Z2162 u44 44),Z5276,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2846,Z5595,Z2846,Z2846⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4183,Z6416,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1494 93),Z4691,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R Z5364 u32 32),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3005,(R Z5685 u103 103),Z3005,Z3005⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4326 u32 32),(R Z6728 u68 68),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1761,Z5109,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z5440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3211,Z5757,Z3211,Z3211⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4442,Z7006,(R (R Z1038 u68 68) u88 88)⟩,⟨Z1964,Z5191,Z1964,Z1964⟩,⟨(R u113 Z2713 113),Z5519,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3525,Z5851,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3833,(R Z6128 u92 92),(R u1 Z91 1)⟩,⟨Z1333,Z4599,Z1333,Z1333⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5297,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2878,Z5614,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z452 65),(R Z4223 u103 103),(R Z6528 u92 92),(R u65 Z452 65)⟩,⟨(R u93 Z1530 93),Z4712,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z5380,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3035,(R Z5708 u32 32),Z3035,Z3035⟩⟩,⟨⟨Z927,Z4355,(R (R Z6807 u68 68) u92 92),Z927⟩,⟨Z1819,Z5133,Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R Z5461 u32 32),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u64 Z3276 64),(R Z5792 u103 103),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u24 Z1099 24),Z4478,Z7137,(R u24 Z1099 24)⟩,⟨Z1996,Z5213,Z1996,Z1996⟩,⟨Z2764,(R Z5537 u32 32),Z2764,Z2764⟩,⟨Z3589,Z5868,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3878,(R (R Z6192 u74 74) u92 92),(R u65 Z233 65)⟩,⟨Z1401,(R Z4631 u103 103),Z1401,Z1401⟩,⟨(R u45 Z2298 45),(R Z5316 u32 32),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2946,Z5639,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4248,Z6580,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1581 93),Z5057,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),Z5400,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3054,(R Z5724 u32 32),Z3054,Z3054⟩⟩,⟨⟨Z969,(R Z4379 u32 32),(R Z6850 u68 68),Z969⟩,⟨Z1856,Z5152,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z5482 u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3355,Z5810,Z3355,Z3355⟩⟩,⟨⟨(R Z1147 u88 88),Z4506,(R Z7514 u92 92),(R Z1147 u88 88)⟩,⟨(R u8 Z2040 8),Z5231,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2784,Z5556,Z2784,Z2784⟩,⟨Z3671,(R Z5978 u68 68),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z6030,(R u65 Z21 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R Z4539 u32 32),(R Z7697 u92 92),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2110 109),(R Z5259 u32 32),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2834 u103 103),Z5578,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z298,Z4156,(R Z6358 u92 92),Z298⟩,⟨(R u29 Z1477 29),Z4670,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z5351,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2988,(R Z5659 u32 32),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4300,Z6680,(R u80 (R u76 Z804 76) 80)⟩,⟨Z1723,Z5096,Z1723,Z1723⟩,⟨(R u113 Z2517 113),(R Z5423 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z5744 u32 32),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u24 Z1000 24),Z4416,Z6950,(R u24 Z1000 24)⟩,⟨Z1945,Z5179,Z1945,Z1945⟩,⟨Z2671,Z5505,Z2671,Z2671⟩,⟨Z3465,(R Z5835 u103 103),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3794,Z6070,(R u1 Z39 1)⟩,⟨Z1304,Z4568,Z7789,Z1304⟩,⟨Z2204,Z5283,Z2204,Z2204⟩,⟨(R u64 Z2851 64),(R Z5599 u32 32),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4192,Z6432,(R u24 (R u8 Z356 8) 24)⟩,⟨(R u93 Z1498 93),Z4696,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),(R Z5368 u32 32),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3015,Z5695,Z3015,Z3015⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4334,(R (R Z6737 u68 68) u92 92),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5113,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z5446 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R Z5763 u103 103),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1042,Z4451,Z7025,Z1042⟩,⟨Z1969,(R Z5197 u32 32),Z1969,Z1969⟩,⟨Z2734,(R Z5524 u103 103),Z2734,Z2734⟩,⟨Z3564,Z5855,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,Z6136,(R u1 Z102 1)⟩,⟨(R (R Z1356 u74 74) u92 92),Z4608,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2279 108),Z5301,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R Z2890 u88 88) u128 128),Z5618,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z469,Z4231,Z6538,Z469⟩,⟨(R u93 Z1534 93),Z4718,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2396 45),Z5385,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3042,(R Z5712 u32 32),Z3042,Z3042⟩⟩,⟨⟨Z933,Z4360,(R Z6815 u68 68),Z933⟩,⟨Z1825,Z5137,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z5467,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3318,Z5797,Z3318,Z3318⟩⟩,⟨⟨Z1114,Z4487,Z7150,Z1114⟩,⟨Z2001,Z5217,Z2001,Z2001⟩,⟨Z2772,(R Z5541 u32 32),Z2772,Z2772⟩,⟨Z3613,Z5872,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3882,(R Z6212 u74 74),(R u8 Z258 8)⟩,⟨(R (R Z1409 u75 75) u92 92),(R Z4639 u103 103),(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2304 45),Z5321,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2962,Z5643,Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4254,Z6592,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z5064,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5405,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3061,(R (R Z5728 u32 32) u103 103),Z3061,Z3061⟩⟩,⟨⟨Z980,Z4386,(R Z6858 u68 68),Z980⟩,⟨Z1871,Z5158,Z1871,Z1871⟩,⟨Z2644,(R Z5487 u103 103),Z2644,Z2644⟩,⟨Z3413,Z5814,Z3413,Z3413⟩⟩,⟨⟨(R u24 Z1154 24),(R Z4515 u32 32),Z7531,(R u24 Z1154 24)⟩,⟨(R u8 Z2045 8),(R Z5236 u32 32),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2795,(R Z5561 u103 103),Z2795,Z2795⟩,⟨Z3679,(R Z5990 u68 68),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z6036 u74 74),(R u65 Z25 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4543 u32 32),Z7733,(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2133,(R Z5263 u32 32),Z2133,Z2133⟩,⟨(R Z2838 u103 103),Z5582,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u8 Z309 8),Z4163,Z6370,(R u8 Z309 8)⟩,⟨(R u93 Z1486 93),Z4676,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5356,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2993,Z5667,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4308,Z6684,(R u80 (R u76 Z810 76) 80)⟩,⟨Z1734,Z5100,Z1734,Z1734⟩,⟨Z2522,Z5428,Z2522,Z2522⟩,⟨(R u64 Z3169 64),(R Z5748 u32 32),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z1005,Z4422,Z6965,Z1005⟩,⟨Z1949,Z5183,Z1949,Z1949⟩,⟨Z2675,Z5509,Z2675,Z2675⟩,⟨Z3493,Z5842,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z6088,(R u1 Z44 1)⟩,⟨Z1321,Z4583,Z7813,Z1321⟩,⟨(R Z2212 u44 44),(R Z5288 u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u24 Z2856 24),(R Z5603 u32 32),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4202,Z6444,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u29 Z1506 29),Z4702,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2363 109),(R Z5372 u32 32),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3026,Z5699,Z3026,Z3026⟩⟩,⟨⟨Z907,Z4342,(R (R Z6761 u68 68) u74 74),Z907⟩,⟨Z1791,Z5122,Z1791,Z1791⟩,⟨(R u113 Z2554 113),Z5452,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3263,(R Z5767 u103 103),Z3263,Z3263⟩⟩,⟨⟨(R u93 Z1070 93),Z4459,Z7087,(R u93 Z1070 93)⟩,⟨Z1974,Z5205,Z1974,Z1974⟩,⟨Z2748,Z5529,Z2748,Z2748⟩,⟨Z3572,Z5859,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,Z6140,(R u65 Z127 65)⟩,⟨Z1368,Z4616,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5305,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨(R u49 Z2895 49),Z5622,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z525,Z4236,Z6554,Z525⟩,⟨Z1553,Z4723,Z1553,Z1553⟩,⟨(R u109 Z2420 109),Z5389,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3046,(R Z5716 u32 32),Z3046,Z3046⟩⟩,⟨⟨Z953,Z4366,(R (R Z6834 u68 68) u92 92),Z953⟩,⟨Z1834,(R Z5141 u32 32),Z1834,Z1834⟩,⟨(R u113 Z2603 113),Z5472,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,Z5801,Z3328,Z3328⟩⟩,⟨⟨Z1138,Z4495,(R Z7312 u75 75),Z1138⟩,⟨Z2031,Z5221,Z2031,Z2031⟩,⟨Z2776,Z5547,Z2776,Z2776⟩,⟨Z3637,(R Z5956 u68 68),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z267,Z4122,(R Z6228 u74 74),Z267⟩,⟨Z1415,(R Z4647 u103 103),Z1415,Z1415⟩,⟨(R u109 Z2313 109),Z5330,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2970,Z5647,Z2970,Z2970⟩⟩,⟨⟨(R Z695 u16 16),Z4266,Z6610,(R Z695 u16 16)⟩,⟨(R u93 Z1595 93),Z5070,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2505 49),Z5409,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 Z3070 64),(R Z5732 u32 32),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z988,Z4399,(R Z6871 u68 68),Z988⟩,⟨(R u45 Z1885 45),Z5162,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2652,Z5493,Z2652,Z2652⟩,⟨Z3427,(R Z5823 u103 103),Z3427,Z3427⟩⟩,⟨⟨Z1167,(R Z4520 u32 32),Z7543,Z1167⟩,⟨(R u8 Z2049 8),Z5241,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2805,(R Z5565 u103 103),Z2805,Z2805⟩,⟨Z3684,(R Z5998 u68 68),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z6058 u92 92),(R u65 Z29 65)⟩,⟨Z1254,(R Z4548 u32 32),Z7743,Z1254⟩,⟨(R Z2157 u44 44),(R Z5267 u32 32),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u64 Z2842 64),Z5586,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z343,Z4172,Z6410,Z343⟩,⟨(R u93 Z1490 93),Z4683,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),Z5360,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2997,Z5678,Z2997,Z2997⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4316,(R Z6713 u68 68),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1750,(R Z5104 u32 32),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z5434,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3206 u128 128),(R Z5752 u32 32),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1009,(R Z4428 u32 32),(R Z6989 u92 92),Z1009⟩,⟨Z1960,Z5187,Z1960,Z1960⟩,⟨Z2679,Z5515,Z2679,Z2679⟩,⟨Z3500,Z5846,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R Z6102 u74 74),(R u65 Z71 65)⟩,⟨Z1328,(R Z4591 u103 103),Z7849,Z1328⟩,⟨(R u108 Z2269 108),Z5293,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z5607 u32 32),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4212 u32 32),(R Z6504 u92 92),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u29 Z1510 29),Z4707,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2382,Z5376,Z2382,Z2382⟩,⟨Z3031,Z5704,Z3031,Z3031⟩⟩,⟨⟨Z923,Z4349,(R Z6793 u68 68),Z923⟩,⟨(R Z1814 u103 103),Z5126,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5457 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R u64 Z3269 64),Z5785,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4468,(R Z7125 u92 92),(R u93 Z1083 93)⟩,⟨Z1984,Z5209,Z1984,Z1984⟩,⟨Z2755,(R Z5533 u32 32),Z2755,Z2755⟩,⟨Z3581,Z5864,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z6154,Z194⟩,⟨Z1381,(R Z4623 u103 103),Z1381,Z1381⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5309,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u113 Z2928 113),(R Z5630 u103 103),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4243,Z6564,(R Z534 u12 12)⟩,⟨(R u29 Z1567 29),Z4728,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,(R Z5395 u103 103),Z2435,Z2435⟩,⟨Z3050,(R Z5720 u32 32),Z3050,Z3050⟩⟩,⟨⟨Z960,Z4371,(R Z6842 u68 68),Z960⟩,⟨(R u108 Z1849 108),(R Z5145 u32 32),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2613 113),Z5477,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3339,Z5806,Z3339,Z3339⟩⟩,⟨⟨(R Z1143 u88 88),Z4500,(R Z7390 u75 75),(R Z1143 u88 88)⟩,⟨Z2035,Z5226,Z2035,Z2035⟩,⟨Z2780,Z5552,Z2780,Z2780⟩,⟨Z3645,(R (R Z5964 u68 68) u74 74),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z290,Z4134,(R Z6256 u75 75),Z290⟩,⟨(R (R Z1434 u12 12) u32 32),Z4655,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u109 Z2317 109),(R Z5341 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2978,Z5651,Z2978,Z2978⟩⟩,⟨⟨Z724,Z4276,Z6620,Z724⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5077 u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z5413,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u108 Z3086 108),(R Z5736 u32 32),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z992,Z4406,Z6892,Z992⟩,⟨(R Z1920 u103 103),(R Z5168 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2660,Z5497,Z2660,Z2660⟩,⟨Z3454,(R Z5827 u103 103),Z3454,Z3454⟩⟩,⟨⟨Z1193,(R Z4527 u32 32),(R Z7580 u92 92),Z1193⟩,⟨Z2070,Z5245,Z2070,Z2070⟩,⟨Z2810,Z5570,Z2810,Z2810⟩,⟨Z3710,(R Z6010 u68 68),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z6020 u68 68),(R u1 Z18 1)⟩,⟨(R Z1199 u88 88),(R Z4535 u32 32),(R Z7688 u92 92),(R Z1199 u88 88)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5256,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2822,Z5575,Z2822,Z2822⟩⟩,⟨⟨(R Z295 u72 72),(R Z4148 u32 32),(R Z6276 u75 75),(R Z295 u72 72)⟩,⟨(R u29 Z1472 29),Z4666,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z5348,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2985,(R Z5656 u32 32),Z2985,Z2985⟩⟩,⟨⟨Z750,Z4294,Z6664,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5091 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z5418,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z5741 u32 32),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z997,Z4412,(R Z6909 u74 74),Z997⟩,⟨Z1937,Z5176,Z1937,Z1937⟩,⟨Z2666,Z5502,Z2666,Z2666⟩,⟨Z3462,(R Z5832 u103 103),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3773,Z6066,(R u1 Z36 1)⟩,⟨(R u93 Z1292 93),(R Z4558 u103 103),Z7771,(R u93 Z1292 93)⟩,⟨(R u108 Z2176 108),Z5278,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u24 Z2847 24),Z5596,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4186,Z6418,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1495 93),Z4692,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z5365 u32 32) u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3006,Z5688,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4327 u32 32),(R Z6729 u68 68),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5110,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z5441,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u64 Z3216 64),Z5759,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4443,Z7010,(R (R Z1039 u68 68) u92 92)⟩,⟨Z1966,Z5192,Z1966,Z1966⟩,⟨(R u113 Z2719 113),Z5520,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3540,Z5852,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z6130,(R u1 Z92 1)⟩,⟨Z1342,Z4603,Z1342,Z1342⟩,⟨(R u108 Z2276 108),Z5298,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R Z2887 u128 128),Z5615,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z4224 u103 103),Z6534,(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1531 93),Z4714,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z5381,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3037,(R (R Z5709 u32 32) u103 103),Z3037,Z3037⟩⟩,⟨⟨Z930,Z4356,(R Z6809 u68 68),Z930⟩,⟨Z1821,Z5134,Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R Z5462 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u64 Z3278 64),(R Z5793 u103 103),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z1102,(R Z4483 u103 103),Z7146,Z1102⟩,⟨Z1998,(R Z5214 u103 103),Z1998,Z1998⟩,⟨Z2768,(R Z5538 u32 32),Z2768,Z2768⟩,⟨Z3591,Z5869,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z244,Z3879,(R Z6196 u74 74),Z244⟩,⟨Z1404,(R Z4632 u103 103),Z1404,Z1404⟩,⟨(R u45 Z2299 45),Z5317,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2953,Z5640,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4250,Z6584,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1582 93),Z5058,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5401,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3056,(R (R Z5725 u32 32) u103 103),Z3056,Z3056⟩⟩,⟨⟨Z970,(R Z4380 u32 32),(R Z6853 u68 68),Z970⟩,⟨(R u108 Z1858 108),Z5153,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2628,(R Z5483 u103 103),Z2628,Z2628⟩,⟨Z3357,Z5811,Z3357,Z3357⟩⟩,⟨⟨Z1148,Z4507,(R Z7516 u92 92),Z1148⟩,⟨Z2041,Z5232,Z2041,Z2041⟩,⟨Z2785,Z5557,Z2785,Z2785⟩,⟨Z3672,(R Z5980 u68 68),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z6032,(R u65 Z22 65)⟩,⟨(R u24 Z1205 24),(R Z4540 u32 32),(R Z7702 u92 92),(R u24 Z1205 24)⟩,⟨(R u109 Z2115 109),(R (R Z5260 u32 32) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2835,Z5579,Z2835,Z2835⟩⟩,⟨⟨(R Z299 u72 72),(R Z4159 u103 103),Z6362,(R Z299 u72 72)⟩,⟨(R u29 Z1483 29),Z4671,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z5352 u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2989,(R Z5660 u32 32),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z806 80),Z4302,Z6681,(R u80 Z806 80)⟩,⟨Z1729,Z5097,Z1729,Z1729⟩,⟨(R u113 Z2518 113),Z5425,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z5745 u32 32),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u24 Z1001 24),Z4418,Z6951,(R u24 Z1001 24)⟩,⟨Z1946,Z5180,Z1946,Z1946⟩,⟨Z2672,Z5506,Z2672,Z2672⟩,⟨Z3467,(R Z5836 u103 103),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3795,Z6072,(R u1 Z41 1)⟩,⟨Z1307,Z4572,Z7803,Z1307⟩,⟨Z2209,Z5284,Z2209,Z2209⟩,⟨Z2852,(R (R Z5600 u32 32) u103 103),Z2852,Z2852⟩⟩,⟨⟨(R u8 Z357 8),Z4194,Z6434,(R u8 Z357 8)⟩,⟨(R u93 Z1499 93),Z4698,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2360 109),(R Z5369 u32 32),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3018,Z5696,Z3018,Z3018⟩⟩,⟨⟨Z883,Z4335,(R Z6739 u68 68),Z883⟩,⟨Z1782,Z5114,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z5449,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3259 u128 128),(R Z5764 u103 103),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u29 Z1044 29),Z4452,Z7029,(R u29 Z1044 29)⟩,⟨Z1971,Z5199,Z1971,Z1971⟩,⟨Z2736,Z5526,Z2736,Z2736⟩,⟨Z3566,Z5856,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3855,Z6137,(R u1 Z103 1)⟩,⟨(R (R Z1357 u74 74) u92 92),Z4611,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2280 108),Z5302,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z2891 u88 88) u128 128),Z5619,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z478,Z4232,Z6540,Z478⟩,⟨(R u93 Z1535 93),Z4719,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2397 45),Z5386,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3043,(R Z5713 u32 32),Z3043,Z3043⟩⟩,⟨⟨Z934,Z4362,(R Z6816 u68 68),Z934⟩,⟨Z1828,(R Z5138 u32 32),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z5468,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,Z5798,Z3319,Z3319⟩⟩,⟨⟨Z1127,Z4491,Z7165,Z1127⟩,⟨Z2002,Z5218,Z2002,Z2002⟩,⟨Z2773,Z5542,Z2773,Z2773⟩,⟨Z3620,Z5883,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3884,(R Z6216 u74 74),(R u8 Z261 8)⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4640 u103 103),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u45 Z2305 45),Z5322,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2964,Z5644,Z2964,Z2964⟩⟩,⟨⟨Z671,Z4256,Z6596,Z671⟩,⟨(R u93 Z1592 93),(R Z5065 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z5406,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u64 Z3063 64),(R (R Z5729 u32 32) u103 103),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z984,(R Z4392 u103 103),(R Z6859 u68 68),Z984⟩,⟨(R u45 Z1873 45),Z5159,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2649,Z5489,Z2649,Z2649⟩,⟨Z3417,Z5815,Z3417,Z3417⟩⟩,⟨⟨(R u24 Z1155 24),(R Z4516 u32 32),Z7540,(R u24 Z1155 24)⟩,⟨(R u8 Z2046 8),Z5238,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2796,(R Z5562 u103 103),Z2796,Z2796⟩,⟨Z3680,(R Z5992 u68 68),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R Z6038 u75 75),(R u65 Z26 65)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R Z4544 u32 32),Z7735,(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2136,(R Z5264 u32 32),Z2136,Z2136⟩,⟨(R Z2839 u103 103),Z5583,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u8 Z310 8),Z4167,Z6372,(R u8 Z310 8)⟩,⟨(R u93 Z1487 93),Z4679,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z5357,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,Z5674,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4310,Z6692,(R u80 (R u76 Z815 76) 80)⟩,⟨Z1735,Z5101,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z5429,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3183,(R Z5749 u32 32),Z3183,Z3183⟩⟩,⟨⟨(R u24 Z1006 24),Z4423,(R Z6982 u92 92),(R u24 Z1006 24)⟩,⟨Z1950,Z5184,Z1950,Z1950⟩,⟨Z2676,(R Z5510 u32 32),Z2676,Z2676⟩,⟨Z3495,Z5843,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,Z6090,(R u1 Z45 1)⟩,⟨Z1322,Z4584,Z7835,Z1322⟩,⟨Z2215,(R Z5289 u103 103),Z2215,Z2215⟩,⟨(R u64 Z2857 64),(R Z5604 u32 32),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4203,(R Z6496 u92 92),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u29 Z1507 29),Z4703,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2364 109),Z5373,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3028,Z5700,Z3028,Z3028⟩⟩,⟨⟨Z920,Z4343,(R (R Z6766 u68 68) u75 75),Z920⟩,⟨Z1799,Z5123,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z5454 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u64 Z3265 64),Z5780,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u93 Z1076 93),Z4462,(R Z7096 u92 92),(R u93 Z1076 93)⟩,⟨Z1975,Z5206,Z1975,Z1975⟩,⟨Z2749,Z5530,Z2749,Z2749⟩,⟨Z3574,Z5861,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,Z6146,(R u65 Z130 65)⟩,⟨Z1369,Z4618,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5306,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2916,Z5624,Z2916,Z2916⟩⟩,⟨⟨Z531,Z4239,Z6556,Z531⟩,⟨(R u29 Z1564 29),Z4724,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R Z5391 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3047,(R (R Z5717 u32 32) u103 103),Z3047,Z3047⟩⟩,⟨⟨Z954,Z4367,(R (R Z6836 u68 68) u92 92),Z954⟩,⟨Z1837,(R Z5142 u32 32),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z5474,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3333,Z5802,Z3333,Z3333⟩⟩,⟨⟨Z1139,Z4496,(R Z7323 u75 75),Z1139⟩,⟨Z2032,Z5222,Z2032,Z2032⟩,⟨Z2777,Z5548,Z2777,Z2777⟩,⟨Z3639,(R Z5958 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z281,Z4123,(R Z6244 u75 75),Z281⟩,⟨Z1417,(R Z4648 u103 103),Z1417,Z1417⟩,⟨(R u109 Z2314 109),Z5334,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2973,Z5648,Z2973,Z2973⟩⟩,⟨⟨Z696,Z4268,Z6612,Z696⟩,⟨Z1604,Z5071,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z5410,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3076 u44 44),(R Z5733 u32 32),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z989,Z4402,(R Z6876 u68 68),Z989⟩,⟨(R u45 Z1886 45),Z5163,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2653,Z5494,Z2653,Z2653⟩,⟨Z3430,(R Z5824 u103 103),Z3430,Z3430⟩⟩,⟨⟨Z1174,(R (R Z4522 u32 32) u103 103),Z7544,Z1174⟩,⟨(R u8 Z2050 8),Z5242,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2806,Z5567,Z2806,Z2806⟩,⟨Z3691,(R Z6000 u68 68),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,(R Z6060 u92 92),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R Z4550 u32 32),Z7745,(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),Z5272,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2843,(R Z5587 u32 32),Z2843,Z2843⟩⟩,⟨⟨(R Z347 u72 72),Z4175,Z6412,(R Z347 u72 72)⟩,⟨(R u93 Z1491 93),Z4686,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),Z5361,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2998,Z5679,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4318,(R Z6717 u68 68),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1755,Z5106,Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R Z5435 u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3207 u128 128),(R Z5753 u103 103),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z1019,Z4435,Z6993,Z1019⟩,⟨Z1961,Z5188,Z1961,Z1961⟩,⟨Z2680,Z5516,Z2680,Z2680⟩,⟨Z3503,Z5848,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3824,Z6114,Z88⟩,⟨Z1329,(R Z4592 u103 103),Z1329,Z1329⟩,⟨(R u108 Z2270 108),Z5294,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2867,Z5610,Z2867,Z2867⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4216,(R Z6512 u92 92),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1527 93),Z4708,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z5377,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3032,Z5705,Z3032,Z3032⟩⟩,⟨⟨Z924,Z4350,(R Z6797 u68 68),Z924⟩,⟨Z1815,(R Z5127 u32 32),Z1815,Z1815⟩,⟨Z2575,(R Z5458 u32 32),Z2575,Z2575⟩,⟨(R u64 Z3270 64),Z5786,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z1091,(R Z4471 u32 32),(R Z7126 u92 92),Z1091⟩,⟨Z1987,Z5210,Z1987,Z1987⟩,⟨Z2757,(R (R Z5534 u32 32) u103 103),Z2757,Z2757⟩,⟨Z3582,Z5865,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,Z6156,(R u65 Z221 65)⟩,⟨Z1382,(R Z4624 u103 103),Z1382,Z1382⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5310,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨(R u113 Z2933 113),(R Z5631 u103 103),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4244,Z6570,(R Z536 u12 12)⟩,⟨(R u29 Z1568 29),Z4730,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z5396 u103 103),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3051,(R Z5721 u32 32),Z3051,Z3051⟩⟩,⟨⟨Z962,Z4374,(R Z6845 u68 68),Z962⟩,⟨Z1850,(R Z5146 u32 32),Z1850,Z1850⟩,⟨(R u113 Z2614 113),Z5478,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3341,Z5807,Z3341,Z3341⟩⟩,⟨⟨(R Z1144 u88 88),Z4502,(R Z7490 u92 92),(R Z1144 u88 88)⟩,⟨(R u8 Z2037 8),Z5228,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2781,Z5553,Z2781,Z2781⟩,⟨Z3647,(R (R Z5966 u68 68) u75 75),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z291,Z4142,(R Z6260 u75 75),Z291⟩,⟨(R Z1437 u12 12),Z4656,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2318 109),Z5342,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2979,Z5652,Z2979,Z2979⟩⟩,⟨⟨(R Z745 u16 16),Z4277,Z6622,(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5083,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z5414,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u108 Z3092 108),(R Z5737 u32 32),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z993,Z4407,Z6893,Z993⟩,⟨Z1924,(R Z5170 u103 103),Z1924,Z1924⟩,⟨Z2661,Z5498,Z2661,Z2661⟩,⟨Z3455,(R Z5828 u103 103),Z3455,Z3455⟩⟩,⟨⟨(R Z1195 u88 88),(R Z4528 u32 32),(R Z7582 u92 92),(R Z1195 u88 88)⟩,⟨Z2073,Z5246,Z2073,Z2073⟩,⟨Z2815,Z5571,Z2815,Z2815⟩,⟨Z3712,(R Z6012 u68 68),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36204 ok36204)
