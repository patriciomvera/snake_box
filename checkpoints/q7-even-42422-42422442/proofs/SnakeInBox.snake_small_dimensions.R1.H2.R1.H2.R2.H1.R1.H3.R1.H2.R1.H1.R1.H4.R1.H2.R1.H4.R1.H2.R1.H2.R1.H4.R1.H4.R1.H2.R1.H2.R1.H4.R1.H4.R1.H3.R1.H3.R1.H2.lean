import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s27759 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123154966773795) (lf 57349) (lf 57349)) (node (lf 131403384938639) (lf 8265042151815214858270) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843409) (lf 138005084798996) (lf 1843409) (lf 1843409)) (lf 139104664576213)) (node (node (lf 9887797112474035109892) (lf 900827140072210486) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407855654) (lf 9150449846254446313516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1826971) (lf 1062946279485440048) (lf 1826971) (lf 1826971)) (lf 1024097)) (node (node (lf 1302559) (lf 94569275457580) (lf 1302559) (lf 1302559)) (node (lf 516127) (lf 7896107289032050409536) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 1099005862830047336) (lf 7315726437) (lf 7315726437)) (lf 3522861)) (node (node (lf 128104447402149) (lf 963886878154211412) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 698136016963354636) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792478765) (lf 1108015258624950292) (lf 68726792478765) (lf 68726792478765)) (lf 3342691))) (node (node (node (lf 1335435) (lf 918841536836894748) (lf 1335435) (lf 1335435)) (node (lf 11879702697) (lf 1135002774884286510) (lf 11879702697) (lf 11879702697)) (node (lf 64327135043605) (lf 129752774836246) (lf 64327135043605) (lf 64327135043605)) (lf 8121147479)) (node (node (lf 9961448981879698046982) (lf 1135012667535679552) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1405189058732695604) (lf 7379517380278345973806) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 6241755165) (lf 138004547862584) (lf 6241755165) (lf 6241755165)) (lf 3350935)) (node (node (lf 1843393) (lf 954857688666898476) (lf 1843393) (lf 1843393)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 114354578161672) (lf 15906676901) (lf 15906676901)) (lf 3359035)) (node (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 59928551710733) (lf 1130517865075179532) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 8560226089090658467876) (lf 15906480301) (lf 15906480301)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 112163273637964) (lf 13221601413) (lf 13221601413)) (node (lf 92487031301390908245950482) (lf 1135012670488936512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 1062939682415673380) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 9150697582724241866934)) (node (node (lf 114910844559501) (lf 1008923970718318659) (lf 114910844559501) (lf 114910844559501)) (node (lf 2056371) (lf 9298167915131978907694) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 1071964473856475204) (lf 1843423) (lf 1843423)) (lf 3277077)) (node (node (lf 10773348927598900822020) (lf 900818891184865332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289221) (lf 9298276029010826690656) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 127550328602632) (lf 16040927463) (lf 16040927463)) (lf 3211591)) (node (node (lf 90673421238059478307651596) (lf 8265006121918684200988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 792718756098211854) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960209) (lf 1107993268392067128) (lf 16040960209) (lf 16040960209)) (lf 3539325))) (node (node (node (lf 13356032135) (lf 918828892922937388) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 1135043456814514296) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2040021) (lf 1071947981182058534) (lf 2040021) (lf 2040021)) (lf 16712114409)) (node (node (lf 10256777044238822162438) (lf 900805697045331996) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 9298276004821570879540) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1107994370387132486) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 10847144907794593103878) (lf 918839886764146752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 107762541953032) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598295112) (lf 1108015258624950280) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3359063)) (node (node (lf 1433647) (lf 8264916051025648255006) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 96767425511444) (lf 16040845455) (lf 16040845455)) (node (lf 7986913395) (lf 8560226107782356140102) (lf 7986913395) (lf 7986913395)) (lf 98965710602275)))) (node (node (node (node (lf 548871) (lf 136349106503715) (lf 548871) (lf 548871)) (node (lf 8781505959783715651726) (lf 783720904437121068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 15101206733) (lf 91269867290646) (lf 15101206733) (lf 15101206733)) (lf 139104933028021)) (node (node (lf 95117487743109) (lf 900827140743299136) (lf 95117487743109) (lf 95117487743109)) (node (lf 1107989974220161190) (lf 7822338316140471222316) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056395) (lf 1098975076504469552) (lf 2056395) (lf 2056395)) (lf 794689)) (node (node (lf 10551960982613777399822) (lf 109962438246472) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 7822338327135587500096) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 1071986464089030764) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 1044931881915957412) (lf 1008923973939626070) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638012101) (lf 738675560435449868) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590572) (lf 891820483057057814) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3228009))) (node (node (node (lf 1089541) (lf 783713199668355102) (lf 1089541) (lf 1089541)) (node (lf 97318390276241) (lf 864791195288076342) (lf 97318390276241) (lf 97318390276241)) (node (lf 102762974726246480931749908) (lf 138005084798998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986798647)) (node (node (lf 9731956871) (lf 963880284506996808) (lf 9731956871) (lf 9731956871)) (node (lf 11584834534455200006170) (lf 9297978763947629002798) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14832804045) (lf 138005084799032) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 319523) (lf 1135001673762045996) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 9150593976835685220424) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 108856348950536) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 26941055131685) (lf 7822203199355556839452) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162573) (lf 1130533258238197772) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 9076734923155465437220) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3211639))) (node (node (node (lf 1006706695) (lf 123158389915744) (lf 1006706695) (lf 1006706695)) (node (lf 12282388627) (lf 1117002670025932872) (lf 12282388627) (lf 12282388627)) (node (lf 16577650887) (lf 792724804284579878) (lf 16577650887) (lf 16577650887)) (lf 66528440393833)) (node (node (lf 1543675923) (lf 1117015865977405536) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150015983770) (lf 7527136372163099492404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1585320401457348688) (lf 1107993270875504708) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277079)) (node (node (lf 99517145063557) (lf 1008905282241953844) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 137998238859272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 1098986069003108360) (lf 16577847527) (lf 16577847527)) (lf 3342663)) (node (node (lf 130303739125925) (lf 8265042150715703230492) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 936833944174329870) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040730801) (lf 1107999865461932088) (lf 16040730801) (lf 16040730801)) (lf 3506559))) (node (node (node (lf 1188989884648439812) (lf 1116987273641484332) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1098981675319574692) (lf 8264925065921484406828) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2040009) (lf 1107976778201088038) (lf 2040009) (lf 2040009)) (lf 2056427)) (node (node (lf 1286299) (lf 1008892088102420508) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 8265006136212335362102) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1062963871671484496) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 96218610196615) (lf 1116998270368809024) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 114359611817992) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 882782497342423052) (lf 15638241449) (lf 15638241449)) (lf 3359067)) (node (node (lf 34637904994319) (lf 7822203200455068467230) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065159822) (lf 138001863180308) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16577880275) (lf 9003056051943247773766) (lf 16577880275) (lf 16577880275)) (lf 105564056191040)))) (node (node (node (node (lf 1138821) (lf 138549405024380) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 918828893258481708) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 16844783638) (lf 5839167571) (lf 5839167571)) (lf 139104664461493)) (node (node (lf 7526974222789667537028) (lf 954870336271843392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1107989974220161190) (lf 8265096202707324796972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321749) (lf 138001863180344) (lf 6510321749) (lf 6510321749)) (lf 8120967233)) (node (node (lf 1581215) (lf 136350717313144) (lf 1581215) (lf 1581215)) (node (lf 1581121) (lf 9298077853035035983936) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1108015258624950299) (lf 7852564517) (lf 7852564517)) (lf 3375413)) (node (node (lf 127555161366692) (lf 1135030261064368224) (lf 127555161366692) (lf 127555161366692)) (node (lf 12175328511995280900106) (lf 1130500272888872972) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16980484331) (lf 1044943972181000214) (lf 16980484331) (lf 16980484331)) (lf 3539307))) (node (node (node (lf 4630585349) (lf 1116979577060089886) (lf 4630585349) (lf 4630585349)) (node (lf 12953460905) (lf 963870387090407478) (lf 12953460905) (lf 12953460905)) (node (lf 16443416773) (lf 792723704772952100) (lf 16443416773) (lf 16443416773)) (lf 136905775538359)) (node (node (lf 6420178585566483398790) (lf 1008918473160097859) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1548443) (lf 7896071250339426730030) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 1130512371275055172) (lf 14832738461) (lf 14832738461)) (lf 3326217)) (node (node (lf 1368227) (lf 918829991159496750) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 9150593979034708475980) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 891803990382395400) (lf 7047274535) (lf 7047274535)) (lf 3547567)) (node (node (lf 26941055082509) (lf 7084360458003596869660) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114897932) (lf 1130537656284774412) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648378493627318318) (lf 7674728336952530599984) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 783720904101576748) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579221) (lf 1008918477992099916) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761493) (lf 891803996086911014) (lf 1761493) (lf 1761493)) (lf 66528440295481)) (node (node (lf 46731190509587) (lf 1135043453861691459) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094074925) (lf 9298023803242437673012) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 1044943975603830854) (lf 843877) (lf 843877)) (lf 3440925)) (node (node (lf 125906229502117) (lf 900819990696493110) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736542807803314182) (lf 16844505096) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781927) (lf 1098987168514752520) (lf 16577781927) (lf 16577781927)) (lf 3539277)) (node (node (lf 130304812884133) (lf 9150593952646429409308) (lf 130304812884133) (lf 130304812884133)) (node (lf 14966988999) (lf 1130533258372415502) (lf 14966988999) (lf 14966988999)) (node (lf 15638077617) (lf 9002902928456405270596) (lf 15638077617) (lf 15638077617)) (lf 107212853870620))) (node (node (node (lf 1006739467) (lf 918841538044854318) (lf 1006739467) (lf 1006739467)) (node (lf 134153036538020) (lf 7084369473998944649260) (lf 134153036538020) (lf 134153036538020)) (node (lf 1827037) (lf 882802294390292528) (lf 1827037) (lf 1827037)) (lf 1139548161054703836)) (node (node (lf 1286173) (lf 864777999537930270) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 8265060179407863906358) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1098992668690514000) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 100617059360903) (lf 1008916277358231624) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 129752774836232) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835670185) (lf 7674584203072756809742) (lf 136904835670185) (lf 136904835670185)) (lf 3318163)) (node (node (lf 61026049777679) (lf 7527091324072197799966) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 138002668584980) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 9076861048134287851600) (lf 68727597867093) (lf 68727597867093)) (lf 109962102702152)))) (node (node (node (node (lf 1138823) (lf 783712100156727324) (lf 1138823) (lf 1138823)) (node (lf 167130062790700) (lf 900815594260594734) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430134419) (lf 138001997414422) (lf 14430134419) (lf 14430134419)) (lf 9298276040563618382004)) (node (node (lf 7527046286980976582788) (lf 1008911876090257472) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 66524816023605) (lf 7084360467899201519662) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820749) (lf 138002668585016) (lf 6241820749) (lf 6241820749)) (lf 3219847)) (node (node (lf 1581213) (lf 819749699845537836) (lf 1581213) (lf 1581213)) (node (lf 106115624304816) (lf 9298113881832055013440) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638241477) (lf 1108016360619688046) (lf 15638241477) (lf 15638241477)) (lf 3424567)) (node (node (lf 7181017131) (lf 8264852999531353325596) (lf 7181017131) (lf 7181017131)) (node (lf 1663115) (lf 1130511268005314572) (lf 1663115) (lf 1663115)) (node (lf 15906676941) (lf 7674638258362913259556) (lf 15906676941) (lf 15906676941)) (lf 3162479))) (node (node (node (lf 2483200005) (lf 105564391891008) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 918839888374759488) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 1130512369127571492) (lf 65426781003799) (lf 65426781003799)) (lf 135805995245751)) (node (node (lf 11879456911) (lf 1135019269370642508) (lf 11879456911) (lf 11879456911)) (node (lf 1564827) (lf 8265096203806836424750) (lf 1564827) (lf 1564827)) (node (lf 6510338079) (lf 1044942876092203076) (lf 6510338079) (lf 6510338079)) (lf 3162383)) (node (node (lf 29140078338053) (lf 1116988374764159022) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115941660810297348) (lf 9298167936022699835476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798663) (lf 1044931877552914440) (lf 7986798663) (lf 7986798663)) (lf 3260741)) (node (node (lf 59926403915789) (lf 7379562406379015110684) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 85221680791566) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 9076861030542101807152) (lf 16040911023) (lf 16040911023)) (lf 3391869))) (node (node (node (lf 4764917767) (lf 864785690951942188) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 1008923975550238806) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040023) (lf 1044926383417786406) (lf 2040023) (lf 2040023)) (lf 8121032761)) (node (node (lf 30238650327059) (lf 783712106733486108) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107757) (lf 8265060178308352278580) (lf 8389107757) (lf 8389107757)) (node (lf 827427) (lf 1071965573368102982) (lf 827427) (lf 827427)) (lf 3359007)) (node (node (lf 8412526037914533249156) (lf 1008906381753581622) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512007) (lf 96767425511432) (lf 13490512007) (lf 13490512007)) (node (lf 1621361843598311524) (lf 1098992666072973320) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3375445)) (node (node (lf 8707655931444491223180) (lf 6420241643651337650206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040681671) (lf 16844505108) (lf 16040681671) (lf 16040681671)) (node (lf 130857723101360) (lf 9002947964452679057476) (lf 130857723101360) (lf 130857723101360)) (lf 94568939913260))) (node (node (node (lf 1155085) (lf 1008905279020490804) (lf 1155085) (lf 1155085)) (node (lf 65424767508519) (lf 7527136367765052981292) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810587) (lf 936845489918836784) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 10478164998020038606868) (lf 963857191340261406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 9150593966940080570422) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1062977065811017832) (lf 1990851) (lf 1990851)) (lf 3326247)) (node (node (lf 8486285992611741450374) (lf 963882480107700300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 134150821412872) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164705535279146) (lf 936856480001851412) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3514795)) (node (node (lf 97318524477583) (lf 7896071241543333707806) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 138004547862548) (lf 15101206733) (lf 15101206733)) (lf 112434528969722038816768052) (lf 112163273441356))))) (node (node (node (node (node (lf 90117) (lf 123156242235488) (lf 90117) (lf 90117)) (node (lf 7010555477762724118670) (lf 8265060166213724373022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712273) (lf 135250333057044) (lf 1712273) (lf 1712273)) (lf 139104664576181)) (node (node (lf 9887797121270128132100) (lf 963877534855512118) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93696104730989123407855638) (lf 9298023798844391161900) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 1130533260654116912) (lf 1728715) (lf 1728715)) (lf 1024065)) (node (node (lf 34636696838159) (lf 95668787085358) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575607) (lf 8265042170506912530496) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1130537662458789992) (lf 7852597349) (lf 7852597349)) (lf 3359023)) (node (node (lf 128104984289447) (lf 1008922874427998292) (lf 128104984289447) (lf 128104984289447)) (node (lf 15638012103) (lf 85221546557452) (lf 15638012103) (lf 15638012103)) (node (lf 59930162339885) (lf 936838887815544854) (lf 59930162339885) (lf 59930162339885)) (lf 3539303))) (node (node (node (lf 1597579) (lf 1008892084880957468) (lf 1597579) (lf 1597579)) (node (lf 106114751783057) (lf 900818892795478068) (lf 106114751783057) (lf 106114751783057)) (node (lf 12544308438262509879364) (lf 138004547862550) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8121147447)) (node (node (lf 1215988393071165446) (lf 1135014321366990912) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 499763) (lf 7527091332868290822190) (lf 499763) (lf 499763)) (node (lf 8389369885) (lf 130852286480440) (lf 8389369885) (lf 8389369885)) (lf 3449251)) (node (node (lf 15101075601) (lf 963864887921655852) (lf 15101075601) (lf 15101075601)) (node (lf 1614019) (lf 9298167925027583557696) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 127550328307720) (lf 16443547845) (lf 16443547845)) (lf 3391803)) (node (node (lf 15772016811) (lf 8264916049926136627228) (lf 15772016811) (lf 15772016811)) (node (lf 51132727140421) (lf 1044920335097200652) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590605) (lf 8707800041680603316260) (lf 139104127590605) (lf 139104127590605)) (lf 3195253))) (node (node (node (lf 13221798021) (lf 116561320149076) (lf 13221798021) (lf 13221798021)) (node (lf 12282405043) (lf 918844286421270600) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672278) (lf 1071946881670430756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1117028512710705334)) (node (node (lf 14027202705) (lf 1008923977362178134) (lf 14027202705) (lf 14027202705)) (node (lf 1400987) (lf 7379517383576880857140) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (lf 3293461)) (node (node (lf 99517413531813) (lf 918833289694380084) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 85221546491912) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577798375) (lf 891820483057057800) (lf 16577798375) (lf 16577798375)) (lf 3227975)) (node (node (lf 90673421238057828838834188) (lf 9150449837458353291292) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 882790748645785614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960177) (lf 936857579513495608) (lf 16040960177) (lf 16040960177)) (lf 3359103))) (node (node (node (lf 108862792384647) (lf 918841537910636588) (lf 108862792384647) (lf 108862792384647)) (node (lf 93091568025198314593337364) (lf 6641611587432091074604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950537) (lf 1130534359494672422) (lf 16711950537) (lf 16711950537)) (lf 136905708437736)) (node (node (lf 1269787) (lf 918820095554846748) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 7379562420672666271798) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1130538759688732742) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 10847144912192639614982) (lf 954868683783176256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1646665) (lf 138001863180296) (lf 1646665) (lf 1646665)) (node (lf 16712016103) (lf 7674584201973245181964) (lf 16712016103) (lf 16712016103)) (lf 3408215)) (node (node (lf 26941189349391) (lf 7084333437505344225310) (lf 26941189349391) (lf 26941189349391)) (node (lf 1071978771065159878) (lf 10402332692) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16577896691) (lf 8707800060372300988486) (lf 16577896691) (lf 16577896691)) (lf 98966986424372)))) (node (node (node (node (lf 286739) (lf 136350381768824) (lf 286739) (lf 286739)) (node (lf 8781505959783715618958) (lf 810742502201393196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432081) (lf 137999849668630) (lf 14027432081) (lf 14027432081)) (lf 136905641205941)) (node (node (lf 112709673787525) (lf 918839882200670272) (lf 112709673787525) (lf 112709673787525)) (node (lf 135252682399922) (lf 8265060173910305767468) (lf 135252682399922) (lf 135252682399922)) (node (lf 1663131) (lf 1107982275759226928) (lf 1663131) (lf 1663131)) (lf 8389599329)) (node (node (lf 999903581552459918) (lf 112161461502028) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 7896125303430559924288) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1130534364192292972) (lf 7315693637) (lf 7315693637)) (lf 3244337)) (node (node (lf 1044931881915957412) (lf 1117010364996714582) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638077641) (lf 747682759690207244) (lf 15638077641) (lf 15638077641)) (node (lf 13429720636300764741676) (lf 936856480001851414) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3260777))) (node (node (node (lf 872488965) (lf 864777994370547742) (lf 872488965) (lf 872488965)) (node (lf 11879686313) (lf 900819992307105846) (lf 11879686313) (lf 11879686313)) (node (lf 12544308438262509764628) (lf 135250333057046) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 7986667575)) (node (node (lf 10671497359) (lf 1008916280780783688) (lf 10671497359) (lf 10671497359)) (node (lf 1564861) (lf 7379562416274619760686) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 135250333057080) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 352291) (lf 810743600102408238) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 9298167929425630068808) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 114354578178056) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 59926672416811) (lf 7895990175650529263644) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551661581) (lf 1071941932861472780) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9076861023945032040484) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 136352529449080) (lf 1543577607) (lf 1543577607)) (node (lf 16308953267) (lf 1135017068535447624) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 137999849816102) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528440393785)) (node (node (lf 3422740499) (lf 1135030259721961539) (lf 3422740499) (lf 3422740499)) (node (lf 4362575925) (lf 7896071253637961613364) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1130538759554515012) (lf 1843423) (lf 1843423)) (lf 3326231)) (node (node (lf 125906229469349) (lf 1116991673299042356) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 10402037768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 1107993268392067080) (lf 16040911047) (lf 16040911047)) (lf 3162443)) (node (node (lf 103915728511141) (lf 7822338307344378200092) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 1130517865209397262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906709713) (lf 1108015258624950328) (lf 15906709713) (lf 15906709713)) (lf 3539327))) (node (node (node (lf 1188989884648439812) (lf 900827139535339566) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134153036538034) (lf 7084360466799689891884) (lf 134153036538034) (lf 134153036538034)) (node (lf 1117015867253227720) (lf 1130538757541249062) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2072701)) (node (node (lf 1302683) (lf 1116978479159509020) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 9150449851752004452406) (lf 16980091037) (lf 16980091037)) (node (lf 1925351) (lf 1130533262801600592) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 127005338443943) (lf 1135012668878323776) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874311) (lf 138002668584968) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 1107962482066391052) (lf 16712016073) (lf 16712016073)) (lf 3391835)) (node (node (lf 61026184060943) (lf 8264925058224903012382) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978771065127054) (lf 108862053597204) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224480056519836713138) (lf 9076861042636729712710) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105562780491840)))) (node (node (node (node (lf 1204357) (lf 138548129792067) (lf 1204357) (lf 1204357)) (node (lf 1369129474381430828) (lf 1008900885806055468) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5704933395) (lf 107762541953046) (lf 5704933395) (lf 5704933395)) (lf 139104664330421)) (node (node (lf 7527046280383705464964) (lf 963875879145463872) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737953558581) (lf 8265105209906579554348) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 108862053597240) (lf 6510321741) (lf 6510321741)) (lf 3162371)) (node (node (lf 1843359) (lf 138549740568700) (lf 1843359) (lf 1843359)) (node (lf 4362543153) (lf 7896161332227578953792) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 1108015261108060268) (lf 6778560549) (lf 6778560549)) (lf 3424565)) (node (node (lf 1400875) (lf 1135043455203901560) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 85221546852364) (lf 1679563) (lf 1679563)) (node (lf 15906726093) (lf 1044949469739221014) (lf 15906726093) (lf 15906726093)) (lf 3195245))) (node (node (node (lf 1409392645) (lf 94569275613228) (lf 1409392645) (lf 1409392645)) (node (lf 11879653521) (lf 1008906383364194358) (lf 11879653521) (lf 11879653521)) (node (lf 134705007206597) (lf 90170355810340) (lf 134705007206597) (lf 134705007206597)) (lf 136905775440087)) (node (node (lf 9731956877) (lf 1008918479804039244) (lf 9731956877) (lf 9731956877)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 16980353181) (lf 936856480001851419) (lf 16980353181) (lf 16980353181)) (lf 3178765)) (node (node (lf 1400995) (lf 954858788178526254) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 9298167931624653324364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986864231) (lf 882802288551657480) (lf 7986864231) (lf 7986864231)) (lf 3178821)) (node (node (lf 59926672416805) (lf 8264952078723155656732) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724082885) (lf 1107970729880502284) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958123) (lf 8560172052492199690288) (lf 1958123) (lf 1958123)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 783720897659125804) (lf 2617368583) (lf 2617368583)) (node (lf 29140480991253) (lf 1117004869049188428) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843415) (lf 1130512369261789222) (lf 1843415) (lf 1843415)) (lf 8121131113)) (node (node (lf 46732801187861) (lf 1135043458626453624) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094074909) (lf 7527172400960118521908) (lf 4094074909) (lf 4094074909)) (node (lf 876645) (lf 1130531063107223622) (lf 876645) (lf 876645)) (lf 3473693)) (node (node (lf 6641602578041397330052) (lf 918834389206007862) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821732469624815622) (lf 90170355646472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 1107994367903711240) (lf 15503777959) (lf 15503777959)) (lf 3178833)) (node (node (lf 130303739076749) (lf 9298167905236374257692) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730823) (lf 1071941932995690510) (lf 16040730823) (lf 16040730823)) (node (lf 130857723298000) (lf 9076689904751377694788) (lf 130857723298000) (lf 130857723298000)) (lf 86871082557470))) (node (node (node (lf 9597722763) (lf 1008901980485435427) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 1810643) (lf 1130511270421233712) (lf 1810643) (lf 1810643)) (lf 1139548161054703804)) (node (node (lf 33537050976269) (lf 900806796556959774) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362592287) (lf 8265096208204882935862) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130537660848177232) (lf 1990891) (lf 1990891)) (lf 3227943)) (node (node (lf 127005875364007) (lf 1117002668415320136) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 138004547862536) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150634525732254580904) (lf 7674728318260832927758) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375457)) (node (node (lf 91277957943850287122169894) (lf 8264961087021922041886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 184723389907016) (lf 127553751547924) (lf 184723389907016) (lf 184723389907016)) (node (lf 68727597867061) (lf 9076861061328427384936) (lf 68727597867061) (lf 68727597867061)) (lf 109964250185800)))) (node (node (node (node (lf 1204359) (lf 878297595318222876) (lf 1204359) (lf 1204359)) (node (lf 106114751783085) (lf 918829992770109486) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309182611) (lf 114359611818006) (lf 16309182611) (lf 16309182611)) (lf 9150688575524852891828)) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 1405158271937331252) (lf 7527082325669036064814) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 8389369941) (lf 127553751547960) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 1843357) (lf 864785696119324716) (lf 1843357) (lf 1843357)) (node (lf 565315) (lf 8265105220901695832128) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130538762373087342) (lf 15638241445) (lf 15638241445)) (lf 3178809)) (node (node (lf 11745468587) (lf 900812294920405020) (lf 11745468587) (lf 11745468587)) (node (lf 15772246155) (lf 891797947766325260) (lf 15772246155) (lf 15772246155)) (node (lf 15906676909) (lf 936838887815708708) (lf 15906676909) (lf 15906676909)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 109962438402120) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 963875884648546368) (lf 3557187603) (lf 3557187603)) (node (lf 65427317907479) (lf 936838892849070116) (lf 65427317907479) (lf 65427317907479)) (lf 1117028513516142806)) (node (node (lf 14026940559) (lf 1008922871206674499) (lf 14026940559) (lf 14026940559)) (node (lf 2056383) (lf 9298113871936450363438) (lf 2056383) (lf 2056383)) (node (lf 778327) (lf 1130531062973005892) (lf 778327) (lf 778327)) (lf 3211535)) (node (node (lf 55528894341157) (lf 1135002773273673774) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 9150593984532266614870) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798631) (lf 107756703383560) (lf 7986798631) (lf 7986798631)) (lf 3293509)) (node (node (lf 90671650296583557193433100) (lf 7527136358968959959068) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 738675560569667598) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 891820483057057848) (lf 1958063) (lf 1958063)) (lf 3416479))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 1117010366607327318) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843413) (lf 1130531060959739942) (lf 1843413) (lf 1843413)) (lf 136905775554793)) (node (node (lf 47830836371475) (lf 810733704497758236) (lf 47830836371475) (lf 47830836371475)) (node (lf 8389107741) (lf 8265105214304626065460) (lf 8389107741) (lf 8389107741)) (node (lf 843843) (lf 1130534361642156102) (lf 843843) (lf 843843)) (lf 3408159)) (node (node (lf 8412526040113556504708) (lf 1116992772810670134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118210990497927) (lf 138000520839176) (lf 118210990497927) (lf 118210990497927)) (node (lf 1621353597059760200) (lf 1107999865461932040) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391829)) (node (node (lf 8707709976289488486540) (lf 7084324430306089467934) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13624729743) (lf 90170355646484) (lf 13624729743) (lf 13624729743)) (node (lf 130857454665904) (lf 9076734940747651481668) (lf 130857454665904) (lf 130857454665904)) (lf 94567664214060))) (node (node (node (lf 24740957888523) (lf 1008913530995081268) (lf 24740957888523) (lf 24740957888523)) (node (lf 65424767508503) (lf 7822284272944942678060) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 1130517867491098672) (lf 1827027) (lf 1827027)) (lf 974959)) (node (node (lf 10478164998020038606860) (lf 1008893187614048286) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 516151) (lf 9298167919530025418806) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1130533264412213352) (lf 1990819) (lf 1990819)) (lf 3375405)) (node (node (lf 8486322021408760414342) (lf 1008918476381487180) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512069) (lf 138005084798984) (lf 13490512069) (lf 13490512069)) (node (lf 16040960235) (lf 936857579513495572) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 131403519221927) (lf 8265006123018195828766) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712333) (lf 130852286480404) (lf 1712333) (lf 1712333)) (lf 112434676557187076642734132) (lf 116557896908835))))) (node (node (node (node (node (lf 155653) (lf 123154966773827) (lf 155653) (lf 155653)) (node (lf 8781505959783715651750) (lf 9150593953745941037086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 138005219033108) (lf 14027432137) (lf 14027432137)) (lf 139104933028069)) (node (node (lf 95117487743115) (lf 1008913531129298998) (lf 95117487743115) (lf 95117487743115)) (node (lf 93696104730988573316399126) (lf 7527172396562072010796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056403) (lf 1071953478740197424) (lf 2056403) (lf 2056403)) (lf 991329)) (node (node (lf 10551816850382935736334) (lf 98967321968692) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575599) (lf 9150485886046581620800) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 1108013062084804712) (lf 7047258181) (lf 7047258181)) (lf 3457327)) (node (node (lf 128104984289445) (lf 1117009265485086804) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027399365) (lf 137998104690700) (lf 14027399365) (lf 14027399365)) (node (lf 68726792233005) (lf 891803990382395414) (lf 68726792233005) (lf 68726792233005)) (lf 3178857))) (node (node (node (lf 1597587) (lf 1008913529384468508) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 918833291304992820) (lf 12953460911) (lf 12953460911)) (node (lf 12544200348022960848916) (lf 130852286480406) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 66528440148023)) (node (node (lf 1215997189164187654) (lf 918844280247222307) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 499755) (lf 7896026214343152943150) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 138004682096696) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 1008911880251736208) (lf 1008900884195442732) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 91262015422472) (lf 16443547813) (lf 16443547813)) (lf 3473723)) (node (node (lf 15771984011) (lf 6715398554930970476572) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 1130531059214909452) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8781587017975575740452) (lf 139104127590573) (lf 139104127590573)) (lf 3309941))) (node (node (node (lf 107763146522757) (lf 117660831776854) (lf 107763146522757) (lf 107763146522757)) (node (lf 12148170899) (lf 954873083440300104) (lf 12148170899) (lf 12148170899)) (node (lf 14430134471) (lf 1098968479434702884) (lf 14430134471) (lf 14430134471)) (lf 1112522164304265398)) (node (node (lf 936845489248256140) (lf 1117015860944044067) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 2056363) (lf 7896026217641687826484) (lf 2056363) (lf 2056363)) (node (lf 1826975) (lf 1098986071620747332) (lf 1826975) (lf 1826975)) (lf 3162391)) (node (node (lf 95119098552453) (lf 954862086713409588) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 137998104625160) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257863) (lf 936856480001851400) (lf 15638257863) (lf 15638257863)) (lf 3260743)) (node (node (lf 90673421238059478307602444) (lf 9298023790048298139676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8117504253868195217548) (lf 1130511268139532302) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040927441) (lf 1044943972181000248) (lf 16040927441) (lf 16040927441)) (lf 3383707))) (node (node (node (lf 145136138895364) (lf 1008900880973979692) (lf 145136138895364) (lf 145136138895364)) (node (lf 93091568025196665124454420) (lf 7084333445201925619756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843401) (lf 1098969578946330662) (lf 1843401) (lf 1843401)) (lf 2072827)) (node (node (lf 237595) (lf 954848892573876252) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 7527136373262611120182) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1044949473161969744) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 88859811120685952352403462) (lf 963875883037933632) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 108862053597192) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257865) (lf 792710503989641228) (lf 15638257865) (lf 15638257865)) (lf 3424599)) (node (node (lf 26941189316623) (lf 7379481342685233922078) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 16844783636) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662547) (lf 9002947965552190685254) (lf 16443662547) (lf 16443662547)) (lf 100065222246435)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349106503747) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 864785697729937452) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027399313) (lf 96767425511446) (lf 14027399313) (lf 14027399313)) (lf 136905641074869)) (node (node (lf 112711552868493) (lf 918841539252813888) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252212596902) (lf 9150503889449974857772) (lf 135252212596902) (lf 135252212596902)) (node (lf 9224371956932425629850) (lf 1130538758212337712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8389599297)) (node (node (lf 1302685) (lf 116559508013140) (lf 1302685) (lf 1302685)) (node (lf 12819226783) (lf 8265060184905422045248) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 1099008061853302892) (lf 7315693605) (lf 7315693605)) (lf 3309873)) (node (node (lf 127554691580068) (lf 1135024763506229334) (lf 127554691580068) (lf 127554691580068)) (node (lf 1044949476249747652) (lf 1130494775330652172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13429788191944845393964) (lf 1044942872669356054) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 878307491057238046) (lf 1409359877) (lf 1409359877)) (node (lf 12953460909) (lf 918834390816620598) (lf 12953460909) (lf 12953460909)) (node (lf 14295916741) (lf 138005219033110) (lf 14295916741) (lf 14295916741)) (lf 113038991888536552793096246)) (node (node (lf 11745239183) (lf 1135017070347386952) (lf 11745239183) (lf 11745239183)) (node (lf 1548467) (lf 7527136368864564609070) (lf 1548467) (lf 1548467)) (node (lf 14832803997) (lf 138005219033144) (lf 14832803997) (lf 14832803997)) (lf 3260681)) (node (node (lf 417827) (lf 864786795630952494) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 8265096220299510841420) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986815079) (lf 127550328324104) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 24741897609229) (lf 8264925057125391384604) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 1130534357749841932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960495) (lf 9076861025044543668262) (lf 7449960495) (lf 7449960495)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 138551552704636) (lf 2617319431) (lf 2617319431)) (node (lf 1482805) (lf 954875282463555660) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 882796796832153638) (lf 14430150857) (lf 14430150857)) (lf 8121147497)) (node (node (lf 115460667555987) (lf 1135030264486920288) (lf 115460667555987) (lf 115460667555987)) (node (lf 4362575917) (lf 8265006135112823734324) (lf 4362575917) (lf 4362575917)) (node (lf 1843421) (lf 936857584546742342) (lf 1843421) (lf 1843421)) (lf 3375389)) (node (node (lf 125905424130181) (lf 1135006071808557108) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 16844488712) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 936857579513495560) (lf 16040911015) (lf 16040911015)) (lf 3375437)) (node (node (lf 97318390243469) (lf 8265060165114212745244) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 1044920335231418382) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709681) (lf 7674737355146901635140) (lf 15906709681) (lf 15906709681)) (lf 89620667826204))) (node (node (node (lf 145140366778374) (lf 918829986595848227) (lf 145140366778374) (lf 145140366778374)) (node (lf 134152566751396) (lf 7527082324569524437036) (lf 134152566751396) (lf 134152566751396)) (node (lf 761931) (lf 96767425577008) (lf 761931) (lf 761931)) (lf 8389566573)) (node (node (lf 1269907) (lf 1134992877669023772) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1071971070926241872) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 100616656707719) (lf 918844284810657864) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120453641) (lf 127553751547912) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016041) (lf 7674728317161321299980) (lf 16712016041) (lf 16712016041)) (lf 3440987)) (node (node (lf 25841409253391) (lf 9297942726354516951070) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770662473870) (lf 138001997414420) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 9003056057440805912656) (lf 2007157) (lf 2007157)) (lf 107215269789760)))) (node (node (node (node (lf 1335429) (lf 138551552508028) (lf 1335429) (lf 1335429)) (node (lf 167129056133164) (lf 810743601713020974) (lf 167129056133164) (lf 167129056133164)) (node (lf 14430150867) (lf 138001863180310) (lf 14430150867) (lf 14430150867)) (lf 9298276040563618513108)) (node (node (lf 7527046286980976582794) (lf 963877535526600768) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 66524279136309) (lf 9150593961442522431532) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389402717) (lf 138001997414456) (lf 8389402717) (lf 8389402717)) (lf 3187075)) (node (node (lf 15100797073) (lf 783720902826508332) (lf 15100797073) (lf 15100797073)) (node (lf 11806208975238779568176) (lf 8265096213702441074752) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1130538762238869612) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 3154485291) (lf 6420178592157042720796) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 137998104985612) (lf 15772262603) (lf 15772262603)) (node (lf 15906726061) (lf 1108015258624950294) (lf 15906726061) (lf 15906726061)) (lf 3244397))) (node (node (node (lf 2483134469) (lf 107213927809068) (lf 2483134469) (lf 2483134469)) (node (lf 12953460881) (lf 1116992774421282870) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364932) (lf 882795697320525860) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775440055)) (node (node (lf 97316511015053) (lf 1117004865827602499) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564851) (lf 9150449847353957941294) (lf 1564851) (lf 1564851)) (node (lf 6510338135) (lf 936856485035114564) (lf 6510338135) (lf 6510338135)) (lf 3195149)) (node (node (lf 1466531) (lf 963865987433283630) (lf 1466531) (lf 1466531)) (node (lf 97926090784102505085681668) (lf 9298276018015710412876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927751) (lf 891809487940616200) (lf 7449927751) (lf 7449927751)) (lf 3195205)) (node (node (lf 59926672416781) (lf 7084369465202851627036) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 1130538755796418572) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 7674737344151785357360) (lf 16040943791) (lf 16040943791)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 878297596391964716) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 1135019267558703180) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711868617) (lf 936839992360697894) (lf 16711868617) (lf 16711868617)) (lf 8121131065)) (node (node (lf 10182836931262867980292) (lf 711654512695427100) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389107765) (lf 7896107282434980642868) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1062958374113345606) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 8412526040113757855906) (lf 954863186225037366) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736550504384708614) (lf 91269867290632) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1044949469739221000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211601)) (node (node (lf 6936768500368374268044) (lf 783718704742776862) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027382927) (lf 1130534357884059662) (lf 14027382927) (lf 14027382927)) (node (lf 130857723297968) (lf 8560226106682844512324) (lf 130857723297968) (lf 130857723297968)) (lf 11275624592))) (node (node (node (lf 13624254603) (lf 864790088998453300) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796951) (lf 8264961094718503436332) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 891809493645049904) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 51129237020685) (lf 918821195066474526) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 8265105215404137693238) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1107999867945271376) (lf 1925315) (lf 1925315)) (lf 3260711)) (node (node (lf 6715398561535624495238) (lf 1135017066924834888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 130852286480392) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 9076861011850404134926) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 91277957943850287122169870) (lf 7379562407478526738462) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 184724396580936) (lf 138004279394324) (lf 184724396580936) (lf 184724396580936)) (node (lf 66528305913909) (lf 9076870070726705397868) (lf 66528305913909) (lf 66528305913909)) (lf 112161125957708)))) (node (node (node (node (lf 1335431) (lf 864776894858919964) (lf 1335431) (lf 1335431)) (node (lf 11879702701) (lf 963865989043896366) (lf 11879702701) (lf 11879702701)) (node (lf 8929188018558074372242) (lf 127553751547926) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9298276040562678857908)) (node (node (lf 25840603750411) (lf 1116998268757762112) (lf 25840603750411) (lf 25840603750411)) (node (lf 1405189058262908980) (lf 8264952088618760306734) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6241820701) (lf 138004279394360) (lf 6241820701) (lf 6241820701)) (lf 3293443)) (node (node (lf 1581201) (lf 900814493138354220) (lf 1581201) (lf 1581201)) (node (lf 581699) (lf 9150548936441364922432) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130538762775740532) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 11611234443) (lf 1008898685977493532) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 16980484301) (lf 7674728330355460833316) (lf 16980484301) (lf 16980484301)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 109964250382408) (lf 4630814725) (lf 4630814725)) (node (lf 7717953587) (lf 1008911880922333248) (lf 7717953587) (lf 7717953587)) (node (lf 65426780905495) (lf 1130517866685792292) (lf 65426780905495) (lf 65426780905495)) (lf 1117028513516142774)) (node (node (lf 11879456909) (lf 1008922877850550356) (lf 11879456909) (lf 11879456909)) (node (lf 1466539) (lf 8265105211006091182126) (lf 1466539) (lf 1466539)) (node (lf 6376054815) (lf 1062957274601717828) (lf 6376054815) (lf 6376054815)) (lf 3244303)) (node (node (lf 10773132750418740527108) (lf 819754097892048948) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 9298167937122211463254) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 108856349229064) (lf 6912794663) (lf 6912794663)) (lf 3342661)) (node (node (lf 90673421238059478307651620) (lf 7822284264148849655836) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 747682759824424974) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 936856480001851448) (lf 16040911023) (lf 16040911023)) (lf 3441021))) (node (node (node (lf 11208351879) (lf 900827139401121836) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1117015864165466208) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711852233) (lf 1062940781927301158) (lf 16711852233) (lf 16711852233)) (lf 16712130805)) (node (node (lf 47832447049751) (lf 819740903752515612) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 9150593965840568942644) (lf 12953559221) (lf 12953559221)) (node (lf 843811) (lf 1098987171132375110) (lf 843811) (lf 843811)) (lf 3440927)) (node (node (lf 1368103) (lf 1135007171320184886) (lf 1368103) (lf 1368103)) (node (lf 15503909063) (lf 10402332680) (lf 15503909063) (lf 15503909063)) (node (lf 13282196222757368004680) (lf 1099005860212703240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424597)) (node (node (lf 8707709974640019669132) (lf 7379472335485979164702) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 91269867290644) (lf 14966907023) (lf 14966907023)) (node (lf 129757943038128) (lf 9076843027138708570180) (lf 129757943038128) (lf 129757943038128)) (lf 107213927612460))) (node (node (node (lf 42334217805837) (lf 864791188510081078) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 7896071249239915102252) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827019) (lf 1044931880975925296) (lf 1827019) (lf 1827019)) (lf 1720439936224313406)) (node (node (lf 85837127663780156267462668) (lf 1116979578671136798) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 9298276005921082507318) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1071984265065775208) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391789)) (node (node (lf 8486322024707295297670) (lf 1117004867438575692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 135250333057032) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 1044943972181000212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195235)) (node (node (lf 131403519221903) (lf 9150449838557864919070) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 138004682096660) (lf 14027432081) (lf 14027432081)) (lf 139104933028083) (lf 116557896908867))))) (node (node (node (node (node (lf 90119) (lf 123158389719136) (lf 90119) (lf 90119)) (node (lf 8781442908838841073806) (lf 9298167906335885885470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724066449) (lf 90170355646486) (lf 114912724066449) (lf 114912724066449)) (lf 139104933028053)) (node (node (lf 112709673787531) (lf 1116999922186387510) (lf 112709673787531) (lf 112709673787531)) (node (lf 104465887019174) (lf 8265042159511796252716) (lf 104465887019174) (lf 104465887019174)) (node (lf 1728667) (lf 1130534360165761072) (lf 1728667) (lf 1728667)) (lf 991297)) (node (node (lf 10551960982613777399830) (lf 105564391735360) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 9298059838636526469184) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 1130538761970434152) (lf 7047258149) (lf 7047258149)) (lf 3178801)) (node (node (lf 96768366002340) (lf 1135023663994601556) (lf 96768366002340) (lf 96768366002340)) (node (lf 128107132035269) (lf 85221546573836) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429788191944845590604) (lf 107756703383574) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3211625))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548462108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702673) (lf 1008905283852566580) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262509879316) (lf 138004682096662) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 7986896951)) (node (node (lf 9731956875) (lf 918844288233209928) (lf 9731956875) (lf 9731956875)) (node (lf 417835) (lf 8264961095818015064110) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 134150821412920) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 303139) (lf 1116987275252531244) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 8265105225299742343240) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 107756703105032) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 1062934733606715404) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 9002947946860493013028) (lf 139104127393965) (lf 139104127393965)) (lf 3342709))) (node (node (node (lf 1105927) (lf 123156577935456) (lf 1105927) (lf 1105927)) (node (lf 16308936883) (lf 1008916278968844360) (lf 16308936883) (lf 16308936883)) (node (lf 14967038151) (lf 1107975678689460260) (lf 14967038151) (lf 14967038151)) (lf 2039929)) (node (node (lf 1204243) (lf 1117015860944044099) (lf 1204243) (lf 1204243)) (node (lf 2056347) (lf 8264961099116549947444) (lf 2056347) (lf 2056347)) (node (lf 1843297) (lf 1130537660042870852) (lf 1843297) (lf 1843297)) (lf 3211543)) (node (node (lf 125905692598437) (lf 963869285968166964) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 85221680726024) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257831) (lf 1044942872669356040) (lf 15638257831) (lf 15638257831)) (lf 3293511)) (node (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 891797947900542990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927409) (lf 1044949469739221048) (lf 16040927409) (lf 16040927409)) (lf 3473791))) (node (node (node (lf 1188989884648439812) (lf 1008913530458210348) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103366241173668) (lf 7527055302971760164908) (lf 103366241173668) (lf 103366241173668)) (node (lf 2040033) (lf 1130537658029604902) (lf 2040033) (lf 2040033)) (lf 2056435)) (node (node (lf 253979) (lf 963856091828633628) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 7896071254737473241142) (lf 16980091061) (lf 16980091061)) (node (lf 1876163) (lf 1130531063778312272) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 100617059377319) (lf 1008911879311720512) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 138001997414408) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257833) (lf 7231916387398939181068) (lf 15638257833) (lf 15638257833)) (lf 3539287)) (node (node (lf 61026184060967) (lf 7527055295275178770462) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074081079438) (lf 107762541953044) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443662515) (lf 9076734941847163109446) (lf 16443662515) (lf 16443662515)) (lf 100066498052150)))) (node (node (node (node (lf 1106053) (lf 136352529252472) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 900814494748966956) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 138000520839190) (lf 15101206673) (lf 15101206673)) (lf 139104664461525)) (node (node (lf 6346382602072256233604) (lf 954868679756505152) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135252682399910) (lf 9298077842039919706156) (lf 135252682399910) (lf 135252682399910)) (node (lf 1810525) (lf 107762541953080) (lf 1810525) (lf 1810525)) (lf 8389402689)) (node (node (lf 1302673) (lf 123156577779808) (lf 1302673) (lf 1302673)) (node (lf 864796144030826654) (lf 9150503900445091135552) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564549) (lf 1130537662727225452) (lf 7852564549) (lf 7852564549)) (lf 3195187)) (node (node (lf 127555161366694) (lf 1117015862554853472) (lf 127555161366694) (lf 127555161366694)) (node (lf 1663051) (lf 792718755963994124) (lf 1663051) (lf 1663051)) (node (lf 13429788191944442740780) (lf 936857579513495574) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 1008913529518686238) (lf 2483101701) (lf 2483101701)) (node (lf 11879686289) (lf 954863187835650102) (lf 11879686289) (lf 11879686289)) (node (lf 14832804037) (lf 747687708499165220) (lf 14832804037) (lf 14832804037)) (lf 136905775538391)) (node (node (lf 11745353871) (lf 1008918477656555596) (lf 11745353871) (lf 11745353871)) (node (lf 1548459) (lf 7822284274044454305838) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 891820488761327684) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 1351843) (lf 900815592649981998) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 8265105227498765598796) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 936838887815544840) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 33538393350181) (lf 9297942725255005323292) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 1098963530625744908) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 7305793455477668479024) (lf 7449927727) (lf 7449927727)) (lf 3342711))) (node (node (node (lf 4764803079) (lf 783720896249823267) (lf 4764803079) (lf 4764803079)) (node (lf 31339638579237) (lf 963882481718313036) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868629) (lf 1130511269750145062) (lf 16711868629) (lf 16711868629)) (lf 8121147449)) (node (node (lf 29139004465171) (lf 1135043456478969976) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 9150449850652492824628) (lf 4362575901) (lf 4362575901)) (node (lf 1843409) (lf 1130517868967493702) (lf 1843409) (lf 1843409)) (lf 3391773)) (node (node (lf 99517413499013) (lf 864791193677463606) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664485213765386246) (lf 10402054152) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16577781959) (lf 1044943972181000200) (lf 16577781959) (lf 16577781959)) (lf 3457357)) (node (node (lf 130304007577765) (lf 9298113862040845713436) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 1062934733740933134) (lf 14027415751) (lf 14027415751)) (node (lf 15906513073) (lf 8560181070686570725444) (lf 15906513073) (lf 15906513073)) (lf 85771571191836))) (node (node (node (lf 145140366778372) (lf 918829986596020270) (lf 145140366778372) (lf 145140366778372)) (node (lf 1098981675319574692) (lf 8264952087519248678956) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12765570287955020955674) (lf 138000520904752) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 14020088509751603462204)) (node (node (lf 1269899) (lf 810734804009386014) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 8265042165009354391606) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1130534362313244752) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 127005875314855) (lf 954873081829687368) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259986953) (lf 138004279394312) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638012073) (lf 9076861010750892507148) (lf 15638012073) (lf 15638012073)) (lf 3539291)) (node (node (lf 34637770711055) (lf 8264952079822667284510) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 114359611818004) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 9076843033735778336848) (lf 68727329415221) (lf 68727329415221)) (lf 109960827043875)))) (node (node (node (node (lf 1597573) (lf 92369916755996) (lf 1597573) (lf 1597573)) (node (lf 167130062790702) (lf 819750800967778350) (lf 167130062790702) (lf 167130062790702)) (node (lf 14295916691) (lf 108862053597206) (lf 14295916691) (lf 14295916691)) (lf 9298276040563618513076)) (node (node (lf 7527046286980775231620) (lf 1008911876090232867) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 66524816023607) (lf 9298167914032467279916) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321693) (lf 114359611818040) (lf 6510321693) (lf 6510321693)) (lf 3195139)) (node (node (lf 1286289) (lf 810742500590780460) (lf 1286289) (lf 1286289)) (node (lf 12953575601) (lf 9150539929242110165056) (lf 12953575601) (lf 12953575601)) (node (lf 16443580645) (lf 1130537662861443182) (lf 16443580645) (lf 16443580645)) (lf 3408183)) (node (node (lf 3020251147) (lf 7084261378811794538524) (lf 3020251147) (lf 3020251147)) (node (lf 1925323) (lf 882790748511567884) (lf 1925323) (lf 1925323)) (node (lf 16980484325) (lf 7674593222366639472676) (lf 16980484325) (lf 16980484325)) (lf 3309933))) (node (node (node (lf 4630618117) (lf 95668787241006) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 900825489865244736) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 891802896575283236) (lf 1761367) (lf 1761367)) (lf 136905775308983)) (node (node (lf 114908697059469) (lf 1117004870861127756) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564843) (lf 9298023799943902789678) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 1130517868833275972) (lf 794719) (lf 794719)) (lf 3244301)) (node (node (lf 1351717) (lf 1008901983707070510) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9150593983432754987092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 936845484885409800) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 33538124849165) (lf 8264961085922410414108) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510062301381) (lf 85221680775182) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 8560181059691454447664) (lf 1958119) (lf 1958119)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 810742495423397932) (lf 2617434119) (lf 2617434119)) (node (lf 64324987412501) (lf 1008922876038611028) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761481) (lf 1130517866820010022) (lf 1761481) (lf 1761481)) (lf 66528306077753)) (node (node (lf 10182981059645083369476) (lf 92369446895644) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094009373) (lf 9150485879449511854132) (lf 4094009373) (lf 4094009373)) (node (lf 827459) (lf 1130533262130511942) (lf 827459) (lf 827459)) (lf 3522845)) (node (node (lf 8412490009117514285188) (lf 963870385479794742) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14430052551) (lf 137999849668616) (lf 14430052551) (lf 14430052551)) (node (lf 1908841) (lf 1062963868517138440) (lf 1908841) (lf 1908841)) (lf 3244369)) (node (node (lf 8707709976289488486564) (lf 1008898686111711262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730767) (lf 1107970730014720014) (lf 16040730767) (lf 16040730767)) (node (lf 1071986469257216176) (lf 8707800059272789360708) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 13087604880))) (node (node (node (lf 7453250302387237781643) (lf 878307492533633076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772698647) (lf 7379562415175108132908) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056413) (lf 1130512369932877872) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 10478020865789331144716) (lf 954849992085504030) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309039) (lf 9298122883533751631926) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130538760359821392) (lf 1925283) (lf 1925283)) (lf 3309863)) (node (node (lf 8486322024707362447522) (lf 954875280852942924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729796874249) (lf 138004682096648) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742795) (lf 936838887815544852) (lf 7315742795) (lf 7315742795)) (lf 3473761)) (node (node (lf 105015240155303) (lf 7527136360068471586846) (lf 105015240155303) (lf 105015240155303)) (node (lf 1513262256791060552) (lf 129752774836244) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 68727329169461) (lf 9076897092324469669996) (lf 68727329169461) (lf 68727329169461)) (lf 112159850332227)))) (node (node (node (node (lf 1597575) (lf 878307490923020316) (lf 1597575) (lf 1597575)) (node (lf 106114751783081) (lf 1008901985317683246) (lf 106114751783081) (lf 106114751783081)) (node (lf 1744981) (lf 138004279394326) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 25840603750407) (lf 1116999922857476160) (lf 25840603750407) (lf 25840603750407)) (node (lf 1405189058732695606) (lf 7084369475098456277038) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8389369933) (lf 129752774836280) (lf 8389369933) (lf 8389369933)) (lf 3318163)) (node (node (lf 1843345) (lf 918828891647868972) (lf 1843345) (lf 1843345)) (node (lf 614467) (lf 9298122889031309770816) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 108856348934152) (lf 15906676933) (lf 15906676933)) (lf 3309881)) (node (node (lf 15772000427) (lf 7084324429206577840156) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 936833944040112140) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980484269) (lf 7674737337554715590692) (lf 16980484269) (lf 16980484269)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 112161461657676) (lf 11074117765) (lf 11074117765)) (node (lf 7717969971) (lf 1116998271979421760) (lf 7717969971) (lf 7717969971)) (node (lf 12618104422856248672326) (lf 1044925283906158628) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1117028513516011702)) (node (node (lf 14026940557) (lf 1117009263874179139) (lf 14026940557) (lf 14026940557)) (node (lf 1466523) (lf 9150593962542034059310) (lf 1466523) (lf 1466523)) (node (lf 778271) (lf 1130533261996294212) (lf 778271) (lf 778271)) (lf 3195157)) (node (node (lf 10773348923200854310916) (lf 864790094165835828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 112713432342661) (lf 9298276023513268551766) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118569510) (lf 114354578456584) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3162439)) (node (node (lf 90673421184014633310388236) (lf 7896071240443822080028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130306960629957) (lf 1130494775464869902) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960233) (lf 1044942872669356088) (lf 16040960233) (lf 16040960233)) (lf 3506557))) (node (node (node (lf 13355835527) (lf 918828887084204067) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 1135030262674980960) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745097) (lf 1130533259983028262) (lf 1745097) (lf 1745097)) (lf 16712130793)) (node (node (lf 10256632915856606773254) (lf 864776900026302492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 9298167918430513791028) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 10846928735012479320070) (lf 900825488254632000) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430036103) (lf 16844783624) (lf 14430036103) (lf 14430036103)) (node (lf 1621361843598311496) (lf 1108013059601661960) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3539285)) (node (node (lf 8707709976289488437388) (lf 7527046288075924013086) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 137999849668628) (lf 16040648847) (lf 16040648847)) (node (lf 1990771) (lf 9076861041537218084932) (lf 1990771) (lf 1990771)) (lf 95668451541038))) (node (node (node (lf 9887652997285959254020) (lf 878307492667850806) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 65424633159703) (lf 8265006130714777223212) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056415) (lf 1130531061630828592) (lf 2056415) (lf 2056415)) (lf 1024121)) (node (node (lf 990895282651873420) (lf 1134993977180651550) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 516143) (lf 7527172407557188288576) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1130534363923857512) (lf 1876069) (lf 1876069)) (lf 3457325)) (node (node (lf 97318121824421) (lf 1135019265948090444) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399367) (lf 138005219033096) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 1044949469739221012) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 131404458746023) (lf 9298023791147809767454) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712329) (lf 134150821412884) (lf 1712329) (lf 1712329)) (lf 136905641320629) (lf 117657408552995))))))
set_option maxRecDepth 524288 in
private def p27759 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc942a183831c890efe76d806a876b14d41a8406d9b421c7c26c84d11e0a36a403685470a12368c26b8ee11b3e0c9461e8c3b070619841b08da709861114227850f1b3a39241df83b509193c1632f84d69de3013c1a8450989ae14243308da680db365c026806d0d5e1dc437b816304f2366a771c313053d135e26b8ef11dc53c062688e7c9dc7367c02784d11cfd3b862688ee289af368c2858d9d0646135c2a2837d06c210dc2248d771b0636a4025806d01921a9c3d986c51dc2038226bc4d71b3e013c78185431b523b6c03486b10e561d247804f039b46142c6ce85091b4e13fc26b84d1009e0c8c76d8389086201a41a48e490d620054020872b0e920d4c21b846b094a0f241ca8ebb1b523c067588d829ddf3b4c7774eff8e561eba0bdc13102f53bf633d8da89df711641b04ef98d52019a77bc54506fa14642b94ef58006029273dc129009a01be29d8e7a800301b4000806e9de70c6c01883389de31514192838306c211246d485bf1ddf19ec6d24eed8bc618f2772c5e31dc93b7629e8e7c8e3f368476e871e9dd71b3c36d4e699cd21cd276ecd83009601b435387b30d8a1514192838306c211246d48d831dba3b8613d8d9a9dbb1514192838306c2360c025843701c203246bb471f9b3e366c6d0804f1db601a435787710dee3b841398ee91b2e3b7438f86b10e561d2435487b50e6a0c746c18eb11b523b8c29a8da51da6366432386550626369c14d85170bc60934772c61b083e10c47724ee9825214f40b14ee1809e3b6c03486af0ee21c34358872b0e923b8473b8d969dcf0c4c4b44ee58672367276ecedd1b2e013c76d80690d5e1dc4386871f1dc209cc6cd829f1dc614d46d28ed306263662771cedb1cf93b862a3813102f605f40c181e11b32366c76fc313042d3b760278edb1dab3b540344edb805a35da736c12904ee39b40364ed983ca058276bc04f00da3b56358872b0e9239da769c1fb1c813ade75b86f89d3b09dc32b825d0d463a72768c00f003e148c21883489d9f1a9c0354ecd8ee21bda765c5010ab93b262ae8ec786a23b1672987849d87079c0b04ec18d621cac3a483509d7f097406b4ebd863a0d3a75dc5e30a4613f23a2ceb10e8a0382700c3231c01001602580e1000a01aa75cc27f1d393ade395878f0ab13ad61b1837b0aba14146ce4eb3805e00ac6b1474584e21d12758c539087a0d4a757ce951d5b013c755c78d00d60a3e3b886ae851b0a3415a828e9d53145c33085729d4f0144038800c8e37049c38d4ea58c2a091c30c4e9d82523a72751c12904f2058c730855e9d431bcc35ec7ab0d793a7e72a806a9d3b14c402b81629d3704a4064827702c6038437a82718f3a1b22136c271055a09b270cc0611c313a66344868314bd3a5e097803f02a518761c983e48c33187427286188dff1e8437f47018e621c0274ac52f0ab93a4e293815a9d2301cc0474e8f86120a1a746c4fb004d3a2e395878e8e7f1ecc39f8350827f049c01a81b9027d3a2603980928c87178c30d463f8c7e13b43214e87826215440be47cb8f961ca615487310e511c663d887189d0b075c0ef819d01213a0e03980909d0303bc07480908f471ed43d14e7f86a239740364e7d809e397a73dc27902c539e600e84fc9cef14f41a8c31d06a139d618e805b06a539ce12182c89ce30ac416181d49cdf04c42a684fc9cdb058c72ac77b0d4d25161b68e548be713041f245f18be625342f889448be717cc2fa89869cd701a4372c6e51cd31ed43544e678f121c2e3d5870a9ccb156c731c1611cc31dec3c24e5b8f661c1a72ace551cb601a272fc31d06a201a472ec73f1cb71ecc3534e5986ee0dac5b3475d8f621d7272bc4fd0cce17a42464e55863a04a4377873f02c618941a9433786360cda729c7b30e7d3946093813e9c9b199c7264e4f863614141b883369c9b1794246471b84b2141c01c81408d470a7437787b30e3502663098674812b0254008809888db15ac20285dc8763183c30084fc875b0eb423683b08887110c35186dc8cef12bc33b4e4b8cca19d433b85e30a3a13f234cc00d0d321a5a724c5190685391e283813e9c8b11241b04e43898e0492720c1310a8e060c0bc4e3f8a56157a71ec62d09aa157271dc4a9079138e63ce871c9c6f111424647a5864604bc0218026877f147c1df83428f331ecc3cc469f8d3e1e9271acbd517a61232719c6ed0f0d38c62938043068d1cee3b8873a8ddb1ed437246a18d421bb203bc0ef00ed38be252839307f20f12715c3d51c5d1b6671586d89c4f0c147134e2f87a60822716c13102f938ae3e287729c5304c42a9817c9c4f0b7c18c4e258e6e1ade3d586b68d831b0406b4e238f3a1b023cac7ab0f2938862f186149c3f129c1738e1d8cca19da70dc7b50e6938662a9817a80130024000850b0b160cdc3ca87ab0e6d1d863e287609c2f1b3c3ba46fd8f761bf2351c6a30ec9385610f83189c271cec3b886ea9c231c4c3d886d09c1f1cd43da87869c1b04cc09a82c89c171cbc367c7bb0d9d3826193832909191fc63f987f1004d381e20884269c0b090c0cd82e30591380e07284a301f1380629183489bff1b8c3bdc7b30ddd1a5634a877b09bd1c163d087048e071f1438147b98f761ee26fec7c50db11b7e3bc86de8f871f143e14dfb85c6075a352c6a50da937e62be82c30919) (q (ReplayFast.packedGroup 6 0x3a6c3d484390876119c2308a33145e124426484230eea1d6e3dd875a9ac70c8c03686570ca2369c6d48ed10892153c1b04c3d817202c23c7c03100d51abe7058314877f34bc0368d99077e10dc2248da91b06366c328827b187a14b46b1433986360ce21dfc3bf1e1234ba1dfcd9b0d5e0efc69746af9a5e3c24357471d8252058a357c6af0ee21bdc358872b0f1e3664192806d1b061c746d28d9700c2154c6d183611b5214b475a4da5825214c478a4da39b32153c38e86b10e561e3c192806d00c20d8475a84d10ac136666cc8d9e9b4314bc7604d999a5e013c6cc872b0d623b826ccc74900da35c629783509ac71e3c3d78e3c987b1cac35886cb00092b86016806a8ff709cc77147e182523b0a3d4cd9b064a01b46c187a706c2153c2a98da9051a194413d8a348f4f01b40308ed11b2e3a746d34765887e11bc3b287b10ed91e4e2988ad48e3b196403646978a0a1906295855a8a6714bc76345099c1e3a521eec6b11d16156a1a7ce8b0d610a7e03281b50d5e08543b8870c82fb0f7424641019dea0192040c0571d3501b60808d971b363684697806d010236a4026866102fa369a040cda10cbe01b6040806c82fb0fac6bb40819b4214546d185171b4e366c6c186550cda0d3c6bb406d9b3634bc040817d1b0604046cb827700be35c402681291b42151403683630ae6061c2e385cd1b4a368c29b81f10aea1e7c0b1417d8202365c6cd8d2f1b4202042a2832500da0d8c1b084370a120a7c6d3817d0693013429d864b1dfd0a7e040806d06c636842a281010a2e15cc0c385c71dfa36920bec4d71b51040608080811b4215140368363064a018477d41019a5e368404080611b3615140368363064a0d8421b84d71b52360c13d804b0202366478981831da63bdc7548da51b3a17346d3831b1b461784325800b8a66002a080cd9b1b4202040308d830096135c6d4827b1db6193c189806502fa0a7a040cd2f01020404007801f1b3e01b41b18da106d2367428c8461069102060408d2e87d7097432586a285431ed43c940818202007c0078da11b3e01b41b48d9d0a320d8c1a48347095235dc7688da7187a366c136825d010217346d186710cda195457040819b36367c08080470d2e01746c18641010236a2080c1010c8e367c6d0865f0cc20a8469743e787ce11f41f542a19b4e36a46cd804f1db635dc12e82a11b321a8c38e8d968d4709e4351806e8e3b36a47778da085430c4c150871d0f3a1ab4032479b814a1ae63d986b88d871eac3cd469f836a142c1d58f0c8bf7396c10a44d982523c6a080c1011a5d0d3e27f84d9069e0974361869f0bf51e7e2d886f90e561e7a080cd9f0202365c6c18d9b1db6016c39a86ef8dde1ecc3bec6a700c91b1637c85f90e561e9a35fc1b50756020a1a7c5171b4e14646ce84d900760d3a34bcd971b36016c03683631b420da40c38d9d0a3215cc2a18da90c82360a080c101009e34ba080cda10a8e01b41b18101030615cc28c8d9d06d234ba080cd9b1b061b146c181011a5e02066b88d991b42151c0988d9b063a01b41b183691db6367403283230a321aa43da86970d6a1afc75f83491c9201041ce8d771ac6031406480711d4e020c04087fb036a034c6d187e10b263aec13647218f8a1c84154417d82fa1c72080cd9b1b060404362cda90c8234ba005c5750c5a1ea43d787b50e561df436584df00160382320c27b087a3b6c6bb80c901c20194364817d8f3a1ab2080cd991b0636842a381311b3601b41b18d2f06d23b6c6ce83230a3215cc03286a90d5e1a9c3da87710f661afc38686c51d7e0d24008810104e605f40f08ede8203360c6bb80c91b3636842a3806d06c6038406f8437020211ac3208da704da047c12e893d02ce02c275fc41f086235dc6d3834f81923afa036cda100da0d3c030805f1ae234bc0238d971b36360c13b8ad71b323b6429b85c71b493b6613b81291e1e058a56bc12903ca000472a815e869f01b41a78da095ab04a476c47458bc618ea26cc5190a2e13646ce473989a20d42360c6b10e561d2475e434f9a5e367c6c1834f1b36011c76d838908d2115c22f8d9d15ae3b6c6cd831d008e151c6bb80c90d8236a421e827b0e891b066bb8d9b15aa190439c8da70f3a097421086c095ab35dc3208da70a1e108419c46418a2e178c30d86150c82090c1738266869f360c6978d9f069e366c0238edb15aa2b5e6cb806b1caa1cd256acd9b0a8e3aa46d38d7704da097456b865f08b236a421e8ad495af195456b473584ee3ba21a7c0471b060c746978edb00d61ac439587491d6236a432f86af0ee21bdc35487b50d7e1cd46cd801d003e35dc0648ee501ae107c1a78047086e11ac089811f11e603744a88ee902da365a772c65f0a863b6c18e824d04ba369c28b85e31dca185c27e85911e0501b60368d2e9c3304c470c4f219d42029277fc06f0bc218b477f86f89e3f0c8c1a44f1d814a1af43a14f1b82c2085c72dce5b0ddd3c6628b85729e2f1ecc3624f138306173477b8f129e2b09dc0b14c3b8646010461d4f139b46142c6ce4f1187260fa2037c12900dd3c3e76d8e9e9e1b15d42c54f0b8192038277ec4d71df93c260258d829e0f07e47204f05863a09fc7588ee91d9b3b343a34ee19db63916027806a98770f041a3471f89861232284c2771b0513662108da689af) (ReplayFast.packedGroup 6 0x32412c8f3f01ae388c37a42239bea04040c18dad0a6e358402681851b5600bc7b58dca820337c40808dad1dee35846c18d750092151c6fa8f511bbe00c403486a71ca636746f5806107061ec47208909044611647ab4f51808214641c48f1f08c215ca77bcd6106c60dcc1b68ddf1bd6010428c8f1f1dee01847b141019bea358402685371ea235d40f881610de61bdc35e828f02013d466fa85371ac201346e58f511eca3d9c6f5837d1bbe00c47b5c06b1ed31a9c3bd8f3f1b293d9e7148d949ecb05746e58d95051a09dc5154f519ac20d8c1b9836d1bbe37ac02085191e3e3d4402f8f63889e1ec27b0c537009a3d7e0f88f5d80d239540b04f5b9bea35847acc5351cf93d5e51b868714913d561d383f28f371e6c3534f538ba237c27a8cd611dee17446ef83731be13d3e1be83469e9b154c0bc4f4b8a6a3d26027802b1cbd3cc66b0836306da0da47984f4786d6156a7a2c3a71df6382a7a1c035036239427a0c03b04b2050279fc05704ee1c72393c4270eba1c9a79ec52502b13cee12183090515399e10a8e670abd3ce628d81569e6f1bb438fc7870ab5105620a871e9e6b12a43d44f338e7a1a840a04ee39dc6156a798cdf11bbe14643bf4f2f8a8e146c0bd817902b21de40ab4f2d8a4e0562795c52702ad3ca60e681569e4f130c78846e99c461ba2792c6590ab939862988e609e470d8c1bd8e3d1bbd3c861b183770f6237ca1e6c71705050f1e1e38475079937e629e805b03ce37e2284c5050a12382a78ece93072611c41f14f1b8402153471647bb84021eea78ace631c15037e06480de9e270c0c18c4739806e0e9c39c47538dfe1c3a39cc3f30eaa1d4c70d8e530e713c3e2698f029e1301546ce81eb1e393c1e12182668f1715440bc44838c5a1da43c5447b88f6120c1f44f058902122c1f24f0383d616c2764c52f0a0a3b2277fc39f0e4938962858071006e06d40418e25066d3bf61d28e4e9df715841f94ef587260f0a777c4a70839369602b8da4920f04844834e619cc21e4a774c0db0d313b9621d83509dc71e147298d969dc315ec3b64edb8b76176276cc5030cae1572705c0371c153b3632c855e9d8f143c19c4ec39c1e0cca760c77b0e391b0e3ce86f309a61b0a75fc5030ab53aee262830b0215003600680a49d6b07946974eb18f0a1562757cf2102bd3a9e1a88ec50abd38a613b8e289d470914066465b8a86196c3a24ea18262009a74dc4d1066d003635e800c9d270e4c1e245618eae1cda2afc56109a2157a3d3c6510f4d30e661b8c3909193a2e1d383368e731ce419b4e778cc210d2732c6930e65398e7078e3c9cc3398471e4e499c7a141401d87871c360ce23c9c0530f25391e29881609c7b14142ad4e318a960d82714cd971d9a366a26cc31309b1382e1d38e4e9c0b01546cf4df9928a365a6d4c5030cae15826d3c5eb09f9368e23d848307c9367e6cb853d03ca2512697c0a51d4205824a2c7490df205823e2c1fb0f7715340bc47ad88e21eb23dac4c10c391b0e36185b08f67154c1b047b18a8a0d823d7c09d0d311eb623a83e48f5714ec4a247a78a623a8a3d0c36f1d5d1e7629887a68f2314042ad47838a621eba364c5310d911a8e02686a28f0319a46fc477f864634ba3b8c0490f250d2613c83488edf013456a476d86463aea3b5c05b1e091cd618e8eb08e63016c39a472b824e391a04cc665013103e607280f8820b039c082410981ce042209ec12702790506093814081f7039407d40fd81ca03f207bc0e501ed0cce18d8332866b0c6c19a433b86360cea083c0e7020d0596094816482bf04a40af4353863a0d4a0b0c12902c10d5618e83548dc31cc437046d78e621b5a358c72b0d611a763b8869c8e8f1dc43a3474f8f421d3a389c7b10e251c8e3dd87228d371eec34d47258f8a1c9238ac7c50e291da63ce87ac8eaf1eac3ab42418f6a090235ac7b50d690e463d983908d271ecc34945798f2215e229fc7830a7d137e3c084de8e971dfc26f446f8ede11ba393c76d08dd1c963b4846e8e471dac23743918e960e42154c72705511c3e39282a88d371c8c15442418e1e0902006c69b00191a4e349800c8d3b1a740064d9d80aa0ed26cdc05b1dd136660978e92827f143409f4d9780b639da33bc6650ced19d61918e48819b03b406645eb8cce17aa0bcc13102f105de098817681ff03a407f415b825e056a0acc12f02b10556097815482af04bc0ab4175826205d21a2c32306890d2e191834a8afb19a42be46738cca19d2338c6650ce51076332867086c30c941b04329865210720a9c12f02a5042e075810a8cf3199433c434786460d1a1a1c3230685360e02e8f069aef01847144d63864638c2697c3bb068d135615e82b70511077e26985b082c714c409484d502c507660ec82af03bd30ee23a83e8945f147c61d47798612381236ac6d505521de439346f98e561be23d7c1291c7e079c73147a987260f223d3c12903ce3992365ce610ab51b26328806f09ab39842ae443b9d8a156a21cc48308950fae1c983e280db34bc7848d9b1a5e35dc1df836300da0dd46ce836f1b3e358c6c180c907d610dc2248da90a5a09ec07086c90d961e74395878b0f5e18b426a855887d70efc1b1806d1a5e0dbc6cf8d9b1aee0dd46ce8d830f4e0c8c2ab83610a52153c2a98da9051a365c0c6827b07d6))) (q (q (ReplayFast.packedGroup 6 0x149c021834a838f155c03983d30bb906be6b0815d009201cc2d58d111be615bc2e285690ada06046f88dab1b96049c0178313038e1aa435386ab051e386c3768e530e161d5c12d8219042e37dc0d481b1035e07a46b783d11bbe0c6c1b985130672050419b841f049a093c1d1839f0c361ca42ef85790e9614fc75e83f5096a104423743d180820f420a9cd75020236e403984b11be617146f88dcb1ac201cc2a680490626138c00780611bd60db400086ab0d5a1c2c71c8217043207840d3817704e60a6c12681531b56345612c8d8089c73584039854d1a2a344c0bc81e1042e1c3414781c7005200bc7af44b180e6153425885bb02f112c66b0804900c237ac1b7852f1cfd111e297836f005e10ce28380d48147019c35486a71ca61ae41a88ebd01461374774410180e604042e38df2820301cc6ba8d61020210cc1bb836f1be20f4c6f544339ac201242168d6f086636ac017806a886735840bf81cd007e055c293878f1bbd040603981fb0a9a35846ba80490d4e394c2198dab02fe0402219c6a90dda372c38d8d80876713cc271861a820305e40308deb06de35c2039c1011be637d41d980731b56141c295855b07663d946b0442f8a0e14ac79b8f42885b00ac024806880e710b4147878d076601cc6b78df5020237cc2958d611c7a156c6ef84ff0a06010c6fb8f49086237ac7918f1e885b0ecc0008d6087a310c478f43cf80863c7a1dbc02b0a5603521d9c1011be636541d98dab0a0e0f3a1d9cd6106c604046f983771be20dbc6f583751bbe345468985271ac6010c1d983b71e3e10b41e8848c879f01cc6b78d610056012c0328d61020237cc1ba8ddf06de37ac1bb8df106c601cc6b7802b1a2a344c35486a70dda1dec0a08433088e10bc1e783da885f0edc21783430a46360412f8df6886704046f98df500c2017c21944479ac204046f9836f1bd60ddc6f883631bea1ecc1ea84339b5a3dac6ba43db888e38da039c1011be63584039836306ee0dbc1ba8df11bd6377c02083bb1ed2358c1a284ff0a4636ac20f8df7005e36046ca825f0192035e06b814080e7358421981011be601cc6d585071e4237d42958d6101ab0f7403540c7873a0cda039cf211ac201cc6ba804900d601cc6ba8df5020237cc29586a7051e3cbc3cc878d1b723c3c2ad4073816600fc7728deb064a04bc02f8073004e031c6c08f211ac20f541ed8f6f1b7207347448e9101e212c41e18d99049a3654025806b01aa388c3564f6f82020f547b6c20f0bad3cbe6b08049007e04046f98df50d4e0a3c3bd878d1e5e36b47b5c1f11c8d3da61bc8f629ecf156c7b2c78d051e00027adcef71cf93cbe6fa81011be614ac0e6817f02ae13fc2928dcb0aba195c6fb4f219dee3582772cd611dee3d6a374c52b1dc9088e39f86e282fb14641c38f6282031ba40808db91bea358468a8d1302fa37ac0278f2104460da46b78ddf005636047b286a90d4e1bb43bd87e11b5a01747978dab036204f412c8dca9ecb35847208d6e9e4337d40be8deb020236e47908df91b593c867908ddf1bea05f46f585351ac21ba468a8d1300ba3cbc6d5802f1cf93cbe0218f2e9ec701043bf4f219bea05f46f585351ac211160188e7c82fb35840be8433809636520bec1011b7237d437483d51be2017c2a28d611a2a344c6c0802d00ca1a9c355877b1e2e1c2c3f08dad08660d8c7908373086e377c22285191b2a05f406480e1085e09cc78f8e2d0082010c0f08d6f1b5606c410a44339bea04046dc8d611b0200b403286a70ef61f846d686ab0eae1aa437686e907aa37c402f8d151a2610cc6ef8f551ade3d8c6d5803f1e5d3d8e2898f411b9510ce35587570d521bb41ea8df100be3454689851906fa1ec41ed83f3073a19d46b18f4f082a36ac02084331ade37dc2888f429ebf36ac797c1811e5d05f61ed817c8fc314dc3f046e99aea1ba46e54f5787e63d4e3ab86aa8dd335843748ef7805a360212dc25b1ded1ba60808db91bea07ac6b08049038e1aac3858ede838f01946b041019bea04046b781c70306372c6d685371ac200ac3748f6900c93a2e2898336839714dc0158f5e838f04040e585d11ade35846f881c71b5600ac3748d811d160db46e58deb04b215140328ea90d5237dc3768ef78a220502745c101039636046b78d61038e36ac0158f5b1bd615147548dcb04da09645114e5f8a6a0e561b483508397071c6d58395039637c21cac3631ac204046b7802b0dd237d403486a91c360e041ca8dde8703144c74541cb86c60e040e58dea83ef397c6b041c7838e3d4a0e5cdf50a6a35840808f491add071e0e38ddf03ee04046b783ef074e0f1c117890a838f071c0fb81011ade37d46b081cb072b0df47a58dea839708bc48441c783ee071c0e5851b025e35841b18ef71bbe0c8c0218d6302b23c7c218826b048e0e5427e85451bd60db47a94395872a15f277bcd6106e63d4a0fbc51b02ae05540078ef71b5a151c0bc817b03ee3d46121828a9def146c0ab80431bea14dc6ef81011ade1ba477b86a70ef605840f88d750ba237c41e38f31874e02e44854ef79ac2390601580648dd3358402680491b5a360c6ba40d78dd2035a080c5d10201088e6b08f3106d201046ef41019bea35846f88101030a060c6d58dcb1b5a00bc29b822306c60dcc6ef80410a323c7c6c0841f1b2a) (ReplayFast.packedGroup 6 0x3bc0d981b5096221440138323079613de43083ab189a07945e141b397162e045c481e503662142258c2b10586076c7c181b5096206d420187d889630ac416181db1f0605347bb883309d2122c240847907920f9443084b11f0913c607680ef10c505367c182b10586076c7bb848b08f20f5c1e483df07ae03b4077814d036a21847c283a906461e9462a8ccd004e01b429e805b09d204fc1a386e306c61cfa0a6c3d701da03bc7c48b89036621847c28323004e13ec27484f109ee20cc0a683469f130f7c5cd83d7173e03b4077812f0f4a009c5cb8f8506ca2104453856f0719218e0ab812f09ce009a430c0ed01de218443180269f0b3e141d483a5172d3e165cf83ab19693e0e15882c303b63ddc07680ef174e31747c18027025e13a462081b110663e1465e84b119aa14f45d3812f188200d42748f89068e0d8c73e8b709f132e9c0978c410362122c23c83c91f0f0ff43ec44b1891611e47c384b1068d3e1e1be818a9f0b0ac416181db18ba04bc6208ba70362122c23c832b0f760f2c37188610ef60e9c6748f8507a633527c2c53d00b63e127c1c2b10586076c7bb8f83174d3e1656a83d7179d3e0e62e832519aa14f41918cbd006e2dc47c0c3691cf93dde07680ef0262009c191832509ce3ddc5d38cbd19aa00dc7bc8c4102ae06045b88cf91eff0dd47bec52f1cf93de61918cbd0a2600dc1928cd516e20da47bc4f7788f2122c19183cb064a21740d9850d10c63ddc5cb8b9b007a3df45d1852f06ce3cdc3954f7d88f2122c19183cb0366218c7bb8b97074a3dee2e28b9e9eef0c8c01a83ab075232d47bb85c519713de60278d809eef06cc3ee8325064632bc286852f0e561b9c376840f0e161e1c43382190d22156242ec4e7064a0c8c7bb81b510c60eac1d48cb5186a32bc3ee815703022d8465c836f081a21727bbcb9717362e24285815703022d0c5d1803106ea013c06ac52f01a921565d58ba70a020ac416181db171e03b415c80ef171608140f3885103662e2409787a5004e2e5c1928b9b00b60d9c3ce485181da03bc42a8851004d3dd60d98b889ee703bc07687a5172e14ac0988f71004e0c945cd83671de22d0a7b8c0ef01da1e945cb802916860dd42ad878d051e01ac12d804f17020f545cd409989560b9c04c4f6f80fa03ea2ccc167031d05362b7818b025e009c0a684fc8b27164c2cc84fc9ec70bac2598f231c3a17f47a44f5f826604c41014f5b86460c9c1e14f498b2e164427e4f2f8c06184427e42a589da138430d41c58b3a0f2a0dfc1c5054a06fa788c2211e5d10e6261843907d937561fd8f109aab37546aa83691bc13cfe1b283731a7912b625686071e453cbe0b382069e470bac3394e37896638da790c2331bed3c3e16682111e1d082e0b68186840f082c15b82069e3702b42dd822704113c3e0ca81c09def15fc70e4ee98b3a0f0a1afc35f0c393b961708e1c8f7b38641f340a7814e1ef276fc52102ad397616b8dab0bee1b5c3e08e5c9d9b17a41944ec78352098273fc5250a4219e272ec585093e19ba71bc2eb1c39388e20185bb015a0fa26fbc56d03210e663048672814f1d7421340778732029c03b4df582ba187c1464df382e23a3a2cac59b0b2a13f26f5c2e91bd537c6121826a88fb11f41e4439f873e108a38cc51f1e3d1b7638c86dc9bd7129c6e541778a9a05da20bc41701991d7e36b875e9bbf0d7427e4dcb8b3e3872382c70503e51f2e31582390f9536e615e81d68f971f2c33e4dad860a082212ac255038536ae168849900fa365606980fc9b0b187c1454d6182ce080a698c51b02a934966b08d3100b601646924d319ac234c402b8d289ac3012c026804f1b0934560358e5d06a51eee2898f4284b7012403241f79e820406372800080e7358477b81f700e604041ef8deb1ac20f5c6f8836d0f7601a20fbc07302020f7c6f58d6107ae37c41b687bb03ee096c35486a70dda394c6cb83511b5a13440c08dab1b9600bc68a81409b0339ac7a147bb80e604043dd8d6083ef04040398d6103ee1eee02787ba83ef040403987bb1ac23bdc6b08df306de14bc0fb4d7580ba3c6a6b7c507005e1aa435386ed0ef61cac0a08e4705a206540fa470f805e39ac10b41f58a620134723871d04720bdc0fa87050e1d344629885070ab51ebe51b8123148d096e08080731ac21ebc1ef8deb06de0db412d8df28f5f01cc08087af0f770f7c6f547af9ac236040168073020207bc76e8dac8e53108476345798a4e0e147b141ef80ba1eea0f6c507005e14c402486a90d4e1bb43bd872b02821dc4723871d04720b440f681ef0a7f1c8437d81c089630f4c1e443d1807e055a06fc6a71e2e1dec35481291e7e09dc06484db02be1ebc06f41019b0235846e581011b5a00b46ba8049096213441e88df100ca1a9c147877b0f1a2b546dc80731ac2171c6f983771d990f461e88d8089c7096409e44b19b0212c46f883d180e617242e28db907a237ca258cd811ac2372c0808dad005a35d4024807300ca1aac147870b0f1a12c46dc85c71be614c41bb855a896304046d68d7503ca3b7a1e7c527079d0f460808dad1ac200b46ba80490dde1e4a1d1c28f00c9096e2e28df0838f144412f80650dca05020d7c18102b1054e3b1843e820335d40808db902a606bc0e38deb1ac214bc1b78f5b1ac1085e2838f4283d3)) (q (ReplayFast.packedGroup 6 0x26845478a890bee034c5ff48638b8a3e123cbc3370e7739a403444f1836a002415882c303b6122c23c84f10b8a0f2403683a9142113c615882c303b6122c076847901de1e941e584f1036a21ac64744f1836a0ac415c831906262832258c1b500120ac416181db096207bc48085c5018912c600481b5029a060425884f10d560f5c1ef875700da30dc1d4836d07e512c62e284b08e1b0eac71244b185620b0c0ed848b08f20f24062806d0752247a1c3c7970e760cda004c38703c205340048b7509622d0a34ac6ed0e1112c60da82150e120a84376869f027e0a7e5b0804316a5002616182b9070e08240f0814d0052002427484b10a1a3944373870b0429002616182b9070e0814104814d0562076c24580ed08f203bc3d283cb01de03b43d281e10052002434a8863053e2e5c1b4870c90c703bc07687a500d21aa435386ab1c36394c3858215036a2e5c5c1850b0e520cdc5d78f851ee62e8c0c085470d7f0e2c754469583c22eac66081b5075628440a48167030229b45398ca319fa0a541ba8e66801303bc07687a5000e1a5400086a90d6a00245d586bf198100260258575170e304c0da83ab00111a5602780070e1a1a546608cd906e6215e1ea8cec8e1b2e5c5cd837307aa2e7a34ac1b5042a1c2415086b50d3e020c65783d51f0912c6014848b090211e424384e917120854384870d0d6a0a3c0328007009e020c61c83a907aa01b21c3c38709622d4c0a684e9186613c435585898e160c4c10c44f1805201940258c06896313c40a68387096215d4274850d027e1b9c3ca870b0b121a0c10c45df851e01940258c1a89e30ac416181db029a0e1c25884e908f2120424584870f0200a45c48b430a1a3944371877b09e2177c5c5804d0fc1177e2ba8b890a1a00a472886e70f2a162c37687870dd60a3c3718f17024e005400b88631746151c42b8b971f0a0c6c53386950bbe15a427e4a678a6a2e6c1ea887184b62e0242bcb931712049c00a801705620afc28c8b8304ce13f412c85df10ae298c2d7869490c714ac2ad836306de2e6c3d98d7717062e1c21b827300963c2a278c2b10586076c07780eb09e228245c581eb02f22e042a38863016121860f58214896313a46218bab005204fc37386eb0d6e0a3c5ba86e919da0ea425846e98916120423c848704b6019471a804f07aa3362258c083000e01921c3c14d05620b0c0ed848b01da03a423c80ef0f4a0f2c1c38cc117562fec1d581b51342247c508814914da034c544811d08c229e4546829919450e1e23c848b01de03b43d283cb029a0ac416181db0aea12c44308b971686142c1c38b8b02f2154c2a38b9b17460da402786e890c306d4430886b87562842431c4030bad21860da8b6109e231340bc85530a8e32bc65c804f06de14041db44f183ce2822258c0ef01da1e940148149096206d42788b6110c231340f38537009a085472d816090c303bc07687a5030232e4295885510bb3d943c8485585720afc1b1836f195e206e6bb87b30f3f112414544f1836a03a41d5850b0d3e299c4d08a6d0f2e079c39d83370676034c5ee8b4b03020dd45f944b18aea03bc07687a500522e5c5a1850b070e2e2c0c08ba306ea14ac7b88791173e1e1c70d8efc870f079c29b804d03671e7c0b0414d85620b0c0ed848b01da0ae423c80ef029a06cc09781370f4a13c4258802707960c941c3881b036a21745d58b9717362e2c42a820503ce2e8c2b78b4306d221aa40dc32508f2122c1e582c301d20ae45d38d09197a3354430820518ba079c438807d1035218629a803703022dc467c836910a3013c39fc069069e38f21c3c2b10586076c0d980ef01da04bc013847909161e941e584b1029a0ae44308387174e342465e83a70fba33a439f88510176082239fc1eb01762f3a1c3c2b10586076c23c848b01de03b40d987a5079621840978027096204dc0a682b910ba0814431873e8367053415882c303b603b415c80ef070e06cc27488611b3e08241028131004e0c8c7508f8501761f72750cba71ef231026cfc4e910c203b407788510e7e218c6848c4103ce31740988f79004d218e4288861091603b424080ef0752367c4318ced07c6079c1928ea118a9367e24580ed090203bc27d8131004e0c941f6486381de03ac20180b08e7f214407680ef01d62e9c5d581e703d62e2c5c081310162009c19184031f0913a639f8f75174d06ce1c3814d05620b0c0ed848b01da0ae423c80ef07920f2c19180270262081427484fb10a21cfc0d98ba68e7f06c40da8c4089f713ec0f581e518c113ee245848108f2121c5de81e71c6913a607780eb09d10e1e0a682b10586076c24580ed057211e407780eb19022e3c6428c31070e06e41e483cb0646009c0988205189221440f88bc109d30ff4058414d85620b0c0ed848b01da11e4077814d19022e3c2588c3103720e1c1e483cb06463e1c0134387986206e407680ef10c20ea41d58c7918e20c8c013813109d20d1c1c3818b106512c65c78c8101da03bc09787a5004e31c419283ab0a1600dc63a84b1066e1cf45ac84f78d623912258c36916b1053615882c303b6122c07682b908f203bc7bb8f83029a080c258812f0f4a009c1e5832509ee2e2c5c08b971736014c6cf8369168513de0da84f710a112c615c82b10586076c7bb814d04063e0c24580ed08f2) (ReplayFast.packedGroup 6 0x14345ba881709e202ec1bf8b47041207ac201892e89e313c45b08b431e8a2da240bc1550a1a2dd45a18b650d662d1c35f80bb856203a415c80eb0176133c3cdc31902491afe245848107c51ace0388f088aef0f7c062450d80122d0c2788b611e8a17045b4405587ae3b2402a8b4689e32d0c0aa80ed01de1e945a982170dda1e1c2af865916b9104e1e98cae880f2ecc623870f085e013c0248d1919c20f7c5eb41f583ea15342a48c6883eb34642a88c60837315ec73741b78a3e07d20aac15518fa06dc286840700520024209836316b20dd41bb8c7118f2010c1dc8c31068613c40dc81408827055463e81b7171e2d64000841318d91436282850718e2010c6184413851e1e3435486ed1c36104c63885051c1631e4792852b0a5e32141e98c748827010c618871b17c1101e0db80090a3e148402241b7836e055400480ef01da101c2098026880f00240db833b18e2055463e8b8f05860ac409781d5080e0dd45ac4407825e04c4074818b107620cc40b807d0faa101c41f441398fa0cec638832518ea14145c7803716b231b432c87a0874703b407784f91d190cee28f838503eb0ee41a341b782aa31f45c7800901da038c0778c790676009c09781311862312401a85070a620e8c209855b0f0e1e143c686ed0ef60a3c7288141036e06b4278871906f62d6463a8f4b085a07d2278c43117c2097c644441386ee2d621d1cc79171e31c41c8c3711e290cee63c815518fa2e3c245847906460c9463883c506e20e9c1c688a68537172c00441558012172c004848b090216fc642867b1916135c1f1414d8c0e19ca037c73d0d620002004c14d001232045c7806f18e2010c0148c31027e1bac147815516b106e6375828f02ab0f74606406f80122e3c640814d05620b0c0ed848b08f20cac28583ab079601bc0dc8c3116b200a40aa829b066e1cf4358800116b10a6e16182b9057e0dd41b4837318fa31d463c8d3107a6135c1ea81811c5632146458291178231b462481f104f22a8a0aacb5905620afc0a4815506ea0da463e8c750a8a0a6c135415596b200a419b873d0d62019c0258c0c80df11e4245832b079600245c78c810756053415882c303b601bc5ac815514da0524508429b86c63aa20aacbe101d2268453380d3150a2a241ba836908a231f43d88c7480df0cac022814c801300245b8800905620b0c0ed814d067632f45d3802900de33e41ba81551efe33541ef8d090a563c541c8415580120ac416181db029a0cec65e8029174e01bc67c8375179e10b435486a7051e386c3bd878d1c161e4c6748c5d0d2e34240aa83d31cfa33520aac52d0a5e344c66a844906fe1eca037ccbd00de0da41b98cd519d20f4c1ea8d09179e308403881eb00921e6c1ee406f997a0e8c620851b17ee104c35486a70d5a386c3bd8e531c721ca468684f100de33546cb8c5d0302151c0aa817b049a327c1398313053501be28d85450cc20e0c26b857300e6060462e806f193d13c60258c2087471eec375828f0002096c1b4837307450cee014804309d231045b88bf70676104e61083dd809601921d1cbcf19aa0e461ea8ce886771aa437684e3193d0356038808280130ac416181db029a002406a8b43036a00a4245847906760f245b483a9123e03141c8829f16c214341d18a8507be0f745b286e706d61e545b6858f0cea10c43368b78874714341c4837b16da2d942978f471c6604fa1c8c1b50752142c1c8836309610e4654283df06ca2d9219dc0d505620b0c0ed814d00122d0c0da80290916038c074847901d60fbc1d1832b0636142c1d583cb10be26844ef84cf07ae2a2c5a384b9092e1324038877301061acc35b83d30e6e2d9419d84f10d26104c392857707210e8e0a6800901aa2d0c014829f024e0f741e98b65063a13c41eb8b4700e20e8a278c05507ae2d1a1eec50d1e850e8e5a586e30d2603245a740d580120e8c06a8b9b029a00a407680ef07a62e7c1ee87a5172e3e14285837309633bec19b43dd874603545cd8009029a00a45c4850d07ba1bac14783df10e103561d18009029a00a42588b8101aa2e8c2a084f106da3dea278c02901aa2e8c02780690d521a9c70d86ed0ef61afc2788181171614f456a46bf971214341ee44f1805203b407787a5172e2e0c28583370e523e1435f8bae896300a406a8ba307ae2e7c1b6804f00d239f435484d10a7a1bb45c581ef03020f762748e5117110e8e004814d005212c42788a0d074603541eb8bcc81ab013c280836f01a90e8e027802907ba29cc65c8043187e04fc1d186ea94e70da438643dd8a020dbc29783dd0859283601483d319a2283435483d704b62f1a506c501091603b42408479090e03bc70d86ed027e30e43d28caf10d70eac1ba833690c7085c375828f07be096c5e441018202085a278c5dd096300240a68029096214347a186eb051e21ac431850d1e861bac14786e70d6e06d40148065000e012404183a909e121ae2e2800890c7013c03244f197920f7c66644b1801206d40a682b10586076c24580ed08f203bc25884f1030e1e9428d8149079621ac43182b108f238745064a6781d22684069845f1511283607489a114da2a3c50680d31512116c3308a8b0d162a32506ca6d05720afc5f18661151a185c14a85e3051229ca435c47909160f2c15880e9090e19e421a886314da)))) (q (q (q (ReplayFast.packedGroup 6 0xa4214fc0ef01da1e9414881b109ae19ec623429192020ac415c856d0632249c343891a83bf03bc07683250262009c195802916860a7c0d88b4b16ba138c2c486e6827b0a6c0aa82c301da0ae40778535027a2d0c5aa8861040a2dd40f3853705221e945a980350362085438487070dda1e640ef8e5085232d545b48b4309160ae423c82bf078a2d841d384d716fa0a445a7827f154504f60aa8535027a2e2c026853b0d66214c03486a70ef61f843558baa8d6714ec09e8b8b009a055407680ef0f4a218435b8bab0aef01a472a87e08a7704f45c5829b173e055407680ef06e62e5c3d288610d6e21545d5413d82aa14d4004851501da03bc015857706c61acc3d2853b185e06c45ee8c0900960f740e386a918ca1bb43308431027a0d0c126859d0c3114ee29a88610056013442f84d700ca346461286a70a7609fc76048618d5614d242fc02b10aa0552359c02b02aa0a6c35586b310aa31541b98c4c90ab013437787e08d6733b41b98cc08d5716fc004457782aa0a6c29a80090aee16fc01586b3009a01a435386ab0ef61d5c3f08ced1eaa3302359cc55189a0e9c7ab80008d2b384c1c0457782aa0a6c29a8009058603b415880ef0f4a0df40ea85bf0aee01340258c088aef03bc07687a5005601a4355870b0eae15dc62a8c2f03620fd434482188aef00ac03486a70ef603bc07687a50fc2310c0d88187141d14d614d807f02aa0b0c07682b101de2e8c5b68ce518b214d467e869519721e940ea8c3f031606c42bb89008d2b14d467e804d00560e9c1b980690d521a9c70d877b066e13443b786b28a6b013401580ed01de079c3f086f30dee1c2c147821500d206c41b98c3f0f4a32e214dc15500fe0a6c5b685350d2a0f545d18bcd00e233f40f580490056029435e86ab04b514d603f829b16da2e8c34a800901da03bc668885519fa334429a8b6d00563e0465c48558a3e1e941dc8855080f0e14203485597e630fc027802b038e3402429c02b00622e5a427c48b09020fb2374cdff02c11ade017802b171113c61b484f08d670f7c5e646958b820022278c3d319a1035613c831310fd01fe004807f0b82035210bc3d302020dd41b7841282032d941b38b6081ab002403f857b02020d8c0aa82c301da0ac415f848701de177c191851f0f4a07542788b4316a62da40d88035042e0dac3738b650d6e152c1ef8e31168e031422480d50fb20e7427e83430b5218042f544f181de03b408085df0f4a01fc0aa837706de2e7c759806d10c6333203fc10101da03bc03f84f10f4a177e2ef837506ee32d22efcb6906e22d82278c07f02020d8c0aa84f116862dd45a98b690a5606c4283821706d61b9c3768b650e161e1c10a855903ce2d543d984490c9a2df2278c377173e3acc03682170bbe1baa03fc10106c6055400482c3056213c40ea86b306ea0dbc03f8b89172e2e6c017851f07720d0c1ea8b8308622e045d78049038d01fe015883f00fe310c10b86eb051e1ba2217c25f141501fe1ea807f186a10bc5e1407f87aa0ac415f851f07720d0c218826f00fe2f6c5db842f8362085c34a886080ff0b0c15c83d5041200ac074807f03622eec038804903d6214403e8a9b109e10ba428c40311b1213e03e80cf10da21bc34c407f8056214435a86ed042e2eec038804903d601fc427885314c6033c34c485180561aa438483dd10c22ee241fc02b0916120423c84871872085c375828f07ba305a359c4f102020d8c0aa800916862dd45a9852b0362141c10b86e70dda1c2c3c388610ab22d1c1ea8b6506ce2d8428f83b9068610c43298b7889e304040aa82c301da0ae407787a509e22d0c5ba8b6106ce2d941ea8b47041207ac07780ed025e0c9401380e908060fec48188d91262051403e891489e303bc07687a502aa0b0c15c837506de2e5c6608caf0a560f541048bc300e2012475a8855189910be3548064880f10c41a1410182aa13c4004842f0d6600ac08084071efa122c2408479090e30e4387804b182d20ee65784471869101e01580ed01de1e94203881b9efa32ba203c02b080e33342978850880f01bc705410180120554278842f0d66155c2ed8101064a00ac07680ef0af6152c00086a9051e386c3c6855f080e04bc29087a5103613f441d8e0b1c7a1ca42968cf10bc633d241dc64d0ca633242f18cc4880f01b43268e0b080e30d4224837b06c1206e07680ef0f4a2fbc7058be68d671acc192881b1712141c01780010d520a3c70d86ed0f1a05046888b8b026220ec2ad8b970a5614b41bd8bab080e1124718483b8abe191c1268b89005e141c158847906721a5c71e841f0bea2eac294852d175e15ec20388339c96186240dc6b3064a03b4077812f0a421e940138b9700522e0c00086a9051e386c3c687290d2e38f45d78bab0a5a14c42bd8bb31716178c73746b381da03bc5cd88170a5e013c3d28b970a1b00c439f442f89e2143400485c102aa122c2408479090e1acc40b881b187210bc66c481b80563df240bcb891736111e02784468d6700242e0815501da03bc3d286b3172e2eac5cd80311d5a1a5a359c0ef01da1e943598cc119b214bc40b46b381de03b43d2852b102e32bc35980bb1785205e0158e3d0f1a0a3c2168069009e02ec5e3450d8012170420183d506fe055416182b9057e0824497881b09f513c60aa82c30572) (ReplayFast.packedGroup 6 0x122c07687a5078602cc740403387de01e40518bcf0702136c0198c5d00ba00240bf84d889b70e045b883ef091611e403c83c906c60dcc6b18cbc80670e045b880a3179e0fbc245847900f20f2407680ef09b633e401980090f4a06147988cbc806701340ae805f0065136e5b8802b009a01a43548e1b07020fbc245847900f20f247058cbd1ac60ede22f81e887032dc401580a301c631041c08cf906ee141c26d8c5d009a0edc034870f1add136e0518bcf00f203bc075805d001207e461e44d983f201743e284d88703028c5e78079070231746c1805d00cd0e066208381197a171c16180790562077426d45c78a320c8c5b883ef091611e403c83c909020afc243836306da171c1a3867519aa1e0400780150a8a135c2188da689b72dc402685190056028c5e783ef091611e403c83c901d201a43538e5309b60d1c09e800f0172002226dc37d1b2e33521c0cb710056028c5e783730d2a0e04640873d1b061ac462e81fb809a01a2051cb7101360fbc24580790902136c0518067030701841f240a381360fbc245848107d2327c26d802b00e201e42e380a302fe060c2168c4119f21aa4376871b17ed028e0fd804902e23354610831d0145136e62e804900e201e43498d090b8e10b472a84da8b8f0fbc245847907920db41bb837319aa33e465e85191e9e003c2e3800889b701c40248c5d184204a4015842d0d521acc38e84db0d3203245fb46b384ee327a349c1f10a6e34ba050c1290d721dec0b0815f0142136c06c86928d570ddc29884328bf712fc08445618ac20cda271c54f06c11366245848102e20f8a217c5df0e7e32d21aac68714b908660da8967042b1a1c4c741b58d121a144b441b198fa0dbc63a417180c23d3209fc72f0629040e08182b101d20ae4075879a8257122c24083e8820703a446b800d00ce003c16182b90b7e040c48985970b3e16744808157121601f45c780f5170201841018b8b03ca240a081c90708ce1a3448840f5902e2e8a052c36d1e9500ce62e8c2119aa327c674853d06da39b2006c067008e0b0c1588b59168600345a3805f00ba2d945aa8b4f006602940ed8b71036a03d40818b5d0e621bcc385856d16862dc40da848b056211e42e2821916d20f2470e83a9151a1a34547410380ce003c0068b4700ba00cc15882c3014a076c5b88b4300be2d945aa8b4f1e722d4c09f86e30ef61cc45ae40f596aa2d6402a8b74814b019c0068b4700be2d9402e8b550a7a011c5ae80a516aa2d645ba81e709b103ce2e583e2814b16fc019405583ce17ec3f0403380ce00345a3805f16ca01745aa853d169e2d0c5ac801d16da00cc0f38b7500aa2da41b5876b1e2a2df45b08549014a15ec3b68b790a063b8a052c5dd00ab019c0068b4700ba2d545ac8b430066079c3554033968e01745ac818f00ba2d54023805f16ca14f40b086f30e1600cc5b8800f01e60852006c00d16ca2d64033806116aa2d0c038804716ba07945a782771d5d00ce0da8214801b026c2458481069a0f9401986b516b200340f58b75063a2d0c0388067001e0b0c15882bf014a06045ae8b6d00aa149c19d83851da2076c135815a80ab0d345b081010cb20152052c067169e2d0c5ac804716a62d2c01a81b1024e032434986e309c62d72019c34d0136122c24083e516b200340f58b75069a2d0c07a8b4316b2019c00782c305620afc19d83851da2076c5b88b4b16f206d47958b5304de10ba006c06716861ad45a7800d02e2011c052803281eb2d842e085c516e22db4080870c81e7069c35940a585860ae478d4033863a01c40758b4b019200cc05286bb0d7a1a643a184dd0fa61f9406e8354801b0d3404d848b09020f941f78067169e0c745a18071008e133c5a580c90066003407180e901d604ac096881910e620a407980f50972132408187210ee51ad61a6809b00c6019a359c1b11dbe2d4a355c3d716e918de18988888a770c941f143f3974606c461f408381062e5a14dc6370515001e1d3800683bf2f340f28c5882ab30bc0f28bba827b25b4470807d1239020e0d88c3480ff0b0c15c80ef01d602c41ef8204800f0d9401b83f30e721d5400386b5010501ee03486a91c363c0419b406782aa0a6c004807f027a019c24584810b7e0f8a033c48b01da03a423c80ef17462db46728cd100560db418e804f0a76019c0d88c3f0f4a0f141c68cb9138e229403d8bf31df2386c34c80d10669019e5d18b6d19ca334429d804f06da00ac24580ed01d211e407781df187e04bc3d283c5071a32e44e38a85114e009c0a78bf315a6034c0338e690669077e027836d0056077a29dc04f06da00ac07680ef074e32e43d28c3f03bf3c046c0413d80fe055409e81df16da14ec5d180ef01da1e9461f81b1064a04c40138bf3005230741ee86a90dda138c64d453b80fe0a6c0ef8ce516da2e8c07780ed064a04f40988027005232e41b983a70a76307234ac3730d2a1eea0efc0090b7e077a29dc04b07e63d4c033429196621a1c58641df827a077c0c0829f1c31077e09e81df01de03b41928131008a009a0efc155053604f415882c301de03b43d281d503be0df43d98437064a04c4013802905222e0c26b8bb3170e012c06483dd0d4e3c5c070827b17250a46240848b07d20a4429acd77053f0ae415f84d705150a4607780ed0f4a02b414f8c430362)) (q (ReplayFast.packedGroup 6 0x33a407583bb174e00ac216807111e61fbc48486a902da1a6406c89508147002462e813d179e017c05180ba827b308404d8c5d16e20024023803319d2018c09e80c3017e32045d381e5005610b403880a10d4d04f65b88035197a0024023803319d20eec5d381cb01a30f4c6844035801203445b8803100ba2f3c0308cd5006a011c0198ce900d21a9c7298d9d1a1204f429785c519f104f600480d100c2335401a844516e103460688009027a02ee0198ce90176018a09ec0d1190231745b88031006a0024023803319d20b0c15c805f179e080c61081e500d224bc35380bf014201c45d340d196e200240688c5d00c2335402e8bcf006200cc6748035008e01ac3538e531b3a172468440d1806a028e0ae803319d203ac06180e905720afc2678125193e0a1c6108277046228aa01acb7106ea0da40188cf919aa0024610801f001e171c62e805f179e011c0198ce90ba2320464f81e504ee096c72a815e8013028c67c8035197a09bc1ad8ba7014633e40048179006a32f40688381179e01c42828037063611e424583cb05860ac40748b71027a23843f781dd029e2fdc4a080d3019e0ce40248e64870300cc67480ef01d60f540588cd503f214bc1b38c5d00b60e02068c035197a028c67c80d104df0dd45b840d182f203b407787f0806b2dc40518cf901de03b41918035004e04c462e853102f20d6c004803319d201340688bcf07aa33541b7838081a303bc0768323006a009c0988c5d02f2028c67c803319d20b0c15c809b0fe20dbc66a83d31a1208340f887de806b0d6c5d380ef01da1e946208035014633e40198ce916e22fdc137834101a233541ea8bcf0092327c03286e50e3503460518cf906b62e9c01a812702f20024074831d0a5e0dbc0278381179e01c421688e112de1aa40688698870303bc075838084df03bc07687a5014633e45b882c306b60ac40ee8179174e03a41378cd506de04f21c0c0b103c207e41a8894518b909be5fb82c306b60ac407780ed0f4a07746208179174e028c67c803319d203a415f83d31a1214ac1c085231a1a09bc12f88db122e01f44a1438181de03b43d28c41014633e45fb850706b62e9c01a803319d2101c686825f02821bb43c386530ab105e60bc835b806633a405f80a319f200cc67480e901d60eec65e8505070233541e98d0906b600a45b8837509b60cdc1ce8095072a133c116812489b714ac0198ce90776398c65e435b814633e40198ce9070233541e98d090a560c941dd8cbd0a0a03b407480ef011e171c01383d5034e31740978bcf1882014c0f8803d06b50e060518cf9006633a41dd8cbd0a0a03a4077838109b61a4c1ce84f7011e069c0e68c41007a3a2c39e86a11ca113de26d803319d20eec65e850500520cdc5b884f70e791a4e297803319d20eec65e850501d203bc0488095005200fc0d38b711882013c72881fd0dc50eee02083ba89b70dbc5b843bb87763a021c0c0a319f200cc6748395077632f41b3803319d20e541dd8cbd073a028c67c8b710a0a14bc0188381066d0e5616182b101d203bc0488095007e075a1c0c04f0e6607f6729839482f3002406fc033018633a2051cb71006633a406f817d197a00c41c080a318ba07f462e803319d20b0c07682b105720afc077832507aa0f4c2a28bcf1a1208340f88837004e00fc7548c4117ee3434137825f1429028e1c0803319d20b0c15c854702f2028c2e88e2a81470e04098803319d2037c0be8cbd19aa028c1b480bf058603b415880e901de20f4013803f03ae0fec04a4381806633a406f817d197a00c45fb83811882144c64f8f410dc61bac729828f04b62f3c1ea83d719aa34240278e5e870300cc674817d197a00c407680ef025e00fc0c0802718ba0c940fec04d19aa0da476a40df801200cc2e88ce88147122c2408d831da60fb2019cc9f07020c8c0198ba70082136c2e38c5d16e207f45e78049014631040178c2117ee037c03245c781da03bc0988061004d136e0fe848109160fbc1f243818146310465e851316e20dcc5fb81f7193d0df6289803d1cd639420fec37d03f90d6e3748e5083fb00cc5d3835b190202d41f781fd00ba317466a8b7106da30847148c9e83fb122c24080ef01d602c40fe83e286fb00cc5d383ef06b6320405a818301de03ac02f821d01610d6e0518033174e0fbc16182b1041e075c0598183891603a423c80ef012a023c02083c2814700cc5d380ed01de04bc01f80a318ba060c1ad87a5004e32f41928cd516e200c476e435b96e2028c62e835b19aa060c76b435b808e060c0518c5d00662e9c01f83ef091603a423c80ef00be2dc45e78c2106b632f41e18031012e073464081e500d21a9c3bd86b302bd0d6e610805f179e2dc40238183014631740198ba707de0b0c15c80eb06fa0e040e68c81040607944ea8a1906b6287406e8ad686fb30840c180a318ba0df467c85311cda327a1becc21179e317416182b9057e0df40c28c810406327c14381e504ee2a820c1c0a318ba060c0238b7106da3354610805f179e2fdc01683dd01be327a26cc26b02b1060e0198ba7007e04bc07680ef0f4a009c1928cbd06ca3352051c3ef09161204051805d03050e0601f848b01d211e407780971e560f0a051c033174e00fc09783ef091603b424080ef004e0c941f28033174e03bc01f83ef08f2) (ReplayFast.packedGroup 6 0x2407780e9012e074c0d383250b8e30c4617804d0a6201540348c430d4e0a3c3bd878d0ee238f408141cb8006020c0048031005a2f9c1bd8a2e82070f7c07a4003810600240018103005200c4017802d03960f045f341cb81d203bc04b81d317b5040e0e581031efa002407480ef199a0ef401a80b7012e2f1c0d381d3009230dc03486e50e55072e08181dd0d5201a4023804f0092072c0598bc683bb002424580e9090211e424380ef1c361bb40ef881b1c9e0e7404b81a703a607720efc009091603a42408479090e03bc28f83c10696025c21881a703a61cac61c8c45009e14bc2818069069e3d1a0eec72b1efa30e20e5c0ef01d6013c026804918a22f1c10080b0820700fc0208102838f1aa40004103907614147be8beb186e07dc64940d1873a0ef41e08c791c9e31c2060c2230e55000e04180c1026203440018f7d19b214ac08181b79eca1a5a081c00901da03bc65783230082009c0818047086506c61de83c11969000e098800901da03bc0148003006200bc01681b102063c2407a805d004e0c8c5f34103891603a42408479090e03bc61c8103195d06c607480ef1982040c62140f581d203bc5e1810317750346041800901d203bc068802903610306041800901d203bc060853101ea31d40958e7d036300c40178c711862040e1e081d3012d03d60608531010603d466c8103025700a473e410381ea013403c800901c603a407786bf077a00d404b80b703a62f4c621802f03da01a207ac531009a079c36187e08183020c0048c51088e30bc05dc18f00c5020e0048067010602ec02e80f50182040c5c58c511e963182081c0670176017407a800901060304081812b005600b45c1412b8a62019c02380690d4e1dec723812b03ce39f463a412b80ce011c2988c251cda328a081c067008e31f45d18c5919fa00ac2bb40c180ce003c09580c102063342060c36f018103d6004857b00ce02ec02e8083008e003c2e081b70362019c05d805d0106007400f800901d2164c27e851f0a42166c1c6812b031603d44cd8a0f00fa290a0dbc0090b8215240db8cd11736314460b8ccd19c200ac1bb8e9f1d7106de00481b70056071c0818c59183a1dac68241c786de01a4353828f1ca61e342af81c71812306c3d58c2a838f14a439a8c691cda32aa0dbcba3170e2e2c5d9836f0ed506c600485c100ce02ec02e8083008e06dc0d8802b17462e1c5c5836f0a5e39b45c941b180ce011c04180bb00ba00242e081b7001e06c40818edd18b106de6688b9b18a2305c666802b06ee01a4353828f0ef61e3475c855f19c2194c2f18cdc81830ddc666836306ea030465741b18a5e0dbc73e4179873a05b6282833682bf3b84680412b80ce003c0d8812b06de040e081836d19c904ae668883f1735040e1b78369067632e205dc0830176213a068c1b118ea31f4642852b1cf902ee0418f050b820022041c0670012018402f80bb0316020c06281030255020e03380610176062c15c805f0586080c023800f00120f4c09e808318b230bc6248b8b01a2313209ec379036d020e03380470106321467e8c4317563304068c3750e1d020e35b8e7100ce011c09e86f7051e01a406881f11412055c041837507e5055e63e837518e104f629b87e102c2037e0f88bc08177019c030818f0175036e62c8c610d2e313206bc379018103465e68375178502ee033805f017631f406b8c7902560ddc06840d7971e019c02f8bc100c23124023800901ae072c1e98c8481af0d8c1ba8c7101830ee46b140bb80ce017c03080bb03be13ec06080d180be0d641e980c51211030627d837707a631540f28bc881770ae4033805f05860184101890308060312051c65f0ae5018e01f80628067010c01940a180ba0f92038c5531c3201843cf836080c714840e98156806b0ef47404033839e3b7a004c03319d2002401a838b19f100d65b88009006633a401a837f19a900d6297804f006a32f4018800906c63b3c027803503fa32f201ac03319d20e14004c03319d200240078035197a028c0318bcf00be33545b88c2106de33e40be85191da22e9c78f8bf71a1a01c4015841f01923104288825f01ad018e0318c2080e314640be82b1057e136416182b1057e06140ed826b1b31018e01a8cbd0012003c0198ce900c62dc4017802b18822e9c293877e80c700cc6748035197a03041dd8ba700e2026c05d8c5d0012011c5b8806301b61a9c06880a081b7002402380648183036c05d8c5d006a32f40048047001e00cc6748b7101822e9c03880c319020794050877c818305f43bf80c10a4e062a06dc0bb0012026c0318c5d006633a416182b901b6037c48183d30419037e0198ce901a307c406840db81be026c05d8c5d006a32f4004800f006633a416182b10572320410181e5120602fc0ed8f2b09d2282205dc0a3006a32f40048047001e00cc67482b1057e018466a8b7106de33e40be85191da22e9c1a38bf71a1a00ac05d8c9f04d6102c12e8904817706040e38c40814700d465e8009001e00cc67482c3056203ac5b880a300ba01845e78cd5184202ec06180bf1902076c5d3802b085a01c435486a71ca604f40b480db13ca2774108811d13e904f65078f2b09d1036e18e804701b61a6426e8e7c81b7036c75e40bb8012028c0308cd5063a308402e8bcf16e200d465e80470066))) (q (q (ReplayFast.packedGroup 6 0x2d645b28b6d006a0e3401c804107822d547408e05010500d62978003001a0d8c1c28b61006a000c05dc0bf001900f6394825f1e6500d62828009077a03a401a8095007e069c5a98f370079020e0598b4680732db45b2852f02620d8c00480ed01d203bc1c6832300820f040138097008e069c0e98b4b16a600e4060403d807a144c728407b801216fc064402f81d203bc04785a10121000e004848b0902000c01785bf01e500be001800909161204017806700be16fc04183e8805f0c9401785c70176017c03d40bb8012000c2df848b09020fa4004802f0175036e0c0806281a303bc075820100ba02c2067c01f1cf1020e00485cb000500be0048003005e020c064c48b090203ca041c0030b7e0022017c00f00ce000c004848b090200bc0ae85cb0b7e0fa403dc0b300fd00be001800f05860ae403d802f1c5614d2017c07b005e000c0078067007e01e4004800f09160ac424082bf070616fc1f48267053e026c6bb80ad0105031e12c827b1585020e07580e911c223cc4a084bf06020b4c08486db0d9e03ec24b849d12e2116c4b7407b805e000c0078067007e01040148009091603a42408c4d17ba30bc28985cb00021aa470d86ed0672050406983830b7e238405983e8805f00bc001800f00ce00fc01480090b960dcc5f7806d0a26306c64b83dd0dca3d02017c00f00ce01045f3800306c600a43d8843709ae3324609804b07ba03243538f1701c209ec647400380120b0c07482b90106000c1b18a2f02ae01ec1b7837706ea177c0d88caf005e003c014803f042e2f9c61a8cc107aa08242838bc3009207ac428806510aa1aa43538c4d0dda3c5c3d98d77028210dc13980cf01c2304a017c325001203a407785c7006a025c62680b7034e074c2988bc3186a1dbc0178dff0e5501ee001808300120d8c517815719720dcc672807b017702fc01a407b86e633941b48cd100620d8c16182b9001e13c45f98cfd07aa2f34104804900ca21543538c591e2e1ecc6bb843704e63c2c60e4003800601ec62c80d119a202ec29e812a8177000c03d8c59009a020c00480c7017630fa068c00300f63164026808318fa034465c8031001203a407780db001e017c0638bcd00d230fc35486a703a6386c3bd809715aa0e7474d40db864a000c04180ed01de036c61f812f007e009a06dc0830006037a03dc0030106034465c807b064a171c01f80db187d01ee0688cb90062002407480ef19a2013c06f8c3f03a600fc04b839d00f5037e0688cb901b72fcc28981f71935031e0688cb90a2600c407480ef00d20df435481a71c36031c04b40d1801203b407480ef0646147c02083c10696025c0d381d3187e00bc0688c590262171c0138cd1008e01740348bcd183a1aa435386ed1ca639446ce87350a2233f468281f502bd0346017804d00d21aa43768e510a2210c468040038106002407480ef0006034406d8029006200bc01681b117ce025c09e81d3077d036e06880030106037c06d81cb064a0d342e38041082632d206dc0830006037c19280db0b8e010401f81fc81b7020c00180d101be038c00480ed01de036c3d2813d00da33b463c8c550a0e088a06dcc4d03be013406d8068827b147c7b440db98e213ec06d40e3801206c403c80e301d203bc007804700c2017c04b81c703a604f461a8069189a07b45e140df81a2000c041800901d203bc19581dd01be003c023805f038e0ef41e98097034e074c034837d1862055406d41c798f2071c62a40df83ba034400180df03970f4c62a804d03960f4c1ef81c797923a7c3b840df83ba141419580d100060c9404182c3057208140e38c4918f23214026825b007e062c1bf83d501be286212dc009077a03b407480ef004e025c09781a706fa30c20e3c1df09f6071c024806901b71a9c147877b0f1a391c06d41c7977a071c111c04d0f39077e04d807f038e02dc2958c55009a10ba0eec00301a23d940ee8bef0d2e0f4c5fd41dd80060c942e38083007e3d9409880010d52386c0ef41cb87a631e20e3c48b090211e424388571c690346001808303960344020803f03ba071c1ef81fd0a0a3d9434b8c4317f607dc65141fd986a141c660852b1ecd071e020803f064a00240e38c3517ce2f0c283804900d21aa414786ed0f1a05042ad825f0a5a14ac6628cc903fa33020e3c03f002a01bc0e38f650dda141419c841f001238f42af852d0c8e077c5ed8c03028209342fa8bff0a3a190a0efc55f0c8e38f429686970a0a0ce419280090e52077c6218c47188a07f62bd85e30a3a39ba0efc6ed083e14142a9832500120ac423c814103ee09346518ca7195615ec41941dd8002020c068803f008200540e58003051e1e340ee81df009a1aaa0efc28f0f1a1aa470d83250012313406d8bdd0af6152c3948e3d18ca14b428e8c690bc613f20eecc35185e040e28280f58a62156a068c1cb00060c94041800901da03bc2e38103073a0f040ee81df00d21aa43538e1b0ef603447278c35189a04bc3b8802700be03d20efc0ed01de011c0268027025e30ba0eec0830396040c00183250b8e04dc0c581df00d201240ee806883bf00241e0839d0d520a3c70d878d1c9e344462641dd81da03bc023804d004e2ef405987d48207000c19285c70396020c07480ef012e3a040d381030e561bac1478069009a01240598bbc8207) (ReplayFast.packedGroup 6 0x1a6a3f8c2d50cdd1fbe1208a588a1315a428447e58ada063a3e9c2d30e361cd200ec021003a02c236ac2f704721b523cfc59f0e1e19c210dc21b1c4d1e6e3cd8acd0f3e2b1a3cdc7d30f3e1e6a3e9cb21052a2ba23dec683140d1eee2388c3a8d9712ec36547b38ee227022dac72915990f5e2ee83d70ba902fe17480be8b1716d42c546e58dca23320a6c4ab02991e061ff87808e37034c38d47a58b3a10723cfc293052e2b723cdc29915f1071619183270e0e07122d1c4af0b451e062b785dc84cb04dc132477f860a38522d1c5a30c0a10723bec54509f91dc634389d0817712bc2ce80ba8d5f12bc2ce83930d5d1ca63438adc84b3181c20e425184b20944394475585a21d52129c253037504ae2fd809b01be0af4095476d8bee1db23b7c24902551db62308b148ed71b3436887210e263b1a3aac6cd0da61c8437f824f854e093c0dd41a983520aa23a9c5ed0cc51d0e01f851b02b11ce62bf83c68a7716ec29d473585a6127406980f884830be4120472b80863cb2394c75303751b76368871304c10a0e06e84bd05061b74083459b844a166a38dce1104c5144625182db0a22031a387c1db03ae00fc79e470d804200540484709807e099a29ac5350c4618ac59d41bf8afe06fa383c023002e023a379c4bf0602041a2fdc3010bf51bb65bd866d16e51bae17783148dd3146c28b826c8dcf1ef410345df8ac6177a372c68311351b8e0b582068d9718ac33e46c3855e09aa1a5c66706950e66173839889f713ec245c48b164513ee34184fa8d7f106424646bd85ca052235dc26b0d6e393430a439787d20f9c1cb8dde8d7322bc45980268c3b0fec30e43d18d6e0f4413344338bda10ca35bc2670a4a09aa35ac3970b5117a61c983fb07d216cc2f443bb8dbe0aa20e0c3bb03811ace1fd8f348d5f1ea41e180411d211aae53f86a18d0e2a5234ac687157d1a4e2b685dc8c870eec0dd463588b22a4a288c6d70a2117a61fd83e90b6e13f42c985230785177e2a886628b8f1894075c411097a03aa2dac7950f11166e18283188b1f0b8c30885a50ce116362cf85d48aef0b6c701453b87f6176229bc59506b213f229acaf90c422bd2289c3671a9914463e0866e87db11c423a83ec8a13159c27e45078652123227dc67f164113de30f867c89e3090c14344e98dba0a1226ec09b02ba081a26dc2e7085d13662cf80d089a7163c269858c89af152432244a98c3e16ac33e448b8d0e2d02243c60909030b9c135447d8c12057a223c5a103b111162cf8e368887043450341498292099a219c13704d110be2ce8676885b0d5c1f344158b760fec2ed40af898a16ec05744138ada1752057c0af1ba90d3e09a834e880f03cc09243f388e211f21eec4c31ba90f0612385ff04d50efe0a8860b04d90ef678783bb8dfe1b4a1c0c38114b90ee60a78e82872b1854135438382c2099a1c0c29714650df6110859886f3126c337435b848e17aa1acc3970af90d3e122802680bb081402e8208830711e42458183079105ee01f8f3880bb01740bd434b848e0b22082c0dd02090c36193853a853f17a427e426f897a0422064c22b02860324133425b807e3ca2120c0dd097a041a114c16b0311085e318863509f908062d985b709f907f61ff85da83ef130c1f441f58b6a16e427e41ed8a621e420efc36b0a11071625781c483bb01347b5412d825a09020a0c2d70281034617380d0818f0b6c06340c1894a03020e5c03b0e5106be28d81ae838f15d42d840f3898a03ca041c521010506c619285c682c3010c795415f89663c8a0abc0610f6505560218d98828312847b7413d89421abc7b7412b82ce3a3a080c6310c6a164a079c30d015e042a075c443020d038e15b82ab0452075a06fc3091ac1036e185828681a3182433840c9857a0ab40a181d6818f128c07d40c187260fe41e440bf8b4e19da05dc3fb0f51028e2bf85d8810700fc0e9815a80ff14740dc407b809a391a01ec4a90726105201cc543014500d6224863e805f1b2c0b0400d84ee058a001c003005e0d8c01a837b16c20e0c5b683250072171c0068b4b007e2d4c01e8b7500f61a5a01ec003001a00d4192802f0072171c004836306f62d841c18b6d0a0a00a45a5803f16a600f45bc851d0af639bc2f18b7d0a5a38f403dc7870dda01ea01cc37b16c20e0c5b6850516b20d8c5aa8e61168e0f7c5aa836316b22dd43ce8057169d00be001802f001a02cc01c405f851635da01cc003001200bc01c8b6d0176030201cc003005e00340048a2f00be02fc2ef402f80be000c0068009145e00d40178b6d0072177a017c00d005e0034007803f09ae2df45a98b4b169e0ac415f8b5d053e099c13d82591279017e001800d006a002415882bf01062db45a780c900be02cc26b807f16fa036c5ae829f16a62d2c13380c68193003401c80c1891612042df83e88107000c004800d145e2d845ac8035064a020c2e380c116aa02cc7308b468107141400780830f0e1a5c2ad8b750a5a38c42248b7c8183000c006802f001100e615880e9057203ac01c403580060ac407482b901d6003401a8039899e02fc3cd4035800600d401c8009001a28bc0808b610a0a2d94297848b09022da47a387851ca60f8c1f28d97016603445aa40838dda00fc5a58b5300f71c6c5ae403980f6000c5b6403586c601ec0018009001a)) (q (ReplayFast.packedGroup 6 0x30b460c8c150ac2191431e84370c8e0d4c7628b52800b09dc00287311b4a334a002c6670dea1bdc138828f000a01ac21b80310c8a332a319c66718b6314c6358c4f0c7a141401886470f41020669280d5030a0b0415d82870a52020462d8b5718a631ac1b786330d4e0a3c729878d06a63b6421b8c670cba18fa319c36f0c5b01ac0168bde8103349406a8185010215246838b7f185a338c1b78da50dee0a3c14ec06b005a3012040cd2501aa061416082bb050e1554040827716a2307c60c836f053a18fc299862c853b30641b784e10a52199c33284370c660d4c3a087471c361e3476c8c290c2a10c420f8c150a0a3bca040c529030a1c7437b8747053a10dc32f8c1901022fb232fc35309a60dbc60f808117e9134e5a8808116990a76294871d0ef61e1437a8e390de20a840c2863f0cbe0a721a3c5010ab10a7632384e119a6336c14e824d1c7e2d9c1b18e5906ea333c658804302aa0cec1a3865d034e335c1ce8cdf0cda134a32fc63f0c8e14a438e877b0f0a1bdc14786f51c7213840c2822b0cbe1b145b78b5306d615645b18b6b0a02010c19d8b728d8b0dbc14e83f7049a055232fc55f16de0a74035824d0052056a316c64716a2307c613836f1c7d03560c7856701a910f616282bb040a0b041438c6f1896304464a8ca504fe10f4552457184f219943278aeb06931a0c57e40d5825e0b0415d8287031e146c31686690cce0acc23f84850aba13f4192844b0d8a19842b883190cbe1da44408349192a035463b434991060da460a8c91198e10f41a4488396be2d4413c843d11051b160c7847f090a0c9422582c105760a1c2b7865f0ed21b14440cb7f19c60da466546c58d8a09e413f8c108ed32d5c6298369189d1b164418621110d197e23f8485064a112c16082bb050e2204454862b195a31ac13b8c2c8c5b199c2a1865f0c7917be6028e9d1a3909762b085ef1816314c5ef8c6704f610f412e8ac48bdf194413c85ef18522f6460c850304ba17843628d9a8bdf19446d286f50ed217bc21e8cdf1d3a2fb22f7c2790cca020457b8ac50c5a17bc6004aa583ce2a925acc6690cce04bc2ae84fd197614940e58d028abb19a4333812f0646149c27e41038aba312c0818c908abb0c9433484890cce0b1c23f8477025e2d6440c84fd0a52152c2ae8cc31996194471f455d8a0a1a5c2ae86511a352d766858697197d2d66290852516aa14c46d48c6696ab1e4476c8d0e8ac314bc2988c5287ef334c65d836916dd07961d2850b0ac20fda017c05303ca00ba5a9c50506ce3a52017c531005d2d3e018850b06711cfe018852f0e7d0afe15f82b9050d2d2e139877b1b351a7e0c2869e968f07340b0469f839a05ea29ec53d1ce90e1e1d58037070e1a7a5a1c32d08492b5e15582ad15ab055c14340c3818602f41e34ad39c2e1322561c2e10ce12a8e2ce825893bf0b8421749d58d0a23aa33bc9d513be16744ef84971546237c170867713a92a8e24b8aa30d2223aa551c497092223944ef882915431a2446f4a9f8ace175a50cc2d301f1169650c837506de36ba2c6c22d0b19053e167814e85870ba42d2410585f20412001c2c3000615fc15881da8f970bec3e547ab80b61eaa09ec2d702792a6e17d8a9e951f153c3a24a8d85ae03ea544c24304d62776155828a829f0b5c4ee4045829e0112542c46908b20d82538c14114e1272e28c89ca94f310c41354a7382ae0f9a1f4c47f09120fa2533c019001e023a2bec55309f906960d2857c94c734ec1b38d3c943336cc1b48db68a6f36fc1b48dc4833f13f40cf8536942b34e469983671a6928462708360941b0b5c07c4a0b856a0aac13441779d7605da099c12f02650ee617181d70772076a504c47f09120f8a4efc495092e23b24eec2db15051c26048814f1b721c224eac4970926238a4e7c68512011fe63fc83f10fe5272e0208f1e938f0b3c07d41338266075a4d0c49309222c224cdc685160925be29085a892db0f3c1e3441988323a8a20dc493092225da1cac41b072925166b183430a4609b2480c90112e5244628c8f1e920f12542488b18920b188c3158b1c9207125c2498491139521be238886e8d7709e43288a34848b091435d4507895e0f0a122c2450582091c283487f825e21fa480c3f112f923860458026919b1254249897e8023004400780b0915f125424b8491139d22965878a810282270a43fc131030d21ce367814080133e1400446d98a3e0d0a083c6d9020d13b62f185230c290ca61b084ed065121c627684e10c2921be23a83e290db09ac2f183958d6e0e52431c4b5087d218639a8eeb04811c0e1c9808d07fa38ea30dc4f909ce186a12cc4ab04b107ce25f87c30e0619f46fa81f28ed70394069876b0e69217e25583b10ce516f60b985bd040d215e1fe8e928dbb034c36e87348fa717d43e946178472205a067c5250c2d007600e80cf09f9059e27e801702b5037e0b384d501bd21560aa815b0a420f0a429ca33144e0a4c51e429f9c120a7c24640cf819e008c05845a58b4a1814338485184720a0e17c8282909f12ac70e475585a612746ca460d81ca039c4cc42518c1a09aa07ec0e50eaa094407e483f842e20fa365c2fb0d9520fe0b9828c90770b84789483784721f4a419c2e1063120a6170814c903718bc31985929033153c72b437d8ada0df240bc19505a2) (ReplayFast.packedGroup 6 0xcda19dc0050302016409780f50a4a0d440bf83ef0cd2122433384770afe0cec1e1838d19620e944538e6f0bad0cee032800500b204bc07a852506a20604669855d0a52217207ac065000a060409780f5067610ec2a983510aba13fc7b38cbb183e00c41d2804b0f2d10ee19d857f01ea019402c80050302325421d8cd2876b00c477e433b81ea019402c8005025e0cec1da852706a2325466f8f651db10ed619d80f500ca0ed42908ca108773d945aa43b5867603d40328059000a19a4332812f06a2325466f8cb11db200c41c88787173a386c727839d0d46335a1a8c6690cce0c942be433b80b200140c086690cce04bc6698cfb064a154c1a840f580ca016400281810cd2199c09785290aba03d419d8cd319f60c941a8c52109f90cee002818102fe016403285290aba04bc07a83ef0cd2199c15982bb0a5a0cec1a8852109fa0c9464a838d0c650d46650814b1a1d0cee02c800502fe19a424482c708fe11dc0978c77191a320c1928521103103d607a8335992232ec199ccc70297195c0a3cf650abd03d62688031019f0e94258406580b200140bf81810cd212243338477025e2dbc5af8b67064a154c030855d09fa2d8c27f85210a4a051c0a58b7316f6195c2af87870f0a0a8470d879900ca2ddc1e98b6b07860e9419980cf0dda161a067c665019e2a1459a40cf8bee1604536406596b62dbc5b985ab0a5615d42eb83d51e062d2202cc0cf000a06040328b6f0a5e03d45b18505087601945a880cf000a06040328b6f00b235c207ac005069a19a4244866708fe0c8c2938e6f07c601ae002817f05660b041c2806a819f00140c0806516de0d340bf82b305820d8c1b38e5916c62dac035c0cf079d01961a6800502fe060415982c100ca01ac1b1836d07ee0f3c67380cf886209ac19d406b800a0604032804f019e1d24358806b005a2fd2067c0cf0aba14a477840cf819e00140bf818100ca31fc64e804f197600c403586a70d5a394c71c80f5076a33fa07ac04f0cce15341a88ebd0a7210dc68387fb0c89033e002818100ca013c32380cf0a5214e42ae8d0719761b2401884370d8201aa067c647000a06040328c9d009e033c29285271a0632ec32580310669033e32380050302019464e804f01ea32ec01880cf1a06192c19acd070d9210dc68a40cf806200140c086690cce199406786150286107c03586a91c362d3c19a8cfb073a16a207ac647000a060464e86670cca15742a885ef1a0d019602780050a5e0dbc378855d0aa201942868ed90abe194407a8d1c80cb0014378855d0aa20dbc297804f195a019475346f580623aaa378c6f106de013c39f46f186de14bc02783510e921ac4035802d17d11b2633385510c751b162a784490c751a8e0e985a88cbf31ec3c987e10cbd0cee19d81548cbf33bc66783df17950cee02182c505660cea281c5010a06343c67980d719bd15e6353828f1ca61e3429e855f086e191c31f433b8af20cec0ed465d9bf233fa31bc55d0a9633fc0d3804d00aa31fa319c3190c6d15863348667064a1df2299c03f039a02d4744450d86de013c29943ab8cd21224163847f08ee332c658832510310616015802d170903d629386670cca10c430a8647180a00b4755855e81ab194475b8e7a80cb19943238649195210c4438400581aa06140028b5f18963274026853100ca32b407a83ab0a1a32421d5cb5f030a327407a804d0cd21224163847f08ee04bc1918527103232542998b5f030a327407a85310cce19942b08ca90756050c0e780cf1942191c76545618a623afa1d5c15505661994160865d086221b207ac37506de324464a854f0ab901960028b5f1896013460880d5030a327415982c11d721bdc147806501ea0d8c1ba8c9102aa059e53c83ce81eb2b845f2406581aa06140028c9d1896304475c877b0f0a1bc470d853116be073c0e68ca1172a019464880f506c60f3c2188ca90c920d1a07ac5011896304475c877b0f0a03d2032c02b0a0221aa02bc3ab066d001606a8185000a015c0b38c5b009a39ec37b828f0ac232ec01880648c5b193c3514561830a316c73d86f7051e199c33285270ac2055412686a30c8e17be3258d03086218522b0c18518b601340e68e411749059e002867b02cd134e23083ce86a70f545e8425d98ae313c62980d718bd059e002852d01aa015c16082bb050e08ac0b38c0b18c6012c2e485c318ae317c1bb85010ab61e34147862c82cf1944296804d1cf61e9c3bd836306ea0dbc3c2855909fe059c12686a282cf19a4333812f04ba05540b3854b19850a7602686c884bb187c23f8485089632c41e7841f0862097202bc18516de2d5c5a88eb90ef61e1402b86510a621e9c2ac83630a0a140c5b18b7b08620f3a13bc3d316ed001606a818505820aec1438667000a09dc0408b7e84ef199c13b8c6b0103153c0404277809a00342a78d07185a369437b828f04e2332c14e8363079e10c42f7427186ea1e3a006c04d064a19a4333812f0aba13f427f852504e209dc0408c2d1a3a195c00642778cce09da138c66704e209de0408d0684e3199c1ba8ccb01031124322400581aa061416082bb050e199c040855d000a22043b483f70c8a158421b84d302c70dbc1ba8cb0800b34943338271000a2dbc5ab8b7f16c609dc31e85050c8e058a002c271000a18ca138c667183e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14bc72443c38a5e38f21b1c0051a1e018c5d8427f808e001413f806316e6013c018873b1de50d4e332866d1495015e01b8056868f0c64199c31302fe28dc2318a3e854337e4685427f808e2d145d480310b7e3d645d6420d9952001442086690cce0aec160812f0a3613f42a385430512319c68e8279145907760ee81b317e20a840bd8047000a11dc242841f086a09fc1068bf4854300141d283a717f2018c5c2427f8cc2290c529844d149e196c3108c04841b14bc1068391170908362828047000a018c5fc83a51d861e420eec1b302f62fc40ee80050cce199410686150c8e19845fa81df170a018c12ec25b0bb908360d98bf1069a011c00286690cce0acc33282c1025e300413581b702b2005c01f84fd169a0e345c280a50a822ff20eec005056611dc33282c1090a148429286b717f2300421a83a5149a29542fb8a2483670ffc0d9417f9d3205fa0d9c047000a19940d941d39ca619a4333883d09fa15446cb8c4e836f292c52285f7144506ce5258681099e291a0bfca3d0d0229020b1c2c104d504a633d8c8c80df20f452584fd0cfe158c5244047800a0d8c023806f0a3604a46b18039110205fc0d985c502c619ec5bb416386c604a46b1817f00de011c0d980050a36171401c8163110106ce0d9836d06d232da0d9cb6b06ca2d8a0bfc3630252358c023806f000a146c01c888116ce32c41b98ccf0b8a05f633d8cda82c70da433d8cc2825301bc023836302c60f3c002851b007205ec267817d0cc20acc160826b0e8604a20bec47f090a112c235417b800a122423b83c500c60f0a0b1c06f0a360d8c00281630ae61504094806302f607340bf817d0bb105fe037800506c6058c094817b039a0acc28d85730a82150c2a3804705760b043b4888105120c642288571087904a6002848908ee04a40b083c50b960f2a0b1c06f000a11dc24281630e5639da0b1c2b305820942094c2c509120acc23b85a1079217440ed406f80de011c1b1800505660b041fb81670e5501be0238363000a01bc39583cf00de0acc1608a7880df058c5b3836716c5017e0a58d62808f017c023806b064a00143348489058e11fc23b812f00de32ec293872b06a2206462d81291a0d0596035812f0a4e0d4462d80050c6e05820a5c005091211dc0198b47079104a6126862d193901be023836306ee01bc029c05301ea0f3c326847f064a04bc23b866909120b1c29388190862194c68e40f58c8e199c06b86c51995035e3288c9080a70c941a680050cd21224163847f08ee04bc07a81610a4e1cac2ae8d63079e069c1a88819049a14a42a5839d083e04a406b8d1b0862014c68b40d78aba14a42ac804d1ac60e740028161034e1e1c3c282a10ef60774786834d000a035c67580330cbd035e06b83528253097463185750b160d1a07ac005196e03d46638129189e38640ab827307a610dc2248cc3199614ac2ac85e1090504a629883d3198615643c2877b03ba074a07ac325069a19a4333812f0a4a0d4427e83ab1922313c29480d480df011c192834d06c600143348489058e0acc23f82bb08ee0b0409784ff0a020d4440c825d00de32dc1d58cbf0b9e0a24648831918e609e41898a2880df0f3c218850280bf011c0358363000a2dbc5b181611ac6017c28085a116e5017e097804716c6149c23f832508ee19a424482c710322dfc0358b6f06c60f3c20f855d0a520014395824d08622dec32480538bc217e43d187870ab1011e09786670cd20c9402384fd0a9614a423f847709120b1c40c835100be0dc41ba8505000a0b1415d8b6b16ae2dfc5bb835d07aa08345a481f100a601bc5ad8793143a1dec3108eb080df173c5b98575036501965bb8b57058a0aec102806516b5011e02f837106ea0d8c5b5800b8a4a1484282831b05760b041ea800b008e01845a88b5716e62dec5a4853107a62ddc2ba81f100de2dfc040c28700b101be09485e104fe137c37c8164801713841b0843707a60f5429285210a0a0c6c5b98b7b16922ddc2248b5116fe014432485e1001609ec5af405f80d6017c5b7406b825e146c2b0405f8062017a032c1e7142d017e1b1804b993a001415d82c1183e012c0388c5b050e016468386ef1cf501663338080800b0b1415d82c1000a06040bf806506c601642a981570aba01ac0378b6f06e6017c673406f86c6055c16282bb05820dd41b8805f16d501ae1b18157058a0aec1608b6319760ddc65b805f9c56112402f405980ca0164002818116ce334c1bb8375199e01ac658406580b200140c0806506663254669806f0a4a052c66f406f81ea00140c080590666334c0378ccf02fe019420681b719b5103633486671cde31dc64a82b305760c641898889081a1fb219dcc1904e3012c1384333825e00141a8852501ea01bc032818106660cec002818100ca03d42a983250062307c02580690d52386c5ac8bf486770cec608804b0dea1a5c1e98ca48677052c000828f0f1a1a5c1e98d168667339c64c814b19e503d607a806500b200140c0812f1962324465d83510a4a0cca0e9c3d5178903d60378059000a04bc293835100d6333a037c06500b200140c0812f01ea14941a88c9519a601bc658855d0aa2338c0a3c651028d01be097800501ea14941a880590676335c0c08cd300ca19a4332806f073a0e9c2d481d3173901be282803100de) (ReplayFast.packedGroup 6 0x19a4333812f197e330c290854b09f900de0fc83e88017002c2bf832500020fbc02380050cd2199c0978b6f16ee2d8c2a584fd0a4a2dec01b80391d961e1c70d81cb169900e65b7853116ae01843e285dc806f195c5af400b80022dbc5b1852b00162d6c01b8391168900de00085ab07de05ec29983e8801700042d5857f07de3db2000c0070002002c5b7800d80d62d9a005c00101aa001c0058cd30a36001c002838b007217140be8ce2801700040358cbb01aa01ac018837f0095000600580d50002001c13b8b668003002c06a8001000e325466d8047000a0acc15d86650b9231dc18c86590665000600580d5000214041e9837f0aae011c00282bb0582329401b8071050e309c6318a2b04f6003201bc5530a9e318c14e8d1a801703540008501008e14ac01b800b18e62d6c2ad878d051e09c4607400b81aa00dc03d852b0002140402380050cca002c02b8e1b06fe292c029803102da1614507822d0d0628da02bc52b0a02011c38f400b80021404023871f16c600042808047000a386c02b8b450016096a03dc001000e32c463b852b0a02011c00282b3058238f43c38e1b00ae2e740e683d11d2d00de06a8037041e14ac0008501008e001416282bb016e2d8c2ad87850ef601ec12e8c4e80f7079c03d400b86fe002a05bc0d50002011c2808387006e001434b87850f3202dc0a881e103ce05c45c641518a56071c00040b7808e1a5c3c2879901aa00dc29580010aea001405b85b103c2079c0b88b56816f001402380d50d2e00c42d580370f1a0a3c05b83ff121102de10782c5057602dc0fd8069041201240b88bbe806f001c0238cb10d2e1e34147833b16cd000600380011962335c5b385cb19a6011c01b86970b82336a094ce6903f500de0238f648003011c00286690cce04bc192806b000232ec67d80630a42173c5d2835109fa31fc01b8c5b0a52152c67f81e716de00a60268f5c80030f4c15d82c10002173c685837f0cf601cc2248ad500b100060a88129008e00140008d0b04fe101420589088003011c34b87870f1a386c1478029000105e61388c228003011c0008b728053011c0028edf04fe00a40bc4151800e011c0978cbf198631cc29083510756313c06b8783009a2d8a094c047025e04a45ae852106a2040a094c3250cd21224163847f08ee04bc0a88c871906148440c812882a31e143bd812f02a2342c290835118c61e4c1ea8bd482a31e1c70d8505064a011c00286690912199c163847f08ee199409782130a9e20642ca852502a2343c5b98ef3083e0dfc0db42138f121c2c0d38005058a0aec3328339040a19ec63581e714421a0c1094339800a0b1415d825d9c5605c206ac007199e01ac67380d519e6097465b80470abe1e1c70d81cb17e103560038ccf00d6339c1928cb70cd2122433382c708fe11dc097852506a2206427e852919ee315c2828c9901aa2daa13fc6690cca25ba12ec6571931077e62d86591895074e45388b90ad619fc45b41b38cd2199429081cf0b5101be2c48788800f06cc003834d008e001409781d3197e14840ef806f0719077e3328a4b12121a0434187ae83a706cc0038cb702f6011c00286690cce1994097857f03be32ec29785010ab61e1413f883d1496290c2c283a9141e2e640e685d70672074c7378ccb04ba313a19cc047000a11dc33284850a4a054421a81b7198d09fe0ef81b3069a0e3212ece530ef6366c315853c83bf011c002812f0a3601ba0eec541141100ee2b58565109613f2003c1b302f6011c00286690cce04bc00381df0a3600ec1d28a431082103201dc1df0a36001c28581dd007606cc0238005025e097413f841f06721cf43588e4516d509fe33386650cc2185212ec6690cce11dc242843519e60d4c21088430819077e00381dd007606cc0bd8047000a11dc24281df0a4a10d412e852f04fe33cc2108e4884ff3bf470783c284bb339c68183a508422932106c31902fd077e003857f03ba00ec0d98047000a083412e81de841b001c0d9817b069a011c0028ce7074a0e3452141df8a1614bc2ad87871c363bf402b8ba0800f07740d9817b008e0014334866705660aec332812f000e33ac29085a9039e31ec0378ce70a5e392420f842119e618543238347193101be33486670cca01bc2b5856509fa213433f884a800f07740d9817b008e001400381df079608341b1850f08422914421843b04fe33ea21dc0050cd2199c09780630a422e94206c56509f9083600283a7149a10841068d02879714bc1c881dd036605ec00381df0aae0d34023800506c610841c68a4483bf011c002866705660aec33285250c2a191c33083cb03be10346508ba904b60d1c641440d808e001433482b30576199403185a9172a073c1a38b908797011c002866905660aec3328cfb193a16a40e7834718fd001e0ee81b302f6011c23b8485086a0f2c23f8489069a0f8c097847f0cce12243348005008e0d34292843b081a0f940f7800708ba10f2003c00505760b040038a5b0c3e18ac1448a34887b20f4100443b889a20f427e85b707c510363238525069a001433484890cce11fc15d82c1000e187c31088450c4628c41448e6f07c50fde7378a08800f149402380050cd219941fb80630b52069c0e7840d000e2ed2206c6670cb61b2431d8c7f18b6152432e43f799f6196c03943cb883e)) (q (ReplayFast.packedGroup 6 0x102c283405580aa14dc6a04063808e1b92030c49d00bf118445e405b895601662cf8ee480af0bac07f4053895e0e62025c807008e045c0878825105e014c22c8461118622f4069887b0dca1824173826d04d6090c44288490482050c36d88670d9e0504025839880a7011c029405594c60dbc1ba8dba80a7226c027c6871191013611c82950c4a0a0a025c4af116501261218303050d011e08e880680770c9c1918ee88073007c00b8e8100cd00de34088a2806708ac1eb4031911a0cb4448402f894a3d6a016c4c1061900ae1ba851280530b742cd400d89823822005c325064e131405583e4800f169450a40058c2637c2000c00500021cac15982c1000e0e140b34007800e00340058cf2801b000429380050cce0acc15d8665086218541e781e908c6052c106400b8002001439582b3058217b41354007801a00042ae8527064600143348489058e11fc15d8477058204bc005800716ce2d7c1a888190a962d5c1448b7f04f20192003c00b001a00140008161034e15742938323008e19a433380070a8e154c737855119a631dc64a8cdb19c619440378e3e800f002c0068005000205840d3855d000e05946698c7718a61504026805519b5001e005800d000e00042ae8529008e00140168063005e2e7463b8c9518a600ac014804d0f4e079c671854919b500be000855d0a5200140b081a70a4e0c8c023866909120b1c23f8477025e20642a58185005e31bc6528053189500be017814718d500be02687a7191a015468d402d800a00040b081a70aba335c6418c5f0a96013402a8d0a801b001c1f780010aba0014006805f168e052c01981e916e62ea401680a51a1500b665082bb058215042a6854919f6117462f82890d7601ca006c34d07de19a400083230cce149c1fb800700021574002800d005e00b46418c7f00c615045c880a5190d00b602380010aba003401780070a520014016854119f6018c0c28e7c805b001c002802d000e00042ae8527000a058402386690cce04bc6fc8d0b19fe018c2a180311a3600ac3d5803b0b42358a017c34d07de07745b7400d808e00340178b5b16ae37e45bb402f8aae0d34000855d0aaa001c0028047009e00bc01b8069005600c403182a1190500de3538b4b0af100c65c88df9175900be0038005005b317c6318063014a2e32006c0070002157400280470a920034027802d18be31ac031818500d20a3c3c6855f0ca2312a016c007005a013c023802f03f500b6002802d030a018c5fc402f808e3682006c0010aba15240238b5716fe016c3d38b5e801700041f7814b03d2117c02f40078002002c2bf83ef000e11740f4814b08d9001e000800b000e00143958489058e0acc23f84770cca003419e8244801b00041db800b856600041e78431000a058c39540078002115c22883ce80030014003800b00020fbc0bd80470cca00341d2803114aa1a040f2400d825e003401783510a4a01ac0058047066900be003800d00d6002c0008047006e00e4280804918e6313c017804d178a1e741ef8cc2809300040038047001600340358039076a386c3c38102807332ec62d80310a160e940948336806f001c006806b001600040238037197600c428580ce806f001c0058001008e00143328037189e14c402681ed0f0a1e243bd87570e3a00e41d48b9904b6149466383f5098e05fc3368235122500e6139800d00020fbc0bd8047000a290c02c80f51996294c3158455149d00de023800b000e00041da8e1b0f0e07b4006806b03be157a003c00d064a002c02386690cce04bc0038cbf006200dc685854b09fa1494687804918be013401c4049800e04bc3338669001a0c9401b8d0b0a9613f42928d0f001632fc0188047000a07bc5e88049007301a43548e1b03962fe201bc007001a01ac00083ef0b56175c0038001001a00e462f800502e216ac1f780368073001c000804b197e0e9c5d4800d00d633ec282800b00620fbc0bd8047009a3d843ce8bd10a66320a003c04b001a01ac192800b00020fbc0bd8047000a199c09780630a4206cc13f859506a2152c00383a7174a2eb45c88b8d0a0a088a003c12f001a14841a8800107de05ec0d9806b0016001c0238cbb00720eac6398c4f01ae01343c1404b801a00041f7817b000a0b1415d812f009632fc01c8521036616ac1a88c73040a313c0f38a1a809700340358325001600041f7817b008e199c0978031009633ec29081b304fe16541a88c7f0a52152c62d8cff00a7079c014404b801600c40068001008e1414727873d1c361ac43c380530c82012a029c1790015003600083ef02f6001c0238005196200341c6805319ae018c5ce83a71485014e0038cb1001a00041f7838d02f6011c00283a5148500360058007196200c400083ef02f6011c097851b001a335c28583a5066e1cdc3ca8057034e3c340298cda80af001c6588001001a335c1d2800b0062011c28583370e661dec28d80050cd2199c0978f39002e13f42a1854719c6314c73d8c9480a719a4333854109fa19940e9400d800e01ac658851b00020fbc0bd8047000a19a43338665025e018c2df8b9d19b60e9c0e984fd0a8619ec671400b8016001c006400b800e2d9c000800500162dbc5b98b6300c6012c5a2852b0721012e1928001000a19a4333812f00c6148427e85290a960e445d64039864a) (ReplayFast.packedGroup 6 0x214205cc293106d02c607680ef004e02e47af4091841202c410140198032003c048416587fa1ea202bc4b300ad058e196849908550586195842882b30e7c392415185ce19ca034c49d01a601a20a5c1c903a20b22096c0cb04ea04b436380e0828f15b42ed41078972041c26440098012067a091c009069d040e004885e8203002441f40ff8012206a07ac0090bd1035e004839681ab002410040cf80120402058c009037101fe004807e814b00242ca4097801207d2043c009042d01c60048f6280cf00247a440658012164a02ec0091e5d012e00483b0808f00247254037801213f2013c009004d00c61138206805f1e2c1458174804b002443f85088047138431d401f857a0abc13340178012021c470400d8d0a1a24587400b8d0e2cc2004c00b004a1a24004805d002e0094229889508ce227c22d806709de13e4191802f0c76011c3108665094e00c4664800c802f002402e888900ce207c02580170646008c0818037003e1184446803107e2019426c885b012e01f42018d6c80cb002402e888900ce007c44683f10206118444880310096100c0324067822e012a02ec05d08ca009202ec00908d2040a025c0090fd9011e00f802508ce011c017401f8012011c01b401d86063d42004c01d045a0b7c011801f0232167c4ef80090096047438481468013007c4ef801d0b3e00242c68119045a0b7c2738017023a13642b681591d09007e0058025003a08b416f84ef003e035c789805d1c5a1f9406a405d803a0b7c789800909de0c140cd877f00b900ee1188f12803b007408e87d6803b08c401d84ef003e019c1818e2d003a1f94017c00b01ae009200ec01f09de00ec03383031c5a047418382ab005e13bc27a84f909ce0074004832507da38742e5818e80cf019c273801706320b740ad8df680cf002c012831905c2035a01dc03b001600943bf82e10ada035a01dc21f09ce005c052877e807302b4103402f823a0024191802f064a04643838f1c805f002c0128067005e04743fc402f80ce00241928323016200e46f18dd7005e1fcc1b48d56807300e4033800b001213d427784e7064a005c27c85a90b9a0b84038856d1e2618f418c803b019e0c1c0ad809908d6047400e8438819f13d427384ef0b520b8401c85cd00e23c4c00f803b1c5a061a038c067007213d427385a905c2002427783251d5221bc339403980ce00e41188071107902c6004857f0ba615fc00485d90afe019c27784e7046215cc0588661158502c611880f480cf0c94191838d001611a4012856f0d0a212a01dc225001213d427385d90b360b842d440398012176a017c2350bb100b61b583771a85002e00484cf0059002600580250236002c01283270646002420484a5005e0f142d0811f0e0d002605880cf001200e41188840807302c40058025024602c40058025007213342658e0905760acc18c400981fe052c058800b004a13d427380170646008c26684cb0246024403385a90012382401d807d0fb900ee191803b17520e945cc40ff8162002c01281230fa1019e1168066819f002c2008024816302c43f680b101fe20b40058025081e033c00580250d9a37f42fd809b02a1033e0058025019e37ac451867f08ce227a0a8c325064e17ca07fc00b022a0092058c0ff0161019e00f80671c120acc162800103a9052e00580250996133400f8017004619946f58e09012e0ac403385c31c3903fe005811f004903d6420884d0b0a20d2058c00b004a1a1c233880e8077133c5cf8ba1099a0032005c00b01fe16ec34086850016054407a8325003e008c407881505c2044423480b10fe61eb4339866100e1002e34480f502a200ec192800b01361eb408e803702060e6423484610062224408b806590ee0c8c40f80d31af1002e07a81510076002c1918d73029611a4230811d0061002e01d83e100ca002c6fe877302a212dc264400b81ea002c2fd811d105900c6018888882a300ec34281510ff211a4407415182961a2401d811d111a0fc4234888882970474081414783b60adc18c412985ba3c4a07ac0f5080603fa081c6890d0a227a07fc6890fd903d62e485c509de007c07a82e10b76100c18c83031c5a063c3eb40f58d02100c40a403b87f600ea052c2dd02b6064201dc0a500760356340884c814b00ec34280d5014a15b407a80710d0222b207ac68508d2035201bc689006d029634083ef00761a2405288a281af1a1406ac68111a502e605c80b300cd033e40f885b02822232035c09b00f20312032c0650cca01aa05bc2dd06310196247806501d23822055cad30e69029608e8814812703740754071864a0c8c0388d5506ce01ee1b78d4480e30c941918dcd00563782037c74f0eed012e174805f0b3e213c30d4047808e012a035c495092622e2032c49709262082031c59d1c6d018624e85f51c0d017e174859f0ce1013e1748dca809702fc0e24047881600ee257803a804b011c44d804f00c6009400f80170046012c43d880708fa0b9c26c8099104a10bc43388bd093a1ae40a0875f00c9012e031804b05d638dc217859f022e0bac25980170046024c07f404b80c6017c30388bd08b2230c20885ed0096209403080698e6a1d7c213405f80be018c0af882505a6012c03080f90da21d74403806580c6012c193832308d222ac22c88c30822109419688b30b3a))) (q (q (ReplayFast.packedGroup 6 0xa7a158c68116310a8e3408b06853f0a7c4c240ed81da1afa150c143045637ea14fc9930bee252a03dcd55005601ec6e6429d85ea0bfc54d42958d0227fa147c6810d0a264a144c6890d0225aa143c5b70bb509fe174814c83cf0ba42cf805f058617f40f34229844208a207ac3931c9a03d2037c493065a132403783ac84f317f406a42538dfa0b2c178819504a6205a09dc1390276045213bc90515cd09ce0b487e484e30b4c07d411584e204543a54271822a1a72134c5dd0afe033c070426581821c64717421385be084a12ec38f0791093e2ff860b01a9092e11680b6843b1a2458f41d7896601620ddc57f025d032e0dd80cb12ca1a1c233898a8377048406540e18ea619ba065c9890d122594088824f11ce092c4c689890d122594342898b1052260417080cb12461364116859f00be251c41d83190bda0b4c10e80d312ae0adc368823903ae1c4c13240cb91f20c0412788e701ca26243448965049626344ef897905c21a144c582d700fa050436686d31bfa1bfc37985fb0196166c49a40cb822a01443ff8195013a1c8411b80cb04ba251c11c895701c220ec363820f0d3204e40dd425d85c20344304825b8afe09a40e1c1370385093e4c4868902322592125c6811311087e02f859f0b1e180c06a80090aca174a10ec59f00b238dc25588e70e6a2602109c22d1e2507ee0a18f2083eb148c1a141538ac6019a08ac213022a125c18f832102a6092c25b80e50e4a1d6410e86d703ea07ec4ef88b50636087a125c6850229087e0a0886900b2017c25585ed084622fa0fdc1fb0d0204520fdc153022a1a1446841f5822a1a240a981150d0a22720a9c1fb022a054c08e81f483f707ec36b821d8426045424b80e506420c7c25b846e83f7054c41481fb023a1ff20fdc15313be084c08a8497063e0c8425b80e50e4a1d6418d84230bda017c0fd811d0fed07ee1098141023a1f6a0a9c1fb0426045424b80e506420c7c25b86810e4a228436684591126087c447821d02a618ac43e421f842612ac551804f1116050442c421d8426045424b831f0642039439287590d9a0c6c39a842310ea17b40f441fb8d1204561278115043a231c0fd88990426039418d8321063e1a0c465824b1162128439286cd0e9a1d6410f887901a213642bf886500fa0eba10fc2130942045412d8865009e017c25585ed043e22ea12dc2130942045418d831f00fa36ac1d788bb0afe0962125c11503f6226434188cb049e0874463821301ca0c8418f8aa3095e167445d8399083a127443c85ed0e4a092a127c115043a231c25d84591181087608a821d03f704740fd424b8eb2087a122c0670bb1088e11c82950fa5087e109831b0642034c214421d8d0e226210bc2330415084e1098217103a04743e742178426045434488228427045408b8805022e1a2408c87ea83f7045440241f58d02204a08ac121022a07ec0738115042e07d424e821308ce227210bc1150242116c447415386420c740a9421388a604544498321063a0c7c25d86210ec90456343811483f312f40fc420d8bb217f404b4115822a083423388b4841b119c232845b03ca1a0c46841e587261024252859d0176141c20e8041808238020bdc2f102f5054e0f28152840f0d141a1800f1421080e1a186d90a46107208ac2030d0e119c41881151019080e25f86870d06080c073831b06420c7c24c87250d9a1d6421185ed08ce23446f5815f10d20504413420388ce116c34388be840317d403441fb822620aa0fcc0dd08821d9c370824083eb046c090881c83e713ec34484fb0d021a1459241ef8d1a263a0f6c54507cd04fe17a8195059a04fa0f4c2430901079e0cd821d012e104c38741e5863e0c8439141df87f21ed20d3c68914c905e62cf85d8802f13041fc83ea802b005400b4009802a00220b6c015053d040e00a81028203005408040ff802a03fa07ac01501e9035e00a80d681ab005406a40cf802a033a052c0150149025e00a8096810f00540434071802a01c2033c01500cd019600a806480bb005402e404b802a012a023c015008d00de00a8036804f005401341318ad63c7a00ac01510fe04c209ac1ad062904c600a813102f220e2098c1310fa9005600a8235046620e4098c11f0d12211a097c07d077a050200ac015102204bc3f4868f034e200a097c01510221a0409740158262202c00a83170d0e1fa2098c015062e119c40186890fd104be0908802802b083c3ea8221046205b400a822b0fb2077c09787e9026204d43f1829305321f9c40580db08ce04920efc7e90fbe0bc40b687cd027a02ec3fa41dd8bb615ec2ee403d807a055a0e9c63104960a2a0e8c49d01a6109a0e5c5170a2a10720a5c0010295061617c818480c3034c030402b86e200aa0bbc1ef02ed00861178020800b0b9c002410189c204020e4c2d70ed5071e17f81f281fb0b5c07e41c585ca0f4206bc4c301ad06e625d87ca8013035400441338546093a047c24b0bd500860468446802b0054010808f0e1a08ac099412f85ce04ba0dbc2cf094203e20d9c41100d1069e23381a6835b0394396872f0e421b3c0d68a8c834f1a1c34188ce833f084418a418581ba171a0bec4af0f4905ee108813c825f04d4097826682f321fc08e87d48267169c174813282eb18ac141413f8d3604fa0b6c0e90cca0bac70641678526) (ReplayFast.packedGroup 6 0x1b346fe87c3097e1bcc2fd809b00a21ca4241824101b21a1c59d80b1070209ec13a867d0e4216ac0c98209080600c41d5822702d2176c7768181141502c620c81410da61d3c37f86cd0e2a1f0c03e80e5059a04f452e83ab0162026459b88c50c3e18a4313827d0e42065c0cc81ab065e0eb41f785bb02d102c633e85ab00620574058828082d3089c20785d908e6164419c8066816305ac0b482e7044e199411b81490162009c0d082c903fe070c301805d00ce06920e1c237054e0b9c12d8670837715fc0e141a98d4209343cd80a1021e06a40dd4245821e06ee3438a0483530bd407282cb049a1a1c57c817503522cec228843483472bbc06e8b2682e7001c0878309022e068c0f481bb133a05cc53789ef00fa09141f54173822e11840dd899d021e0c240b989e115221cd4122c6cd1bfa17ec04d81d303c7089c20185bd0b7609120b9c1170376267417a830902e60c4c1c380fc82e7045c0dd899d0376118417a8309044e04f452b81c9046e074c747817300ce100c76d41bb844e15b42cc41a38256001a0bdcf3b09e2187c0b9867d0b5608240d1805d1be104ae35080a1021e089c3438a0502821b3452e8dfd0255028608b8770800f001c0bd869503762a74304839908e211d42018a1f046615b43f286631aee028474341bb954e29a434a8117135a0b3411c82930376113c55c8dab01a61b443898261026e3c8450f41bb954e0a4c11c8abd0c560a0c22a417b8d0e2afc0ee8a1e800f11fc0f1817b14de0b9c3508459029a11a45498a91150e251419681bb142608cc2b687e51aee0c4c00341bb94ea043c4f080dd1b0d05ee23f81e308ba0b3c07282f10422065403e817b037603442bf84470a7d06ee236845c82f711fc0f1845d0376065416782f102f60a5c072810f028228143668dfd0e4209d4379446d832a084407882f108d906ee56381bb09071a1c57c445d8906084408b89b305ce1dc40a68469139225144ce82330ada1f946bb8006837706ec06841e388fe117453a811713461a1c54a80e5052608e416582f1021e27840ba8a93089e2a4439a86cd0d9e37f4390872f0bf6078c18a445d849a11fc1788211032a117408781170c1a1252231c0e708c5125608b84628913043c4f94485822e26da23fc47f0802121453781e90d4112162448687090a07a4248c10f13dd12260ca8211059e050409783f70d0e1b342bf81371bfa071c2fd85ab013612240f48f21144d122656e82e708061eec70e440188021a1c54a840300fe284a200c2f104221002242c10f1409120e08b89a288ff045c343847f13a1120602a89c888ff100c03f899c88ef043c4f0446f84661f92236c9b308bb0b3409e83f7026e1172231c13f136d11764298f210f35115608789ea889b045c0a089c087d303741f44447846e121a0d4c4a100fa2a3436887130d4a0a4c11c8261035204f2220c2d30eaa17d438d443d963610ee3aa875f00c1067614c8a5c80ef067403b443994fe01f44e042018822080221acadd01a62cda0e8c7550ebe0742218c5630ba909560ca825487a70f4c120442d8bee01a2052c0d50149108625f8330883f180c033441b8db219d42ee4175847205d2207c22705ce19cc70e86110c06025c03385db0a8e00c2206c2330d25059e3158166880b07ac33e4401832a03f21fbc07d0c8605021fac39908e211d471140fd894201f407e813c827f08441498239027d0fae25089c680eb01d4726419f859a0bc40cf43e98c5603aa1f2ca77028226e21f1c2ff102d0776201807f8ada08cc2ed85dd03ba165c04386630bfa01fc0c743e1810603121ebc681163d0f563428b1c87a71b7c3e486ca87a323940a08920870b06841c243cb8346040a1e4c2bd0d8507a630481e8878724143108aea877b0bbc17989f0876f1a243408a82828f089c0a343b58d1223c21d8c68111fd0ebe34288fc875708842dc86e2874b1a243428a80873f1a2448d439b8d0225321cbc68112b90e463428926870b0c2473941478b76051c11380ad07090a56344829487171a044e2438783263c6a1c2c4030dcd0dfe05685bb0dcd0d9e170859a86c71a04476435782820fc456943539dee0d121a8c3f109910d3e2c78603068f100c06a85d8868b050403e81c084ab0b642c2814100fa1b3436985110e421bfc12a4179880605e213cc3f1123905e602f82c304f205e21a1c3f112e90c5e1f88316867b0bfc30b433b8106175a19cc05d06b5087e1ff821e84e7088413941e789b2079a15cc0bf019504062758100835b0b5c0d640b1857202c219bc2e90b3e19e2198c30106ae130c6fe87c30212026c2168da30b5613dc225432f86620cbc08a433594e226d2192c685138506961cd81a4807f056c01f8056863f1a044ba40bf88a202fa150c681122502fe18f822d05be0cd418c8119056e0ccc05f859f00be13642c783b90542180c06a845706490cd618f84b705be08b419981d7017e167c22c8319056e1e7c3c089cf0d0a2614475831712950cce22c828e864f106c41488cc864b016402f858d07da145c1ae85728647387433884ab05490c866ba818e863f131c22c8218863b25a446f894f12c6088c49f431b898e07ca18bc49701550c363408ad0860f1a0458840a58bb617642b180a481930b8c06442c792a20fc44a942c5892e12444de42b387260fec1f1429f8be2)) (q (ReplayFast.packedGroup 6 0xecc01b85e70bc6013c23985ed0bb2045c028807300f20054343805d00aa001a039c79b018a0f7c06b8535052201cc6e483a91ad5014605e808900a2038c14540bd83b2076c0a281af09a9022e2cf84ab017a0cdc307808a81af130c22540bd8956180419b408b8012035454f4051835e0a3200acb2113822ba458a879b00a22b32005c08d095e0592003c11713a1001600a82e7085e0014545811d000e29fa002c10f002a00140f4811d00160bec22c82e7029a022c5018b2d07d22cba045c015000a07a408e800b05f61164173814d000e27ec58d83e91629002e574800715e1001608e810f0016022c559800515d22c844fd8623161a12fc17c8015022e27040a086cd1bfa1f0c2fd867d013616ac01cc4030f7600e2045c00b000a2ba459089fb0c462c3408b89c105ae065425f82f9002a0b9c0a086cd1bfa1f0c20185fb0cfa026c2d581eb0f760d4a002c00b13f62c845868117138210e400a8005162a0b5c18084bf05ce050436686d31bfa1f0c37f85fb0136022c5598227061205ea045cdfd0bf6026c18084bf0ec2039c00a81950e42100c0e186110c0603541f380d7069a2c6c3108411087d00e620180ad081d00c605681e2804b089c2dd8038802b005401280310b3a102c2068a12806304740128a7f000e2a2a012c015004a00c4030c59d095e10742fe8aa30b46102c05d8ef501aa022c09885d280630474566800715b1009600a8461021e005408e8025095e018c2ce840b033a10742f68031081a28f403080bd154e02e455c40bd8c1a04fc51940619332118c4d64031802a0094257859d083a17b421782ab055a018c205807f053626742058a5714b21cd424e80d308221b443ae81611de9009600a811d004a2c545868117138236ac06986d10eba126408e846916061164196842508222c6a012c02505a2047400383bd15e22cb41498239022e273424e86dd039204d2012c11d004a28f40ee8014804b005408e800703ba294200ac11d0d5604742da811d021e0094018801513f62ba4590804d032500c600a8025006216742058061044e02f2030c015022e18343438af9027e2afa018c1a100622cc4501804d08a22cba00ac10f004a00540308b21157e089c0958b310b3a102c05ec4ab083a17643078601012d01863438015156600941848227015a3c6c2de82af0795005603080e5004a0b4425580bd164208442008b31081602ec1c980790116215409e81150e5e00540cf821701b102f601280610d0e0bfc4fd80df0b3a12ac05d80bd022a060451e41158492105a06fc0df161902760ca82d1068a0fdc2fd85830272027c04e811481bf12fc44b819501ca0b4422686cd1bfa1f0c39085fb047a08ec04f809d01be19f42d785ad03d604ec1fb40df8c42064a030c1170f65009608e802480a308e422040258b6a043c16880250f36045c306805116422c544fd89c115d217d406982fb097e08e4311826308821c4421c87c30e422c3433e81950b3a102c2d58ab3044e1762028c025022e1dc43438af9166e02e400585ed02f900962da810f004a045c0288b15156627ec4e08227097e1cd451e80df0d99014634389d1140a2cdc55f8435097e12741138a190d9a037c52e4025821e045c30682ff00a212bc2ce840b085e107415682ab076604cc5908b1513f6270425f8061163628f411985dd051618e40124061893a10ec030841100f21d6412e8724826718340ca82d104221a1c4e88b370e6a1b3436986cf01761c8437f872f00f204cc18a4051822e01440058b21162a2c344e085f51b56034c368875d02c6115c581400b8062002a076c4c301da0052028c1a300a22c8458a89c1087210f20d1c9cd16622cb41008b2e83432ba40188af0833b089c257859d0816168c106841c8333100c14340df860237f43e185fb01363c4425480de832f037427482408327114458d418187fa3bd40b28155041600520b9c7050f8d05a611b8d84827b1b3c12980f681b30674513403f85d612cc73f803e8163001c028822f080601762cf805f0bb216dc2d9805d0e5102862cf822f069e017a028c0070b3e08bc02880918586017c2fe834680ab2be405c8b3680a3001c050804f0956017c2f6859f06aa1284126822f0f021a1c21a8b37165206dc19686d10eba10aa003c00702e600c4028805507ea29ba02ac055044e124430480d1090e165c15a82bd048e019c04b85df0409015602a822702821b346fe85fb013602c406c885301a2121c2cb82b5057a091c04840d981620154790813708b2050436986ff0d9a37f403e80d904822b6c18981bf01a103661fa8ac6816301540a086cd1bfa17ec04d86f3016228cc22c87ee81630fd40584055822e0fd44d9405182e600c4028847714ea0a4c0ba863480a3001c018817300a20154149848880ab015408789d680ab089c3f2816b049a3c840aa856d04e611a45428055021e2802028c00702e600c402884a100fa2a3436686d11bfa1d7437985fb01360364149846115e6034c22c8af508d210445a181a281b3128403e8a8d0d9a37f417a824d027a02c451982390482072452c844f14ad02c679083ab02aa11642b6827308d22a1402a81a280a300c40b9800700a20a4c2424051849a045c4ce822704e63c842b687e502aa05ac2348a85090100c6350800702e606a412280a101ca0b3411382f30282) (ReplayFast.packedGroup 6 0x54c03484030c3e240c21b810f004a0a740368b0915ca024c4fb406d896a0fc409984c9033a276a034c0e315c61b346fe810f048227d2027c403022e005402580990d1226f426d89bb08d226e419683f1128a07a44da810f132e03746c5404b8d1201a422f801500d212ac027806d074a045c19284b5133604cc006840b0956013c1d28133001a167420e86010c1e10bc15780bb068e03541ac80b50ba607b40254133892e0d5a036c46100d3005408b806d095e167420e85ed0266025c192841100d104ce00a806100db005408b806d012e10441928133074a017c2f6806980d2029a099c06d022e0c9407280970822003416284b50d0a2b3c06981d31b55025e3428b1680db11a408b82c5002a01b40bc84b5028e1b3c3ba84c907de025c1198f2100fe15b4206813507c1025e51b83f1147101b608b82c5002a12d421b89b1137626f44dc83f1065a104426487750eb61094211825f04ae100c0bc802500da267c0aa89a719660f8a012c5bb004a02b453940738dfa04da00ac689098e07cc23084c703e6058423480730276058420584c703e6005411385bb00a202b429d8097027211ec067808e802b045c0a6814f076e131c09d824d02c2043c14a84b5017a0c0400a86cd0da637f437f8109013604cc0ca840b03e6031403c817f1e4206ec2064133898e08cc0bf4015822e05341db84c703e604ec0b0840b092e2a3403c8165046615b4099819f0bfe005409a4165898e05fa09bc137079e1ce40de413b898e07cc09d846102c904ee26381f302c20c342058117029a043c14a841100d217b42fb813b02fd058608b814d098e07cc18381d902c205041db81fb02fd05863678775022e053424b84c703e612d40b041d9822e053418681d902ca131c0edc46103e5076624b80e5096a104439a80d303a71b3436886cf0eba1dd40e0c4251dfe13220b0c4c907e211a40b041bf882210b20cec7730eea37f43678241033906862fb8726833702342d086b30341037e056819b08063c6c2dd80de834311a4039406b8f6e1efc6fe86a5021201ac13840df8612037c7908143034106de2d0870300e505e61178178835f0b4c36e41ab85ae0fda06fc22706fd02be21b83c280e7102c039409d815e027205fc437017d035e05480d6810b093406f4077810a01da0d4c2e90f3d069e13c891e834b0fec35741a384720eec12041a18342067a018c1d30061051e0a38a7b0e6a29aa0a3c141028e2c240698ac883433c842b6833a833f08cc062419d866a2b920a2c34312fd0126024801d028a09aa0c9c193115d0666439895281df0b9407780011e0d03be17282430ede03bc6f986bd004d064e08c890682a70b9c304867308e619c4331835b02a50606173859a82f716ec1fd8393013607dc06540ef81de0e120bbc3d112ed059634482b082c70b5c0e08a8c82c31a2415140978c1617fc04b8138829b1a241c5406785ce0d2c03380d0828f0b5c24b80f8828b15443a2413f8bfe093c09c413b8ada00541198aed0bb616ac1e940df817e037c08e80ca817f037c09d811d011602fc09f811908b21a144758927073a116425c849302821b3c3ba84571202132209fc11d08b20eba09dc0df0276047422c813d8d0a25f209dc11d13be0cca09cc5d90bb6158c0324133881615b4206819900c9037e0458133027204ec34489f9161612e41eb82e70c12136423e80990ce211a453e89bf162615fc06f8b0082771a241ea813988b21a2409c813308a2131c09d813d03e602840da413d934200340da84b908061a1445286cd0d9e0cc43ba8351160904ee08b81b482731a24045868513f904ce09981390d12014c1eb4139826604e4348868f09b62cfa09cc133163a1a2c26d8b1e8267116409941358642176a099c4db063504c61fd8ef481c70f9457f40d789860ff41af40bd817a1a2454c811d125502f6058808b017a035c08e84d90426092c15c82ed08c21a044f68aa907d22aea06bc68101c6035c08e893a81af035c08e80d100a615fc23480d90972245449880df125d035e08c89af08fa11640f480d713562694095c30107d1038e4f689d908fa03444148053096e26542bf89e913ce01f4037846913c9036649d88291265035e4d78829135102f634080b1017a136406b40bd81621184058808b01b202f406b84b905ce182433980d1095e15fc23481a70d122abc4d38aad1556037e03e806f87e201ba06cc0b108fa035e3448ab6817b1a244f140b181620474342893881631a143448ab48117043c0458689022224b2045c10f01161a24088893e814f1a14567409d898a05c40bb82b28117043c0454091878609da045c08b022206d2045c1110d12022c17f809109b20a22048c0e512360a2416b819509b6182404c80d112c211a44b1857f00fa257c1f8832d075a1d343a887210e02070a045c111021a237a044c6210c56256a039c08d0b4225b4010405d84720bdc40b83cc80ab12fc17e819505a205043668dfd0f861c842fd8237047a08ec145861f0cfa16bc2d681eb013901462018146802b102c2b6840d019e198a003c235000d002e16a85f70936002c20880a6801717dc1bc4007800e08cc51e400784663a64002c0050b3e002c08e800701420012003c005045e167c0488015000e28f200ac00701622942003c00500be08bc201859f0bba15a417483230116)))) (q (q (q (ReplayFast.packedGroup 6 0x11e086800d010a011c3cd804d0d0e28140ba8af8808f02d42228031007e011c00680ed1479011e18482eb0966057c71b82a50766147402380370bce0a2a05ac00d04290216006848a809b00345748b21009a27ea018c11b023202140188087014e02c623e808a8157022c053c00d01431a0c4b3408b801a2642043c00d1291021608c821880ff00344c8806d8132260a033c1ef00b9012600688fb131e06144ac4031821a00c4341804880c3039c16a82390776041202ec00d12cd002e24d841103420e840054049801a012408d89368093046c0068991001a00c447d80e70d0e263c0af8e3700e211143028591124a01244ac80dd0c560a4c02e4049801a01b448740318232003408d8966801b00c4024800d098e086403384d900a611f41cf845908d2032c34484b50092035c00689610266257a018c0310092018414a80f301150186024800d098e0a2410c806709b2014c0f4847d0132029c22c80cb02a6187c0304067809200c40068689127d018617c800d01410126018807f05c2018401480bf009207a41cc80d10c12054c23c848707920ad412380670632135c2a785cf10dd01260248061006200a4045810880c30124018800d022223ba024c07f13be00c40068061013200a404280bd02320bf402481e909b2054c234861f1206028446e82c7010e2462050c24101ba1b6c07586cf02ed021e25c84c9020e1dd406e819880930184014807f006202fc04c84c70092087c235404980c201fc01481190176277c0588031017e021400680d902821b346fe824100921a144ad404985c2090c024406180fe00c400686851296018408c8031001a245c006803100fe277c4a188db0d0a252c25c813308d2250203fc07f001a0a3c014808505ba00c423080a10622064c04583b1017a0bf404382310ada00ec1cb846901ba03ac083861f07de02d409f8662810f0034150407f806200341cd406d82de021c146403180fe03d4071803100c612b405584b700d900c601880e3001a131c20340f5801a038c0da40ed9c6e16441758221020605ac2b3818a81c700c41b3807e81b300341c840bb801a2752058c00d0279024e110809280ff01fc058800d012e00c411281110b360abc05d8119001a0d8c1d880a10e6a1b341808dfd04de16ec04d8dac8163003414740938ada105203fc00d051101be2b585bb03f90056149801480d3069407a406180be17f4161859f045a018415b81a901aa024a018c031021a01a40188111001a131c10c867701ae039403780ab0e6a034c36686d10d9e1d743ba8689096e258404b8411038101be00684c708c20862034c07f001a131c03189df0b3a05f406b821904b217b405581b3012d00c603f800d098e12dc0718069043200c425680ab00db38dc2bf800d098e0864234805700f21a244b0806f12bd00c60188069823201fc058882901c6003425b806911aa23d447b831708d223ca034c0b101c6003425b807f0cd601a449888d901b20c5c234892e80d30034058809705fa01fc058882901c6003425b806d01da01a447283e911b901a641482d3024e2554486806907a615b42d5858c824f0c5c430846912a101a617e892112aa065403440ed91c6254c430897680db003407180b100fe20a4170883b0076083c07688d704260c0c1938127124201b423481a6824f039c0ca8055024e06aa076c00d121502c608c800d00fe038c058810901da032c25b81350d0a25f44758985062e1cd44b986cd07fe108209ac00d00fe038c058810901da114406540ed823203b2084c00d075d03b6170800d021203b434288eb130a21844ad40ed86063c4c11680ec8213016c00682fd02121a14493895b032a0b440344109860603b6073800d0d0a25f440488eb00aa249a071c00d096e01fc263806313be16740be8219076a09642f686050bfa0c0405580d703661cd406586cd1bfa042404d80d507b9035e0068aa0815700343448962814f0034344894e80ff02ac053807e816b0034340814480ff0034147807f012f1164065407f816a0034144828f06c60b4c33b809707620bf407380bb014206fc06988610e6a10441cb86cd0da20c0c10987610eba11a4494842500fe06541b2872102d2218a05dc00d08c20a3a05ac4b7001a0a3c33b836309921dd4367873508c20282055c00d02220a22053c00d02320a22050c00d0d02261a04bc00d0d0224ea049c231082501fe006831e80db12d4055406981ce068a030c2df045a0c6201cc23905f2065a018c00d1c85005616586ea801b04743448031098e07cc00a83d5001a12bc33280bb0726035c076400d802a00c426381f3001a029c04280ad0b7600e2006c685002a00c41ea8451006212dc08b89c3001a00541ea8097062e115c4cd40318d1201840348051061200c2034c01508b20f5a030c459002a01b4030806880db1a2400a8069010a2ac458582ff021e27e40738117137e100c0bc8acb14fa065416881410d9a1c8411c8ae700fe28ea034c6810439013e15689dc809707c41424015823a1a2400a804b09b6013c04c8117120612d404b8325082201a405083a480d3039404c809709b6003417382d700fa050436986cf0d4a1bfc3ba84c900d219cc23884751c4602c417f819503860aa2034c1410da21d7436680e50bda0562027c117002a012c027868909b207a404c84db08d2) (ReplayFast.packedGroup 6 0x17ec379823f013e04b413e84051ac9026600280b08097001406c8147010e046405a80b101ca0b4400289df024e0b843bf8145032a1b540a04015802a001410c4015800a01740a3806d016a005402584d90132014c06880b101b211a40848945024e025405d857f00d60cb41898d67025e08840a24015800a017403680b5000a03c40618087002a017c13f85ed0172042200ac00501b20bbc00a80c588c20422061c00509b2011404c805308d20424093809501762514035832d1ad102a625d80a9019502fe3dc86fd05b219bc21981bc80471394011403f894a0e4c01f40bb824e01f405a40ad9b7a370c1b48d3e8153044422c810f08a6086203dc0bb0d0604ca03bc59f0586017c2fe800901aa10c2016c687027500ae03b807b005600b2052c44906f6138a046c3db065101fe6e48d6b074e370203bc07b00ee0dcc1b28d4e80ef351c1b68dce802b0a4c11c81af093a07240d6801480cb129c0a8404581ae001406c4021844a08c405f401f894a3bd2005c5190a3e1772001c005023a07cc00182e3077e08bc20183c10149000e08e800503e6000c0038117023a037c227800a8007047400180eb01da045c05d84a101c6001403081070bee1cd406986d100ca1d74214841101c2040a001c1b7000608bc046811707fa115c08e80c501060082001c22f011a0ff41c98077018602a40228077011a08bc061800308be02a41718005067e048c0138469072a3a8a001c08d045e0b8c03f80030086007c0ea4003823a01dc04680c3015202b417180030246009c133810f079e1c0c08a830f029501fe03b808d045e030c1fe80a9072601161e28473008a01fa061c3fd018901fe7518026804300842d08702804302b40a98021022e0f3c22b800b0286019a032c06500fe047434180c281d7045c08e8083000a038622c81f28187001409a81f3000a11a4230808f065a041203fc11d01da01fc083832d01d20474002846903e501fe08e800503b5019603f80650656047400280ef05e607cc07a80e10c3e03dc08680c301fe040406e846101d60412061c40b0186176207bc40b0c62033c061813881c3001408e80ef022e04cc16784590202020c2308105093a104407c86cd0da237f43ae8241084e038408640f5800a054c06b811d01de045c09982cf01ea1b6c3678a0d01ee123c03c885681eb16ac00284bf023a03bc08b8133059e0bcc22c810101060904230810d020a127420880f90d9a1b443e1875d0cfa109c30f80e18bda2a22032c0650b56047408b81550aee1b5c3e086cd0f860b6c251800503e6102c25f83010cfa187c070840d02fd03862bf85bf01c1019608e8117065605542bb86cd1bfa00140f9840b02361a0c2fd809b01ea04e406180650a9e0f9a07ac6310c5e03d20aac6830175046e2bb86cd1bfa047400281f308d2102c34185fb01363c9c1f3810302ae0904146811a81eb040c120811a80ff043c08e80f5000a01fa0a9c08d0b42102c1e3400d801a1eca003c00d000d00160068004829b00344004147801a25620a2c00d126d04f60068ac0827700345a04135801a2cca099c00d13a5049e006897a82370034574410d801a2bea084c00d1305041e0068b14820b003459c4103801a2c6a080c00d167903d600689fa81e7003447d40ef801a2c8a076c00d161903a60068b0281c7003456640d9801a249206bc00d152d02fe0068a1e817b003452f40bb801a270205ac00d11d102c6006890e814300344c74093801a281a047c00d165502160068b2880d700344b84061801a047c59140378cce19a401b404b801a259c4ac8293129100ce2b68032807b358c01e83ce8017003404189c11636043c025800d000a27ec0f984bd033611840068b0d16462b3458a84110bee034c072800b03a1012e0068083021e27ec55982fd000a2c8c56689c105a6039458d8a7f032a01ac574823901ba18ac19e806103721c5c025406b801a020c53f89c1159a001458d810f13f62acc17e81f3097a2c8c25182d301ca001c2018255161a019c2b6806b04d1020e0068093023e0014042868313a6023c006800515be0bd459e8b390e6a1b346fe826f0136297c2018f21033e020c206409388c20212047c10f140d0216042811f03e50216006811f000901fe00687bc80db00c4065845902360862033c00d1479015e0068687165101360068967124a084449b403182320034018811b014100c6018811b011500c60268031023619ac0584031801a00c408d8067011500c602680310cd61994086805700fe01b412180ef038901b6006804d02360434024806c80ff013408d803101d21de4024807e80e318c4047404d823600e2023c67f0d0e290201fc4c1091900e60068949023200fc3418038807f00340268031007200fc0238b0d001a024c51e4047801a1db4006849f15d228f4110856d021a16ec4fd83010c56011a026c031007e00341be8a3c808f037411c85d50afe1fc43db8dfd0e2a041426e8284807f00e433581f2807300340188047010a00e401f8afb02ce110a01fc00d06fa297a01cc00d008e00c402680b5021a00fc03885630176275c0068039146502ee2b18228810b04340068b23008e00c44fd808515d202ec01f80710ac600e6006862b02ea00e4429815d0442062205dc00d164602d602381e7006102160068b23009b011c018810100e1)) (q (ReplayFast.packedGroup 6 0x1de03b808b1a5101de04d8d9100b2363a034c2c105760202031c0631b16025c695406380ee018c0348d8880bb01740478dc300b23712047c06500c6371a045cd2d00be34aa033c08b00ce35f40318d7e80cf022c04780591af500be0338099005e01646c5407780ee349a008c5bb0021026e03180651b25017669f8d3d00be350202dc05d0136016c0348d34813734cc0318dae802b00540984093809a0114103408b813e3482043c087011601a40318dd2811f019402f8d20811b198430c40738c7e02bc00340679a56349c0338d2c800308ac0c780010321007e4388f188007007c00140719c3e000a021c043000500e601c800280df0994001406d83ca000a00bc017000501860ef800280af3bbc00140558182000a028cdeb0005013622d8002808b114c001403f823e000a016c465000500ae0908002804b044c0014021899a000a00ac4a50005004e2338002801b132c0014007800e00346ad80671abd003601780691bdd00260018393094a004c1a0800d16fa2dfc004400d80060e4c252800d1a0a341c004400d80060e4c1fc84a500b233d467b8009811a00fa003cddd1a9601646ed4005899e000e0108003005600140038014800b001400a400788b2100c2b6846f1e42118423480508007012400a804d00060184026801500aa116401640038012013400a8061022e000c006814f03e6116401280a1002a000c022804d08b2009409e81950806023c049800700da015c0388469013602cc23085fb0db601cc1364025800e01bc012406d88c2013409a80150806045c006808f0126001c097806d014501c622c80150806000c0228117001a023c0268093000e015c234802508c204f4036847b00e204e203bc05b1a510016002811d03e500a601480770d0e2582014c0a712fe00a44be40a780ee1a0c4b040a181ae084409e405d9b6234dc02e8db4813f348c02f8d1e813b027c04e806900ce350204fcdbd1a7e00bc6e3409d9a7601646df40999b2601a46c6409780ba363a003c11f000d01ee03d8de51ab201746ec40858dd209b4438857280f701ec6e880631a9101ee0348084801b0084006802900f50036010800c811f043c00a406b80d628fa045cd4b00b6354a043cddb1bce01746ad40859aa2016c6ac4053883e014a028c15700a1020e310862b146901f66ae8ded00c637a203cc23500ef048400a406d820a12740ca85ab049e071c23486cd0df6050407d813500f204dc136406b8d062982017c375005d01a61b9802e80cf0dc4017406586de00ba031c36d005d017e1b5802e80bb0da4017405b86ca00ba02cc377005d015e1fd813e80870e24021403980c600e202ac31101050096201802480a701940264049822e012201bc03702d901461e7801c8087116c33a403d853224f2000c001008606c41bd803c806700cc017404d800a0052025c089019500ee01d89930d0e25aa01dc67f0d0625a2019c0ad1e7e34ec1b68dba80571a0c033400b80163c7a00ec38d005600ba00ac015003a086200ac459002a00c601880ca805f00cc017895f005e00cc08f80e88067048408e806a805f00cc01740399bd610242ce818302fa129c26080688067119c019402f8d0e00ba019c683011e00a402b402f92e6047c04240298cd6119c00481e9000a116406580390029008608e801d8232005600e80150142008433f808b05c200ec05840218cfe002200ec219002b00540888021002a00a400e82e90616167c70e8471021600cc05840298156084c00ec01d00520df40584029802a0444010c02900b9007600a801d024e04440a280d900ba013401080298d060022010c021055a10bc341808a80430c2c0ca80a901b60a2c0ae861f019e00842d5809d07f615b42e9402185fe05cc33e401d802a02d41ce814505fe04440174015803a049c07980b5024a0084014804b01b2084c00a404b811603940a68015060607a402a80868053008409280b5003a049c2508029041e08b406c807d032a16140b14029816a007409381250042118408480f3060200a4789814708b20fa4065402981ca0b7c16e80d904aa021a010c125003a049c05a814500420c14419808b0052086c04380d91cba0312017c1e100ba049c06c804d025e0654053857f01fa022c0688086803b049400e80b513be11840458087021206fc04b401d8096051409280f3016a0b74029808b00a20c0c0948243042600ec10780d9032a0fec02c86db0bf6026c00e84f1005e033c0b88a6707e6187202cc4a30d9e02fc063857f00f20e0c1e34051824a051c02882310161014609280f305ba02dc15a8251021204ac04b404b824a07841828021016e049405a805103c2008407980870b36012c15782ad060a12fc1808dfd0f8617ec04d828b095236b2028c0f3016a051c0288dfd0bf609040bd4051810e012e36687350189012608c806c8013002400a808b009201440f9404981de02f4343813b08de3c842b68d7708d2023c20184d300550056004811d011500260028147002a012c0eb822d00b602d40848009010e088c03b80a08013001402d810900be167c02c822d03ae04444ef82e109b2163c30180490632032c15b800901aa0ee41ae83ec809700144ef8127028e0364025824d030204640a280b5012a02ec08882f7032a039416b80f3013208c425f81410d9a37f43e187210482) (ReplayFast.packedGroup 4 0x354402c8de4804f004c00e802f013a055c1b0854f000e0a3413d834900e5008e022804d000600fc024802b003e0084006801313961ec4019802300521ba402d869f010a09b42f680268053004c773402780c600cc026801300f6388430a8ea5010e1794066827b00520e8c03a80268053004c0a4804f06920242011c013011a0a7c03d401f80a201b404a40038c8e00b40108045009a0014001801f02ae00a401185450f62003c01a803f005600ea01ac0510396014c20e815b0ae617340c340238052000c0168045009a001400f81570056008400686470072153c011803515ae18ec15f867309e600dc1ec85d30bb61ad40e780468053000c0168045009a001400f8093005600fc0188029008a191c5478039805a024c0384029803e055c06587b10a8a006432d828d0c8e0224323803b007201fc014403980a600f200fc01f003a00cc32a864f00f6196c043401f83ea19d402e4003804200940158005008a00fc018802d009a00e40018061002e007c0088e0112220172001c1570072000c1e780470f62003c4884047831a011a001ce930006168453383610f62153c038c09d0c9e001a01ec647063a0a5c01e401f8c8e007401980710caa007c03d405d80ba196432a807c80e3191c00e80330caa193c2b4807b1c42021a029c05300e1))) (q (q (ReplayFast.packedGroup 3 0x104424e80e7097a07e44ad828d057e187c0348ecd087e12343b1838f0e45001e01f80450f620d842a78009000e01141b0854f02ae004c146804a801301140ab804d0026000410383cf007e01bc00780cb0f620294004818d051a020a000c013009a000c01f80490056007c011800f0032299c2d08027002a2444000806a804f012401f80230032299c2d0800f009a000c015801f002600bc013829f04da0f3c0e680330052016a017c0131da21864438801d01923aa2013c07b122200ba011c045009a000c01f80490056032c00f80130046009c51783cf0082174c1368e31006b0a7c017c07d005e019402f8d58805f) (ReplayFast.packedGroup 2 0x256c4a58f0709b609b4276804e8017004c0128003005625a40268007002a003c005841b0022018200ac003002600ac4b480070bb6005c021800f80b60c4c019400d9c3a015c32d804e8013004c101804303ea251401a4007800601340228007003600fc0188025001a00840658157069a004c4c288fd11d6)) (q (ReplayFast.packedGroup 1 0x3742e6800d12b500060018013004a23f40108045006223ac00580cb009a001c0008009001e173402a400d801a00ea007c3cf130a01dc03380dd01a6) (ReplayFast.packedGroup 0 0xb4002803f000e000c00980450196002c03c8025004223f40008063003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27759 : (runProg 6 (evenMask 217) (s27759,get4 s27759 0) p27759).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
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
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h63 h64 h76 h80 h103 h108 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27759 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4029 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1193,Z5272,Z1193,Z1193⟩,⟨(R u120 (R u103 Z2064 103) 120),(R Z6224 u74 74),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,Z2978⟩,⟨⟨(R Z269 u8 8),Z4476,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨(R u109 Z2321 109),Z6474,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z724,(R (R Z4784 u8 8) u20 20),Z724,Z724⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5711,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z6662,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3534⟩,⟨⟨Z1019,(R Z4883 u8 8),Z1019,Z1019⟩,⟨Z1850,Z6030,Z1850,Z1850⟩,⟨Z2743,(R Z7285 u74 74),Z2743,Z2743⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4156,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1234 120),(R Z5338 u20 20),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2156,(R Z6274 u75 75),Z2156,Z2156⟩,(R u63 Z3005 63)⟩,⟨⟨(R Z321 u8 8),Z4547,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5522,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2338 45),(R Z6516 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3328⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4806 u8 8),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5744,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),(R (R Z6756 u68 68) u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3589⟩,⟨⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1934,Z6072,Z1934,Z1934⟩,⟨(R u120 Z2776 120),Z7540,(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4280 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1278,(R Z5371 u20 20),Z1278,Z1278⟩,⟨(R Z2211 u44 44),Z6382,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3049⟩,⟨⟨Z395,Z4675,Z395,Z395⟩,⟨(R u93 Z1495 93),Z5579,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6554,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3417⟩,⟨⟨(R Z907 u20 20),(R Z4828 u8 8),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,⟨(R u113 Z2602 113),(R (R Z6833 u68 68) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3644⟩,⟨⟨Z1119,Z5143,Z1119,Z1119⟩,⟨Z1969,Z6122,Z1969,Z1969⟩,⟨(R u120 Z2869 120),(R Z7695 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4334,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R Z5415 u20 20),Z1328,Z1328⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6434,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,(R u108 Z3092 108)⟩,⟨⟨(R Z536 u12 12),(R Z4758 u8 8),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),Z5650,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3467⟩,⟨⟨(R Z959 u20 20),(R Z4850 u8 8),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1815,(R Z5990 u68 68),Z1815,Z1815⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6876 u68 68),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3716⟩,⟨⟨Z1148,Z5217,Z1148,Z1148⟩,⟨(R u103 Z2023 103),(R Z6186 u74 74),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u49 Z2895 49),Z7770,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z3997 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4037 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1198,(R Z5313 u20 20),Z1198,Z1198⟩,⟨(R u120 Z2070 120),(R Z6242 u75 75),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2985⟩,⟨⟨Z285,Z4516,Z285,Z285⟩,⟨(R Z1408 u92 92),Z5474,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2325 109),Z6482,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z4789 u8 8) u20 20),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5718,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6674,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3546⟩,⟨⟨(R Z1037 u92 92),(R Z4889 u8 8),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u108 Z1858 108),Z6046,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2756 u56 56),(R Z7353 u75 75),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3795⟩⟩,⟨⟨⟨Z35,Z4197,Z35,Z35⟩,⟨Z1239,(R Z5352 u20 20),Z1239,Z1239⟩,⟨Z2161,(R Z6284 u75 75),Z2161,Z2161⟩,(R u63 Z3017 63)⟩,⟨⟨(R u103 Z333 103),Z4568,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5530,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2360 109),(R Z6524 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4811 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5780,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R (R Z6770 u68 68) u75 75),Z2575,Z2575⟩,Z3596⟩,⟨⟨Z1096,Z5108,Z1096,Z1096⟩,⟨Z1940,Z6084,Z1940,Z1940⟩,⟨Z2785,Z7544,Z2785,Z2785⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4296 u20 20),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1292 93),(R Z5379 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2223 108),Z6402,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3054⟩,⟨⟨(R u1 Z408 1),Z4700,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1499 93),Z5599,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6562,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3427⟩,⟨⟨Z923,(R Z4833 u8 8),Z923,Z923⟩,⟨Z1762,(R Z5960 u68 68),Z1762,Z1762⟩,⟨(R u113 Z2612 113),(R Z6845 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3651⟩,⟨⟨Z1128,Z5152,Z1128,Z1128⟩,⟨Z1974,Z6138,Z1974,Z1974⟩,⟨(R u120 Z2876 120),(R Z7710 u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3885⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4359,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1355 u92 92),Z5426,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6442,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4763 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z5658,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6610,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩,⟨⟨Z968,(R Z4856 u8 8),Z968,Z968⟩,⟨Z1822,(R Z5998 u68 68),Z1822,Z1822⟩,⟨(R u120 Z2667 120),(R Z6982 u92 92),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3733⟩,⟨⟨Z1156,Z5228,Z1156,Z1156⟩,⟨(R u103 Z2027 103),(R Z6196 u74 74),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2933 113),Z7784,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,(R Z5318 u20 20),Z1203,Z1203⟩,⟨(R u45 Z2084 45),(R (R Z6252 u75 75) u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2990⟩,⟨⟨Z295,Z4528,Z295,Z295⟩,⟨(R Z1412 u75 75),Z5489,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u45 Z2330 45),(R Z6496 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4796 u8 8) u20 20),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1606,Z5723,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6681,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3563⟩,⟨⟨(R (R Z1041 u68 68) u92 92),(R Z4896 u8 8),(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨(R Z1894 u39 39),Z6056,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2762 120),(R Z7364 u75 75),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3809⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4243,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1245 120),(R Z5357 u20 20),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2176 108),Z6354,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3029⟩,⟨⟨Z347,Z4603,Z347,Z347⟩,⟨(R u93 Z1487 93),Z5536,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),Z6536,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4817 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1730,Z5808,Z1730,Z1730⟩,⟨(R u49 Z2579 49),(R Z6809 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3620⟩,⟨⟨Z1107,Z5116,Z1107,Z1107⟩,⟨Z1950,Z6092,Z1950,Z1950⟩,⟨(R (R Z2810 u39 39) u56 56),Z7644,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4314,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1310,(R Z5385 u20 20),Z1310,Z1310⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6414,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3061⟩,⟨⟨Z466,Z4723,Z466,Z466⟩,⟨(R u29 Z1505 29),Z5606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),Z6578,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3454⟩,⟨⟨Z927,(R Z4839 u8 8),Z927,Z927⟩,⟨(R Z1788 u39 39),(R (R Z5968 u68 68) u75 75),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2616 113),(R Z6853 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3679⟩,⟨⟨Z1139,Z5184,Z1139,Z1139⟩,⟨(R u103 Z2008 103),Z6152,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2885 120),Z7738,(R u120 Z2885 120),(R u120 Z2885 120)⟩,(R Z3980 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4388,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5443,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u109 Z2313 109),Z6454,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z671,(R Z4773 u8 8),Z671,Z671⟩,⟨(R u29 Z1555 29),Z5675,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6618,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z979,(R Z4863 u8 8),Z979,Z979⟩,⟨Z1830,(R Z6010 u68 68),Z1830,Z1830⟩,⟨Z2674,Z7087,Z2674,Z2674⟩,Z3756⟩,⟨⟨Z1167,Z5249,Z1167,Z1167⟩,⟨Z2041,(R Z6204 u74 74),Z2041,Z2041⟩,⟨Z2958,Z7810,Z2958,Z2958⟩,(R Z4010 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4133,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5330 u20 20),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R Z6260 u75 75),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2995⟩,⟨⟨Z299,Z4535,Z299,Z299⟩,⟨Z1426,Z5510,Z1426,Z1426⟩,⟨(R u45 Z2334 45),(R Z6504 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3320⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4801 u8 8),(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R (R Z1654 u92 92) u128 128),Z5736,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),Z6694,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3575⟩,⟨⟨(R u29 Z1051 29),Z5068,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6064,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 Z2772 120),Z7504,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4270 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),(R Z5364 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z6368,Z2205,Z2205⟩,Z3041⟩,⟨⟨(R u80 Z387 80),Z4616,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u93 Z1491 93),Z5567,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2386 45),Z6546,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3382⟩,⟨⟨Z900,(R Z4823 u8 8),Z900,Z900⟩,⟨Z1736,Z5845,Z1736,Z1736⟩,⟨(R u49 Z2589 49),(R Z6823 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3637⟩,⟨⟨Z1114,Z5138,Z1114,Z1114⟩,⟨Z1962,(R Z6106 u75 75),Z1962,Z1962⟩,⟨(R u120 Z2820 120),Z7680,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4327,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,(R Z5403 u20 20),Z1321,Z1321⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6426,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,(R u64 Z3070 64)⟩,⟨⟨Z524,(R Z4754 u8 8),Z524,Z524⟩,⟨(R u29 Z1509 29),Z5620,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2494 49),Z6586,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3460⟩,⟨⟨Z933,(R Z4844 u8 8),Z933,Z933⟩,⟨(R u103 Z1798 103),(R Z5982 u68 68),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6860 u68 68),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3707⟩,⟨⟨Z1144,Z5208,Z1144,Z1144⟩,⟨(R u103 Z2015 103),(R (R Z6172 u74 74) u75 75),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z7745,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,(R Z3990 u8 8)⟩⟩,⟨⟨⟨Z247,Z4451,Z247,Z247⟩,⟨Z1369,Z5455,Z1369,Z1369⟩,⟨(R u109 Z2317 109),Z6462,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨(R Z694 u16 16),(R Z4778 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z5699,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6654,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3506⟩,⟨⟨Z985,(R Z4870 u8 8),Z985,Z985⟩,⟨Z1845,(R Z6018 u68 68),Z1845,Z1845⟩,⟨(R Z2705 u61 61),(R Z7249 u74 74),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3763⟩,⟨⟨Z1180,Z5262,Z1180,Z1180⟩,⟨(R u103 Z2058 103),(R Z6216 u74 74),(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2970,(R Z4016 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4030 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1195,Z5280,Z1195,Z1195⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z6226 u74 74),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,Z2979⟩,⟨⟨(R Z270 u8 8),Z4492,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1383,Z5462,Z1383,Z1383⟩,⟨(R u109 Z2322 109),Z6476,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z741,(R (R Z4785 u8 8) u20 20),Z741,Z741⟩,⟨(R u93 Z1580 93),Z5712,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6664,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3536⟩,⟨⟨Z1022,(R Z4884 u8 8),Z1022,Z1022⟩,⟨(R u108 Z1852 108),(R Z6034 u74 74),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2753,(R Z7312 u75 75),Z2753,Z2753⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4171,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5342 u20 20),Z1235,Z1235⟩,⟨(R Z2157 u44 44),(R Z6276 u75 75),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u63 Z3006 63)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4548,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),Z5523,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2339 45),(R Z6518 u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3333⟩,⟨⟨(R u80 Z823 80),(R Z4807 u8 8),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5745,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6758 u68 68) u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3591⟩,⟨⟨(R u93 Z1083 93),Z5097,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1935,Z6078,Z1935,Z1935⟩,⟨Z2777,Z7541,Z2777,Z2777⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4288 u20 20),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1281 93),(R Z5373 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2212 u44 44),Z6386,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3050 u127 127)⟩,⟨⟨(R u80 Z399 80),Z4676,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1496 93),Z5588,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3418⟩,⟨⟨Z920,(R Z4829 u8 8),Z920,Z920⟩,⟨Z1759,(R Z5954 u68 68),Z1759,Z1759⟩,⟨(R u113 Z2603 113),(R Z6839 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3645⟩,⟨⟨Z1120,Z5145,Z1120,Z1120⟩,⟨Z1971,Z6130,Z1971,Z1971⟩,⟨(R u120 Z2870 120),(R Z7697 u92 92),(R u120 Z2870 120),(R u120 Z2870 120)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4336,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1330,Z5418,Z1330,Z1330⟩,⟨(R u108 Z2285 108),Z6436,(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z618,(R Z4759 u8 8),Z618,Z618⟩,⟨(R u93 Z1531 93),Z5653,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6596,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3488⟩,⟨⟨(R Z960 u20 20),(R Z4852 u8 8),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1818,(R Z5992 u68 68),Z1818,Z1818⟩,⟨(R u120 Z2659 120),Z6951,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3718⟩,⟨⟨Z1151,Z5224,Z1151,Z1151⟩,⟨(R u103 Z2024 103),(R (R Z6190 u74 74) u92 92),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2921 113),Z7771,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4038 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1199,(R Z5314 u20 20),Z1199,Z1199⟩,⟨(R u120 Z2072 120),(R Z6244 u75 75),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2987⟩,⟨⟨Z286,Z4519,Z286,Z286⟩,⟨(R (R Z1409 u75 75) u92 92),Z5476,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u109 Z2326 109),Z6486,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z776 u75 75),(R (R Z4790 u8 8) u20 20),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u93 Z1591 93),Z5719,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6676,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3547⟩,⟨⟨(R Z1038 u68 68),(R Z4891 u8 8),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u108 Z1861 108),Z6050,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2757 u56 56),(R Z7354 u75 75),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1240 120),(R Z5353 u20 20),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2162 u44 44),(R Z6286 u75 75),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u103 Z335 103),Z4572,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1484 93),Z5532,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2361 109),(R Z6526 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4813 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5781,Z1712,Z1712⟩,⟨(R u49 Z2576 49),(R (R Z6771 u68 68) u75 75),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3613⟩,⟨⟨Z1099,Z5109,Z1099,Z1099⟩,⟨Z1943,Z6086,Z1943,Z1943⟩,⟨Z2787,Z7559,Z2787,Z2787⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4304 u20 20),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1293 93),(R Z5380 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2241 u75 75),(R Z6408 u92 92),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3056⟩,⟨⟨(R u1 Z420 1),Z4703,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1501 29),Z5602,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6564,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3430⟩,⟨⟨Z924,(R Z4835 u8 8),Z924,Z924⟩,⟨Z1763,(R (R Z5962 u68 68) u74 74),Z1763,Z1763⟩,⟨(R u113 Z2613 113),(R Z6846 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3661⟩,⟨⟨Z1132,Z5158,Z1132,Z1132⟩,⟨Z1975,Z6140,Z1975,Z1975⟩,⟨(R u120 Z2878 120),(R Z7725 u92 92),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3886⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4384,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5432,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2289 108),Z6444,(R u108 Z2289 108),(R u108 Z2289 108)⟩,Z3158⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4765 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),Z5660,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2511 113),Z6612,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨Z969,(R Z4857 u8 8),Z969,Z969⟩,⟨Z1824,(R Z6000 u68 68),Z1824,Z1824⟩,⟨(R u120 Z2671 120),(R Z6990 u92 92),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3735⟩,⟨⟨Z1158,Z5230,Z1158,Z1158⟩,⟨(R u103 Z2028 103),(R Z6198 u74 74),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2942,Z7789,Z2942,Z2942⟩,(R Z4007 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4043 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5322 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2090 45),(R Z6254 u75 75),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2991⟩,⟨⟨Z296,Z4531,Z296,Z296⟩,⟨Z1414,Z5494,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z6498 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3317⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4797 u8 8) u20 20),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u64 Z1624 64),Z5732,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),Z6682,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3566⟩,⟨⟨Z1042,(R Z4901 u8 8),Z1042,Z1042⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6058 u92 92),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u120 Z2763 120),(R Z7371 u75 75),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4254 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1246 120),(R Z5358 u20 20),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2179,(R Z6358 u92 92),Z2179,Z2179⟩,Z3033⟩,⟨⟨(R u80 Z381 80),Z4604,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2365 109),Z6537,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3372⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4819 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5809,Z1733,Z1733⟩,⟨(R u49 Z2586 49),(R Z6819 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3632⟩,⟨⟨Z1108,Z5122,Z1108,Z1108⟩,⟨Z1951,Z6094,Z1951,Z1951⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7646,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4315,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1315,(R Z5387 u20 20),Z1315,Z1315⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6416,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,(R u64 Z3063 64)⟩,⟨⟨Z478,Z4724,Z478,Z478⟩,⟨(R u29 Z1506 29),Z5608,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2491 49),Z6580,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3455⟩,⟨⟨Z930,(R Z4840 u8 8),Z930,Z930⟩,⟨Z1789,(R Z5974 u68 68),Z1789,Z1789⟩,⟨(R u113 Z2617 113),(R Z6854 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3689⟩,⟨⟨Z1140,Z5185,Z1140,Z1140⟩,⟨(R u103 Z2009 103),Z6154,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R (R u120 Z2887 120) u128 128),Z7739,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(R Z3981 u8 8)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4401,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨(R u109 Z2314 109),Z6456,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z688,(R Z4774 u8 8),Z688,Z688⟩,⟨(R u29 Z1556 29),Z5688,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3501⟩,⟨⟨Z980,(R Z4865 u8 8),Z980,Z980⟩,⟨Z1831,(R Z6012 u68 68),Z1831,Z1831⟩,⟨Z2678,Z7129,Z2678,Z2678⟩,Z3758⟩,⟨⟨Z1170,Z5253,Z1170,Z1170⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z6210 u74 74),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2959,Z7835,Z2959,Z2959⟩,(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1229,(R Z5331 u20 20),Z1229,Z1229⟩,⟨(R u109 Z2128 109),(R Z6262 u75 75),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2996⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨(R (R Z1434 u12 12) u20 20),Z5512,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2335 45),(R Z6510 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4802 u8 8),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5738,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6696,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3581⟩,⟨⟨(R u93 Z1070 93),(R Z5078 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),Z6066,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2773 120),(R Z7514 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4274 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1260 29),(R Z5367 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2208,Z6370,Z2208,Z2208⟩,(R Z3046 u127 127)⟩,⟨⟨(R u80 Z388 80),Z4655,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1492 93),Z5570,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6548,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3384⟩,⟨⟨Z901,(R Z4824 u8 8),Z901,Z901⟩,⟨Z1737,Z5854,Z1737,Z1737⟩,⟨(R u49 Z2590 49),(R (R Z6829 u68 68) u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3639⟩,⟨⟨Z1116,Z5139,Z1116,Z1116⟩,⟨Z1963,Z6114,Z1963,Z1963⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z7688 u92 92),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4328,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R Z5405 u20 20),Z1322,Z1322⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6428,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3080⟩,⟨⟨Z525,(R Z4755 u8 8),Z525,Z525⟩,⟨(R u29 Z1510 29),Z5638,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2497 49),Z6588,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3462⟩,⟨⟨Z934,(R Z4846 u8 8),Z934,Z934⟩,⟨Z1800,(R Z5984 u68 68),Z1800,Z1800⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6861 u68 68),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3708⟩,⟨⟨Z1145,Z5211,Z1145,Z1145⟩,⟨(R u103 Z2016 103),(R Z6178 u74 74),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R u120 Z2891 120) u128 128),Z7746,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,(R Z3991 u8 8)⟩⟩,⟨⟨⟨Z255,Z4452,Z255,Z255⟩,⟨Z1370,Z5457,Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6464,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨(R Z695 u16 16),(R Z4779 u8 8),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5700,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),Z6656,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3527⟩,⟨⟨Z986,(R Z4871 u8 8),Z986,Z986⟩,⟨(R u108 Z1846 108),(R Z6020 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2708 113),(R Z7257 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3765⟩,⟨⟨Z1181,Z5263,Z1181,Z1181⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z6218 u74 74),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,Z2972,(R Z4021 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4031 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1196,Z5304,Z1196,Z1196⟩,⟨(R u120 Z2068 120),(R Z6228 u74 74),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2983⟩,⟨⟨Z276,Z4496,Z276,Z276⟩,⟨Z1386,Z5464,Z1386,Z1386⟩,⟨(R u109 Z2323 109),Z6478,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨(R Z745 u16 16),(R (R Z4786 u8 8) u20 20),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1581 93),Z5714,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),Z6666,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3540⟩,⟨⟨Z1028,(R Z4886 u8 8),Z1028,Z1028⟩,⟨(R u108 Z1855 108),(R Z6036 u74 74),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2754,(R Z7323 u75 75),Z2754,Z2754⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4172,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1236 120),(R Z5343 u20 20),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2158 u44 44),(R Z6278 u75 75),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3009⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4553,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1470 29),Z5526,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),(R Z6520 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨(R u80 Z827 80),(R Z4808 u8 8),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5750,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3594⟩,⟨⟨(R u93 Z1088 93),Z5103,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z6080,Z1936,Z1936⟩,⟨Z2778,Z7542,Z2778,Z2778⟩,Z3848⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4292 u20 20),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1286 93),(R Z5375 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2217 108),Z6390,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z402 u68 68),Z4697,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u93 Z1497 93),Z5592,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6558,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3422⟩,⟨⟨Z921,(R Z4831 u8 8),Z921,Z921⟩,⟨Z1760,(R Z5956 u68 68),Z1760,Z1760⟩,⟨(R u113 Z2604 113),(R Z6840 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3647⟩,⟨⟨Z1121,Z5146,Z1121,Z1121⟩,⟨Z1972,Z6132,Z1972,Z1972⟩,⟨(R u120 Z2872 120),(R Z7699 u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3881⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4351,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1332,Z5420,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6438,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4761 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),Z5654,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6606,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3489⟩,⟨⟨Z962,(R Z4853 u8 8),Z962,Z962⟩,⟨Z1819,(R Z5994 u68 68),Z1819,Z1819⟩,⟨(R u120 Z2660 120),(R Z6971 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3719⟩,⟨⟨Z1154,Z5225,Z1154,Z1154⟩,⟨(R u103 Z2025 103),(R (R Z6192 u74 74) u92 92),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2927 113),Z7773,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4001 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4039 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1200,(R Z5316 u20 20),Z1200,Z1200⟩,⟨(R u120 Z2075 120),(R Z6246 u75 75),(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z2988⟩,⟨⟨Z289,Z4520,Z289,Z289⟩,⟨(R (R Z1410 u75 75) u92 92),Z5478,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 Z2328 109),Z6488,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u64 Z3277 64)⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z4792 u8 8) u20 20),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1593 93),Z5720,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z6678,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3550⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R Z4892 u8 8),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1867 u68 68),Z6052,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2758 u56 56),(R Z7356 u75 75),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4212,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 Z1242 120),(R Z5354 u20 20),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2164 108),(R Z6288 u75 75),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3023⟩,⟨⟨(R u103 Z336 103),Z4584,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1485 93),Z5533,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2362 109),(R Z6528 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3355⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4815 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1723,Z5797,Z1723,Z1723⟩,⟨(R u49 Z2577 49),(R (R Z6773 u68 68) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3614⟩,⟨⟨Z1101,Z5110,Z1101,Z1101⟩,⟨Z1947,Z6088,Z1947,Z1947⟩,⟨(R u63 Z2802 63),Z7625,(R u63 Z2802 63),(R u63 Z2802 63)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4308 u20 20),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1307,(R Z5383 u20 20),Z1307,Z1307⟩,⟨(R u108 Z2270 108),Z6410,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u64 Z3057 64)⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4704,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u29 Z1502 29),Z5603,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6570,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,Z3451⟩,⟨⟨Z925,(R Z4836 u8 8),Z925,Z925⟩,⟨Z1765,(R (R Z5964 u68 68) u74 74),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R Z6848 u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩,⟨⟨Z1133,Z5160,Z1133,Z1133⟩,⟨Z1976,Z6146,Z1976,Z1976⟩,⟨(R u120 Z2879 120),Z7733,(R u120 Z2879 120),(R u120 Z2879 120)⟩,(R Z3978 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z4385,(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5434,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2299 45),(R Z6450 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4766 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5661,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6614,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z970,(R Z4859 u8 8),Z970,Z970⟩,⟨Z1825,(R Z6006 u68 68),Z1825,Z1825⟩,⟨(R u120 Z2672 120),Z6993,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3737⟩,⟨⟨Z1160,Z5233,Z1160,Z1160⟩,⟨(R u103 Z2029 103),(R Z6200 u74 74),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,Z7805,Z2946,Z2946⟩,(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4044 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5327 u20 20),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2110 109),(R Z6256 u75 75),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2993⟩,⟨⟨Z297,Z4532,Z297,Z297⟩,⟨Z1417,Z5500,Z1417,Z1417⟩,⟨(R u45 Z2332 45),(R Z6500 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩,⟨⟨(R u80 Z812 80),(R Z4799 u8 8),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1627 u16 16),Z5733,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),Z6684,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3572⟩,⟨⟨(R u29 Z1044 29),Z5059,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),(R Z6060 u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2764 120),(R Z7390 u75 75),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4256 u20 20),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u120 Z1247 120),(R Z5360 u20 20),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R Z2187 u74 74),Z6362,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3034⟩,⟨⟨Z382,Z4611,Z382,Z382⟩,⟨(R u93 Z1489 93),Z5539,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2383 45),Z6538,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4820 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1734,Z5814,Z1734,Z1734⟩,⟨(R u49 Z2587 49),(R Z6820 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3633⟩,⟨⟨Z1111,Z5127,Z1111,Z1111⟩,⟨Z1956,Z6096,Z1956,Z1956⟩,⟨(R u120 Z2817 120),Z7652,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4316,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R Z5388 u20 20),Z1316,Z1316⟩,⟨(R u108 Z2276 108),Z6418,(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z480 u12 12),(R Z4751 u8 8),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1507 29),Z5611,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),Z6582,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3456⟩,⟨⟨Z931,(R Z4842 u8 8),Z931,Z931⟩,⟨(R Z1791 u39 39),(R Z5978 u68 68),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2626,(R Z6857 u68 68),Z2626,Z2626⟩,Z3690⟩,⟨⟨Z1142,(R Z5194 u20 20),Z1142,Z1142⟩,⟨(R u103 Z2010 103),Z6156,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R u120 Z2888 120) u128 128),Z7742,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,(R (R Z3986 u8 8) u20 20)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4427,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1363,Z5449,Z1363,Z1363⟩,⟨(R u109 Z2315 109),Z6458,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z689,(R Z4775 u8 8),Z689,Z689⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5693,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z6622,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3503⟩,⟨⟨Z983,(R Z4866 u8 8),Z983,Z983⟩,⟨Z1834,(R Z6014 u68 68),Z1834,Z1834⟩,⟨(R u49 Z2682 49),Z7165,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩,⟨⟨Z1172,Z5258,Z1172,Z1172⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),(R Z6212 u74 74),(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2962,Z7844,Z2962,Z2962⟩,(R Z4014 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4147,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u120 Z1231 120),(R Z5334 u20 20),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2133,(R Z6270 u75 75),Z2133,Z2133⟩,Z2998⟩,⟨⟨Z314,Z4543,Z314,Z314⟩,⟨(R (R Z1437 u12 12) u20 20),Z5516,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2336 45),(R Z6512 u92 92),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4803 u8 8),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5740,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6704,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3585⟩,⟨⟨(R u93 Z1076 93),(R Z5083 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R u120 Z2774 120),Z7523,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4276 u20 20),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1261 29),(R Z5368 u20 20),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2209,Z6372,Z2209,Z2209⟩,(R Z3047 u127 127)⟩,⟨⟨(R u80 Z393 80),Z4656,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u93 Z1493 93),Z5572,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2395 45),Z6550,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3385⟩,⟨⟨(R Z904 u20 20),(R Z4826 u8 8),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1749,Z5855,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R Z6830 u68 68) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3641⟩,⟨⟨Z1117,Z5141,Z1117,Z1117⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u103 Z2832 103),(R Z7689 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4332,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,(R Z5409 u20 20),Z1323,Z1323⟩,⟨(R u108 Z2282 108),Z6430,(R u108 Z2282 108),(R u108 Z2282 108)⟩,(R u108 Z3081 108)⟩,⟨⟨Z531,(R Z4756 u8 8),Z531,Z531⟩,⟨(R u93 Z1527 93),Z5644,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2498 49),Z6590,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3463⟩,⟨⟨Z936,(R Z4847 u8 8),Z936,Z936⟩,⟨(R u103 Z1808 103),(R (R Z5986 u68 68) u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2652 u20 20),(R Z6871 u68 68),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3710⟩,⟨⟨Z1146,Z5212,Z1146,Z1146⟩,⟨(R u103 Z2021 103),(R Z6182 u74 74),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u120 Z2892 120) u128 128),Z7757,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,(R Z3992 u8 8)⟩⟩,⟨⟨⟨Z267,Z4471,Z267,Z267⟩,⟨Z1376,Z5458,Z1376,Z1376⟩,⟨(R u109 Z2319 109),Z6470,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z696,(R Z4781 u8 8),Z696,Z696⟩,⟨(R u29 Z1567 29),Z5705,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6658,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3528⟩,⟨⟨Z988,(R Z4873 u8 8),Z988,Z988⟩,⟨Z1847,(R Z6022 u68 68),Z1847,Z1847⟩,⟨Z2731,(R Z7259 u74 74),Z2731,Z2731⟩,Z3767⟩,⟨⟨Z1184,Z5265,Z1184,Z1184⟩,⟨(R u103 Z2060 103),(R Z6220 u74 74),(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z2973,(R Z4023 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4032 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1197,Z5305,Z1197,Z1197⟩,⟨Z2069,(R Z6238 u75 75),Z2069,Z2069⟩,Z2984⟩,⟨⟨Z277,Z4504,Z277,Z277⟩,⟨(R (R Z1407 u75 75) u92 92),Z5468,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u109 Z2324 109),Z6480,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z4788 u8 8) u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5715,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),Z6668,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3545⟩,⟨⟨(R (R Z1036 u68 68) u92 92),(R Z4887 u8 8),(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨Z1856,(R Z6038 u75 75),Z1856,Z1856⟩,⟨(R Z2755 u56 56),(R (R Z7343 u75 75) u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4179,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u120 Z1237 120),(R Z5347 u20 20),(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨(R Z2159 u44 44),(R Z6280 u75 75),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3012 63)⟩,⟨⟨(R u103 Z330 103),Z4556,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1477 29),Z5527,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),(R Z6522 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4810 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R (R Z6769 u68 68) u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1937,Z6082,Z1937,Z1937⟩,⟨Z2780,Z7543,Z2780,Z2780⟩,Z3849⟩⟩,⟨⟨⟨Z88,(R Z4294 u20 20),Z88,Z88⟩,⟨(R u93 Z1287 93),(R Z5377 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2220 108),Z6394,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3052⟩,⟨⟨Z406,Z4699,Z406,Z406⟩,⟨(R u93 Z1498 93),Z5593,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2435,Z6560,Z2435,Z2435⟩,Z3424⟩,⟨⟨Z922,(R Z4832 u8 8),Z922,Z922⟩,⟨Z1761,(R Z5958 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2605 113),(R Z6842 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3649⟩,⟨⟨Z1122,Z5148,Z1122,Z1122⟩,⟨Z1973,Z6134,Z1973,Z1973⟩,⟨(R u120 Z2873 120),(R Z7706 u92 92),(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3884⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4352,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5422,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6440,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4762 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z5657,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2509 113),Z6608,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨Z967,(R Z4854 u8 8),Z967,Z967⟩,⟨Z1821,(R Z5996 u68 68),Z1821,Z1821⟩,⟨(R u120 Z2661 120),Z6972,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3724⟩,⟨⟨Z1155,Z5226,Z1155,Z1155⟩,⟨(R u103 Z2026 103),(R Z6194 u74 74),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2928 113),Z7774,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4040 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z5317 u20 20),Z1201,Z1201⟩,⟨(R u120 Z2076 120),(R Z6248 u75 75),(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z2989⟩,⟨⟨Z294,Z4527,Z294,Z294⟩,⟨(R (R Z1411 u75 75) u92 92),Z5479,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨Z2329,(R Z6494 u92 92),Z2329,Z2329⟩,(R u64 Z3280 64)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z4794 u8 8) u20 20),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1604 u127 127),Z5722,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2530 49),Z6680,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3555⟩,⟨⟨(R (R Z1040 u68 68) u92 92),(R Z4895 u8 8),(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R Z2760 u56 56),(R Z7362 u75 75),(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4236,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1243 120),(R Z5356 u20 20),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u108 Z2173 108),Z6350,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3028⟩,⟨⟨(R u103 Z346 103),Z4602,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1486 93),Z5535,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z6534,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4816 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5802,Z1729,Z1729⟩,⟨(R u49 Z2578 49),(R Z6798 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3615⟩,⟨⟨Z1106,Z5113,Z1106,Z1106⟩,⟨Z1949,Z6090,Z1949,Z1949⟩,⟨(R u63 Z2805 63),Z7643,(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4313,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1309,(R Z5384 u20 20),Z1309,Z1309⟩,⟨(R u108 Z2271 108),Z6412,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u64 Z3059 64)⟩,⟨⟨Z465,Z4722,Z465,Z465⟩,⟨(R u29 Z1503 29),Z5605,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6572,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3452⟩,⟨⟨Z926,(R Z4838 u8 8),Z926,Z926⟩,⟨(R Z1787 u39 39),(R (R Z5966 u68 68) u75 75),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2615 113),(R Z6850 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3675⟩,⟨⟨Z1134,Z5176,Z1134,Z1134⟩,⟨(R u103 Z2004 103),Z6150,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2882 120),Z7735,(R u120 Z2882 120),(R u120 Z2882 120)⟩,(R Z3979 u8 8)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z4387,(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1358 u74 74),Z5438,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6452 u92 92),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R Z3183 u61 61)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4771 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5667,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),Z6616,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨Z971,(R Z4861 u8 8),Z971,Z971⟩,⟨Z1828,(R Z6008 u68 68),Z1828,Z1828⟩,⟨(R u120 Z2673 120),Z7029,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3741⟩,⟨⟨Z1165,Z5242,Z1165,Z1165⟩,⟨Z2030,(R Z6202 u74 74),Z2030,Z2030⟩,⟨Z2953,Z7806,Z2953,Z2953⟩,(R Z4009 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5328 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R Z6258 u75 75),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2994⟩,⟨⟨Z298,Z4533,Z298,Z298⟩,⟨Z1420,Z5501,Z1420,Z1420⟩,⟨(R u45 Z2333 45),(R Z6502 u92 92),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3319⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4800 u8 8),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u80 Z1640 80),Z5735,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2550 113),Z6692,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3574⟩,⟨⟨(R u29 Z1050 29),Z5062,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6062,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 Z2771 120),Z7493,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4258 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,(R Z5363 u20 20),Z1254,Z1254⟩,⟨Z2189,Z6366,Z2189,Z2189⟩,Z3035⟩,⟨⟨Z383,Z4612,Z383,Z383⟩,⟨(R u93 Z1490 93),Z5540,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6540,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3375⟩,⟨⟨Z883,(R Z4821 u8 8),Z883,Z883⟩,⟨Z1735,Z5844,Z1735,Z1735⟩,⟨(R u49 Z2588 49),(R Z6821 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨Z1112,Z5133,Z1112,Z1112⟩,⟨Z1961,(R Z6102 u74 74),Z1961,Z1961⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7654,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4319,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1317,(R Z5398 u20 20),Z1317,Z1317⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6420,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3067⟩,⟨⟨(R Z483 u12 12),(R (R Z4752 u8 8) u20 20),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1508 29),Z5614,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2493 49),Z6584,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3458⟩,⟨⟨Z932,(R Z4843 u8 8),Z932,Z932⟩,⟨(R u103 Z1796 103),(R Z5980 u68 68),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2628,(R Z6858 u68 68),Z2628,Z2628⟩,Z3691⟩,⟨⟨Z1143,(R Z5203 u20 20),Z1143,Z1143⟩,⟨(R u103 Z2013 103),Z6162,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2889 120),Z7743,(R u120 Z2889 120),(R u120 Z2889 120)⟩,(R (R Z3988 u8 8) u20 20)⟩⟩,⟨⟨⟨Z244,Z4428,Z244,Z244⟩,⟨Z1368,Z5454,Z1368,Z1368⟩,⟨(R u109 Z2316 109),Z6460,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z692 u16 16),(R Z4777 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1564 29),Z5696,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6624,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3505⟩,⟨⟨Z984,(R Z4869 u8 8),Z984,Z984⟩,⟨Z1837,(R Z6016 u68 68),Z1837,Z1837⟩,⟨(R u49 Z2687 49),(R Z7207 u74 74),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3761⟩,⟨⟨Z1179,Z5259,Z1179,Z1179⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z6214 u74 74),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2965,Z7846,Z2965,Z2965⟩,(R Z4015 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1232,(R Z5335 u20 20),Z1232,Z1232⟩,⟨Z2136,(R Z6272 u75 75),Z2136,Z2136⟩,Z2999⟩,⟨⟨Z317,Z4544,Z317,Z317⟩,⟨(R (R Z1438 u12 12) u20 20),Z5521,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2337 45),(R Z6514 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3326⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4804 u8 8),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5741,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),(R (R Z6755 u68 68) u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3586⟩,⟨⟨(R u93 Z1077 93),Z5091,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,Z6070,Z1925,Z1925⟩,⟨(R u120 Z2775 120),Z7531,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4278 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1267 29),(R Z5370 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2210 u44 44),Z6378,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R Z3048 u127 127)⟩,⟨⟨(R u80 Z394 80),Z4663,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1494 93),Z5578,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6552,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3413⟩,⟨⟨(R Z906 u20 20),(R Z4827 u8 8),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1751,Z5860,Z1751,Z1751⟩,⟨Z2600,(R (R Z6831 u68 68) u92 92),Z2600,Z2600⟩,Z3642⟩,⟨⟨Z1118,Z5142,Z1118,Z1118⟩,⟨Z1967,Z6120,Z1967,Z1967⟩,⟨(R u120 Z2867 120),(R Z7691 u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4333,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R Z5410 u20 20),Z1327,Z1327⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6432,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,(R u108 Z3086 108)⟩,⟨⟨(R Z533 u12 12),(R Z4757 u8 8),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1528 93),Z5645,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨(R Z957 u20 20),(R Z4849 u8 8),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z5988 u68 68) u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6872 u68 68),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3715⟩,⟨⟨Z1147,Z5213,Z1147,Z1147⟩,⟨(R u103 Z2022 103),(R Z6184 u74 74),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2893,Z7761,Z2893,Z2893⟩,(R Z3994 u8 8)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z4472,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1380,Z5459,Z1380,Z1380⟩,⟨(R u109 Z2320 109),Z6472,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨(R Z722 u74 74),(R Z4782 u8 8),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5708,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z6660,Z2522,Z2522⟩,Z3531⟩,⟨⟨Z1016,(R Z4874 u8 8),Z1016,Z1016⟩,⟨(R u108 Z1849 108),(R Z6024 u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2734,(R Z7266 u74 74),Z2734,Z2734⟩,Z3773⟩,⟨⟨Z1192,Z5266,Z1192,Z1192⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z6222 u74 74),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,Z2976,(R Z4025 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27759 ok27759)
