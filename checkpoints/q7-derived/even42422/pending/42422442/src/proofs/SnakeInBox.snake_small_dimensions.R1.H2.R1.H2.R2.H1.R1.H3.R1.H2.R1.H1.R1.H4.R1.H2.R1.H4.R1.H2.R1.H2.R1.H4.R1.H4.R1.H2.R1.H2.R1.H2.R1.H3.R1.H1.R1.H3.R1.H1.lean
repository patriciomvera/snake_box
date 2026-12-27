import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38922 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114783927) (lf 127552879132686) (lf 57349)) (node (lf 1677893641) (lf 7084333429808762830864) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 112163071557696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007691) (lf 1130512368188047382) (lf 1007691) (lf 1007691))) (node (node (lf 9740205143287027277828) (lf 3326211) (lf 140747555733526) (lf 9740205143287027277828)) (node (lf 1315106070263595045) (lf 94568200896536) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1153027620096901296) (lf 109962840309806) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1594336947366314084) (lf 1130537658700693552) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 87420906365063) (lf 3473729) (lf 129754184122416) (lf 87420906365063)) (node (lf 34637770711055) (lf 7895981168451274506268) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 139651399532616) (lf 1679437) (lf 1679437)) (node (lf 16175145161) (lf 17181139072) (lf 16175145161) (lf 16175145161))) (node (node (lf 46732801155093) (lf 3408255) (lf 9445831958406169002064) (lf 46732801155093)) (node (lf 64325255864357) (lf 8855247890182446678046) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 1130517865075179532) (lf 16174948557) (lf 16174948557)) (node (lf 62129722499121) (lf 130851011411976) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 2483101701) (lf 16443580601) (lf 8560081965106489327636) (lf 2483101701)) (node (lf 253979) (lf 100065222246416) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 1736788) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 1130512369127571492) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 2885804043) (lf 3326223) (lf 9076689887159191650340) (lf 2885804043)) (node (lf 1324114368627269638) (lf 7379562404179991855128) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026937276964864197) (lf 9371810779537410097204) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 7852564549) (lf 1130538758749208632) (lf 7852564549) (lf 7852564549))) (node (node (lf 1140973581) (lf 3457357) (lf 114361557975096) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 7527091322972686172188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 130852286586990) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 76974940848136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626117) (lf 5829873768000938803216) (lf 8781713156148537688168) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 7896107270340352737310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132505178546321) (lf 1130493675953225742) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 8707529812508821061644) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 13221666949) (lf 115457138711704186634747966) (lf 140747421515796) (lf 13221666949)) (node (lf 2080563215) (lf 116557896908816) (lf 2080563215) (lf 2080563215)) (node (lf 4362592311) (lf 100067101294636) (lf 4362592311) (lf 4362592311)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 9445615762534310641702) (lf 81000834017446539126980612)) (node (lf 11745452171) (lf 86871887822876) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 116560447045686) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1130517868967493702) (lf 7986815079) (lf 7986815079))) (node (node (lf 5435957257) (lf 3539297) (lf 127556503011396) (lf 5435957257)) (node (lf 11215908654132681342992) (lf 9371846795140289593372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040730767) (lf 1130512367248523272) (lf 16040730767) (lf 16040730767)) (node (lf 13503584177088541573222) (lf 8707538817509052563464) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 30238650327059) (lf 6641539514444890226704) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669479) (lf 98967589650476) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1130533258372415502) (lf 117112149942421) (lf 117112149942421)) (node (lf 1990771) (lf 107761535320076) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 17249067233) (lf 7674674279463350894614) (lf 11208302727)) (node (lf 4362330129) (lf 7895909108658213191704) (lf 4362330129) (lf 4362330129)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 8657838161) (lf 1130538757541249062) (lf 8657838161) (lf 8657838161))) (node (node (lf 112711552966797) (lf 3211569) (lf 8560118009296671146032) (lf 112711552966797)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595147913) (lf 9371900858127027437632) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781959) (lf 1130533262801600592) (lf 16577781959) (lf 16577781959))) (node (node (lf 936845489248256140) (lf 3342703) (lf 134153707094086) (lf 936845489248256140)) (node (lf 1080969475564880044) (lf 139648446742556) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843418185) (lf 698139315498287116) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 101164197019656) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985488007) (lf 112159850332176) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 131953073193006) (lf 35737953542169) (lf 35737953542169)) (node (lf 118211661586583) (lf 10403086356) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662517) (lf 7305649321597894688782) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 155659) (lf 140204310421719) (lf 135249460641806) (lf 155659)) (node (lf 84122774184073) (lf 8855220860888101011472) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548459) (lf 1572928) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 1130531059885998102) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432581) (lf 3547567) (lf 91270471270436) (lf 84122371432581)) (node (lf 99517413499013) (lf 105563317338136) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565911115726917) (lf 131953073193006) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1925351) (lf 882806692436803640) (lf 1925351) (lf 1925351))) (node (node (lf 10671497359) (lf 3178821) (lf 140749300564016) (lf 10671497359)) (node (lf 97318524510375) (lf 6715398554930970476572) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162629) (lf 123158993305676) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130534363923857512) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3539327) (lf 135255500439656) (lf 86321931657363)) (node (lf 101716973740181) (lf 7527091324072197799966) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 1130531059214909452) (lf 14027399313) (lf 14027399313)) (node (lf 70926083956785) (lf 8707908112678497615880) (lf 70926083956785) (lf 70926083956785)))) (node (node (node (lf 4630618117) (lf 140753999134904) (lf 101165002326036) (lf 4630618117)) (node (lf 1269899) (lf 8265006115321614434320) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 1835104) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 16845668388) (lf 6510321693) (lf 6510321693))) (node (node (lf 13624254603) (lf 3277079) (lf 129753378816036) (lf 13624254603)) (node (lf 127005875364007) (lf 105563317338136) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 117659824472116) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645))) (node (node (lf 26939175854089) (lf 3342673) (lf 127555697705016) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 1130481580922486792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057823917) (lf 78074452492296) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 8265060166213724373022) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 1130500273023090702) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347121) (lf 90169349013516) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 1006706695) (lf 141304358953199) (lf 6493992586751244533782) (lf 1006706695)) (node (lf 855771350710796430) (lf 9371954874934276915216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309039) (lf 8855301941074556616748) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1130512369261789222) (lf 1843423) (lf 1843423))) (node (node (lf 95118293049483) (lf 3211559) (lf 8560226090190170095654) (lf 95118293049483)) (node (lf 26941055082509) (lf 6715326497336932417564) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 131953610063926) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 1130531063107223622) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015053) (lf 3342691) (lf 135253084520516) (lf 97316511015053)) (node (lf 11216124835161333661712) (lf 8855355975473992138780) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16040845511) (lf 16845438984) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 7305658325498614562824) (lf 16175194347) (lf 16175194347))) (node (node (lf 84022336846697872777953286) (lf 7526983229984559317008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135801968418967) (lf 112161729380396) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 1130538755930636302) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 9445624755439914237964) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355835527) (lf 17248952545) (lf 7674728322658879438870) (lf 13355835527)) (node (lf 4362313753) (lf 9371648634557661675544) (lf 4362313753) (lf 4362313753)) (node (lf 1581121) (lf 7084360467899201519662) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1130511270421233712) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980976582794) (lf 3506487) (lf 107763951239216) (lf 7527046286980976582794)) (node (lf 130304812884109) (lf 112160655638556) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035209) (lf 8855446067257749012544) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908841) (lf 1130538760359821392) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3482023) (lf 9445804931310846591046) (lf 1543675923)) (node (lf 1080969475564863632) (lf 105563719991326) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62127843418129) (lf 1130493675819008012) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 8560172030501967134728) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7895918115861830975622) (lf 131951059927056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937331224) (lf 105565196386356) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108007568553951430) (lf 1130533258775068692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443416757) (lf 96766553096206) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1204357) (lf 17249001717) (lf 6789077440436839301140) (lf 1204357)) (node (lf 828746454143238280) (lf 7527082309176361648144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 123158724870216) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 1130494776941264932) (lf 1827019) (lf 1827019))) (node (node (lf 684626317392527492) (lf 3260681) (lf 101166076067876) (lf 684626317392527492)) (node (lf 98967590576260) (lf 7084324427007554584600) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747322053) (lf 8855256909476329340980) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 1130517868027969592) (lf 1876069) (lf 1876069))) (node (node (lf 11745222795) (lf 3342661) (lf 9076843016143592292400) (lf 11745222795)) (node (lf 97318524477583) (lf 8855220867485170778140) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 139652204838996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1130534364192292972) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670547) (lf 6641512492847125954576) (lf 135255768875116) (lf 117108525670547)) (node (lf 134702322573461) (lf 7379562407478526738462) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1098963530625744908) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363565) (lf 9445831918823750402056) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 9463472261) (lf 2056315) (lf 108861583835156) (lf 9463472261)) (node (lf 103914386137229) (lf 7527172381168909221904) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 7084333445201925619756) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1071946881670430756) (lf 15101305037) (lf 15101305037))) (node (node (lf 1155085) (lf 3440925) (lf 140748495257636) (lf 1155085)) (node (lf 126456052375686) (lf 109961363914776) (lf 126456052375686) (lf 126456052375686)) (node (lf 12027736550504451858438) (lf 7527136373262611120182) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398543) (lf 3490135) (lf 140749837434936) (lf 44533509398543)) (node (lf 62125695688749) (lf 8265006121918684200988) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 1130493675550572552) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080994218402152620) (lf 81372987424776) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822230220957683957892) (lf 7526974222785304559632) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 8265105202209998159902) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 891797947900542990) (lf 14430134419) (lf 14430134419)) (node (lf 132506789224625) (lf 7674638245168773726220) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1543626759) (lf 9445881521099197104318) (lf 8560027923010472411158) (lf 1543626759)) (node (lf 8191210140077751713934) (lf 85772107743256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 7822320301741961707564) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 16845684774) (lf 17114587351) (lf 17114587351))) (node (node (lf 95117487743109) (lf 3326247) (lf 130853024677926) (lf 95117487743109)) (node (lf 90673421238059478307651596) (lf 7822131141761518780444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 7896125303430559924288) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 1098987171132375110) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559503) (lf 3309929) (lf 9445795923012080205892) (lf 114910844559503)) (node (lf 106114751783057) (lf 116558702215196) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978771065159878) (lf 1071941932593037320) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 132507192058031) (lf 7231916385199915925512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87421443301511) (lf 86871082516496) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 131952938975276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 792718756500865044) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 127552744914956) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7305658333200028598407) (lf 1157564758318907584) (lf 114359276273686) (lf 7305658333200028598407)) (node (lf 6510092317) (lf 7084261376612771282968) (lf 6510092317) (lf 6510092317)) (node (lf 96718788228421268288241712) (lf 8855256906177794457646) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 140752589668560) (lf 1130517867491098672) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 25840603766799) (lf 3359035) (lf 108863462883376) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 131951865233436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044945627757707400) (lf 139650862661696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621353597059760200) (lf 15838961772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013723795) (lf 3252619) (lf 130855843250256) (lf 12013723795)) (node (lf 16308936883) (lf 131951999451166) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 1130500272888872972) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 108860778528776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7896026205551422750854) (lf 7084324422609508073488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 123157382692916) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 738675561106538518) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 101164599672846) (lf 69826975260727) (lf 69826975260727))))) (node (node (node (node (lf 80273610948740) (lf 17249001657) (lf 7305649324896429572116) (lf 80273610948740)) (node (lf 101165338640520) (lf 7379517363785671557136) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466523) (lf 123158993305676) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403))) (node (node (lf 900803498022609030) (lf 3244301) (lf 108862657576996) (lf 900803498022609030)) (node (lf 1026919682631049348) (lf 8855247886883911794712) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 7822284277342989189172) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1130533261190987832) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745353871) (lf 3260743) (lf 7674728341350577111096) (lf 11745353871)) (node (lf 131403384971407) (lf 7379508363183486566428) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 139653010145376) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722466349) (lf 5239505895649074839560) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525703317) (lf 7822104113566684741648) (lf 140753461313646) (lf 117108525703317)) (node (lf 103915996881045) (lf 8265006123018195828766) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556881) (lf 1130484879860072462) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074417) (lf 8707502790911056789516) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 10000375941) (lf 2056427) (lf 9002947938064399990804) (lf 10000375941)) (node (lf 990895282651873428) (lf 9371846788543219826704) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 7822230229749414133804) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1153011674963247140) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217707533) (lf 3244321) (lf 101166210285606) (lf 42334217707533)) (node (lf 7181033515) (lf 8265105198911463276568) (lf 7181033515) (lf 7181033515)) (node (lf 118210990497927) (lf 105565330604086) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 1130537660042870852) (lf 15369543845) (lf 15369543845))) (node (node (lf 3288473613) (lf 3375457) (lf 8560226106682844512324) (lf 3288473613)) (node (lf 35737416605713) (lf 7527172387765978988572) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966988999) (lf 1130504670667014152) (lf 14966988999) (lf 14966988999)) (node (lf 1080994217999302828) (lf 6789077433839769534472) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 47830433718291) (lf 85771570872336) (lf 47830433718291) (lf 47830433718291)) (node (lf 135802102669491) (lf 123155906297886) (lf 135802102669491) (lf 135802102669491)) (node (lf 46734814781461) (lf 10403037198) (lf 46734814781461) (lf 46734814781461)) (node (lf 8892402629997261095088) (lf 9445525676248111906828) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 4764917767) (lf 70927023743041) (lf 96767089967126) (lf 4764917767)) (node (lf 6509813789) (lf 6715317487938654404632) (lf 6509813789) (lf 6509813789)) (node (lf 17114341567) (lf 9371846803936382615596) (lf 17114341567) (lf 17114341567)) (node (lf 17114587295) (lf 1071947981182058534) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552868493) (lf 3506477) (lf 8707908129171172032550) (lf 112711552868493)) (node (lf 95119232770189) (lf 86871887822876) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 9371864829330008408128) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 13959913552) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844559497) (lf 3162479) (lf 9445669823322025230406) (lf 114910844559497)) (node (lf 132504104607917) (lf 9371909845535072895004) (lf 132504104607917) (lf 132504104607917)) (node (lf 1071978771065127054) (lf 1130538755527983112) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040943791) (lf 8707655911099364409352) (lf 16040943791) (lf 16040943791))) (node (node (lf 118207768879239) (lf 98965710602256) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 12617996332616565440534) (lf 1130511268542185492) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724904574675183108148) (lf 6051207674188580175886) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 129752439291926) (lf 79791760533807327459983364)) (node (lf 6510092305) (lf 7895918115857467949080) (lf 6510092305) (lf 6510092305)) (node (lf 9445602264933595545776) (lf 7896071250339426730030) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942181) (lf 1130531061630828592) (lf 942181) (lf 942181))) (node (node (lf 9961448981879765196806) (lf 3506491) (lf 8560226095687728234544) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 7084324429206577840156) (lf 26941189316623) (lf 26941189316623)) (node (lf 15772262603) (lf 8855446071655795523656) (lf 15772262603) (lf 15772262603)) (node (lf 132506789404873) (lf 16375832692) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3219847) (lf 8707908152260916215888) (lf 1220629)) (node (lf 1089971177462849682) (lf 95668115193886) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12396716473473078755344) (lf 1130511268005314572) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722695761) (lf 8707800026287440527368) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 8855211853688846254096) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703129) (lf 123157516910646) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 1130500273559961622) (lf 778315) (lf 778315)) (node (lf 16577880279) (lf 108861181181966) (lf 16577880279) (lf 16577880279)))))) (node (node (node (node (node (lf 90117) (lf 16577781975) (lf 129751902421006) (lf 90117)) (node (lf 3825410069) (lf 7379481334988652527632) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124558540946620442) (lf 116561118134336) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 936833944711200790) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 84122371432583) (lf 3350935) (lf 8781695096670051434518) (lf 84122371432583)) (node (lf 1315106069726666756) (lf 95667712540696) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1613893) (lf 112161863598126) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130538758212337712) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387271) (lf 3506497) (lf 130853695766576) (lf 96216999387271)) (node (lf 61026049777679) (lf 8855211860285916020764) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 8855392030659290234956) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110461640) (lf 17181925504) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 46732801187861) (lf 3441023) (lf 129757942218856) (lf 46732801187861)) (node (lf 64325255864341) (lf 98966650126366) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432081) (lf 10403020812) (lf 14027432081) (lf 14027432081)) (node (lf 70926084153425) (lf 134149546344456) (lf 70926084153425) (lf 70926084153425)))) (node (node (node (lf 4630585349) (lf 17248886969) (lf 8707655917696434176020) (lf 4630585349)) (node (lf 1286299) (lf 7379562399781945344016) (lf 1286299) (lf 1286299)) (node (lf 9224227824150015983770) (lf 123159664394326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 11006148635) (lf 1810525) (lf 1810525))) (node (node (lf 5033287691) (lf 3195157) (lf 9445624768634053771300) (lf 5033287691)) (node (lf 1324114369164140550) (lf 7527136356769936703512) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 954875284611965060) (lf 7527172400960118521908) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517))) (node (node (lf 26939175854093) (lf 3490125) (lf 8560226100085774745656) (lf 26939175854093)) (node (lf 8781442908838841073806) (lf 7822239228152575868956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 698134917183275016) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 8707493781512778776584) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670533) (lf 85771570872336) (lf 9003074085033454960744) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 8265042151815214858270) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353681) (lf 747682759824424974) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 6051207673089068548108) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 13221798021) (lf 115457138711704186634616894) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 4228112399) (lf 9371900831738748370960) (lf 4228112399) (lf 4228112399)) (node (lf 4362592303) (lf 7527136367765052981292) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 882796796832153638) (lf 8523604055) (lf 8523604055))) (node (node (lf 86321394720907) (lf 3309861) (lf 108862791794726) (lf 86321394720907)) (node (lf 15772016811) (lf 6346391615862070296604) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453701) (lf 8265105215404137693238) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 13288824902) (lf 7047274567) (lf 7047274567))) (node (node (lf 44533509398537) (lf 3162467) (lf 129755526299716) (lf 44533509398537)) (node (lf 11216124835161333678124) (lf 7822338307344378200092) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040681671) (lf 936833943771676680) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 9445408580458776805384) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47830836371475) (lf 6715326490739862650896) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802102669463) (lf 100067101294636) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 1071941932995690510) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913395) (lf 8560172032700990390284) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13355786375) (lf 17249067201) (lf 101165136543766) (lf 13355786375)) (node (lf 6509813777) (lf 8264843990133075312664) (lf 6509813777) (lf 6509813777)) (node (lf 17114325167) (lf 9371909854331165917228) (lf 17114325167) (lf 17114325167)) (node (lf 12987084341976450695248) (lf 1153012774474874918) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 6346382602072256233604) (lf 3244337) (lf 8781478938181588418608) (lf 6346382602072256233604)) (node (lf 130304812916909) (lf 100066027552796) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 8855401031261475225664) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 1071971070926241872) (lf 16577781927) (lf 16577781927))) (node (node (lf 936845489248256136) (lf 3375473) (lf 135253218738246) (lf 936845489248256136)) (node (lf 1080961229026328720) (lf 94568603549726) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 44535388905489) (lf 1130484879725854732) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385))) (node (node (lf 118208171532423) (lf 116557896908816) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937331252) (lf 1425454) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164759) (lf 16845537300) (lf 135804116164759) (lf 135804116164759)) (node (lf 134706483601589) (lf 90169483231246) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1161938600137375748) (lf 140204310421687) (lf 140747018862606) (lf 1161938600137375748)) (node (lf 101715094462613) (lf 95667175669776) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548443) (lf 139650862661696) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 1071941933532561430) (lf 2056413) (lf 2056413))) (node (node (lf 110510650499205) (lf 3178761) (lf 7305703376888051138596) (lf 110510650499205)) (node (lf 125906229502117) (lf 109961363914776) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953868503918762827780) (lf 139649654702126) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1990887) (lf 1130511270958104632) (lf 1990887) (lf 1990887))) (node (node (lf 11745239183) (lf 3195205) (lf 8707908134668730171440) (lf 11745239183)) (node (lf 97318524510351) (lf 7084333436405832597532) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 131955086458956) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1130537662458789992) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 5756068777307456864272) (lf 140753058660456) (lf 99516071190675)) (node (lf 134702591025331) (lf 8264961087021922041886) (lf 134702591025331) (lf 134702591025331)) (node (lf 16175079633) (lf 1130533258238197772) (lf 16175079633) (lf 16175079633)) (node (lf 111225898279995991998988336) (lf 9445777875628221857800) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 2483200005) (lf 135256306679992) (lf 8707691946493453205524) (lf 2483200005)) (node (lf 1286173) (lf 8855301925681393827856) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1966192) (lf 4094074925) (lf 4094074925)) (node (lf 6241820749) (lf 1044925283906158628) (lf 6241820749) (lf 6241820749))) (node (node (lf 11476787339) (lf 3326231) (lf 130852890460196) (lf 11476787339)) (node (lf 100067236438150) (lf 9371810764144247308312) (lf 100067236438150) (lf 100067236438150)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 13154607172) (lf 15638241477) (lf 15638241477))) (node (node (lf 44531361898505) (lf 3424597) (lf 129754720993336) (lf 44531361898505)) (node (lf 1450033) (lf 7527136358968959959068) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 1130484879457419272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 8707502788712033533960) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822122132367603810436) (lf 6715317483540607893520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772698647) (lf 112160789856286) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309199059) (lf 828747553117241358) (lf 16309199059) (lf 16309199059)) (node (lf 132507057660081) (lf 91268860657676) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1543577607) (lf 141304358887615) (lf 7231862349700968775702) (lf 1543577607)) (node (lf 999886538786652302) (lf 131951059927056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341879) (lf 105564659515436) (lf 8523341879) (lf 8523341879)) (node (lf 17114603743) (lf 936839992360697894) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093899) (lf 3227943) (lf 9445669805729839185958) (lf 112710479093899)) (node (lf 59926672416805) (lf 7084261378811794538524) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453641) (lf 139650191573046) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 1130533262130511942) (lf 7449927719) (lf 7449927719))) (node (node (lf 114908697059469) (lf 3178857) (lf 140750642741316) (lf 114908697059469)) (node (lf 106114751783085) (lf 112160655638556) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 1044920334828765192) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 91268592222216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 7822131135164449013776) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 116559775957036) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 1130485979774369812) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880275) (lf 114358605185036) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11208417415) (lf 17248952513) (lf 107762206408726) (lf 11208417415)) (node (lf 6509797401) (lf 86871619387416) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 98967723868206) (lf 4362543153) (lf 4362543153)) (node (lf 123709958095056) (lf 891809493645049904) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980775231620) (lf 3178809) (lf 8560172052492199690288) (lf 7527046286980775231620)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249747652) (lf 123158187999296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282160193960349040712) (lf 1153059507275825232) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 3178869) (lf 9445831952908610863174) (lf 10134659219)) (node (lf 3691421747) (lf 109961766567966) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 747682759690207244) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 8707745983091911983112) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551489900690) (lf 1179664) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405158271937314840) (lf 109963242962996) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 999917328870719638) (lf 1071941933398343700) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1103514964915290292) (lf 8560081961807954444302) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1138823) (lf 16577896681) (lf 82473304375316) (lf 1138823)) (node (lf 84122707067016) (lf 7822230214356251344912) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564827) (lf 131954818023496) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 792723704772952100) (lf 2056415) (lf 2056415))) (node (node (lf 7379382255801213173892) (lf 3293449) (lf 7305793448880598712356) (lf 7379382255801213173892)) (node (lf 125356406571173) (lf 95667712540696) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 9371765743541136310324) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 12349300792) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3162439) (lf 9445795912016963928112) (lf 96217938911367)) (node (lf 131403519221927) (lf 95667980976156) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 1130537662727225452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136283283) (lf 7084234350616960499728) (lf 140753327095916) (lf 117110136283283)) (node (lf 103916265447573) (lf 7527136360068471586846) (lf 103916265447573) (lf 103916265447573)) (node (lf 132505178579145) (lf 1107970729880502284) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 6051171644292049518604) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 10000343173) (lf 1040507) (lf 9445624759837960749076) (lf 10000343173)) (node (lf 121506572181645) (lf 7896107262643771342864) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559213) (lf 7379481350381815316524) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1130534359360454692) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957888523) (lf 3473693) (lf 8707908128071660404772) (lf 24740957888523)) (node (lf 1035927981531652230) (lf 7822338305145354944536) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430052551) (lf 7822284278442500816950) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901))) (node (node (lf 1140957193) (lf 3359067) (lf 8781695115361749106744) (lf 1140957193)) (node (lf 35737416622097) (lf 8855301932278463594524) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027415751) (lf 1130494775062216712) (lf 14027415751) (lf 14027415751)) (node (lf 8855504637150434525356) (lf 8707529810309797806088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7822230220957885309060) (lf 7822122127965194256400) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 8855401012569777553438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 1130512367651176462) (lf 16309182611) (lf 16309182611)) (node (lf 141303419117745) (lf 96766418878476) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 2617368583) (lf 9408965512754617893054) (lf 8781388851895389683734) (lf 2617368583)) (node (lf 2080612377) (lf 6346382606463792283672) (lf 2080612377) (lf 2080612377)) (node (lf 12953575607) (lf 7896107278036934131756) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 1044926383417786406) (lf 14967038111) (lf 14967038111))) (node (node (lf 112709673787525) (lf 3375405) (lf 134151559610406) (lf 112709673787525)) (node (lf 97318390292645) (lf 7895918118056491204636) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 8265060184905422045248) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 1130537660177088582) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316510998665) (lf 3342697) (lf 9445804930211334963268) (lf 97316510998665)) (node (lf 132504104607919) (lf 9371900838335818137628) (lf 132504104607919) (lf 132504104607919)) (node (lf 999913480043151502) (lf 1130534357481406472) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114734831) (lf 7674638242969750470664) (lf 17114734831) (lf 17114734831))) (node (node (lf 100615985504407) (lf 9371657637358869921808) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 1409068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 1130500273425743892) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1122313) (lf 3162371) (lf 8560226081394077073430) (lf 1122313)) (node (lf 4362280977) (lf 7379409281792660979736) (lf 4362280977) (lf 4362280977)) (node (lf 106115557171377) (lf 100067235512366) (lf 106115557171377) (lf 106115557171377)) (node (lf 140752589652176) (lf 11812429872) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 8707755012281399296048) (lf 81604190059559036492267526)) (node (lf 8707709974640019669132) (lf 1277980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249747592) (lf 7822338331533634011208) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1621357445551800392) (lf 16846258284) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161207443) (lf 3342711) (lf 134154378182736) (lf 14161207443)) (node (lf 12282388627) (lf 1294366) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078755400) (lf 828747552983023628) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202545) (lf 9445624753240890982408) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1253401) (lf 7379472327789397770256) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 1474612) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 1130493676490096662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 7674728318260832927758) (lf 69826975031351) (lf 69826975031351))))) (node (node (node (node (lf 1089541) (lf 16577798329) (lf 90169885884436) (lf 1089541)) (node (lf 101165338624136) (lf 7527091316375616405520) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056371) (lf 131955086458956) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667))) (node (node (lf 900803498022609028) (lf 3162383) (lf 8560181053094384680996) (lf 900803498022609028)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 7896071253637961613364) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 1071957876786708536) (lf 7852630117) (lf 7852630117))) (node (node (lf 6420178585566483398790) (lf 3293511) (lf 107764488110136) (lf 6420178585566483398790)) (node (lf 131404458746023) (lf 7822230220953321111580) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 139654083887216) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429734148749317144652) (lf 6493884492663606050824) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 99516071190661) (lf 8264825971336519286800) (lf 135256305746036) (lf 99516071190661)) (node (lf 134702322458773) (lf 8855301933377975222302) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579089) (lf 698140415144149006) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 6051198665889813790732) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 11074117765) (lf 2089087) (lf 127553281785876) (lf 11074117765)) (node (lf 990895282651873420) (lf 8855355968876922372112) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 98967589650476) (lf 12684992669) (lf 12684992669)) (node (lf 1008927826794610844) (lf 1153059504323035172) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 42334217805837) (lf 3178789) (lf 7674728331454972461094) (lf 42334217805837)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 15503909063) (lf 7896107283534492270646) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 1130538759554515012) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5435957261) (lf 3408225) (lf 8707800059272789360708) (lf 5435957261)) (node (lf 62126769446957) (lf 7822320292945868685340) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730823) (lf 882790748243132424) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 30238650343447) (lf 9371648630159615164432) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015777091751) (lf 131951999451166) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 16845488142) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464107209818288) (lf 7231952416195958210572) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 4765048839) (lf 70927023611969) (lf 8560081966206000955414) (lf 4765048839)) (node (lf 2080579601) (lf 7084252369413516525592) (lf 2080579601) (lf 2080579601)) (node (lf 12819292335) (lf 8855355984270085161004) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130534359494672422) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3359023) (lf 7305739412282139934768) (lf 95118293049477)) (node (lf 103915728511141) (lf 9371657643955939688476) (lf 103915728511141) (lf 103915728511141)) (node (lf 110514274869385) (lf 7896161332227578953792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 16846028880) (lf 16577847527) (lf 16577847527))) (node (node (lf 792713258540826760) (lf 3211631) (lf 127556637229126) (lf 792713258540826760)) (node (lf 132503030833297) (lf 123155772080156) (lf 132503030833297) (lf 132503030833297)) (node (lf 1071978770662473870) (lf 1153006725885853704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718439) (lf 9445525674049088651272) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782161559) (lf 100065222246416) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 109962840309806) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104422856248672278) (lf 891797948303196180) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724904574675183108148) (lf 6789077437138304417806) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 9740205138888510980100) (lf 3227907) (lf 130851950936086) (lf 9740205138888510980100)) (node (lf 10625756967207180632080) (lf 8264852997332330070040) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1153027620231151800) (lf 8855301942174068244526) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876647) (lf 1130533260654116912) (lf 876647) (lf 876647))) (node (node (lf 87420906365067) (lf 3522875) (lf 8707800048277673082928) (lf 87420906365067)) (node (lf 61026184060967) (lf 7379472334386467536924) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 123158724870216) (lf 13758980235) (lf 13758980235)) (node (lf 15638257865) (lf 16846323828) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509587) (lf 3416479) (lf 8781695128555888640080) (lf 46731190509587)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 891797947766325260) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129722695729) (lf 9445669789237164769288) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1677910025) (lf 94567664025616) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 131953610063926) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 882790749182656534) (lf 778267) (lf 778267)) (node (lf 16577880247) (lf 9445624756539425865742) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 155653) (lf 16577781943) (lf 130851414065166) (lf 155653)) (node (lf 31337759285257) (lf 7527055287578597376016) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564861) (lf 123158187999296) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 16845553686) (lf 1827037) (lf 1827037))) (node (node (lf 110510650499207) (lf 3449251) (lf 9445795897723312766998) (lf 110510650499207)) (node (lf 1315106070263537668) (lf 98966247473176) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 46734412161093) (lf 117659421818926) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1153018272033013808) (lf 1925349) (lf 1925349))) (node (node (lf 9731956871) (lf 3522881) (lf 134152230699056) (lf 9731956871)) (node (lf 91277957943850287122169894) (lf 94568469331996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388921869) (lf 116561923440716) (lf 44535388921869) (lf 44535388921869)) (node (lf 1925227) (lf 1130533264412213352) (lf 1925227) (lf 1925227))) (node (node (lf 83418980732527781374738436) (lf 3473791) (lf 130857453863016) (lf 83418980732527781374738436)) (node (lf 64324987297813) (lf 7084369466302363254814) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206729) (lf 16845471756) (lf 15101206729) (lf 15101206729)) (node (lf 70926084153393) (lf 135249057988616) (lf 70926084153393) (lf 70926084153393)))) (node (node (node (lf 1409392645) (lf 140753999134952) (lf 7231952420594004721684) (lf 1409392645)) (node (lf 1302683) (lf 7527136352371890192400) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 131955757547606) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 11007123492) (lf 6510321749) (lf 6510321749))) (node (node (lf 9597722763) (lf 3277077) (lf 114360215797796) (lf 9597722763)) (node (lf 10847144912193109417990) (lf 8265006119719660945432) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026932878649892996) (lf 7822320306140008218676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549))) (node (node (lf 44531361898509) (lf 3178833) (lf 8781587028970692018232) (lf 44531361898509)) (node (lf 8781505959783715651726) (lf 100066027552796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 1130480481410842632) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 6493893499862860808200) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136348821) (lf 6346382602065745772560) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 109961766567966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 1130494775464869902) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057856689) (lf 82472767504396) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 7231862348606289805445) (lf 115457138711704186097745982) (lf 9445831925420820168724) (lf 7231862348606289805445)) (node (lf 86441664369572064459407374) (lf 117657408552976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592287) (lf 7822284272944942678060) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1130511269750145062) (lf 8523603999) (lf 8523603999))) (node (node (lf 95117487743115) (lf 3326245) (lf 9445624769733565399078) (lf 95117487743115)) (node (lf 1053937981860438154) (lf 6420178592157042720796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259987013) (lf 117659958689846) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 16845946950) (lf 7047274535) (lf 7047274535))) (node (node (lf 5436219409) (lf 3195235) (lf 130855037943876) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 7896125283639350624284) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13624729743) (lf 1130517864806744072) (lf 13624729743) (lf 13624729743)) (node (lf 13503584176538450182190) (lf 90169080578056) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 47832446984211) (lf 7084261372214724771856) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 105564659515436) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 1130534357884059662) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 108861046964236) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10134610055) (lf 141304358904001) (lf 8560117995003019984918) (lf 10134610055)) (node (lf 6510092319) (lf 8855139800492854706200) (lf 6510092319) (lf 6510092319)) (node (lf 17114325151) (lf 131952938975276) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 1130504673351368752) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7526974222789667537028) (lf 3408183) (lf 9445561724836340236336) (lf 7526974222789667537028)) (node (lf 130304007577741) (lf 105563585773596) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 117660629778496) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 1130534362313244752) (lf 15503777959) (lf 15503777959))) (node (node (lf 936845489248239752) (lf 3408241) (lf 140750776959046) (lf 936845489248239752)) (node (lf 8855301943827497320592) (lf 95668115193886) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192781) (lf 698140415009931276) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 7674728314962298044424) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782210711) (lf 117657408552976) (lf 118209782210711) (lf 118209782210711)) (node (lf 11511056563710617616408) (lf 139649654702126) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 135804653068487) (lf 1044920335634071572) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547861) (lf 91268994875406) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1106053) (lf 140204310323415) (lf 8707908115977032499214) (lf 1106053)) (node (lf 101715094462601) (lf 6715425569931664982032) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056381) (lf 112163608428616) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 1130538756467507222) (lf 1810587) (lf 1810587))) (node (node (lf 110511187370117) (lf 3211529) (lf 96768029491236) (lf 110511187370117)) (node (lf 125905692565637) (lf 123155503644696) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512800755716) (lf 7084369478396991160372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1990891) (lf 891813891691561016) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3227973) (lf 8781695110963702595632) (lf 96217938911371)) (node (lf 131403519221931) (lf 7527055294175667142684) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928820162573) (lf 139651667968076) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1108013062084804712) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108257235091) (lf 5829855753602429288464) (lf 130857722298476) (lf 117108257235091)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206673) (lf 1071941932861472780) (lf 15101206673) (lf 15101206673)) (node (lf 111225898279995991730552880) (lf 9445795890026731372552) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 4630683653) (lf 140753999036600) (lf 107762072190996) (lf 4630683653)) (node (lf 1946329101) (lf 105562780467216) (lf 1946329101) (lf 1946329101)) (node (lf 4094074909) (lf 139654083887216) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 1130531060825522212) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624270987) (lf 3375389) (lf 134151425392676) (lf 13624270987)) (node (lf 126456052433063) (lf 7822320290746845429784) (lf 126456052433063) (lf 126456052433063)) (node (lf 56630687899719) (lf 139650057355316) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241445) (lf 16845930564) (lf 15638241445) (lf 15638241445))) (node (node (lf 3288473615) (lf 3359063) (lf 130854232637496) (lf 3288473615)) (node (lf 35737416622125) (lf 7822284264148849655836) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 1130485978969063432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 9445372551661757775880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7822230220957885309074) (lf 7084252365015470014480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424767508519) (lf 8855392005370522796062) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916691) (lf 882790748645785614) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314385) (lf 6789194529629104635916) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2617319431) (lf 9445881521099734106334) (lf 7305649325995941199894) (lf 2617319431)) (node (lf 999903581552459926) (lf 139647641436176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 1130517866820010022) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552835723) (lf 3260711) (lf 127554489745446) (lf 112711552835723)) (node (lf 59926672416781) (lf 7379409283991684235292) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798663) (lf 1071965573368102982) (lf 7986798663) (lf 7986798663))) (node (node (lf 97316511015049) (lf 3211625) (lf 9076843027138708570180) (lf 97316511015049)) (node (lf 97318524526737) (lf 9371864809538799108124) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040648847) (lf 1130531058946473992) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 9445480638052814864392) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 100615582834835) (lf 8264852992934283558928) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 117659287601196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 1130493676355878932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880243) (lf 8560226075896518934540) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13355901063) (lf 17248821441) (lf 108861718052886) (lf 13355901063)) (node (lf 4362313745) (lf 6641539518842936737816) (lf 4362313745) (lf 4362313745)) (node (lf 70922862534705) (lf 7084369475098456277038) (lf 70922862534705) (lf 70922862534705)) (node (lf 140752589668572) (lf 1130512369932877872) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7527046286980976582788) (lf 3211577) (lf 8707746005082144538672) (lf 7527046286980976582788)) (node (lf 8707709976289488486564) (lf 117658213859356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936859236700815496) (lf 131954281152576) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621357445551800420) (lf 15570526312) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 12013707411) (lf 3277173) (lf 127557308317776) (lf 12013707411)) (node (lf 12282405043) (lf 117658348077086) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084202601) (lf 8781532959386884407304) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7896026202252887867526) (lf 139647641436176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 112162266251316) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1130537656821645332) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8707655914397899292686) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204359) (lf 16577896633) (lf 8707538824106122330132) (lf 1204359)) (node (lf 101165338640532) (lf 98965710602256) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056383) (lf 1638472) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 1130500274499485732) (lf 1826971) (lf 1826971))) (node (node (lf 900799099506311300) (lf 3326217) (lf 107763145932836) (lf 900799099506311300)) (node (lf 125355869642884) (lf 7084360455804573614104) (lf 125355869642884) (lf 125355869642884)) (node (lf 112713432342661) (lf 7379562419573154644020) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 16845832248) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480967) (lf 3211591) (lf 9445804919216218685488) (lf 10671480967)) (node (lf 131404458762415) (lf 9371729701549977747484) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 139652339056726) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1108016358136594459) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 7379382255796850196496) (lf 134156391448686) (lf 86321931657349)) (node (lf 101716973625493) (lf 7822284265248361283614) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724066449) (lf 1130538755796418572) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363561) (lf 6493893502061884063756) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 11074084997) (lf 2089211) (lf 114359142055956) (lf 11074084997)) (node (lf 846763051944411276) (lf 8855337954478412857360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 8855220876281263800364) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1130537657895387172) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3490077) (lf 96768163708966) (lf 24740957921293)) (node (lf 1400875) (lf 112160387203096) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 7896071254737473241142) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1071964473856475204) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175837705) (lf 3490139) (lf 108864805060676) (lf 26939175837705)) (node (lf 62126769446959) (lf 105563585773596) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040730827) (lf 792718755695558664) (lf 16040730827) (lf 16040730827)) (node (lf 1080994218401956012) (lf 9445399573259522048008) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 117658348077086) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771796639890) (lf 936833944174329870) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445818464107210014928) (lf 8560081960708442816524) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 4764852231) (lf 2105473) (lf 7305658333195195957270) (lf 4764852231)) (node (lf 2080612369) (lf 6420169582758764707864) (lf 2080612369) (lf 2080612369)) (node (lf 12953575599) (lf 8855337969871575646252) (lf 12953575599) (lf 12953575599)) (node (lf 2089183) (lf 1130531060959739942) (lf 2089183) (lf 2089183))) (node (node (lf 95118293082253) (lf 3391789) (lf 135251071254566) (lf 95118293082253)) (node (lf 97318390292621) (lf 8264852999531353325596) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 8855355995265201438784) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697043081) (lf 3195245) (lf 114362497499206) (lf 114908697043081)) (node (lf 132503030849681) (lf 8855401011470265925660) (lf 132503030849681) (lf 132503030849681)) (node (lf 1071971074081079438) (lf 1130537656016338952) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16175194287) (lf 96766150443016) (lf 16175194287) (lf 16175194287))) (node (node (lf 118208171548823) (lf 94567664025616) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 139649520484396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1130504671472320532) (lf 1761367) (lf 1761367)) (node (lf 1675403390463279156) (lf 135249326424076) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 40133852274697) (lf 3187075) (lf 9445669796933746163734) (lf 40133852274697)) (node (lf 6509764625) (lf 7526983234382605828120) (lf 6509764625) (lf 6509764625)) (node (lf 141300197695665) (lf 7527136368864564609070) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 16845766704) (lf 843877) (lf 843877))) (node (node (lf 9961376916589078724614) (lf 3440955) (lf 9445624775231123537968) (lf 9961376916589078724614)) (node (lf 8707709976289488437388) (lf 139648446742556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044949476249731208) (lf 8855355999663247949896) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621357445551784008) (lf 15973179502) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 14161436819) (lf 3449251) (lf 135253889826896) (lf 14161436819)) (node (lf 16308953267) (lf 8855211861385427648542) (lf 16308953267) (lf 16308953267)) (node (lf 12396644407632368042000) (lf 1130504670935449612) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129856716849) (lf 114358336749576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1677910037) (lf 7527046280379342618640) (lf 1677910037) (lf 1677910037)) (node (lf 12953526455) (lf 105565330604086) (lf 12953526455) (lf 12953526455)) (node (lf 778333) (lf 747682760361295894) (lf 778333) (lf 778333)) (node (lf 13798700558169410289718) (lf 107761669537806) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 872488965) (lf 17248985321) (lf 91269397528596) (lf 872488965)) (node (lf 1269787) (lf 7822239221555506102288) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 1671244) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 1130511269615927332) (lf 2056395) (lf 2056395))) (node (node (lf 1138699) (lf 3244303) (lf 8707755005684329529380) (lf 1138699)) (node (lf 1324087980348203014) (lf 8264961083723387158552) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 125908377247941) (lf 8855301945472603127860) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 1130534360702631992) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 3342663) (lf 108863999754296) (lf 1187857)) (node (lf 131403384938639) (lf 98966515908636) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 107762542403652) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 6789032397843495747592) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117108257235077) (lf 8855121781696298680336) (lf 140753863966836) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 105563719991326) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132506252353737) (lf 1130485979371716622) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419363505) (lf 7231790286609372577804) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 13221601413) (lf 70927023792239) (lf 129752305074196) (lf 13221601413)) (node (lf 8117414155484147122316) (lf 112159850332176) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 7084369473998944649260) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338135) (lf 792724804284579878) (lf 6510338135) (lf 6510338135))) (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 107763280150566) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 131951596797976) (lf 11611234443) (lf 11611234443)) (node (lf 14430036103) (lf 109963377180726) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1153059506470518852) (lf 1892455) (lf 1892455))) (node (node (lf 44533509398541) (lf 3490145) (lf 9076734940747651481668) (lf 44533509398541)) (node (lf 62125695672337) (lf 8855337961075482624028) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027382927) (lf 1130511267736879112) (lf 14027382927) (lf 14027382927)) (node (lf 69826572574767) (lf 7674521149379438624776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 86871082516496) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802505339063) (lf 139648580960286) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544200348022960848916) (lf 1044920335231418382) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 9445818464106941382832) (lf 7674674273965792755724) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 9597689991) (lf 70926084087873) (lf 8781442895090918227990) (lf 9597689991)) (node (lf 4362330137) (lf 7379400274593406222360) (lf 4362330137) (lf 4362330137)) (node (lf 12819292319) (lf 112161729380396) (lf 12819292319) (lf 12819292319)) (node (lf 6510338129) (lf 1130537658029604902) (lf 6510338129) (lf 6510338129))) (node (node (lf 112710479093893) (lf 3457327) (lf 7674674293757002055728) (lf 112710479093893)) (node (lf 97318390243469) (lf 94568469331996) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035271) (lf 8855392024062220468288) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3244399) (lf 129755660517446) (lf 936828446616682632)) (node (lf 132504104607889) (lf 131951865233436) (lf 132504104607889) (lf 132504104607889)) (node (lf 1712209) (lf 1153059502443986952) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7231952413996934955016) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615985488019) (lf 105562780467216) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772813337) (lf 112161863598126) (lf 31339772813337) (lf 31339772813337)) (node (lf 12618104422856248573974) (lf 1130512368053829652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1675403389523623988) (lf 82472901722126) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 9740205143286557491204) (lf 3260675) (lf 134150485868566) (lf 9740205143286557491204)) (node (lf 1351717) (lf 8855148807692109463576) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 105564793733166) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 942183) (lf 1071953478740197424) (lf 942183) (lf 942183))) (node (node (lf 96216999387275) (lf 3350935) (lf 9445669811227397324848) (lf 96216999387275)) (node (lf 61026184060943) (lf 7527046286976412385308) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925323) (lf 131954818023496) (lf 1925323) (lf 1925323)) (node (lf 16175145189) (lf 16510050422) (lf 16175145189) (lf 16175145189))) (node (node (lf 29139004497941) (lf 3359103) (lf 9445777915210640457808) (lf 29139004497941)) (node (lf 31339638579221) (lf 7084360459103108497438) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 1130512367516958732) (lf 14027432137) (lf 14027432137)) (node (lf 70926084186193) (lf 127552476479496) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3825410071) (lf 9371720687753653223440) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 1490998) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 1130511268676403222) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 114358739402766) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 90119) (lf 16577650871) (lf 134149948997646) (lf 90119)) (node (lf 3825410057) (lf 7822203192758487072784) (lf 3825410057) (lf 3825410057)) (node (lf 1548467) (lf 131954281152576) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1044920335768289302) (lf 1810643) (lf 1810643))) (node (node (lf 110511187370119) (lf 3482023) (lf 7305658340891777351716) (lf 110511187370119)) (node (lf 10773348927599370608644) (lf 100065759117336) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 42336097181701) (lf 123156980039726) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990885) (lf 1153059505128341552) (lf 1990885) (lf 1990885))) (node (node (lf 96217938927759) (lf 3547567) (lf 135251742343216) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 9371720694350722990108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551710733) (lf 117661435084876) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 1071984265065775208) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 134155988795496) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 7379517371482252951582) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 1044920335097200652) (lf 16174948553) (lf 16174948553)) (node (lf 62129454063665) (lf 140746616209416) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 2483134469) (lf 1153056760913526968) (lf 7674674278363839266836) (lf 2483134469)) (node (lf 1269907) (lf 7822284257551779889168) (lf 1269907) (lf 1269907)) (node (lf 4362575925) (lf 1753174) (lf 4362575925) (lf 4362575925)) (node (lf 6510321741) (lf 11006861348) (lf 6510321741) (lf 6510321741))) (node (node (lf 11476770955) (lf 3162391) (lf 127554355527716) (lf 11476770955)) (node (lf 100617059360903) (lf 8855301930079440338968) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 112162266251316) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 1140973577) (lf 3244369) (lf 9445669815625443835960) (lf 1140973577)) (node (lf 8781505959783715618958) (lf 9371765730346996776988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 698136016694919176) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823949) (lf 7674485120582419595272) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283269) (lf 6420169578360718196752) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 9371846796239801221150) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 792718756098211854) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347153) (lf 7305649320498383061004) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 1105927) (lf 115457101795695841518534718) (lf 6125057705276382412822) (lf 1105927)) (node (lf 105014031999119) (lf 123154966773776) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523358271) (lf 7896071249239915102252) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 891803996086911014) (lf 15101321431) (lf 15101321431))) (node (node (lf 112709673787531) (lf 3162407) (lf 114360350015526) (lf 112709673787531)) (node (lf 1417261) (lf 6641539521041959993372) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1044943975603830854) (lf 7986864231) (lf 7986864231))) (node (node (lf 79724190736521) (lf 3228003) (lf 134153572876356) (lf 79724190736521)) (node (lf 11216124835161333678096) (lf 8265060165114212745244) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040681615) (lf 10402988040) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 7231871349203642138632) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47832447049751) (lf 7379409277394614468624) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 109962706092076) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330671253) (lf 1130537656418992142) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 8707754992490189996044) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208351879) (lf 141304358772929) (lf 8707691947592964833302) (lf 11208351879)) (node (lf 1946361873) (lf 85772107743256) (lf 1946361873) (lf 1946361873)) (node (lf 9371810785588483047582) (lf 139649520484396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474257) (lf 882802294390292528) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046280383705464964) (lf 3424567) (lf 7674728336952530599984) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 109961632350236) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 9371909865326282195008) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1130537660848177232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3457393) (lf 9445795924111591833670) (lf 1204243)) (node (lf 1080969475564880016) (lf 100066161770526) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53331750395921) (lf 738675560435449868) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202605) (lf 107761266884616) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 6715326495144419672198) (lf 123154966773776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405154423445291032) (lf 100067638165556) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116066455) (lf 1130531059751780372) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7674638246268285353998) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1138821) (lf 9372058511608756486326) (lf 6051207677487115059220) (lf 1138821)) (node (lf 101715094446217) (lf 7084360451406527102992) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564851) (lf 117661166649416) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027))) (node (node (lf 110511187435657) (lf 3227913) (lf 7305739405685070168100) (lf 110511187435657)) (node (lf 125906229436549) (lf 1245208) (lf 125906229436549) (lf 125906229436549)) (node (lf 11953940565910847266820) (lf 7822239241346715402292) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 133056612319460) (lf 1130512370469748792) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 10671480971) (lf 3293509) (lf 9003056039848619868208) (lf 10671480971)) (node (lf 105015240155303) (lf 7822203199355556839452) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 131955623329876) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1130538761970434152) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626131) (lf 83572547584016) (lf 134156257230956) (lf 99516339626131)) (node (lf 134702322573477) (lf 9371765731446508404766) (lf 134702322573477) (lf 134702322573477)) (node (lf 16174948497) (lf 1130534357749841932) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 9445804897225986129928) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 4630814725) (lf 140753864818872) (lf 8560172037099036901396) (lf 4630814725)) (node (lf 85837127663780156267462668) (lf 9371810759746200797200) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094009373) (lf 2080894) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 1130533259848810532) (lf 15101305045) (lf 15101305045))) (node (node (lf 7453250302387237781643) (lf 3391773) (lf 135250937036836) (lf 7453250302387237781643)) (node (lf 126455515504774) (lf 8855337958876459368472) (lf 126455515504774) (lf 126455515504774)) (node (lf 1468229558448218118) (lf 7379562420672666271798) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957263) (lf 3424599) (lf 135252279214136) (lf 5435957263)) (node (lf 26941189365777) (lf 7896071240443822080028) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 738675560167014408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994218402152652) (lf 6789068426640514777096) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7822230218758660702340) (lf 7379400270195359711248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65424633258023) (lf 116558836432926) (lf 65424633258023) (lf 65424633258023)) (node (lf 16309215443) (lf 1130511268139532302) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314353) (lf 7305703363693911605260) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4764803079) (lf 9445881521099733975230) (lf 90170020102166) (lf 4764803079)) (node (lf 999903581552459918) (lf 5829873772398985314328) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341871) (lf 7527172396562072010796) (lf 8523341871) (lf 8523341871)) (node (lf 1827031) (lf 11141341222) (lf 1827031) (lf 1827031))) (node (node (lf 86321394720901) (lf 3309863) (lf 129753513033766) (lf 86321394720901)) (node (lf 59926403915789) (lf 7526983236581629083676) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 7822338327135587500096) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798631) (lf 1130534361642156102) (lf 7986798631) (lf 7986798631))) (node (node (lf 114908697059465) (lf 3228009) (lf 9445777908613570691140) (lf 114908697059465)) (node (lf 132503030849709) (lf 7896161312436369653788) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845455) (lf 1130533257969762312) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 6789194527430081380360) (lf 16175194343) (lf 16175194343))) (node (node (lf 118207768879251) (lf 8855148803294062952464) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 123156845821996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 1130494775867523092) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 8707800028486463782924) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13356032135) (lf 141303419248833) (lf 9445624760937472376854) (lf 13356032135)) (node (lf 6509797393) (lf 6715326495137909162008) (lf 6509797393) (lf 6509797393)) (node (lf 8657575993) (lf 7896026214343152943150) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 936845489918836784) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1171471) (lf 3277113) (lf 9445615768031868780592) (lf 1171471)) (node (lf 8707655931444491223180) (lf 123155772080156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560226109437932765320) (lf 9372026958916594040896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960349040712) (lf 16846225512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 14161191059) (lf 3162487) (lf 129756331606096) (lf 14161191059)) (node (lf 12148170899) (lf 123155906297886) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 792718755963994124) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 9445615746041636225032) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7896026205551489900678) (lf 6420241635954756255760) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108003719927611542) (lf 1130538756333289492) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 9445525677347623534606) (lf 69826975260759) (lf 69826975260759))))) (node (node (node (node (lf 1204363) (lf 17249001705) (lf 9445408587055846572052) (lf 1204363)) (node (lf 828746454143238280) (lf 7084369458605781860368) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1466539) (lf 139651399532616) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715))) (node (node (lf 900803497552822404) (lf 3195149) (lf 8560172045895129923620) (lf 900803497552822404)) (node (lf 125356406513796) (lf 7379508360984463310872) (lf 125356406513796) (lf 125356406513796)) (node (lf 125908377215173) (lf 7527136372163099492404) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1130531062167699512) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222791) (lf 3227975) (lf 9445840948013237714992) (lf 11745222791)) (node (lf 131403384971431) (lf 7084360458003596869660) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082829) (lf 131956428636256) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722712141) (lf 1130538762373087342) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516339658901) (lf 7526956208386795044880) (lf 135255903092846) (lf 99516339658901)) (node (lf 134702591025317) (lf 7896071241543333707806) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353741) (lf 698139315632504846) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7674485122781442850828) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 13221568645) (lf 2056435) (lf 8560226080294565445652) (lf 13221568645)) (node (lf 990878240020267148) (lf 109960827043856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1130538757407031332) (lf 14832803997) (lf 14832803997))) (node (node (lf 42333143965709) (lf 3490079) (lf 8560081975002093977638) (lf 42333143965709)) (node (lf 3154485291) (lf 116558433779736) (lf 3154485291) (lf 3154485291)) (node (lf 13490512007) (lf 8855301946572114755638) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1130534361507938372) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3318163) (lf 114362363281476) (lf 44531361882121)) (node (lf 62125695688721) (lf 9371810766343270563868) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027415695) (lf 1130500272620437512) (lf 14027415695) (lf 14027415695)) (node (lf 1067481769849749676) (lf 6124994647185017716744) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17044108140563) (lf 8855139796094808195088) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107957911) (lf 9371909846634584522782) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 1130517865209397262) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014896) (lf 8707655913298387664908) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 2617434119) (lf 70927023743073) (lf 91269531746326) (lf 2617434119)) (node (lf 4362330141) (lf 6641530511643681980440) (lf 4362330141) (lf 4362330141)) (node (lf 12953575583) (lf 109962706092076) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1130533259983028262) (lf 1826975) (lf 1826975))) (node (node (lf 112710479126669) (lf 3457325) (lf 140748629475366) (lf 112710479126669)) (node (lf 130304007577771) (lf 8855148809891132719132) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614661) (lf 112163071557696) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 1153059506604736582) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559501) (lf 3244397) (lf 8707800060372300988486) (lf 114910844559501)) (node (lf 106114751766673) (lf 117658213859356) (lf 106114751766673) (lf 106114751766673)) (node (lf 1071978771065159822) (lf 1107970729612066824) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 17114718443) (lf 8560081958509419560968) (lf 17114718443) (lf 17114718443))) (node (node (lf 100615582834823) (lf 95667175669776) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 100067235512366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 882790749048438804) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463148084) (lf 140746884644876) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 9739988966106397196292) (lf 3195139) (lf 127553416003606) (lf 9739988966106397196292)) (node (lf 6510092313) (lf 7822131139562495524888) (lf 6510092313) (lf 6510092313)) (node (lf 869299194305118384) (lf 7822284274044454305838) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 876645) (lf 1044931880975925296) (lf 876645) (lf 876645))) (node (node (lf 9961448974183116652550) (lf 3473723) (lf 114361021104176) (lf 9961448974183116652550)) (node (lf 1433647) (lf 6715389547731715719196) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 112163608428616) (lf 1679563) (lf 1679563)) (node (lf 16175145191) (lf 16846274670) (lf 16175145191) (lf 16175145191))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 140751448047696) (lf 7748434236364146507923)) (node (lf 16308920467) (lf 94568603549726) (lf 16308920467) (lf 16308920467)) (node (lf 12396716465226405969936) (lf 882790748511567884) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 70926084186217) (lf 8560226073697495678984) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13745439023113) (lf 7822194185559232315408) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 109963377180726) (lf 12416639129) (lf 12416639129)) (node (lf 761931) (lf 792718756635082774) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 8707745986390446866446) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1409359877) (lf 17248985273) (lf 96766955749396) (lf 1409359877)) (node (lf 237595) (lf 8855256889685120040976) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 123159530176596) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131))) (node (node (lf 1006739467) (lf 3293455) (lf 8781541981979301953572) (lf 1006739467)) (node (lf 1324114369164197927) (lf 100065759117336) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605))) (node (node (lf 9346855575561) (lf 3391821) (lf 8560181064089500958776) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 7084369465202851627036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 138004682096667) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429720636300764741676) (lf 7674476113383164837896) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 117110136316053) (lf 83572547584016) (lf 140753998184566) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9371810767442782191646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085524113) (lf 738675560569667598) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507191877809) (lf 81373255860236) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 11074183301) (lf 115457138711704186634747998) (lf 135249863294996) (lf 11074183301)) (node (lf 1302559) (lf 9371864802941729341456) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7379517379178834346028) (lf 1564735) (lf 1564735)) (node (lf 8523620447) (lf 1130500274633703462) (lf 8523620447) (lf 8523620447))) (node (node (lf 81000833945388945089052676) (lf 3227941) (lf 8560172046994641551398) (lf 81000833945388945089052676)) (node (lf 15772000427) (lf 139648178307096) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789254) (lf 112162400469046) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7449944167) (lf 936857584546742342) (lf 7449944167) (lf 7449944167))) (node (node (lf 3288473609) (lf 3514795) (lf 9445669822222513602628) (lf 3288473609)) (node (lf 62126769446929) (lf 109961632350236) (lf 62126769446929) (lf 62126769446929)) (node (lf 14966988943) (lf 891797947497889800) (lf 14966988943) (lf 14966988943)) (node (lf 69826438324271) (lf 82472499068936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447000599) (lf 6346391609265000529936) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107859607) (lf 95669054717996) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 1130531059349127182) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818463007429755056) (lf 101164465455116) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 10134560903) (lf 17249067249) (lf 7305739397988488773654) (lf 10134560903)) (node (lf 6509813785) (lf 7526974227183351070744) (lf 6509813785) (lf 6509813785)) (node (lf 17114325175) (lf 116559775957036) (lf 17114325175) (lf 17114325175)) (node (lf 6510321745) (lf 1107976778201088038) (lf 6510321745) (lf 6510321745))) (node (node (lf 112711552835717) (lf 3178801) (lf 101166881374256) (lf 112711552835717)) (node (lf 130304007577765) (lf 95667980976156) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 116561118134336) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 1130531063778312272) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638247921714299016) (lf 3285391) (lf 130855172161606) (lf 7674638247921714299016)) (node (lf 864788446912544912) (lf 9372026939125384740892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750395977) (lf 698136016963354636) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 7674674271766769500168) (lf 17114718383) (lf 17114718383))) (node (node (lf 118208171532435) (lf 109960827043856) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 123156980039726) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 936833944576983060) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443662549) (lf 6125057700878335901710) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9740205143287027277830) (lf 3293443) (lf 135249997512726) (lf 9740205143287027277830)) (node (lf 1315079681447600132) (lf 86871619387416) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1153027620231119024) (lf 9371810776238875213870) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 942187) (lf 1130534360165761072) (lf 942187) (lf 942187))) (node (node (lf 9731956875) (lf 3375425) (lf 127555160834096) (lf 9731956875)) (node (lf 25841409253391) (lf 7822194192156302082076) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 9372026963314640552008) (lf 1663115) (lf 1663115)) (node (lf 15638241481) (lf 16846340214) (lf 15638241481) (lf 15638241481))) (node (node (lf 46731190542357) (lf 3383707) (lf 9445795929609149972560) (lf 46731190542357)) (node (lf 31339638464533) (lf 7527082316872943042590) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206733) (lf 936833944040112140) (lf 15101206733) (lf 15101206733)) (node (lf 70926084186161) (lf 129751499767816) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 31337759301641) (lf 6715398548333900709904) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 109964048269376) (lf 12953526425) (lf 12953526425)) (node (lf 679963) (lf 891797948437413910) (lf 679963) (lf 679963)) (node (lf 17114783959) (lf 9445669792535699652622) (lf 17114783959) (lf 17114783959)))))))
set_option maxRecDepth 524288 in
private def p38922 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ba98ec6550ea621323afc4630ebd4c6e64f8427085230ea98ccc2910b630ba0f7c0310122004c07341eb83de00540f5531780760a4298ac4f70aa54c4e0b581a8a62316744348670a61f18bc3354739802e032c8e347358e721a1439a48d792d2235a986c6c30de14c2e2e08620a6130294071424f88161014326824e877b043c00c43b9877a0ee421153078e761542982c45b07994c0e0b581e8a6031a0c3428760a5ff21b433852fda2e245b43b2916ea3770c1c41991ba849b0894939824ca5c723f44a948d5a5c6235297dc6b1174d4be63ce882e90eb21d44a552f7804e0b3c14152f582d606ba979c0a502354bc63278620a5df029407352e392f626028e8c22523a218820c8c19125c5499e933826714ca095453e52eb8c0a4baa976c6490cd64bae3048550a5d318bc31884a8a5cb09e4931c2751551093632b824c8ce7498c97246718ce6181433849078c6649f247dc9890806241c47d49758766260c473c97511cd4b9e35a84a90c6e17248d352e5a5ca298c12a8a7aa5cb096c1338ad4a5c718dc8d352e1a5c24b8c13c826314e14b8e9708a7b04c22a92970c25b04ea09cc5cc52df85da0bd415e80e4a3f711848fd423b844608ea0d9c1b304f209d41378a5aa5bb193433552dba5b609cc130826d149d4b6e96d8a5b04aa29c296dc25b04ce2b2a96cc5250e5d4b5e05280e4a5ab08a411180e4a5a716ac3e852d1857a0062424c8490ec14a8e02792a2a59f0eb415152cd88aa11da965c88b10eb21d448984aea5931b44257484b862a212c3b052c780b612c23edc7db258b23044b6c95f12d94b0e1b68422a583102c20e82eaa57f01040d552bd8dbe1a3a95dc2a3257346f444552b78c92154a95ac6df2567018415752b180ba49d2957c07b117b22f4956c97911194aae4a788e392e2238a954c6ef254f0a84952d1bd1295237e4bb88de924b4a4449252a3895e01ec489897711154a864d1825913793a7e26a84c91a8137b674f837f1bd94a7e02e8552925725d4495529d806e129a94dc68f106e1f2c310529984ae26f294bc9df15ce09bc6085295888611c27cec027005e3e72949c8bb252325dc489528f8c1a187c294528d875a2fda945cb29159a097452e528980be024a943c133028204fc7d85011840207ec1039010a50b017403185528f8f20dc3e352838d2e133c2465281913222fa93fc4f70a5149f6324866a8f8f1f1c310527b86fe1a640158284a4f3015c1d582a124ef0f9c463897711d549d615d80ab023549ce0b581aa81db1964232885081d303a400780eca38711748e152718c6a1244294526f88b220d43fb8863109d49b6112824ca4d71894331526988b22142933ca6504b62b5a932c27504de299a931c27504de098c527526199d6345c42c8d18836706cc531826d154906ce1338273166106b60d680110365120601a86b708ff0e5c14b409b8902101423f40998136003404c525f80be026243cc041094521de005887910ed4976054851701cd496e8d88938a3bb0d2c8ee52598d56128292bc6ad0e0549563b886bf0de5494e34c8282a4a31b94157524f877e0ac2926c5bf0b8a1882925c6d9055d49261ba8422a48f18d429652458fd220aa921c4dd24831b5c25f523f86da0f3a91ec041035d23b691188eca47725dc4a55239858e0d9290ec223243948de0b581ec90a720d442948ef92be23ba91ac043003148ce2d48620a46312a42be84a68a431ac429084a0a45f1ac429084a8a45b18d431048a392f2228a4acc97712b148ae29985390bc21882914cdc51b861882913d2231299489635c80430949243e49b890ea44725e445e522187b62a12462c16d0845220e44188c4815f08a4057430f861e0c24211521fa3be123a90ec621081a08f290dc63109ee15fc29452198a7a14ec192521785621b6437284f0a42b005c0f852138dc60ac2908c17103cd483e0b581e6a41b164433551a98c6646a2905c1190649482621d8238a40f13ec05752058346064400c5203831a067400c52019cde14f473551ff82320aec19242398c6e08e28fec6350b9947ee32b82250232093a8f3c22323cd1d7e41a86550ebe21428fcc6e5056547de21a847ca3eb10cc23d51f3921a22664b88898a3cb088c8f248a592be22924abc97112ad47c63198b4aa3df25e448551ed8dca0ac28f5c48d12ae25c4486492d92fe24b2498c8af127524be49f8930910b221449751e9926224fc47451e78c72479621a823aa3c7243c49b88c2a35718e48d551e18de2477e485897912992e9e384873092c7258c3c5497d85760c823c6c78d12c725f44bf896292cf069c24f85d2910f221c4b34a39947209545d351dd886611da8d7c3f9235d476e20b8328a3b3037411d51d785760bc28eac8c712ee2422457c97b115d474e2148c56a3a305cc12651cf8b4e176a8e6c36d23970aec21b8422a39310e40cb91a6932b26541348273135d26564ca826d14b9471e11d8237087206ba8e2c19f0435470e11281d30499470635a84a6a37f22ec8dec977118d24164c4847111132224482494390ea250c34051bb908a261446ec96911b9236e4bf88daa37305ac00c51b7844a093a8dac5a90b9d46ce4c388b7927e22da8d8c97f12f946be2188476a35b1a044a58977128546ae11180e1235310ec11d42398446066411c51a7844608e28d2c4fd0aa1) (ReplayFast.packedGroup 6 0x4d463628053119e246c9a89099099212ba9a8d1bd1296232c4ae86c5097e1b749a890aaa74f1b9425f523ba4fa192491d53518ede0c0ca0653318d8a4cc299cc4cd2671471e11191c6a3b31b149fb497f8d264f0a4bdc6c5254d25e636293f092ef01349da4971806250824b4c05d2821259e02493d292931b4c9db49478ed64eca49fc04d26c924f602d9350926f016c9d3484b8f3a212a49ac63512cd24ce31c91d8845f087c117424584420912420c8331081211e4198846908720cc421483f906620fa422c833108923d649f88f4924724fc49e48fd927e248a440c8fd1101228647e88a0912b23f444a487f926e21fa48dc9371235227e49b889e924325a4490487d92f621f248fc97b123d180e4bf8602924f25c449348b992e222e244bc979112d21ce4bb88728d03252434048f7928e1a02301c9330c0523d649a8602880723d420148f391ee100a43ec8f30805002e43e800a90f721ec005487390e6002a43fc87f00152206440800aa8631a34398539984464e629c3c055270d50be31992dca6d3016c9b452d3906e4b4a97bc69f25ed4c7641a931ca593016c9644f9d80563e728eec45523b949a641a9268a49f01ac927542d8db2495a8d4c223235147c631891f082ef089c0bb47d1906e1f42426c8351099213e41a884e90a320d44284235844608d211bc223046d08f6111823c8e2720e4389424b844a092a128c22504a109261128248879701ac1e553bd8dc24ef29b3c06b26cd03b641a80eca3f301bc8fc4fdf80aa016c7ef542b8a3a1292a14c41708220f3aa13c5a90bd150960e58018a847226c484542182a60242a0fc0fb0031507602f941b841a025a92fc20d24bd484e36292130545506607f8018a82f018418882ae85eb13fc31042ef85de102417a54158c12155aa09c7550f7150460a68090a81f1d9437548f98c06100c47c8934a81b1d0c33b86eca8171dc43765409900e17b2a03c09f01ed501601b84eaa7ff181491dc6090aa5231e36188c724764c329c4c6b12711473622d91cc916b22d420188f9927e23e218dc061256a1b7c18b831b27fd500e030937691a323f446849138c0e17a2463c8c712260a8c25883a90baa07b2a00c241013e03d29ffc2b1076b0ed421153fd82360d7c979836701561ea417952a7a4aa0bec95353fb845a02fa9fcc4f70a594fde17d877125514fd638491a4a7e7018404b53f1a59e484e95286f087970f2c90953ef8c9e17b29f6c3c10dc60ab29f5c4f70aa14fa615882af076a0c3a39cc6390e714f9e3e3862102e616d2985c16f0c41171e2e3930aa7cb0c0c15053e38d8a4e529f0c6c325954f7e08f807aa7bb1b0c25753db822200629ecc6dd097d4f5e1e591eca7ab0efc8f653d38d8a4d929e8c0a90c414f3e34b86bf0ee21bba9e6c13500f54dde3719376a7971c2c31053c9827e01ea9e3c7090e5d4b8e44a92e30ddd4f169718894a7871dec37753a1841e4e829e0d2b900ed4efe2a58620a77b01b42f384bea77718d42e753b9900e47b29dbc7990e0525564bc8954a40f13dc31045598d5600dc25384a50c6a0abc1588097012a1c0c9038559276e20a42e787a10c2e16b429680c700314ede40e87df0d1e1d2c39087ba8ab30f2c10a45558aaa18442ac53b5875a49dc967489b92ee226a4aec97112b94ece166869d0a1e4e329d8c8df06894ebe46888fd12c14eb612080f891e325fc4788402a7574ae414e48ab91fa22aa399c6a70e121e3c39953a9832e03aa9d3c3ab26d14e960198092a6fb1fd49be88d0a747201c1e945d38412025a2e8c5d10c0e174a9afd2cf26be23429d0c033012d4e7e40385eea40f1aac25284a7031a006416080c701fa481a9cec0f72737227448b53998c6e08da9bdc6170c2217a2485c90b12f2016c9bd539785420d1c46fc8df118d229e4bb88a6a72b0eac15153938c2e17a29c4c03d27114e4617b874287270e4c1c48422a71f13dc2ab538d8e0e1c729a8c3b126764da49a8891aa7171a9c01e84d92713149425253878d9212ba9c2c1db04314e0e3fb868ea70319d4951537f89b21c0a9bec8fd12e525164bc89450d0125be4bb896ea6f724549645379809a4b3e36792ce81031c24399407f80fe0004040537787820ac29bac023091d48de105923687d311ac1f453738da24a8a9b8c85b15114dbe1618422a6db15340b152ada55a242a9b5c6cf07620a8a9b4c6d105454d9e36c924ea57707fc1d592bb00fd4d9617c82a0a6c7027400c536192364d44150535f91fa2474964535d807249ca9adc31324954d661bd83e6a6af119432c926ca67b4cf4468535585c20b542115353a3de24529a8c937119d4d1648d93450dd54d3e3088526a69b1a343b0534b804612329a4c2e50a4a039a9a3c6930de14d0e9a186f0a68b24dc4a85343a522252a9a0c2fb054117c626d929c8bdf17bc30785f0a67f16a42f6495f8762257a99ec8fd12a61bb299dc6cd0bae12c299cd30d009e254403e8893926e224a99bc05f012d4cd637083d580c612fa1e9c3d3081e0f52999c031028e4bba998c3ad05464a94379532f919622764b8889ca65b004400681e6a65700340f4495f8d8a015c15148a992be22a21d3c58d24f90e8e1d3840707454ca632784b30bd14c9e31793258c8e19aa8f6c06f23d94c8e0ea86530bd94c860cc86370b9d4c7e2c5866f8c92)) (q (ReplayFast.packedGroup 6 0x4740dc8579212641348238fa300aa4b2404f8917113a03d4545825304ba4ffc57391e517fd3e6e2bb86ef0a0251f27c9d45b14e506e62bc8559212642940318099012e047400d8037006200cc0dc495392a651dc5b541b9a8b6403c028905104822e840dc8f93013e07d47cd5051848229ca5b5ca8b181e06f45b5500fa0a2412c7d1900f013e142c9ad49539516303c0df8bf6914322844a9487b90f603daa08c037281b1aac252509ba8ae03e2537c6c50da2426a494c2f9281915e62ac90a5125215e47f14929a82200dc9f945798ab229bc852909328ca4fdc04c811d282200dc35584a50a02413c028824128c642340b09389211242a417c87810af2198441190b08af303e42bc88a11251518e852946327ed5196a0880371fbf018c04b4a6fa14a504401b90930ab229bc9fb86ab094a1404848812f013251940b093891fbd521e8de829ca8cb4294a3293f694df4cd41e9904f211242441d5945b03fa090453754858492117423082aaa90710d48d3548188ae0922a3fc817215d412602a9049208d15662ac8fe2a8fb1a44252547b8bae42ba2acd0930ab2516c827824116d551e68238053209a4126a1e9048a8ef11741244a338aae13dc054c0a901c9286650c81c71465271e1b7817692c300c404a4559a14a50442ac8fe29157018404a4559a14a22ac4b0820f025e271c01890a527ee1aac252850121224e242aa93150da6252430a85591fbd51ae36f82b10032517e1b9817692c322ac4e380312126429410a93f70d56129c2528635287220842e748ab938e4e240189093214a018c99a9241274e4f6425f86bd1156083c5d1882a915707cc80d904f211205a412090a700a242a485790ab0ef21c1c1d883030e8607244558960a84718e411b535ba8be51527c9c0f510f7227443d49c7938e3f8a566c6110cd5271e8528f93284651a45669411212615544e3808302c24d6c844805328d551d618992b4a8e7249c4865423959a424c8528f93209e014484a90a71f525004014942328a9517e8f980bea82350440319241212a133c8534acd959a3f8a2acc0610ab12b3656686ab28be42947c99469212615544a48161138d51be25284a30d6a173a37ac94b0de71bd433a86f2959b2b34a3754718c9a092aa37d0a51f26517c84989c7010605842aa946f28664222a37c053214a3e4ca35d0992592245c44e9400a01f3e8c116900ea8033ea4a00904e938f51aca2d89c6a8db50d40b0545d8d624fe25d1c5c923812b36849945f00c64cd49ec84bf0d0600dc25284f70aae195c3248037094e51749d0939907fe51ac5d18acd04e22e42a35c241209d517ea2f8fe2a8d3018c92054678da61552a2fd46700c2018c01b945f0d56129c25286350a0242947d4812528d2155436987030f1e14b430b870f0d1e1f7c2e7820f1fbe4242a34d46700c65194a2f5467a8ce00dc0b08094a8cf517c92094658d56518e4a48554a8bf4294a2f806327ed517e7f190a528be4fda27dc4fb015d518670f8e210c41517e01b9093097e4cd49d393d90d06129c25284f70aae195ca2e93a12112406c9cc83f7209e0904a2f83b1215d517e564822d1f51517610a85c91055516e32b824a90ff21fc46753518a161232849d09326a14ede35393638f1e1c0a849d45b00be424c9209363006600c49db90a4a8b7017c849924126c600dca0890a4a127424c9a8c05f26c600449da5093a6a242949b18011006e00c48498033276f02247c993ff046e26bc7d4822d20354d469b1801100be4ed402f93a7277a4d44852509380be424c9de93a7276a4d4602f820d26a2424290fd1df2835425e952941aa127425c84d84cf2125421ea0d8697005a487a7f0d09b1fc2421c84593b70d8a4f4c8de894b0dde506c3499093271242729e9c05327a5516636282a0a8371a5c37749258d861e1c25789250af54d8e9b1805f28364242997c05305f20a8499780f8a8af4cbc14e54558a164a0aa29c82f0f8a20b284bc4c90986425a9afd08926be42ba9b0d3612591514634a86f4a89f1ac425253c38d861e1c9e1544d8f0e1e04859544b82d64ed2a1cc60f0c2e154a9cbc4ff00313f7e9cb8fdf211a3f8c844943921514e5e84590871fc2427423582f900a61e049cb83470cf619d4470871b92aa1c6aa24c0c30031511e436809aa88b19348db51e18a1600a434b91e12505510e4308670a88318cc11b4f93825e04ec7c9540d81ee4cbc15053f7a1321324853536380be429404a8097023a0824a06816127ee0f2c9d385550dbe0abc15882f7039a5104a088fe3213242bc02a86cd095e245c44e936301ed51069ff8019018e13fc25284a30aa61ad4a1dc60f0b9d4fde85293f728763f8c8449099211a50fe02a943da5921b4417c9360a87750449c48fe32112426484690a900aa50e6368846b05f21e049cb5437a4fa1924a0a540d80be50349d394358aaa50ce18994218dbe0abaa06c05f012a054c04b820907b242949fb855527fe08dca0689490d561aa41d1941120363ea4856822d07062c62a08d09909864252a06d01b1f52429c84c822d09922b9a9fbd0a5277a49049a853f18c662b9a9e1c4af2522252c37953b7a1161e1c84d4aa58c924c52452c65708ca46da005c8a50015298e5528a7b04ae298a9a8cfe3214e4224857805326a24b3a9dac1e903da11749d9c657236d) (q (ReplayFast.packedGroup 6 0x3e436c9367215e0abc82782f7048503e605f827b00c203e40dc4243a75a4e6c99d41858c2a187c2a940f980aa429425584c109d6429c36184af122e4a44493894b212e42a435880f921621e0c44040f9a14a1b0c02a84af2522252c84b90a9122e257449384ab286a42343c386eb0aee19dc28080a121561c243c8872e81430bf43a14009a14a04bc13d90a5095602fc03081b909820c6c36c9091055e0024050908d08d6155407c90b10ce2026c3c4875519d103e602a8795102e42bc36684af122e249c2bd85750f02140485480a38d4e4f1a050c4ab114d002605f806106361b6415883a9055e116c17b81b909ce42548488e291c4e3894711827b00aa429425584c10cba198432f90b1114242342358a49011e155418b8971122a245c48c88a3113a23bc9d680f901ee413c11f825f048609640018009014602841e2930307ca108c80d8425030a0df42dc88f892e319844b890b09493198485880610db20ac415782f700aa25c448b889d275a03dc827809d013e3ea401893d7012125c602a84af0d9a51fa450c0610db20abc17b8055065622849c38915122e47bc44e80f7013a000c04f8fa90062054c65d90ac863709ec05f831b0371229e030943491434234a1990aa8637015485284c109560184a1a831a868f1724254431ba11a4f0c85342e98d121cba13dc1b904f629244b888a11c42387c85287870d2e04c405f806109820d1ca0190a10d821bac4a6894b23de226c45386851f4e00c42aa86df256a0c6c15882f707520efc8268051048203cc04e800300124a0c0e485010a1207d484e901905d208c407543478f0e04c403084c1211e1bcc235894f11c60d1c17b82fd2842427a053c711014e0b12450d0a5017e06e437287870d2e04c403084c127c642449ea9403209e0abc85782f70d824eb445086eaa7c71e1c09884c108d61bcc4a788e3124e0d1c1a485770af60bf416385010a12198485590a921621e4439a53ad80a24eb29ebc1cd003125c60dc90a5149204bc4b84a49a13213848534971837209ec05f90a514920184260908d286625c485593e31f5129260dc827b017e01845249435211529260dc808f017e018426090a50dca4234157943323f650dc85593fb21621d7c3308a49139a20f412090af27ae413a9fdc061286642ac17b876f0d7e1a5c375894d1296253c8f78959124e1a143a185771f521c1c28090a905ca1ea439a53e38ede1a142858558a767477c37540bf817e3f8a9afc45708f947ce34e809f00520b3406091f309194d2630785cca08f208c338491d88ae4eca05fd089123a015405f81b9098250f4846491da11206e49a480bf03721304852908d0dea429a45cc50925052206330857a8ab351cc2bb427ba132136c84a40bf9fc642242ac935f0372130485292c9122e249c44e8915112e47bc02993e304f604bc44081531f52027c014850b017e03d412c8574910304bc4408013001a017c8279401048232ec07a857500061984a2a90b0910325c40488fa900664fec80d427b89824b2448b89271172227448a889723de2474029808f011a04bc13d904f2802090407a809d000632eca2a85750cc242c213dc12f03e622041049091203600b49fd8fa928aa42c4330846f0aea09ec28085090456411c85454558f5e42b42848cbb2152027417280f705ee0d8a856c48d0d42207485653fb805a04bc04f850b27f54f8e2739094a6bf06e42ac934989c24262537c6310cd115667f185590372429427584c1006e4224853909914de014c964812f122e2474948889d1296425c854935f1102413ca00824102a64d2404e80f49103017c10689711f52027c07a823f03d24c0c0b3888120354d7e84492c92522252c02990a721221bcc378935f0f061a548588811215922060128880a6b71ac43975343919e0a928f0c4090475425e34987790dd52e8635884a88ab342242ac8fe2970f015c9f145598372136c03184c1214a15645d08971214e42545c38fa8974306e4852808f041a413c0978241212d156602981b909b6018c26090a5214e42442ac90950d8a0ea41d58697209e1bc44a6894b23de226c3428fa90062054c0488209025e406c01692831976005c04e8ba103e1425ea2d89bca127192498750538c5e1732828d3d30f0e425a37ad3d30f0e46f437a504b838621ca824c4af0ede4d12823c2e501d115662ac9094a01f252c7f0d29125913f6636184af0d2e4d0a7d1c6970de13e4e31885269977140428480e705ca42a25d0c23f01e92e1e36291e08ab31a5c90941b9837201842ac8099012e00c49d3946c95cf1a543784685805251522bcc7870de506e67f190890372156484985790d0a4124964891d11a21b4402a8f9328b62e1c1d4900f0549254e350848e837306e4a3490930ab215e44a94685a112424c2ac8579037251a44a98055214a02640a9811d0da24b2448a8917123a47bc44e88d115ce3e4c2aa945b0da625243cc8685170e0ea415282f70ec21954400845f109e208c1e94b87970e2e840dd8cba970f06fc0de8b8695cf3e8c04f80f70606414c4a486910d56412c014935092a7254c82641b98af2156484981b912a63f620dcd0a5212615e40dc8ae728f2156404c811d02c23f84120908900a24b2448b889d01f2403e17c908c95cf424c2ac857912a62b9a7c9c2411f252b9e2ac809902a6) (ReplayFast.packedGroup 6 0xa9c98247238e521c8c347558f888e210aac6c8692b17162c33843c588a60f12a98c3ff288d29ce435953092cb29cc5d2491f92c61e2c2fc891f12c9558621d80d5046a06240ca95070c12020c00c92d12ac2053405755898b3218c4335558381a2560aac3c257167d561639e8844ab07031400c558190c2550aabfc0ff015d55f635884a6aaf7099467d4a7394e6099467d8a7304c2095c51b9565167d29ce5398cccaacf21a4ab35579833e173aabbc6332352469c01c80c903120062abac6b5094955ce36f82acaae318cc8d3556f8c92162c335556588765592ab6c5990cd555ae325866aaad316b40bb55678b4619c2ab2c6332a0d558e1ff8476aac3035411a956105e128e64368a39168255663198b90aa83116443184331c4f0ffc23d4a7394e65504aac8e2706ae553667d8263146d389eaad8cfb04b22cfc2198477082228dcaa680d5046a389cab0c2eb032a557e3598296aabb065c1d0555b84c633eaaacc3ff14e5546e219834b2a35555e2d485eaaaab21ac67e555399f6096459f55518b1e0592aa7c4bb0d1d553667d8a3704b22cfc0cb954b81aa08d2aa4c3592a8f21acaa2c3ff0135550e2c686708cdf1634337554194e621b4a99953f07fe026c1ab8a36aa7f095459f553d959a14b2a9dc19f074154e631783a6aa6f1cf44b142338b6a08caa7fc68729fd54ce319886d172319243364a73956207cc129825f14e654cc5c855358e560364178553399f64fc4a838b3eaa630fec04d552f90c611f2945c06d241d258e4b188449723096c51b491f923e1442539c43308764a2c5c8826904ae29ca5c8caa104a62e42a96c64d2385547e41987f306d6547aa95c45307ea11eaa88c4612a2154a61d29527882e0bb2a92c5a90b95548e20882ecaa4306948d3551f91f6211aa8ec3512a37115423e55198fe6210aa8bc86d2a1d5456323866c8c5710ac31580bb2a27060c1175511820e5112a87c62f0cd954360838324aa1700d404b5509925e261aa83c0d504755416358950385d60afc39755018082513aa7fc68d0e5d479601f8290a0ab18cc8f24f498c6608ea1f9c45307e611ea79dc45b076a0ca279bd0551e76016c02c8f369e7741547a480571e754156025804d009e4152a7ec6a528f153ee1049302a9f31ab4a7bc035052951a62709468a9eb527c1c088eca9e701240948076a8e70814a3988bd00fd53c630385c327cd08ce01c81b1044608cc31051b980ca46e2a77c6d1054153b6a3c8135255d53ae0b6837886830b1c1a054e9804204d495794c8a9cf194c93648f3826601fa183c6c5009a5164151836b08920c1c46e88f2a9cb1b1434c87870ddd538e325884ea9c305944f049538b76254a93bc937075649da2dcc0670b71537e36286f0a9bb09045b34301838221da17fc69900421b14024888d1116488c8de9253050a259ca2c82a306d610ac17f830111a723c446982d0a9b71e5c38154d980760a52149c6b70525535e3698702a6ff1aac9bf54b58d7252d2a6ac6a3070a01dc45e8284a94f00fca5354d38ca646daa68c16301d11f263e4837887d307cc1f450198d72010c80c54cf807e1adc1cd8296a99b00f425154cb82524a8aa64c69928f1531e35c8043095153169e1807aa987114c8d753c391264f0aa60c6c3099a0084a5fc69925c552f638882c4a977008c03e54b98d321afc3b893fb28f152de35f86f0a7bf007402493dea96b010c25352e3a5c601eaa59d1df091952c61819458a95f0b6421154ad89ae50aa824c6bf209152ae35584e328552e8e0208ba2a85700f4a1554a980464a8a9dfc545277d4d063659340a94f1ab4a52c395052d527e1c0949ea9471404a50c6a509195246365801d023e5242a4fc6a305094d463529350a93b007495154998d925262a4dc7b109c61c0aa4cc01d026e4a8aa4bc4f90e25525636b8702a9270db41e848ed91da0f9a9f4c06f27d15246181948f80f64ae4150548d82ae1ec41b4548b89b21292a44c2d3084551fe4938576a8fb142c60653538a0212bc9a9848ca8f74ecc246546d80a651b2a3cc02705920a0aa39c02d06fe0a129cac057272951b604f81231251519626280591fb1518e35b8296a8af489c37953e3805e13149f18284a5570d1495586f2a8ab18142f65435886e475aa00c1cf02ed413601a806120994fee91180bea73b4e7425353e3a446253498653c392a21bca978c5a925e14eb62d493eea73b18d49fc539b8c1e19aa9b0c91111060a1290fc05f012142b680786eea0a3130482850a18412024284fc05f0129423e1bf927b11da0faa828c6a50506478c247504d8db21ab480cc2b1055e0a5c8e682949f371ae414b4e27886611dc711c41105e133a612089c8997713a43d88702949300dc272809492e31ae414a491985ba0a5248ac05f041a024247cc64f0bd1229e03184e10129228e01b84e701292276285889c9143065c21c8639234d227609d89e08a631b14828452b8a56182429848818da2016c17d93608f071b9408582ae8cbf1cac3dc465d8d86132425789172522249c4a58f9a8b730c74a104575a8f6413a1f2d21f0d090f161f98476801300247f1437d8a021cba18dc055270e0bf49ce431786da0e7213dc6e3055d090e30786170aad06e68ef86f281f305dc00c40bf929a1baa004d0a5025e02fc004940304f6015403081b90982)))) (q (q (ReplayFast.packedGroup 6 0x36e2b08c135003a08a41139235044a3b3475193cf0d2e25344a891ef1126123c479807b0b6e07cc026804b2c66391c6ff8ddb03ce0814b0854219a8e39cc6798d83026a584c2a0853b1b62027c02493df111646f444d896701ee391c17b9420ac27351c7398d83026a5912a3eccf31ce6351cb21877128fa359c6c680210a7635ecb0995f0ac8335dcb1ac6b12c69584eb099640a8fb39cc6a3801d026a5934a3e8e72ac8739cc6a38d83026a590ca608e2499e733cc6c1564989de1142679c61f0c1a08a41139649246a14a47398cf30dd23b643c38eab09ea142c67a56499ce6351cb2396452c87592ca3ed6491c4933ce7398d470ec6590cb238d83003a33cca3e964dabe2592e30f86150c1a186ca3094e9297201340248ecd1c8e16e46d8547d803a591c374861f044e183411492350a5213bca3e95f11d4551f600e947d1d7e1b0c027960099e7351c73996431b061ba430f82270446183430d82291db25924712923500323aac29484f5007e1a1428585cd1bc2244459c8cf302fe22544795649a9d252e40248ef50a9a36e2b00d6012835591e0a181351afd591600e95f0a983013ca605643ac121e4c3b18e731a8e089c1148d831dea1afca5c8e25246a0064755803f283637844a88893040223cab20c129026a357ab1fc61f0c2a1542b1ec05b23b158ee04f8123063558e62a6815eac6f14ec75156358a360202b19c227044600fc0d556318e124af2b17c58902c958b63589626ac571a5c34c8e670086384ab14c6c10de1589e28d84a4ac4b15f438156238f1e4f1ab10c6d90e05587e1d68be6ac3b146c39a561b8eca1bb2b04d6091ce558661128450ac1358247785617809607dc03b5615813e048c0605609ac12360ab09c1430a8235fa971c04f0ef61a4c26686c325c558461df8e8cac1f13542a68ec6ac1b3b0c2658ed8ac174ab403d5609859a102c20e82f117a547ce28791f291c3488c4705607ac0e010c01b8d2eac0f34ec01a8e1aac0b0efc99656038a7a3b8a70bc227044a07cc10281f71c2e37c41df81e6ac034f1403d55ff809a4d02afec2fd02460d12afdc2fb177d57e617d86cb009a0d1446f82a0abef57dc17e82f91cb157de30f86150c1a186c6d182fb245157d611482250b06046aaf9d2b900f557c636192a2a7f74fec92955efa4a657b6911894d0dd957ae02d84c523b157a61138229003144fe13c913e8e431c84393868eabcf1ac435785caabcb20e43878620815b18dc05680a50c42103411d55e38b26125427a55e184e209dc4c555df83be078c00c45bd873616f2aeec45d0ca6079493655db8c7a18fc67355d988ba074c12455d78ca6075412555d58ca6075493655d388ba078412455d181ba08f2ae2c6170c2217b2adfc581271d55ee89f914f935a09644e2513f84de098c5654f8b89ee14ba040c79301013dbe26884cf1f152e9689f8f6f09aa453a337d1ad0ddd11462288ba50cde55ec66655b99002117cadac655109d567e0cb83a28bfb1a343f545bd8d6e0a62281c5fd0a0616f2193c7ff0ca2213a191c32708220c8aac5c64f039e17b2ac3c1992731556e21c95beaaab217c3ff931caaa708bc058815caa9b2154338553f83321732640c1d90431259631991c88cdf11445d28965199a18cc3374b3d81ae08da337c3a70cdd2596ac38ccc8cdf098451b4451974a19bc2288c8112ca4fc421a8b3c92cb25945d2866f08a254fc59ecc81167a21b412a86710b1a28d2a9fcba50cde114464093f190de562a4b2c965174a19bc2288c810c66469c0c4819520aa0ffca98886d18665454ada867107e611541b1859701ce004c04a81f1043132061ff8c812aaa026a640d55b19fa0d7451b4a398b6205da228cba52aa61144aa6486788aa0d8a228d553174a11444338c8088a3554c2288a38a36700cc04a4c81aa7e28da629c86d2a2930fe22a8c3e88a3114439e8ba50cde554c51b8c8104aa115459f8c3f886a30ce1ff8c328f170ffcacf445192ca2e94337955308a2221c51b825527e219243c54c3390da11ea443c32b2a611e2e336866b10aa57144c288870f15191630385ec88a327cc12a8afb086a18cc4338c5910da0fcc7138c3f08aa30cc078873d08a2545462944518c8a11443f991b290cf18cc43395b8ab9f10c41fc847aab9b019c15542d186620adc38c80bb05a1572e8f68554ab934ef49d383ceab8f1cf4ae2c4510c8a21123c5c8550aba15fc3c5871919ed56e6325866caaa719bc5d289652b6e56e4aa983ff086a570464055c389fe02baae0c45506a211daadcd5c110c656e2ae0c3ff2b82116423d84352aa557061ff809b06a256e45ed55bf832e08d2adcd55323ce340422686452b72315aadec56512c556e667d8cf710ae1c64adc55bb8d660a52adcc5652b6156de4369542ab3b1154ace55b5aa6221b40ab8670a69b1a2c9a655b38c660e9a469c2b711a51f2e3e585b4ab630cc4a9b55a98f9a53aa8d9c1c7108e46cc122466f974a19bc4368ab104be33ea337d5a9174a2ac412d825f146e3044319866eab5f0fec23d55ad8caa49a2ad5c06b055556a65588ba504a62cfaad3c86b2a5556963179514ab47218c3af55a18a2217e4331559f886a11ea8f3c0d723cd56761a891aeab370adc19882d0ab33192c430866cab2f18ccab7559589ee149aac9c58f02c555fe27f957eab23) (q (ReplayFast.packedGroup 6 0x183430d8b3905d6518435394991a952ce604086770c3e089c3068229246a14a41148227246a13b460645bd8eea15da059cb39111a39cc16482c7003a0204b048cf30cee01e43538ca3016652642de8d4b9c621a86384878f0e6116f6163861f044e18543068229246a14a40bdc7330aa102ce8f782c9058e187c11382230c1a08a470f92350a523a8c24686a11da216f46ed8ae9016605ea651ce730102591c33b861f044e1834114804f1c3e48d429494e0967339cc16480812c8e33cc33b80791672013c026804b1c8e387c6ff95e926ce00fc7468ddb040a01fa59cce73003a0204b23807a891738c474d94a71bd501e630f8227044618341148d871a963b74763801d2c8e132c0278d5100f20b2471592350a5213bc7578b390166006401f8de502f6223403d417ba3de21dc0bd848a80f3361c6a58edd1d8e591c6a8804f0996007430f8227044618341148d5b1c5648d429484ef1d5e2ce46278019007e0a246f28ca302fa060c03c92ad0915356e02784cb003a27f26a8c04f0996007411382290a163abc91a8e2b13fb4e04a76467799e619dc776474189a21d0233bc677010258244fe86a70e121e3c372861f0c1a4dfc294872e93fb27f46a880811a8e355e75584d11db13546b0c87011b06020476c8e7301023544b23861f0c1a27f429486771aae3ad43ba94210f0627a26abce730a163bd43ba8c1a9aa3586430f80810c1a27f429486771ce6348c6a18d511a7604f43ba850b0e0228ec3c1815e93fb39cc04096090cee102c20e8229044e48d417589fd2c8e360c30a861f0aae49440858229044e48d44ea82c91c4927f630a861f09b2155c9d38229044e006424186e51a46350c6a89607027a0b2492891ed26fe042c3d09555100e356c4fe883d1aad19de33b8d4698b31a9c20c861b0e121a3c410881b0fa11a2603d92b9268119de6c186770d121b5c26080810c3e107430a84130452089462c83212c26155a72fc04d27824d0262cd3b72c1119de73980812c8e1a24b0486a70c3e183433b85292c460074727804d00f6222c8de93411de91d06a7e91e326a119de73980812c8e1a24b04841d044e102c30a8413045248d426c82eb2c4a19dc026804b1c9639647078df50eea0b249de8c5510a6397c3d08c59107a398a33bc229044e48d400e807b1116223c4ac88e3124e58cc7258e591c1e1dd416494ed0af60d2462a86770cea1e843a0885b1cc558ce00e807b111646f41148227246a4d0471882c9178d589636b878f26fd1a260408cf31ce61074113840b0452361c6a58edd1ca604d43448f072c4a3abc91a82eb1c560b24b1c89d4ac4b1a24783804d026a007428584d100f6223444591ef237a123433a893f2c991a260268135003a089c114877505f64d0446588cf11c6224c1a2807b0592134471592351d5d0fa60ad89d6810333cc7768d4707d2020430f86150d121b5c2ad468987d20204b0487a30d4e1a24b2855f59ad63964723963b1b451a2626e870287d3102c20e868905d658243d1808108260fa4260942d064257d477cc6a705d21c0a1f4c53d0452089c205841d0d120bac91a9653010239cc209822508a2589419086d905620ea4b2a83e9009e3b0a1f4c61b0c1a172c75593c9112223bc44691ef1df25914a53963307d23a4ab2ac6d90562089c30a84130832186c11288211026533c1e885e9043607a2b29c01d004635dab28c61f0c2a156a4f7c9ef2c9e27c41988a2aac9f0cb419a89f893df27bc504833b140159164a98de0ac4b08a4112858902351a26b0486a70f461cd439886892c4936e694080c08103582438487931b7202043538730a9af3b0c2638eaa9a7f008400e8d66810358246dc963519e639cc6c38d4b1d5e00740408e2b29fa1a9446188931a7e53b49ef804f2c9d34fe26394d681031e4c3598d3f0d665914040564f9d8e59362a68dbc8b7b00fc2de5645844a15f42284db9ac1233cc20e840b05d636e43c986b31a7e08a41139235044a14ec2788450a9af14ec763547d8a820c7a6dcc6d32c121c243c9840b083a0bac35996250e5d34fe1148227246a130429d8d2729ae352a693c4c11a4e131ca6b8ec69a4f1304a6b8eae99e7582420e8227081608a46798db91a4e34fc91a82eb2c6934fe29d8d3f09a61334b1b4d3f9a7e131469d4d27ac1236e43848cf31ce61074113840b0452592c358923505d651f46918d2f1a860b2401394c9099222fc69f88990a9a349cb0a85010e6d51f6a3e8cf29b7333cc11382291b72591491a964bac96134c26a8ea6ac97350c2678d3aac8b36e46798e7304520894a3e8d231aa234bc6a187710592532409e88bf11c657f41a28d2705ee584e0b2811aa8fb135476c4db999e639cca3e9613099a360cb088ef50a7a1dc47128db90592532447095fcac23187c30a860d0c365184b088eccac2751f47398d231aa234bcb08c7710d7e1a64af694c8a8fb33cc739841d044e104c11492352c22348c6a88d3b0ee2131469f853d1a4e0c9409182fd28fa2f82b08c229044e48d4739841d0826134c2668d771d6a3a8c09a87710a7a0c946d6942105fa51f62c789d6a8433ad420e8413064a36b417e8be099e739cc6a3947d1b06007409a942119e657c4b084cf3a842351c7398cf328fa360c1148227246a14f4b09889312a23bd49e78eaaac8701246dc5613a7be) (ReplayFast.packedGroup 6 0x361c6de801d2ca201ec44591bd01ea381c0358e530da224fa07acef11cee36f46c380792ca258ec78387091a46011c00e807b1116226c948809f03861acc13e80730c3e18540da933b00e23c3436f92bd07d20bdc07a87930aa503d6384861f0c2a1d8439785530afa202c4048583143203d21f4d651008e007403d888b1136501a0e1c27d00f2011c6918ef1083a104c11292c11a7e3b4403d888d1116488c9488c5107d20bdc18f832500d6359c73b8e2b1b0e36f470394ed0592027c43b867516c6070c2584d679a4601e40238d3f00f6222c44d929125821b0c25894a91b3e359c6f8809f209603caa54cd2300f2011c03d888b25221b0c258889b111a52a46d38d6f1bee027c43b81c301e552a6a6086c31de253a43c394a92c8235fa628cec71cd631449298e1e9da34b0476896511d8e35ec26a84d31d7e3a8cb1a9610aca3133477643e984fa0fa4b284de59b3e4e1c7184cf39da239ac73b8e7d0d7e4a8a1f4c27d1a7e348c1f48ed11cd657c473b43e980e609f40c28ef10f26348c1f492c11a4601cc0ad8cf284fb01e4039806904fa057c6f24cf393aa0cc44f4427d80f201bcb35841300d2107418f8047001a3bc429d8e0304fa394c7078e3d1ad633cc7214e0389ae58b213ec079008e09f473e8f071c62363475a8cf389a653a213ecd3f258201e40238d232cea233c449807b1c060c0c5df967704fa134c67956779cee134c73356758d964d0415083031b4d59ce7298e59279e390ab38c4d72cdd380e6de84d31b5907066da8e031afe392cb2e801d013e0be40e0565d80fe4f7cb2e566b80f201a469180732cd639dcb398e6f1aee1354b3856739ade01e40348da700de38f40238ef12ce6524429d8e7cace713042698e672cdf146c912566b80f201a40378d2300e659ac59c95f72cde59c603484b70a76057c4ef566fabee135429d966d9c960be46da566b882601e4034841d00de0c7c691807307d159a6397857d0aa557d6afa8e3caccf0fc41fe81eaaccb10742098067064a0ab2b31c4b709d9596601d9658ac4f010cb13566185ca147c074565f82160572b2ec1fb1ac9596e0ed8214acb31acc1738294acaf13ac04a56558a3e4b52b26c3f70561592e0a3814d00f1591e0a68552ac8b00d4b1356338c3e1854942562785be56eab12c0870031584e17c824116c907060e0888aa9e70eaca7a53ab85f207fc1d593ab29e5583e4a4855aac1346fc1415607807a147496a5601883a102c111822901ca03a401d82ecaaf7131c257490b92165282a70c15512c15266113822900de0062a10c6a5005e4abe9578282a78301a400c53b7809a01ea1f2c4cf07c94ec61df82aa88ff11fc14b8873872a173a0e0c89b237a0a7407981c110e54e0617c8a04a6c7132cb07535184b22e4a983c6930ddd398eb2596011d4d34ee11182251cc6088c1128d3aa573273412989b4a4a339bc77193411c953b4673b84cd1cd53abe2698eaa9d3701bc928490191ae2402492c4c91249398e73189a104ca26d2731c27104ae27326f2cd2313d535de30f86150aad2386a6488e10689358626594989ab70bec9d893409aa31a9c36993629a97095c4d14187879a0eac5eb400b8016061a6a1c50f2c2934d635387029a4701e46918d6f0266048469a805d1b4d348e09f8139025a348c02e8d5e9a7755ec5144d2f9d563bb42628ec29a4f1b14a36492980a624a2059c6b1006e1394b13407980f257a401a8e2500f257a4205841d006a0bac69380331ce602cc1648d608167102c20e80792bd200d41758e73044602cc6c14d27844608945b18add04a60954540808913a902ce16480b299e7361c1648e2a84fb09f46bb4ca380660852628c61f0c2a183430d8d7b0592518259ccdbd05f2394a3a0ce0f05f2367a350ca31135e02ec4f946779346278405d89d484fb0b2470d417b883a104c11482250236153419040b3845a2b72040c4ab2c7d01e604080b31a8619dc75f827d1ce6591c30f86150aa2154c03c93730b72392a03cc0810cee02cc75f8d431ce633cc03c9609083a089c2058229098e1a84753923505d502ceb048e7319e6020433b80790d4e187c20e82270816185411480b30a0205ecb23827d0aa2154c3c7873305d648d469385b90e82142c7518afba6e6390a3a0cd7b26e635aa13ec227045234fc91a965282f702cc2808e7319e6020433b80792c12187c20e8227081618541148d230a1634ec91a82eb02f502ceb048e7319e6020433b80790d4e187c113860d045202cc13e8d2f246a14a4b11963e84fb19dc040861f0c2a1544205841d04fa0bac739960919e6020433b80790d431a9c35040b3ac1239cc67980810cee01e4353841d044e102c11480b309961344751923505d61d043508ecc8e83187c30a9306816739cc040964719e619dc03c80b31af6013c11382290e82359c91a96531aee27f603d888d23de4e042464741809e58243538e73083a102c13e802105d601ec44789270b7a1a846c640b39ce633cc040867700f2582430f841d0816183400e8b3904fa1d0417580b30a523a8c39994991d6902ce0598b390816107413e82eb1792089c11480190816107413e82eb1ce6007404096470cee088c0208495093e2bec62889fd1bb605fc0c1807f117a09fa4fec01d009e27f259cce73010233cc33b80792c12187c20e840b0c2a))) (q (ReplayFast.packedGroup 6 0x1f648b811d293200ec03786971de2088c09486f5127a1afc3b8894d12a2421c8f79223112612bc6b7807d01d2590c163853d24a6429248bc54d0a7639bc344c1291b6901fe0608003293200ec01c869706fa1a2403f8dd11bbe4f3c29d8dea80ff000ca4c80c1007200ec34b868906fa01cc778822300fe22348f792231ade245c2a6853b214a494c16394d0927f14ec7374917883a104c48b83251d3524f648b86f5279e369a48bc4ab01de1bd49e7920080ff080403f46f58c3e1854306861b2c0648a2344c00d129a25448f792231126123c03f8de1095f12bc70b44ef844a386c6eb86991d6a1afc377894d12a2488c449927b00fe585c74481f32c0a37ea257c18105090df61be80c1007a1574039822509ea11421bec4af000603047788227045252641be85010a4a1a2437a84ef00f6223444591ef237a245c9418e4312ce0064034893c8deb0304257837d0d12000ca4c86f5127d1a267788223045204740a180e30d12478c48b493f89de01ea37acef10a4a1404446889323de254448b928329ca390a277c227045213ba1bec003095e03041138223045203ac96a82c7023a0df492988c3112601ec277c04700310df696a811d1de208a411180eb05ce0b1ca4c8e131c1e1e1c02686c51ab601ec718888b112646f44a8896728360df2257c00301823bc411182290002006c011802109de52640a1878701ea149407582c705ce383c6ad893f0dea0df62a6893c81eb596470d4003818201cc7788225000603d4257801b00460084628855d06fa088c11480eb05ce348470d4c519de2088c114831b01d60b9c71244af9de2088c1148c5119e6359c08e80e52caa038c6b782c705ce244425790a49acf33cc62895f11acd35be28083e90635359e778822304523afc28f9655029603ac6d882c705ce012470f807b117a494a679ccf30aba01cc7788d2189e64e22679c55d00e60894b244c519de2003401e803b1a42314428080d319e647bc1f48ea30636386c0a18d3f8f0e5302690c03b001a187c30a860d0c360b1c0688cf32446494ca30813f2be133ce679888d279133ce1148225009e01340248e471b620c7408d4c51844603a408e95f11d8503d67788223045239ac02780f509de01ec446889323de488c4a88689122e03acb15930c922f140428f85251cde4a0c73346899de20b1c17392531c2513be111822909dd03d60278ef1044608a408e80f50036008c07285251ccd03d608e8ef1044608a407a80e52caa038c28085251cde0b1c1738e672506384c48884af9106494a07ac11d0d86088c01d8e13095e00f4733962b0d864d4a001c0c11de2000c08e80f51cd639f4027891700361a2248bc61f0c2a59542a846898d863bc4111803b2c56384c8248e6f0a3e12be07482c7095d03d608e8ef10446050c07a804f0d861a24771851f2caa03a400d803b058e38c4257d253252612ba344c6c31de2088c3b8868906364b54074801b007a00ec1638e1b0d324fea344c6c3009e21d49e740f59de2088c7668ebf0a3e5954b0380e9003600ec75182c71c3e4f3c9139252800703041138223044a03d434480032be23b3435f8771122e4f3c34b894d12a247bc449848f00f601fc2db8047009607cc6ff81e7077e3a34102935d1bb5245e778822704523a8c01e8019122e011ca5f4b63858e03aa50cc2e721490c6e28f85251d4d000e77882270452006c0018023004224fc48b831b127a019c00c49178c3e088c30a860d0c3608a4a3089171d4524fe11182291d6a245c718493d844608a46d689171b3d1a260608ef1044608a467984ef803624f207ac0c11de2088c11480f50d8a13bc7358689254624f601180211cce384c48bc52510170b9c07544ef81ea1b14060827d1d9a13bc344c01b254513be13e8d21009a02c4778821d044608a4277851f2caa03ac0a582e71b8638c401082ff00f513be13e8ecd00e63bc41118229044a3b8c3c394c11c620b9c075837d88a21494277427d8d8a013495340f581823bc471e8e471cb21dc4a6096591c1d030603c80c100ce393c03c80c100ce03d4778827d06fa1a2403280471a461b1448b801d1ade35ec6b2880b1b1a58f495d86951ae620546c849178d8a01e40238d2300f6222c8de9459122e0bec9518e6a922f1b1469192a31d991a2603c80471a4639dc6c38e531e0e0074344437d9da20df4b288ec686fb133449f40f58182150403c80c100ce09f4691893d01ea3b1c6c38e53038700749b940f584fa03040e1893d1de21c2403c80471a4603d436192a3095e594c00e89170d6235bc6bf89270f0e0df42bb40f584fa01e40238d231cd63afc3c380f4927b4d8c76e84cd1d7d202e6c38d651ad6364c266893c83873bc43c9876300f209f40238d2300e6089407a81c3003a361c26684f308a1070e6918079008e09f406080670ec63bc43c980f5101659449b98e5281eb3b1c6bd8ebf003a1354a6240c184fa01e40238d231de2070c07a8ec71cd636c46bd809f003a24fc9ef888d1116225c44d80f705fa3b3477886b300f21c240068d23052a0614163879306fa030249fc4d51d7e1304269966f1d4503d603c80471a4603d426686c3127e01aca4e86c3099a357c965965c927f133403c8047101600746b78d5f287a35aa405c6c3099a348c95144b18a020fa634b848c81eb01e40238d231cee) (q (ReplayFast.packedGroup 6 0x70415680f5010239cc75180c100f2348c023807b111646f407980671c8e4d042a08ecc81e71854040860d0c3e186c778800300fe070407a8ea3018235ec73982ad1a4601e4023807b111a488ca7e9461112223bc445889b237a1a9c6d8831d013e3b34b3a82fd1c8e03cc36c829700d659941bd8dff07520fc443b8e8d036e0f9a060cef1044608a428f9655029603ac08e8db105ce01240608e1e8383187c30a83010aa20c040408ef10006070435387090f1e122c0398225090613b4228448ba5b23a8a060c02100f622348f782230452508406094a0860301fc1138229003207040018ef1271601fca4c8e73083a104c0238069063e0c6cb2c830086371b5c35385bc86031a2418d83011d4e494401195f28637088c1148e311d6a0084a10807b058e223407591ef29450c0611182290eea0c0416380eb0a020c6c9a0947f11950c6e7078e430042582ca5043019ab6383ca108e4283830c0403f8e73010201e469181c10636011c77880030d4e35ec00e807b111646f40c280671c8e4d04b118ecc863b122c6a8430180fe39cc04080791a46070418d80471de2000c3538073083a104c36b949900da01a4a45831f02be594c03d888d0e820c046b58d651abe4eac6b943018832104c1e68225063a390c6fa8da30a16027c4e4830114350c7637a831d1bf619d46cd47419de231646bb46f59d1236ac33ac50b27010c76209841907b20eac9d583cd1b5a142c50d41c1808e3afca4c806d00d2070218dc50100f2348c739807f1de2000c3538073083a104c18e831b0dae5264034831f02be280cafb85bd8e121e3c3b086f50d1d0c6e03c80471a46020473980031de235ec6a8801d00f6223c493831a863b4a3c040800309b23b0a18dc5bd1d990206040801d1b0602040108e252cb23bc2156c0210046088c11480f52ca6386c28f880a8103013c03f80031de2088c11482ad0636020407a851f2caa052c075811d058e0b9c03d888b25223794a108dad270e3ad2040c08106370ab42558e731de2000c35386150e121e3c39787310a02147c29282c705ce036433a9315063a1d040a18e4b12160c6a3a0c04f28422bea18ec229044a0c74033811a8d13050c3444675809e429470d814313f90ab603c8ef1000612acb0c82ad0916019c69193731c9d122e35387090f1e187c30a9668855b013c691807b112223bc4459291237a223403c8e7300fe3bc400186a70c3e107430a84130c1a186c3a08325122e1b6403592a30cea1b246c692291c1653b404f8de510ee0a5c0b482ad06f6122c1d481ff07cd1d06691807900ce1d0248bc4ab2bea57dca774741a6e64a8c3648e588deb185420984190c361fdc427881d0fa113be7788223045203940718501058e0b9c70986a5043b12348f1828281eb138cb1640c18a022d8a03fce73001a000c20e841301821b6407a807f064a0aba03fc00d00f201fc07a8ef10006030410e84ef0c3e185411285510816104c228813f0b0a34ec23e882308ed13be30f861502961542257c27104ca293a17fc25914b5087636c800d00f200f4260807d043903d677884af0005030617f807f001a01e477880030182003403c803d1c86391c263801b1cb203d436494cb1b4512be00680c100f10bfe03f800d00f23bc400182ff01820a6c00d800d01ea12bc6d888811b8512be026812900f6222c8de929126824b2476642ff801a01e401e84c1043a1e8c28f8ef8843b087426384d11d7d087675184cb1d4d03d620e8413064201e411482252c7e052c08d407f801a01e40018ef100fe03d401e8eab007a355c026803b00363bc410e888d111647bc8de93411db2050c17f848d1c4a3bd42809421058e1cca17fc03b1de21a940608e30843b087403d40c18d4e1c243c7872f01be1cc203fc0030dae3bc4060807f043b050c76c407f8006003403c803b00fe393c01e821d05fe3aac7128e930d4a51ca1bec37d132205fc4d4437d830606044c542ff8c3618340068079007a00e42e686d71de21074111841318b247b474d83250f06278c4d1817f0306263c1f789d8843b003403c80391bc103d636b80c18f46137469a407f8006003426086d700f200f47788d5700fb1e8c69a40039de2030400184c127123abc77640039dda030477882230452000c1be807d0036008c010831b01ea03ac2578a1880fb0df400180c100fa01fc49e84ab293200f4b1b8ea680ff0304001837d00fa01fca4c803d007200ec7538e671d6a1dc427781290a7a36b203fc0c100060df403e821d1de2089c114807f246a12bc8528ee31cde392c34c817a80ff399c721807f009a399c6d6812905fe01ea257c6b129590bfe73395f70de90876778831b016208741118229001a011c037806901d64b5448b82e7023a380c70d807b1a3a390c17f8dac80fb0df400180c11de2088c114848300fa12bc006804700d2245c28f853b2caa03ac08e82c705ce01eca108e130e821bd248bce6f122e392a257c07d06fa000c257893d8a76392c026893f0a76153448bcdb5025257cc4b344af80fa1a5c241837d00060304739807f2bee12bc02486f5025201ea37ac88b112646f44a894592ce512be6d186f502f701348ec407f80e603bc0bd86f5023a052c35f87711c960134731407d86fa000c0609499007201fc257812900fa377c29e8d96895f39bc29e81271b4d) (ReplayFast.packedGroup 6 0x3fbaa08c1d50429503e3f4819f0745501e36d880e8e834c1c3a083a29c5710dc715839ca7d31c0427953e383960ef29edc6d30d1d1d1e39582ee8d1303b43a38688a7930b0c77a4ecd9d9a17aa9e0c4fd0eae1c4a9d5c4b309d94e9e20882f2a7171d4c96553838caa56fa9c0c05d00ca084a9bfc4b30aa912e60ec84b90bdd4dce0ea861ea6cb188c8e4536390720afc2115361886e0a2c3f3839e875f0ebc182535d83a250929a9c05d01294cee42a88012b693b760708edca60f0a2c3f383a2a5b300ec07352d5839655a21dec11507794b2e32a8850a583086c84fd09f04294aee2d49320a54f045c9ed51cb844e0dbc8e5501982264062949c28903360e8a947d0cb20ea0eac89352518342574246bc8d7116548a614492d6a4034bcc00692eea3e70bcc3d482eaa13701ac15750878c761882825c18f0342006255cc9710ba129ee55c81c714f5412620b8409073d406608680189987062c00c4b8ba4da47440f64a9d953a330c0de8b8a9fb30dc43e84f0d873e0e84783c03f05293bd627e87129dc70dbc00c48278fce209a76ec63904793b460c78018979f0ce45e74ecd8c2e1542763c03b07493afe01e84f49d6b469c11d803901cd3abe21c8ea78476469c01c92ee9d470b9c1d24e9390be245a746c37108453a2616e83a49cfb38ac1d24e7788460afc3474e73a5a61a3a737c437070e5222735c03d0951399e00b81ec97bf0ccc5ef4e6380c20aaa72cd1bf0501394e32c846510a5393e0d2823c9c970e1c1794d3b8c6e34ea723c8012639390e22e8422923300ec48c4d7b887235ea71ec19f0ba138c6036801885531a3c70d82a9079d38ae20b82f29c4b0e341794e1f85de0bcc15d83669c371fec402868e9c2f1d243a7868e9c2710e48d34e0f8c9e155a3a8c437069e0a2c15d82ec8e971d2c3a8868e9c17113cad84e078c2e53c26ffcb6b2ac137ee01594d49bef014c84d49e590b2279218dc4e9063503ce26480f283831a8c0e04df5809a4eaa492c131124917de3629306815b088c05645038bee140a6f8c6e527d137ae35293e28a63133c2984de580a652426f0c4c51fb11ce600787389bbf113cac24cf38c6e33ca62cc4f718b1376e31e91ce89df1afc277441da932107210ec25b0439375e34a962881eb1a8c07a4dd18666593a6e1c04f2af536f62d8958a9b6b16a4a9f4db184f257826d6c01f2c2d36ae09191f29b4f10e4aae4da386b654d26cfc6ab29351e0e03787829b370134a584d9780a64d92697c44b1a5d17ee32485fa8ffb19543fe48918c62224228fc0630a3d364e0ab96609b2300bca504d8d80b653ba6c3c6d726fd254e01689529b07017ca7d4d7f8876541a6bdc6372a4135de356829680b3016499d4d7388ae51126b7c7070e8524ce11189329ad710d411c461f8cae34721c8c3910c3d0d1e35a834692e3010c4b84d6789ce50426b2c06f274d357e22b95d49aaf19343364d51a44a4e241754d3ba34e08ec05292049a5f190ca8c4d238ff620143904d218c96117c42745978c62165c3344d1d88c204641284cf3834a334e3f485ce98b351742944c51887655da5b5c0d52ab52d8e305823c967320041e84afb9b0a360c31048f183ca51da2fdc6310afe19a21d7d1b1108a21042fd83af11e100962ab86090cd1002e04f802500152866084815c9407195c4fec109236d2796223873d066a258a4b3c65908ca213a49fc7e92af124f60e9845d0799245e3a980ec921746dc228489b886e549c1cf47fd8eb61ff4426489189ee15fc296488f8082171cabe48778c7208ea405c7570d1d1d362c093f88e831f8434746f58ffa4e0a344c4650cb203b4427874d270519d60c792d08c3f05b43e445bd809a516228fc4df29c10d1e020834689df1a4ca07448ba8d2193c27086ab0be2504431a85a9240d107635584d9291601bc2539241063b18d427b92f086371b64455859b0e050c0602f816b041207b2156c0610dc6406210ec25304be26d207ac385050903ce02d9048818315f498a40858a361cba03fc25719a5000e0018d47018201fc02e964a80ff3bc404284c101e6018c07a848300fe34ba07acef101e6018c30f86151d5602cc2a94085818203cc20e86150826186c1128063010a018402f8083063e17ac5ed8b6b01e903ce18e95e881830c74af480c109820c7477886150c36018c030808700ba017c2f582ad1a4603cc96a831b0a4a087400442ad8826107418f822513ae263c4de89e5037a03d61808df6818339cc06080791a46104c030841d00ba0c7c4eb82ad00c63bc459c80f513bd0c066fa82f91b3503d669780b301ea132476142ad818201e4778807f9aa2018c03f421d8452088c07182c725aa1404778831b055a087418040c1863a030404a421d8d4a0872060c31d1de20304b19431d801a00c403c431b844608a417380e286033a8c721943f1b590876017821c855b384c733802f09dd07064a9838526c103d6b368e6e81830554b2a4081805e1a94141407f8c3e185402e855a80073bc403f80810182000ca6b80f52c1903ce08e96551a45030603f80031de2187c20e861508265264079807900d20c7c18d80c081e701fc1138229278202042608ef1271203cc29d8d56836f1e8c39740f38c3e1854060c5570102130477880030dae01f2040c003044a070404084dd08a10206778800300fe))))) (q (q (q (ReplayFast.packedGroup 6 0x156a4eac9d513ad5c3619c8333177d58de2f396372bbd399e0098e6693ab0cb44ea570b887207b4a50818f04695c2608495d6ae0f005400681b0ad070424aec47df8fbe5a0ab82c4f701b2160c92357038aae18842d5964a91ab566c46a8ddeae03117450156ff82122292aafc2f1007e557ab7ed20304354d569aa935e93fb195c22b89fcadf71abc2fec5fd0e5d30161b5887c953b075c15383d2878f2ee4602430f878e0c3a0ddc1bb153936d631b8db4adf318dc11d54a9886a52a2a72c05d29ca024aa89c06503d10ace03582b2977309845dc4a7baa26108a0ddc1bb14f55bde018821a97e32fe45f883db18095bd606d96f3832a08d2a89c3c92a254d564b384352b62119432c926d0786541c45280ed044620d4a89842306324d5411a8327246d5bc69438f1f02723d4ab77c20d24d952c6b4294b0addb00d404856eb802e005408d56e98a9a1504275551382e21f325adcb5b04da33aa3e6c7cd06f118b6216862d2a255b9e1558e6300d60842b72c16b04915b8e35787eaadab18e40ca96d4adc35b84136826115a95b865988255173124164828d2eadbf1fa4a9d569b856e5a6ab6ec1c72d315b6e0ec805d04313b7621d8edcadb347ec1b14e2788ae389a423c44b108d5b5e219952a90cf219c23d56ab88a65aaab6ac0dd046d5b4e8fd8bb883cb079430f56d1897a01c2b67c03d25dd5b263fc96c8ad9b1fe42d785e8ad971fe44018722ad93200c39055f1877a57c400c529b8dc24a6a43ec2b7085621f29afc43526bd5b1e0078017035d5b1606d823c974f2e9c38496a4ad87201c41456c18cae18e449984f723a23fbab5fc54127f15af6359872ea677117c99d43b387ba0ecab5dd64907a15ae601c81a8ad6f1f3c2d88378a82b1814a0a56b588b625f22d9c5b30fa125d622588470fe606fc4ba56b3802e004407256b1802e0392423c643108d5abe25984f28f6f1efc2a087b6abd357a438e56ad900e20b2b55c3f508f15aa622b91f4aac7115cab156a780620392b52c6830ec1033606695dead4706fcb4c56a186e60f42b4fc73b06515a7636b868e90ff016c43f8d8c9e4b218c427431986323c92b4dc4490e7a190ca8f569988961fcc4ba8d2ead2f0bac3599692ad2b0bb401d8d76a8531f7c9694309861250a2b49c035052d4e8e40381db27463a6c2f756918d5a0bba0f0c1e12b915a3e3f2882ead1b16a4991568b8daa203a7cdc0431f355a261a9845508f15a1e22a834b08f15a16008801501215a0e3f2868ead0300eca31567f89be17aab3ec6110a511f7601f92728faf00ec01c839c8cf31f7433c87d6a94359d4a5080e6acf71c2c2ad5679801a06aab3bc3a1007e0e7ab3ac013001a039ab39c031115559b621c966aaca7594c01a839c9b2313046c8566b832e5364aad4cc7998e3012af9d5f3065159a60318094ab971ab435483a2a8bb12cc5d8c64f28b906ee0df81bb176147f6ae583229d8f00e47634491892247f2b32c6af0e61598616095c2acbb13f497856558ca2214ab29c39d2c760a52b28c6b30e61211e3f98846ac9f0db43f387e105514dbe41c936eac971d643ae868eac9307840ee8018ac87046430f9641aba201ac18f4e8d906e3a32b1fc03900760e8aae8d5d1064948ce31a9232a97b182427f8eb49e4b02aca5e4ecd9d9a3c9408f812b1f61494631c843924a158f62d886209fdf195c7f74ed19af610e41118639114224cc39c8ed11c25553e2ab855509fa553aa6cd63b29b20e72b1dc39d0d6e0e82b1bc4ff0ab5508632b9420ac6b10e40d083a3007608d2b19c06d03d9390e1b68e42ac5b369c20795ce8a2323f42884e4790aa245a46dc8551c8d0ebe22788db075d58ae03281e6923f116448f562990c6573ab11c701105d586622b91b6ac2f18d429356118fce1f8470b560d8cae56fab05c6572385581e2c393e8ac07548413d83d0abef21ac1b155f58c32182c2e6491f90ca4e2a2b4c569066e113c39e891ea92300c4a4855f3a3da156aaf8c1d128b557a64ab894eabc30174030831eaba31d74158831eab23075cac855b5882e0e3c1764bdf97be3012a91d52308f151fe21b828928fd56c622b847aab171b7c3b055858c2255ee06480aeaaf31fa49185577877a516aab4c4b50aa955862d787f90fc23f62aaec7232a7f3bd4347553581da2064729552186da0f32a8cc6572a0f49b403291b6a9fb10dc0d080db046953ee0488fe7006608d2a78d1b11a5d3f9e01880909f2b0ef41244f259e4a3e5409b8fe6a9df1814304855a9d9b3c9478d81251ea539be3278ecc96c710dc73782dd072a2d8aa76c9811a5d53a602e809529cb003c08d521fa65a487aa6bc5b50c41534632a87fd101621421c6c38d084524f60e994d11279535632b926d27c646daa68c3d10dc60abc0338248a99744c484081ff1f0d52fe1b68801079d52c602f81eca953116423d54a38516226aa50c01103d9526e03082b0a933440c87f87652201524600980e4a91720044b354898c86377a905c2bb24151d463948750a4171184905547f81b60baa727c6371c9d51de2d48cf2a8e7038431c93f8a8c3194c3808587096613cc27580370122017c08a945da87217aaa2cd43f03d9331e6638a8ca87f0dbc0b5839c998f0f7c663543d86de0e7aa12c4170749482e3aa920aa843103c1b78fef877a46da7dccfb9023e) (ReplayFast.packedGroup 6 0x47144c94fcda06e08b47e64e4f8872393a79bc0e50512549c3eb4ea389aa52e210ec65b0439390e1fe81c11af621ac4c947e386e21f8a2a5c4d3226d0e1e1128e42838321ac2a581c1229e5c420e0c54b10d60e1c0e0424da9fa39aa0e0c24d022a043c2a581c110d6264c21b94fd1cd63b8cbba8b63886e0b74751454b90d60ff4b8881c1049a207c1fe886b0a952a2e06f898d0a55152e08a810f132610dca7e8ee30a96412c1d2454b844a2d8c1239718849b09341c4c3fd10d60e1e10d81972ec10936435971110d6264c0e094fd070e09343d683890b0257ac29e87a7022a043c73587e10fce2044973810f02320894b5d854b2e9256d45458207131d152e79b86e70a9639da126c115021e0e1c43581c1049a1ee4a9f8992ad77573422e96baaa7f10dca7e8e6b1dc654fcbbad04b073954feb2c8ea3873608d2126c115021e1bdc40b881d0f42226c1448e6b04990e1e43597111046207c40c83f110d6070408c810f022a0aac75187a70a7a264c21b94fd070e0e540c782ed08223fba1c3c6e7086e384c11a84af0c0e0b6414583870fa254fa751c7b9132653f4771904b086e3a8c11a571985ba5c62bb9cdb121ee3dd489b916d09a65d6a545c27515165c8c09f95b4a95f10dc1c383951c2608d430594aeaee3412c8d356f18ada157cb78576daeda4504263915aaedf13147b8576d899a134c89a56c98c4e189466750f9832e086a79bce6d1a6e39e479b8e688383070443590f907fa453e10d8197227d43e61fe97310435439e35987368a7f1b84b6484be838321acb8881c1022a21ac7688992838321ac1c481c10a7e1ecc3d6853d2e223d4e08c971d1eaa437cb91820715153cde0278de08a7f21acb888389038257ac4358119021e04541af971d0a7e36c47a990f921ba439c10384d3151514fe435881d229e58d473541c190d60e241f88819104607043d9853f0a7a5c44757c119021e0454b8e95cd132651cc75786070bd25c2c79b976c838321acb888823103e21ac1c48119021e04541af971d0f725d84ba88439209608d4977965900360702b8cc43920963b8cb8c576da1fe43c46f090e8a8031bdc37e881d0f423c3420b953ea54316c4a005287a50e4a82b8fc6e50e41453e3d0925901d23c6c4d796f10abe453c87d56f1936209c45124fcf85960b247e74db19b625c7c4ef55eba44a128443c86b50745578e35486ad073d56d67a58f811ee23d9caf58f7ca8e7151425153fd8d56129a73ec6290c4e18945a143898712581a4c6c0431cf90876339821d0cb619cc4c6826b1341087610e825913153c7678e8f4f027a3d7a973c4372b694a1e13782631581093621b810f1dc64d841d081ab0b6609321c4c3890d1b21acbb0424d849a152e208955c87130e243d780690b0e152c94384f510d610e43d4868d023204441a78ee32cd65c42346c43906be1a34a3992e6a50f161c3d780690a9621ac3d483fd103e13d434681192e211a3621c835f28e6531c9fe810f209650841d2454b89ea151621c81a1007a08d21c4c54b0a8a161c32d83892bc621ac38083fd0f721c54001868d04324f8c89f4f1bade24a1c09d81451e35578e43595e2a9af0dbca6b55e38712264a346c4b30b0e004438084f52bc61ac431d976d081a10dc3468620aedb004438095e30c76535c02180412eda207c1d2576d8022578c02080430c760e74a6bc41b06e2535abb5c19707fa086a735c4391dc6412c1d043899cd610e42c387010f7213d491786b10952149411d40ab8872088c034823504760e2430584230156412a735d251034210e42c387010f7213d47358234aed31f5c07540d381a60062a7bc6b329ed50061b79400a5bf0bbc17692df082e1f5abb2d2252ec95cf61ca973c8fc71f8c96957678c4e28f2bb2c5cd0736172abb1c00f001a046a4d7c9af144609bc59449af84f209c44d75761aeba5d7e4ee826f15c95d7613c827113455d6e4ef8bdb06662ffa73bc4371ced5d56baa82652eb309c456057578c5218945a8575594e22da2661c03919855d4e1328a70aa5345548b684cd1ee94d46a949351165554a61328271159d29c612c8ae4895f10dca9442ff895e0bfc2578a7104d62b2a257c277095d0bfe12f82feaea31ac42504e6b8d6239aa346c7370d1a16d2ba7c40f080a0e92ba6c0331986025aba5c033074958060cd804480f3580403c5749a25a446c85c911d225257ae34b95eaae8f018c01a8094ae8b00d49a95743942e09bc58f57318336062c1de4db18ada157c4f049938cb636c40d989ad04d6264a73ec437007a010473e41c1ae624414874901f03824232ba0c4bf0d1616d2b9fc0690dc201e4b9f84bea84b4b7c17782ed00725092b9fc5df277d453e7d8850f21cd44fe89f914f04e209944d0571d93aa5c72b9ed225072e1742b9dc62719ad5ce67718422ae6f31d42428c76ae3b2f64b8e8bc4ae1b0bf417c90d093ab5c344ea57358606440ab99c72b0b0251ca5b2c9bd16d20ccc5b2487781ae21dab98d0f71eaa1344874572f9f660b3c846572dae4e5cae4ee972984c62da2b93c2652e4b09e44de5723a1fe3d5426690f0ae4304d472f571f8ace3032b8ec32f13b95c6e31386251a095c562c780d502c95c4632d92e12e2a5c42b8cc23d00325c5e3038176ae2b097c13b89c4ae270cb45415711931a09944c9570f8c2e)) (q (ReplayFast.packedGroup 6 0x18f45db47418d6a12a239cc63f0c82274a346c06b260504c67668129024604c478f46759c1e12f49cb454f88ce108a291c6130c3a155a257c64f0bd512761a390488713050c09e8f18819b0e2406644938c1e5c3a1cdc06d097d0936009800d01c50786372868e819b03344359710838300f425241a7879617a20d2c43711360e841459392819b06943ce868d0f221e6c3ca86570382069c06687e903c2491444d94af262a4ffca1c976483c31fa43ce87910f36195c40c81e1126a4c542a19617093a385ca1092d283c30934b9e958e819b070434681a5034e21ac3ce87550f361e5432b80cd03c24c54af5839a83c306943ca80cd03821a340d386572c22549a066c1c10d1a06940d387910e921d3c3cd87950cae207c40c80cd262a50e4ab48fd9297a1a3a066c81f03821a340d281a70f3a10dc3c8879b0cae078454591b728b6104403682f1019a4f620f0c1c1034a0ff440c83f1103e1a340d387910f2a195cab494bd1c2e0dc4ab085b32c66092a0d3c79d086e1e443a4879b0f2a195c112960709ea12cc25b85432c2226340f0882b11360a2c70b929b106e0dc41d085c7034e148c17884112dca4b420f0c79d0f22584440c83fd03c2069c24b854f1c2d07864c684931c2e516ca1085b32769069e4c68437298e3abc1768675095d06960e086572b7e1a3439c81a50f521ebc3d9834f0aaa069c47887412bd607823a0c55511e2069c40f956903c336c473941a583821a3439c86572b7e10dcaae87ad03c2069c3f492450f4e226c8a78289033e06948db945b08221174b1b82f11cce3cda0f0d55d0d1a070432b87ad24161ce443595bf2bd607841cdd2e721fe43a47aa8fe921e201246f041e18cb6070434687392aba482c478865710d61eb4adf95eb2b6a1e9ca5e96bb03c214cc2ae971b044a217c42a94250e8218fc33189392362504c3f6882b0fc252e435e947721f24b7c31d82890736085c9ae93e7013a36ec6a48e51025224a2b5dd561097652e2a5ec7e7297956d690586572b7e5dca3d6c7ad0dee1bf440b881d0aae185c7ec94b8ab1f06942575569931a128aaaec3fd10d651daa5ec28b0d7552e634782bf2ab951de97292d993ba302e13b898e8e83302c4f647398cae56fc21b85872ad21c04b03855709ea12cc25b861709fa13fc96c94c70e821ea439c881f07e2263477183a5246e092a3a0c7b928ee1d0296cc7e925b254fa3a0c729298e12a40208740a8ef207c40c8fd90e454b7e21b92dea5cf5d6c679d76d19e539ce8b8916d1ffa3dd486392e7226d07861b6845d03c25482679cf672ede3df2605cbe50666302a346d58f0d1a195c0e087e919e61e543cd8e73248a52bc98a93ff287251daa57c657297939ce679879d0eaa1e6c3c8868d10d6070432b958f10325c74a5793150e921d3c3f486570a86585c24e91b7081e39ca679c68d0fd221acac78657038256fc0d387ad19e64914a5e855b0c2e1824a3bd765297133ce0d3865707fa51dc2ad861719e6264aa3bc3fd13261fa40d28e4f28ee1744b3a94ad1c631a0c25f41a78cae1fa42ab855509fe54fc0d381931c62516aac7c68d038221ac2c386570fd21c0427984b3096e4b64a9f855709ea125cbb08cf30b56385aa9fc6170c12173a96cc19f03264ed4a2d468d83821a3496c87910cae1e9c2ab84fd2b7e15543d0953f0e6e1f9c359882b28c24ef4124553f8382195c34687912b7e4b64ba887a70f521e84b0c83f123fa5dca96cc7910cae1e9c2ab84fd2b7e1e8439b86b109e91a360e0865725b21a32a93c82b297b4ef412552d9ac3247ec1af4739a98e1ce43f087e70d1d1ce632b94b88d1b1a340e092d90f361eb42c385810e7243e421c8657236e516ca5e841108ba156c77a93bd00da20ac3f087e70d1e12ec733970aa827563c4218bf508922f6296cc86b25b25d82a00c4ff0aa54b6639c81c108725004a09886b2e3a4b6487b90ff1eaa3fa426a812b13bd500637e881d0f2a3c341b89400a5b321ac96c9760a97346dca30c40f080a0e7a96cc73903824b629c9c3711c2d4b6638087b921f21c0421c961128c123c68fc88f11ac94b369c9855a9be3013499847398e72070432b961907fa264a39cc657044a070421c886b103e1ce43ce87b306be56fc2ab85550c3e1184304861d09fe37c403683292096105c1d292d904791ce61fe83f11046207c43584390cae08940e0945b23f652e43cd94612a4e4c5439c806d2599549eb8e94aea8c3195c8db840f28b613cc27a9461096e25c4a2583a4a9735c7421c95bf0f7252f42c3855b28e647b4a1254af9b6243daa12c32322063d5487490ff1fd242d4973c4d306062f6a073c0170022039a2a7c37125a50936b9e8eae838321acbb081c125ce153cb08972d021e045412652e78a9e07043ce87490e9e1e441fe8819103e264cb88843725ce1044176828b072a384c3038fd90d1d4b9ea7e8223295e12bc0c78feea45310dc176922905e13abe21b94248a9f21ac2a78eae9ea744fc45097109d5f44fcbb597108a9f21acbb0886b0a9e07043ce854d0f2a5dac7a981c10a9a1e6c3ca84f28a9f21ac2a78d7b2ec1153e2a7886b07fa5c422a7c1c10a9e1e742a68795021e045443583fd07e22064b038eaf13264b3621c86392ee1453e44d92250ba140de309861d0aa1390e21892cc83830704721886b1af6) (q (ReplayFast.packedGroup 6 0x205cb168bd31ece452c84a9143228e1d9c3bf877d004245148749137293e14ec45d9135237a3c641b3858d181221746144f1985ee0c4c6c690bc97a7205c40d86ff0d4e1aacaf995212c5a1ab4348881321a22f4c78c939509a21df47c353959eea4294a128381098e527c8aa88bb11824ef48de896d20e21f540ff867d29ea4e541d491ed218d43468548f7f231e0084263915d277a41e40ff94f507520eac8f690ce97a7205c40d86a70d5657cca90962d124a1ab4348881317a63e0c7a28f87070200bc3bf82851eaa22fc460895712da19e43ea84850cfe1c7c16382cf291a3c825e9c81710361bfc35386ab2be65484b1689250d5a1a4440984c700462f4c8b2909922c21dfc1c0949f21e222fc460895712da19e43ea84850cfe1c7c16382cf291a3f125e9c023098e4ef429d90ab21a21d9c5e9919d29ea0ea4a3050d1a0f646540ff94f507520eac8f690d0ac5b44ac88d91311ec21d9c3be84c7225a448429d911ca04f0e14813549184da2d829a7c6ff01321a9c356881b10260e8c21b959f033608241798095269e5242ae4c4c71ec114e615d86a70d5a147c29d853905e50a1e0178286aa431bfc60a5461a2ca4ef48f690810756435a9a7c81b10261ab4a3086ab0d4e1bfc34386d5102e18c49a795992a2a5724a90880eac2f09b45ae560190b6346aaf9c6fd1855579e12b8bbaab930f2c6518218ab6b096458250aba15242c43b390aaab271dfc8bb558f886a5be267ac26f15ad28d6ad8809b08660d8a2b6c56d146a157c51d456d8ada159c67a555dae0e46ca126c24d12c1549e218946108f1548ead88450a69f16649a74a318ad615c45185127a14a46041c09126a7734ee46b24ca3994622aa962c0152cf13086219952297a7131c0ff9165277a4202492c8130d4e205c35586fd0d5a1bfc40d8c2b182a249460e92c52aba2a3c60a809b2a4e3084242911b22861c641038bd31ece0d5c04c555daa4e3084242911b228e42541c08bf328c2573aa92c62f2a49549e3179526aaa32dcca9dc25915e54b166148c1d182a30ac96285a513fa2dcc320822104b2097c5798a8f013610d4acf878b29520d5c1a8952b17e610fc6178bd317c62ff41b5842b10ae0332a8fc71917a54b162b090a522de45cc89b91210e320e042428081258a19e2492c6ff1026205c37e86ad103654ec614892523eb479c57989fd04b22dca492c9eb18563054614856b2aa247d4617885721624674898838104de09d45f98af3124a2a3a8fac09b08b247d4a8f5551a2ee215c1378c2f29522bcaa9dc8170bf54d3e318934f0cd1549e2e5860f0cd914e620484050dfe14cc29e85392be60ca44038d64aa3f1d7c2c18362a97f114c1fa8476a79718bc8da4e4b886e105c7255393801e003404696fca093579c3978839279540161b596a29d8f161493e48f186da0fbca9d428f87b611c2066c833056e23ec6ef40ab9d8e217c066828f209210e42c788f108ea0d543ce83f10156030c0a4941527261552055c43902ba08ec08492eb08ce02aa478c0cd0b1e3b1c8248823297e23c406780d72b2604242a68d7b09e6128c8028450a97f4124411881f019a163c76387b911e2033c061965902c6041495054bd87e252fa492c3f92c59015602a8924a95f054cb3952d5831a4b52a51c62f1aad03d601580f48b670444b30437786ee16ca9e4c7592791509601090a4918f016c463540f8896547a969c06d2b914a8621c904b1dc60e92763cec7019a163c147940e9d8f0334435828f1d8e042417f4ec7819a163c969879d209221ac147881f02ba0bfc2c786572542280c2ab840f080a13fc76380eaa827112c6365049819a41241ad9715019a163c1479049281f0d6c43582ff27cf04240b1483f907e30ba9d4c6a929454126824879d051e03342c7816502c6042408280ff1d5e033c75796111cd53abe757939f94d64e5e1358ac0a29f201c2f45049819a41241ae828f229e042408280ff02920bfc21c92dfa09608d20d5c1ab01d5453e06690490b1e05741ae828f25be4a848a752df8aaa0574a0a92df0872030c9c9d39328b601b4bb85393981209dc973c26514d54b7e17f86571406155c207840509fe5da2824c0cd0b1e058c07f810502ca4b4c21c80cf01ae3b8c82494d8a5a721ac066858f02c6042414782fea543195c08495bea417412c709514f81ae0bfa824d04b2ed14016bb695291fb33d9c2678f7c9e3345cc8a384d11f053abe12c825f14a139ce7398fe5200a0bec7f44e73ae1a5cd485a41ab802e06aa55cc55709fe03aa147c3fd051d2a2e0ed939e851f033487c828f021221acbaa48f1aaa203320d2c19f0fd2069233ac19f0fd22ae44c6428f851e1e74739428f819a21ac545828f02120524aad9754851f0334545835b0f5e21ac2c7941523923abca0a8243127e0ff478c87ad2d5e57ac33a956111e20a3a33ac6750aa90a3e3279601051e553a78cd41523923c64b4197549e3350548e4855507fa057410d82190336062c03680eb03e213fc32b85569d5f56fc32b975495172a2c43580cd1ce6042445097549ce7564c0664a8b819a2a2c5b5886b0b1e058c0849754976f066c144839c95170ff4066858f02ca058c052821b03364ea24c6c3fd281d24d6009800d01d523c62aa83fd0c9e55843d6954f0cea1f9cb1f47ad83164a823a4c63f0c82) (ReplayFast.packedGroup 6 0x1b54381877d1036204c40b8d9f0f4a4564775918127f24ef420e8679251e5094a7a90a4831b13043818123094a3e1c265858122ed048e7c384c72295002e18686d509821c0c3b1877d1036204c40b800b024604943d18797197644248cc846b2212464c8ce81a52162063416583811842549c5e041a59e023c0ca7c904d058e435c02d82fb2682237c1a1418da1620b2c1c08bc511362fa2092d14b098645da091c30d0daa1304381881702464594a3488a70a3e1fe42f28e17028e553a091c81722ca229c18686d509821c0c031858f012e51a43fc93bd0016206c40b8123024a06342a680ff2ace08543dd87210d1e006441c81890c765cfa0c6c1250daa1304381858f02c1049636a84c10e06163ca3485e512920534aa74123914e0c3436a870300c6163c04b94690bbe204c2e885cb031a048c4a4814d2829048ea0c816080170c3436a84c10e06129c252863502460694005859b049a0494031853f27f109363959704824b205c409916b061a1b5438184a50016166c253877d29f204941c086a31f92009c31a85b7293e23044b687d90f821a3c39084f90a59002e18684a7102e229c45588a301324d4c8628ffb008e017c837877d0756205c7e4830d102607cc8b5800b052e049401394f4801707cc2db837b033e40cc0b4800a834b048c260830d094a129c36a87031036205ca558525049a0494a7c8d770cf203643dd81a5013109362608123061a1294292877d1026205c12682c701b2229c45588a3013243148b5916700be07cc34d838120de0a041d588ec849b130409194ab061a129c40982ad114e02649a9824d28724c82156c30d094a14943be881b102e054c063809b09161b4415691668da30c3425284a70c6a204c0319469012e480c8da448ba1ea3a14743848a824b38ec71c848b2145048e260812502450ab616586d0824b0c342528525295612ac3be881b1026205c8ce91930d3604948588381055a0b2c884894902a64d4c2aa42ad855a054c06c910901361b462358bc4855b22ac45190d700be420414091bf126d04967808f0329f20ab46bb867901b2435c1bd9109114602649a986d100be07cc805908105f249e2091c4c1061a129425386350daa1c0c40b8fd7024604943ea87a527f11f5640b86d5061a130438184a51fae048c092876322121f5486b805b0ff61e3c395919929f2356c16490b08ff71304186939d09491f56030949b04f61fec691874b0f7504963b18cbb01660c6c3cb91092326435c8cc82cd00b6356a091c11d26a6402c09181252212367c8bb478986f60a5c893477d9036205c898476780ba024a38fc01d279919fe010807a8cf30b744b845398da24b1a1f5c50f005247ac4a3430d97a657cc49286ab0d4e1bf435686ff0d22206c40988171cb20c341f590d1118223bc29c867923261e2488046798efa1e048844539a91a14e429d867922121dac8cc46798ece1dfc8814539ab2643da1f5c8171026206c34886ad0dfa1a9c35589252be62f4c72c952107d605640a986710a5619e429c91208cf315ac2b08c188a7305646a1916e87d71b545e9830d28d2201ca4d86ff277a5484af989250d561a9c37e86ad1036204c04c836706d2229c0f98539003600c4295867907d6448233cc56f0ac227821f5d0a522e641c4a7990c6861b19e440b881310361a4437f86ad0dfa1a9c35589252be62f4c72c915d223a459484c91610ece1dfc3be838122be43c478c8d43118202641b3836911de07cc186871f07d519e640b86d51026206c34886ff0d5a1bf435386ab124a57cc5e98e592a42130c78c88bb117e23048de8957113223bc4b686790cfe00bc3ea912b231e45bc0ac809906ce07cc17b94f51b1a0ea4a4d90ce8fab205c36a881310361a4437f86ad0d4e1aac49295f32a422f4c37e8e5909863c6445d91bd117e255c44c88c111de25b433c87d5226244843b38159225a0d9ca3a82f71b1a42e23eac8170daa204c40d86910dfe1ab435386ab124a57cca908bd30dfa39642618f19117646f445f895711322304477896d0cf2350c1b387d505ee46746c6876721a651d48ca4d4382b2054c8bb852b1f9611bc2878c008fab205c35686fd0d4e2494af98bd32a421b54409881b0d221bfc3558e5909863c6445d91bd117e255c44c88c111de25b433c867f070200bc04c836706d207cc17b82bb29ea0fac6c683a92936435c38fc85d17e64d3c614467fa14a42ac0ac947506ce422417b8d8c8cf3130ca46867f0e3e19e49ca471fa2621dfc86f467fa33a1dfc882467989860e046a190f70cf21f54242867f0e3e0b1c1678fb302aa093404c959f17e5350e1c0802f05961dfc8bb8d43013207cca7a83eb07520cd4a4d8d8d21ad350e0aa814f1fae350c805548da152464c895918f22de44041c0846d17d20fac44d81f3178a026416481551fa53c6640b881310361a4435686fd0d4e1aac49295f317a6396478c90d1a1a242a4895918f005e527a868d0d1272b42343bf90b0a1a300bc04082cb21be527c8824f1997a61a9c3568f1902b2054c852916f25ee3f2a78cc8171026206c34886ad0dfa1a9c35589252be62f4c72c8369058e020484890b108de302272cd11b229642548a191470ece1dfc3be8381228a43a489b853b02b244d41b383691e320b1c72c4bd3aa4257cc49286ab0d4e1bf4356881b1026)))) (q (q (ReplayFast.packedGroup 6 0x37ee78c86b903c239546fd89709b83187430596270cf214b24aac9551e4931c63e1896b8fb2250c4b549559e9a130426a8e3b09563ab44b886b9114e489416381e10d7a1b742808c711dee229c35e86b912aa1bb45cc87630ee23a44b138ef292ab0134912850112e20b1c4a6894b12aa46f46cd8dc10e0e1d9438e4dc18956370477096271b6d3706b388dc098e331c472d87070eca57a45cc4e3b9e9a12ac2608ead1f3652d43f48e3a9e9b3d3479284cf09a613047b98d489e27354c699841f082a0c847898d369ee720dc41c868f0dba078401a9747052a0b1c08e8edb1dee053c0ac8dbb1cea39447adc77100a6356a7a6cf2509a6120c2608a631e9a018c6a44f4d9e9a00d46a44f4d8d0612fc29e86b31e5a3522674c50f024233a2796c41f0c3a1034ba3851f012e056405782f100321eb41484f259dde3c663568df49e270bec5eb4349929e238c23583489b8314f46e04eeb8ef21bbc4a6895123de224c7738e691bb237f40a18dac9dcf008c45c41e1907220dc0f04ea98a12342a750c8392ca21cbc17385011a4a00a41f4408590724d1c37987631d0e3a4492a8ee5010a3c42748c8391cf602147384e878f0e1dbc73f4875809e21d2742c4c512a5397e41c87630f0e1dec6a280851a9d396645388df0d2a38ec74084d50af1237e72c84d50dde1e1c46f4e599ce23b0436e940b1dc936de73893d326823b94760854d1b6d38ee34986951e263b9cb388ed29bf31b140268e6900461a5c71c8e810de21a5c4a6895123de224c9ba8953183216dc6e981f3007e0e540d7816b03f637e271cc697106e0e5c35b87eb0b6e123c8ef94de92371bbc9e293b68e3f39540268e791e124d0446788930e3e362448d86b9295a4b247644e0d8dba3b226fdc2c7114e1ae40268e790dba3c246fd8d8905ce52b47828edf0ed6050c6ad4dfb914e1b7478482c7009a39e420f840d016204d41788d5b2ce21dd476f4df5907220dcb4e403b80760b740a492ee98431eac6104d9f9072187421086130c163aec94d8ea49ac7007426694df267225440f98893118e4f7c0328dba9a87007400f8d629a47120c63787651de5323e287848c98e339347228e492ce2395a610c839184131be7628ead1dee1b744534c2185be594260cc4d329752e66349961a96633bbc2668d4893cf0ec42eb89e695ab1fcc7508e6107563832541cd491d8a131c7564a639d5a133c76d49e785f631ba4bfd13f2dc2273451482571369252617f8a63129209741298b3092932e641348ad48cbf107c20a832108360f3c75d8e451d1639a475b83ad0ee20bec6384299883e1054190841b079e3ba47388e4d1d223b941d6877105f631c432f92450531251e40185e8926f24dc26484cf1d4924de76084c51d51249676284c51d5923b69648ed491d7082497a48df8ede39b436e8e7e914f20e441b86b90d1d226e41c883711361a3c35e86dd1f46495475b48a39e224f3c759489b8d661adc44d86c51cae39743bd9450913725fc5738f128ff71b0c3628e488fab3bcc0598eda8f83394473a93d31b751e5e02d85248f13014c17c85248e270b2c7d446d18d6a4f2a34dc86b07f65a222f2ca4b0e3228f22efc4350469174e36987950e0514fe1ca93168a4b1b1495444f98c624c7a245c43306b211f220ed26d08a10f1e23296288687116479242c38c9a115c93642ad89ee48b214ed72d078e279a0d2c3972d01063602f80330ba5048e091916481431dd46ad400b89820c3440986d5102e1c0c005800d0142010401b81a527720abc158818d1c361e8c3cb82c3292e1c4ca9f9258834b205c3be800b0142010401b81251026206c02183a3007a006c006830d0daa130438181a51b3e1e8c3cb82ef053a42c41568f911f1a3d6c1c082fd85962f02156c2ad009e467488490411fae04d46fd42ada1ea43147e4972122d10a7618686d50e061e5c3d188170efa049440d84ab277a14f415682170646163c5408a83131e0cbc7dc41a5824a13040c684ab277a12fc10b880728c22a1a0c6cf8722ca132c8bb41259f0e081482040a180161df440d8813102e028414e8033006a0634a34880707461744092914b0982467482090b128c20e042dd8c8e831b04948b240a180160284018830d0daa130438187b10f4600d41778813103600cc1d1877d102e42c4884818d06fe0e04822418d97820b2c8c940a1861a1b5426087030f2e1ec43d187630efa205c09180a080170c3436a84c10e06205c00581a5053a1e8c18686d509821c0c40b800b034a0a743cb87b10efa06343b180a1855a459429e900b27724ef402480a10046435c8848df5210102868a89153218243bc38380a0855b0c3436a87030f2e1ec43b188171ee63e347ad8f8f277a14f43838f431e5a014405093b91e99028617e86cb05424ebc050429d9f0e452c2689176834b205c36a8813061a1df4005818d09821c0c25384a50c6a3e1c8ce8f0322ca10749de90d7210207fc1d582ad034a15749fc829d0cf242c401094f4853b0eac0ff804d22121eec2a6900b05f237d414e8021119a42c447793591aed0ab628d85250f4a1e3c8bb8fd72212466409b824d803a397a0d2c1a5061a129436a87030efa206c40988170b021b5438191591dd61e2487e87bb277a10742a69075251e432c1f38fff009623ac17c9486834b0c3425384a50c6a) (q (ReplayFast.packedGroup 6 0x25e40b3861309561fb430c85e90d9a20d4a0d8c17181e252c3f991bd26d22fdc1df8e5092ff3bcc48c8b6492f319bc3b186cd0fda334c25581670c2618647568eef0bd23a5434b89790dd639444a6894b23de4a4402c8e0500d625fc77787630dd625343f68835182e303c3f7882d128a1e9c3cd8ef30e0e3bda4bfc167083e103430984150c16164c2d0859d09e25bb401a8209234e378c4a98efb0d6e518c14a882d10d61e9c3d9897f245246da236c46d181119be6f0866f0c2610540b3890b0a823bda6fec3cf251937866fe866f19a612ac7778ead1dee13c47048e5100b63782704c83928ea39d43bd857d2d7a3bca4bcc05b12f137f633786cd0fda334c2558167107220dc30988350c323bbc75685e91dee13c434b88eb0dd620ac6168c2512961adc3f991bd257a4da472848eb806a3ab434b86cd02ce182c30c84810b963bec375894d129647bc9488e8500b2378c702839511d533fe72a87ed082a106c74b83cf075a2fea189c839106a0c4cac54ce9807e5292337c4ab19a6379c33787ed02ce20d4781883d0eda33fc2788825090220b2337cde70fda1cec66984ab0cde1b9c34186cd02ce184c30c8ead0bd21a5c6fe8ce91de61d94375894d129647bc94880591c0a01ac1df92371bc6254c40f8efa99d31a5c0b388390c3a184c305861919d137f66f38ead0d2e19bc34186cd02ce20e430e86130c1618646fe96590e5e2bec280802929663e8a6fec7ed19a620ac0b38de71de613bc4a59291270e36ec4a691ef1d5a1a5c3378683106e1034305841b299e378cafa802d0fd61234280850f1b0a5364052814b05ba469c79b4de799a63bba6d4c159013119be3668cd302ce3bbc756869713361acc35b8ef31df61d9438387c30cdd33a6b2c8c210e5e2bec73a850100521dc4a3d4cd3958a31be3568839106e0a625b2c50f15f52b160b38c1493cf0c8460b8c130e7a2f6a4cdc839106e1a3a4bbc14f1215197e20f840d0cbd0a6637d868e836f20e40db41678532266c45386d50db23e6c1bd84c1296a059c4f394a71dfe352474a8e51040e25da541c6d329b528a630e860b0a52596429349e78c161864669429993ce059c14c8b311d91279e14c8167139b35244dac4cd1d89266e0b38299150519ce339821d2572266a4aad71125c2266c514825d139906ce0d98993133628a413489b4830f3a7c6a284cd1d81059e14c8035030e35dc7cd8167124a3b2232fc15502b20bc20b3c1871f3600d46bb841502ce0174309805f04a2018432f895513ce37f24aac4c51ddd197e14c81871f3600d46bb865f052e1acc148841502ce0174309805f04a21874305815905ba14bc4aa84c51e0a36fc7048ce91b1125564928eb0830f059c02e8613053218740c3855290e73704912465f926e197a0c3c41502ce0174309805f04a2018414c84c1083e1034439809902aa05644aa8187098a38144f3897101660bc24f3c415083e0c7c7228daf2c2639a20c3c29902ce0174030805f10e6130404c815502b220e430e88370c26061c5b28e08830f184c41c861d106e061c5b28e54830f255420a841f063e20e441b8613083618640c38dbf1b521ab434786d50da60f5c2f98dc913ce37120c3c839106e09040c382f9060639e473f86ad27b5061e20a841f063e105430982510c16103411d8ac518de36240c3822d072a379a637c6131072187441b8b6492ab105420f831f0c2609446d98e491c02584c736487382ce017430982991072187441b895510e63b245b2c6ad18de1a3a439c16700be0a6470080611c9201746d9808303e60dec309841508361fec439825107b20eac1e689db16ce03c493c495582ce07cc1bd805f00c225544398e5124ee3812439c2990982182c30c89251d2a52d4240887292ab2554777816700ba0a64260861d0c261ab4b07495582ce020c02e861300be018414c861d12aa2d94637c6d30ab52d9620a841f063e184c1288dbf1cf2395470482f9030e0fe41208b64830f382472a84150836061c74b4955882a107c0b3805d00c20c7c0418839106e1a3c356828b1cf246bcb8e465f9d62130c76f4167898200d404a841f0c3a059c32f887fa9c2053c0574167806a130404b8095053220e420f861d106e103430984150c16106c30c801902ce255432f94e1029e31bcba68177041a0734b29963b2ba20bc434796e7016624947628eef1cea2bec7568dbb1ca21b4cb868029013e21fa32fc4c1006a025c14c860b0c32197c7cd893f2969368e7628eef09921f524aac29909821874305964502b2054c29692250cbf3ab476284c31db50a66260861d0c163d344aa8d492e8e38ec14c964502b2054c296922514c50a662608f4d12aa352471d803500c6025cba3841f0c3a105420d86190532147c29d814f064a02bc74d801918de5d343d68177266a08342c1858f244a197a637c41f081a0a4414b86b305e10a662608f4d12aa352471d8a6309823d344aa8d491c7600d403180972e8e3c642558839083e1874210840d0c261054305861912e21ae47cd88a70be248940f0929b0dba067c6d1897d0b9e120414c8e871cea31bc7288e9185f62f8271dc03500c6025cba38f19083e103420a8eb112e21ae47cd88a70be248945b581e10dba067c06c8da31caa3c246f38d891c7639e419082f105f602cc76f8775045a2c4271dc1591b81) (ReplayFast.packedGroup 6 0x1a3c35e86d30daa3b3c76a87070f86250a1f4c05918de1ab40b38839106e1a3c747841508361b5436c8ed51bfa392214ac0bf1e49069602f90a0817f016405f8ec48253013429240bf817e3b6c29d8ef6817f04a473a8edb025211e40d282950d7e001c3b28d49017e47bc25880070d2601640b38e950dde252c8de83e91d721adc0f08d9f26f239121f4c16700460fa477d86b712fd12c676d8007025211e43b287d30dd230ac3d9882e817f1afc3b2869302ce02fa23cc1a5052a1afc00387650e0e1a4c0b384b1129a252c8f791bd12b2164c236865f08f234f46aa891512a6349429f8d2a8cbf4e4474d447988da47bc003869302ce11e46cd8e451cba24544a98d6d1b9e14fe16e853e88f3001c23686bf02ce1e4c23c804d05460ea432f446d906e11b23c9c53d1b8d197e35f8707106e20d432f86e1101e12cc60a465f8d26197c3e189448cbf14f46e4459382ce34dc6ae8df91c7d12c600386931bc1069614a86bf000e1d94349805902ce3a947368d4109624ecc0b389151afa0b740d293171da60e544a98ddc8963008c35f87650d26059c747941b129a25448f78893122a0fa46be8501007636cc024820718310a5602c8ec502ce184c20a883c82533b6c0038715036e04a401a806309be5d1c0a7865f1e5a38c414a41299db606dc19586bf000e1d943498167083e10540948d3d0dde252c8de831b17ca391218dc2fb0b790a5e1ca91e482533b6c00381670d260fac0db93cf12962564094829705ee0bec74d8d6c852f1afc00387651add04a60b393cf1296256476d81b70d7e001c3b2870702521d0c0a5c2f705f63a6c699412982ce3b6c0038765279e008c39d81b712a2224c0a5831b0252252c4ac86bf0e0e0a5a23cc53d1b490a5e195841f082a1d0c29e921905f60a5a18dc9e90b0e277a0a5c32b083e105408e814b276e01ec1928049052f3a6c6d241b780b23b12003c0590b263a9476596591afa00a40db8ec9184239b418d8ecf0ee2001c6a094f7058e1acc01a829702ce103420a8835279e25344a791ef11c60fa4afe85011b663dcc02e814f0f4e5d140488ed70b3a334c1fc84788637001c6a094f7058e59646be8029036e3b2434b8c211cda059c3c98f730a020fa448691ef11322534b0a8db30b72537c7244007acb235f401481b71d92308473686b302ce20dc09a8007279e3b3c3c98f732c62140472483e9017b4ab49db40078d2e59646be802902ce25344a891ef112e224c258848f11e601ec16385b703e6001c02580bd1c0208ac0bf87dd1bb906de6108e6d2cb235f43598167107206dc3d185012ca20b1c18d8d41111639242be942c911704d402693b7111a222c44b91bd2c2a4d046d985411d9d0c6e0b3841f082a20d401a84e906362a0c4f38ece8b273c642c98eee914704d4026948e8b2714ec2c98c211de520f626f89772e8d164e451883d0b2639ec6e291df0961164e0b3883912f63c44b2c965129ee3d346c78d530b26166c09a89de92f7059c9e7894d23de3bcc258c1672b763d3400d84b09147059c20f84151d663adc73486b303c2391419082fb12f62f6c02684df1a7920f60b3883d1b8a228c35981e11135371634b8167296e39fa41ecf1902ce20e430e84210c26182c4a691ef107a39ecb2c86b31ae2078494d80291c7e0fa42808f730f4e209471c882c907b252c8de883d1e221acc0f08e5b27a614f46e2483d929a47bc34b81670ee220f460984df1de61acc7b98ea10a024d2a41ec837107a1b843918ef2907b252c8de841f082a3574190883d1bce39826aec41f082a2f9690c8e9a907b107c2068415064220f43d382f11cae147c17d85bd1a9d20f60b38e51106a0bec2de8be517b620f426f8d5c9f1b2534a6f4f4d9072439a148c61d0c263d320f7c2dd03de054c14891c901d13dce41c96bc9d1720e435982df0e6d370e734840d082a370c7454539845a2bca02cc167182a016429c4f4d8b72154a02cc0590d5a12ac79bc839106e1a3c74fc6d3206d3a5e284877918353a16779965915f5382695e903683df0b740a981ee9bcf0bec5f148eb881a182c1ca820f11d606b40a9823a9b8711dc647c46b18112b9e0d681af01aa5a1248ac029191d1dde4408f108a73016425584ea88db1adca6783972bea1faa1e5c061122a0efc0a781592ba2398a02cc16700b21ddc2368de71d5a3a5477f86950d862b9c4a6894b23de46f49488e851b86378c6a485391ca20f2ca328e048a73016c5c392130a7238141d485d50601334e98c8c0896cb1e7c189446d99a63bbc23686971d5911b63bb805916ca25348f7846c9b871b0c6e1446d82ce103420a8ead1d2a3bfc77d86b7299e378c408802d1e0612344bf8e7508f211b24bfc61d0c26182c30c8c2112fd2d960b3930c92f3098c4cf477780b2334c2558eef1dfe1b0c4bc88151df6186430585cb1d5a3bbc34b816710323c0c5b28de312a647bc4a686eb0eee1e147798c211ce92d96777816719d20e548f286b31de61ddc67e84f10cbe23aa4bccac50ec63ab4777869702ce182c30c85a109e212042e58efb11d62d946f148eb806a0e54107866fad0a06ba02cccd3095619bc3b1897900b23bbc47584f09bc3059c3754b65a766254a366c613082a107202cc66f0ec61b3466981671dde3ab434b8b651c0a4d1402c4b659d5a19bc3b18cd31dde))) (q (ReplayFast.packedGroup 6 0xb600388a70db63e6c0b38d331ab2016c9988d39072e35548078dd68053157400388a70d7a1ae40b3861d0c261c540168073037200a46a687790d26046c6a085510dbe42b4699411b9a6e107c20a81e10dba34cc3dc8d5306423a42014c00712e21c5420f840d00e60bc42ae802903de001c4538f9b00861874309841b0c32154c3ae805d028e029408d8091246a5cc413ed35d02ed00a600389710e2a107c206807305e200a40f7c00712e2136cba380d9244906e6003855d0372229a039c55d000e229c03981b99e323a7a039c0070aba21cc30e861300e606e4b2384f283731574309860b0cd601cc0038f9b0cf215746e094c71c9e21cc453840d0c26105420d80bf09e65b7c922880510065bb4a58805d04a219ca094c6db206d01ce003855d1b82531c7cd86b91072187421086130c1606e2016c7150aba001c4538f9b0d7220e430e84210c26182c039802d025221cc6e086f9298e13cc0dcc0bf253649120dbcd891ada36546f88d748253157400388a702523c6436e87b88253001c2ae88a71d3e001c2ae86b9106e385c3dc402d80e6157400388a7025200b46fd81b903de13cc0db41b98f021da473c86d31cfd00b6039855d000e229c43981b90ed209f427986dd005909f63698ef68373001c2ae8dc1298e02fc4398129114e1ae40dc8f1903df1b4c01441b980e620e430e84210c26182c27981e1253633fc78741298ef204a40dbc167182505ee67493ba82531ba4039855d000e229c25a84f2817f001c35c80430c16186423f40bd99d2173a016c7790ed23c22014c55d206d001e003855d036e00b474d806f091206dc01681e10d2202fc78c8029000e059c05e8eb11cf2008c284848d02861e042ac40bd817e00a400381670ef205ec6e18007005239a40a180bf0ef206dc01681e10d223a6c17b91ed02ce4f541e08ebb0d824aac77582c7052d00b605f81b71e3200a40038167005a02f43bc8693025239a47228789009a36bc8ec854d1d6d04a600380bf02ce00a40db8f19005a02f43bc8ee723de25342fb889b1c7d02f67588e791caa008c34e8509028602f4246402d817e06dc78c8029000e059c0168eb11caa008c34e8509009a1234488889500f606dc78c8029000e1574514812b026e36fc01d8d88805b02fc01480070aba28a40b38839106a1de434981b91c8a17dc094894b129e0bdc8de8927005a14346bc891900761a0c6d78d9b02563adc3b0879d0af63af432d8cd306ba27aa0dcc167005202fc003877902f706e4773413b8d8a050c3c3891a817f3bcc01681b71e3200a4003855d1452059c41b96590d663a2c7b98f4d0e46078436e80bf0a1636246c78d711ada1a5c0bd40bf836e1acc0f080070aba28a47458f190052059c75884b11cd209f4722405985f6228a016c02900e606dc78c80070aba13d4003855d1452059c6064029800e157401486ad1e323cda014c00700b2059c0168ea51a823b240148ecb0a121de405f8d7d0d0a2434493813a817f02fc01a80070aba28a430581ee817f001c02c8ea51d9200a476580350aba28a40b3840d0c1639b405f8d7d052239242988db300ba11b2148c0070aba40dc003855d052102fe3bc869707d636ac05f8ecf0b7236ca014c0591d4a1a5c003855d1452059cb2c8e8b1ee63d346be8e6d0ec60b1c014850b0d0a24348f78899129a58546d980bf0b723b3c35f86ea817f1fec1f2402d805a02fc14a84b11de6001c2ae8a29107220dcb2c86b31ee61a3c3b186bd0dba0f946c744b1907220dc7598eb70d660fa636e868e852b001c2ae8a2902ce1dbc14a8eb32cb21acc7458f4d1af2078473482c71c8a04f417d92aa852b1afc003876f02ce1a5c375894d23de1a1430e86130c16186474240bf805a001c2ae8a291072107c41b84151e0a3ac4b2c86b31d1636240f0868f1cf2142c72a86dd1e120c8417d8bdc805b02fc14a8eef1d5a001c031855d005a3a6c1f48489a86611e6188852287d300b41f481e10d6e3bea1f4c02d03c21adc30c860b0b96001c28487790aba28a477b803502ce1874309860b0c3216e41f485bb1bc639d46dd8dab15f611e4107839515ce4c5a23cce75081a105474a847708d630021f4ce9b0eaa340a016c0070a121de438a855d1452059c01683e91ca21b143bc86930dde252c8de854d0f8100b677b80070a121de43498e51106e20e436e868f0d6e001c2ae8a290d8a00b41ec92f9183500b60038167005a4ecc941402d82ce00b49d98167091216dc74a88eb1bc50a56003855d1452059c69e850909ea303205fc00702ce0a546a68d3d0d7e11e469b84b11a4a02fc34244b1800e1cec2ae8a290076148a23cc007052a34f428487690e761c542ae8a2906560fa63dc8d0a852b001c3b4873b0e2a15745148167006a3bbc14a832b0f723aa4195869300c61da439d841f081a105430583e908da0c946d78e9b0f123912236c147014a4b5c04880190312469a1f4c32b0e2a107c20682f11af214341668c5a852b3bbc35f80070ed21c1c2ae8a2902ce39d414a84ef1296253c4ac892707d236bc01d8d790a1a04ee09d857687d31d0c17b83031d36391214aceef052a001a05fd1ef017d0a5628486930ed21c1c0b384ef0e36253205fc94d212d001e05f8edb000e01640b38839106e0a547528ec90d3a1ab41f494a708da377476989531212) (q (ReplayFast.packedGroup 6 0x10d41e2483d859e0b2487d47dd8e32382a3d1c0071c511e4e00390a5059639c23b4c41f0ed114fe29f872e891b0fe42464349820e0d223bbc1072ba11da600382ec8ebb023c0b1471f9ede2e9238ec43508ed1c6e10290128e1b041c45246f988b21be22b6c56d0aca28c237cc8630f151bbe3f48e3c8dd7121487746b786ba29ca11ec63901ae08f234dc8210ba119ce21886728d2718e459e468586da117c59c467b8bae41f233cc08f043519ce1b683ed0741197e1b683ed08a60f322fbc4572b5d171638087be8b73117ca5e4593a4b6198a2bdc6310afe49f22bbc121024e3c8a2accf2b02663e6229fd1ab0e6114c63f5882e85230a4487844ef8c8e17aa271c45729a5135e879908b059e3eba25ac3f91c8512c61ae9546891b0d7404d44898c9a1206319866c88ff15048a2446d8c0a469a1f5c6bf17310f961648fd2878345842639146877743a426390f0876b194431043978caa0d0a1a4c461236d0a663248620852f10c434d429580623afa148d1070bae41620f7cfcb214a0b2487b41c387760ed20dcc7811b2e19ec38e41b7830205f4575419f97de2b840bf8a84825701849d04077823e01da03dc0490256135403d417b821211420b3c04f00424aba094c6990ddd046e90b845b249502fe05f813f025a3ca205fcfe9024e3d5205ec2c9004e143497b92812c2902863dc82ef18a901ce0a3820d011e018403940858b9a55d42e74073a90a114202dc9310cc5010e28d86af094217142df87a720921cbc39a86650e1a169432a887106ae10cc6a840298e125a94397401f85960a0a003c01f1db6001c7cd80290d72010cabc4029800e00a435c8ce90c1618642e78043246100a60038029005b010c35c923080533a540038ac509ae138c272840d1f36106c1d08193033e229c014802d0cf23bbc6a486e3151e07fc77d8ec51ca2361470286951ac500b600388a700521b8c36d8ac509c613940b3802d0e3e3532016c007158a139445380290dc61b6c26b86bd0d72059c0168085129646f402d8e491d9e57fc736405b800e229c35e816710e900b61e08d408053001c56284e300b5007e00388a7003e1b842ae8128803f007c014802d0dd2001c02dd2451f35007e014801f000e1ae43058619090202f2014c01f0aba001c35c8839106e17c4704802880b319ac43840298aba001c35c801f0be240dc2ae8007298e370435c801f0be200b401488a71f3625c40b38613106a186436d85e91d8a3bcc73a8e511dfe1cac3c3805b184a4cc461687f31d2a0fc45fd402d803e001c01684e71ddd00b600f802d000e3e6c02194b500e6157430e86130142067c02c40a1881a106c3f483a080e7001ca5a9225003e1ae430c848102f5016694f8096805b001c24184db1c75007e01480070d7200b40398ce9014202fc00f8f191bf6589c782401f800e229c35e81671d963b246ee96592c4e1b4c36c801f1afa39b476780591c9102fe05080070d7201cc6748f9b072e00b4014855d114e1af44b882c702ce20e441b80bf1d963b4c6ee96592c4e1a5400f8d7d052a39b43c3813b11be39244a78951257a238c4498ecf068a57f46d682f71b6638041df95cc817f01cc2ae8007017e001c35c81e11ca2001c45386dd1d0e3e6c05086b903c20a54309860b10721874210929b00e60e5c01680290aba1af40b3804d03de01ec44989511cb10286003802d005225c416388a702ce353c6a096592c4e3c6436e8d251a6e35347438d53027a052c9554073805a001c45386b9107218742108613082a182c20d80730142350469c81e125361b7469983cf1ab20eb478940a180e600b40038971058e229c35c8167107220dc14a80a10db21b9495e8ec91cda3a3c7678e8706924952050c073052a00b40038971058e229c08d8dfb1d9239b472486d3009a0284767411b80e60a540168029000e229c35e81670372596408d8d7d1cda3a3c724801d0f0e228c026933105f63b5436d8ece82371ba414a8007114e1af44b882c70d72059c41c861d0842184c305929b0dba3a1c0db811b0386399474e80591c81070e728804d26623a0c6ad8f168373001c4b882c7114e3b2c73d8e570dba348c0268d5b1e2100b6014855d000e229c255802d10e619e4b138d4f1b1606e46b08f1083731b4c27940bf9b8202fca63402d8956157441c8007106e1ae47048007114e1ae401681b91a6e397c3ba8d4d0da6354a0dcc02d0052059c14a81b90f0e1dd414b8f111cb659640e18290852f001c45381670da63c1472a9659038636220dcc2950052001c45386bd02ce39ecb2c949d1ae100b60148007114e00b414b81b91cf639e4b2c86d31ae2358473f41b982ce001c453802d052e0a5401486bd03721b4c36d8f052cb2046c95141b9837200a400386b912e2059c41c883711023c447848299244a1cac60942978956157474f8d4c805b059c0168297078334dc69988811aa50a5e0148167009e06e49e1829500f6007414896590eee39ea14ac029028604dc73d96591ae10a466b888811b1d06e60148e571cb659646b08d6c805b1ba40148007114e059c36d802d009e06e472b8e3f2cb2050c08d94c48373001c02788a70db600a40f78e75009e059c0a181b9276d07be37480070d72059c00f811b2cb246446f4933119d23a620dcc16727c1046e00386b902ce00746a18ce9036d) (ReplayFast.packedGroup 6 0xb1c0a08d6d25ee034c72b4141862636940278e3f1c9a149429181490282277a3c8c6bf000e013415191bd1296375c3c4881f1c691e2634c92128a4b1e2434f85231e06013c1898059000e34dc6a28d331aa634c43b786990a4a34a40038d310d8a04a44a692230f2202944a591bd103235644af8d2d103e355407a80f31a551e460038d31107218743058d25004e4bdc9298d4f058e034e3d480d30e611e262918f03009e016430e86130f12155a292c30300a614923c4c613082a10740bd925e8d3f25fc777452392fe3bbc781804f1cea016423a8613082a11e4531869f006e5074936829d029a148a34fc6130c1619aa02cce750c26182c41a84750f3a016232ec0070d321a5471a4579a9be1bc43608e6088f3352426a8eda8627013c78184791cea1e741894479809e39d481b818788f23a6a039ce791ce21324736404f92fe3c0c41c860b0c320cac0398769009e00dc0c386b1271255f439887630f2215e4095881f0b9d15e630e86130c16186457d832b083e105419080070af238a472882c92bf515e60038f091c66396c34c8527a9921b14af64187809e1874309928500e6061c02743459caa39242648e4c85f70b2c7794187806e1874305841b0c3250749d0809502ee059c063852c82cf182c30c946e8277184c30c94030bda3592050c613082a051c49b404f80e625fc7818007014204ec17d8167214a51347168e2f1a6238840a1804f25c6006c32e416782ce061c1a2894d1296488c9489253000200849ee8d40868b15e47708ec10ef61b0c09441679dbe3c146a68ec902861a7c265816685f70cac3b488390d621cc43c8903682770cac3b48007107204ec35893890e621d8c3c882fb214a34c47108d691ac238ca17dc2c91b1236046928d7d0286530209dc32b000e04f41a28143027638bc7828d3f1d9504ee1a281430e6e00f400382cb0f0238b4710804f0cb90286039897f1e06001c09d80a1068a0bec71682cb1e090d160038d310596353a17dcf0312fe01cc09d80a1065604f40dcc4d5182904f63c98ee0814304ec00380a1027a42947708d450d3200843bd92532446253437686c10a4d04f6050832b0ed204ec6a48787065613540a18c5513e64db43dc40a1814204ec0038e2d1dbe3c146a687810d3e050c0108283117622fc8de895711c60d1417b82fb0a024e34784854d1b7e06e409e42fb807a0cac3b4840d09460bec6df8069014a34ec07542fb85ee0be409ece9b1ca9028609d832b0ed21874305852d0e6e028476f8f051a9a36243c0850d0286316c4fa96390f71028609d873706561da400382fb014204f469240a18f0e0cac26a8143014104f63c387370656001c09e80a109aa352239bc0070e6e25ec717473785960b246c540a1814258e44f942fb89560cac00390a51dc235146c0877b026a532447088bb05ee46f417d8e9b1c990bee0268db682770cac3b48007107220dc35893890e621cdc3b187912e3e1e2409d90a51a8a36047728e4d026a0bec470413b8656107c20a83210276001c6998e111cb63a8c6b6413b800e1b143cb813b1a6238cc6b484d505f60074451413b8d320b2409d8d248f2f2f1c5df84d505f6354a3c4c0071c5a3b7c6a68d891e1239540a182c92bf11da6003841f081a0bac9c4876880e725fc77780731db5149e40c8ee880e73c0c2938073099f133c60a40f3807246e2039c787000e387434c80f3058e0b246bc80731c8a1e2469e813b89aa008409d47899c8a001c70e8699081a182c0188a630f1236bc02e814701264c2410791a680e7001c70e80f3059235e43cb8d3d00620184455809714c601ca3cbc0071c3a1e1c309841509aa050ca608ea51aca114448595dd023247e2079c0071c3a1e1c0798d3d09aa0084a2b925281e7107c195840d000e279c1758e1d0d321e1c01887971d6e28a472280f31d4a018c04a811d028e3d6c6d74a298062106c30c812b00c222aca0e81772b051e5e20f832b081a001c17580310c321e4451487970dbe493c095806111560314a354a29806220e43098415106a1d8401486dd262a036402e893781265bbc97947979c8a001c70e86990656107c20a82f7063e153475289370f2d279e5318bc68a4f25fc2938eb114c6001c70e8eb30596107c195840d05da2f1a293c60b0c3a149c195897f000e3bcc34e8a310d76279c528877b145242943c9802f2bdd28a65288007099e28a47144a51800e107c195840d05da20e441b8e2d1dbe0b2c2848781189e316c26187b91c1a1a3a4f3c839106e279a518c81f1e0528a63bd869d005e0b2c9fd49e78d7a1a3a4bfc8231e0525ee1668d6892ef2f5c5e182fb000e38cc1658f1092e335949ea85ec92b31ad40f0495382de47444a1c405234d223e296888f24fd238616488e092631b545e9870281a71cd43588528818f031c069491b819e51220dbd0111e5e07d479c419f836e067a48cca6b1512095c52849158d6658c2488c0112655143e488850f1f9614247e0450f8a1a143c89b4911a2de3f4c2859142921b162427a407fa6a22ea403f8b4692130aec47548f3820e5762475c4612a19237e2b588a78b26377a1a4c6530691226e19b8899889e54da440c4531101225e1f6923e912b18fc6ef488d88ae122a445c0d505d522061f6949290cf219c04d40cd889e033243ac10b064521ce38087bc878b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac1c18df280cf1ba441586190c2617b401b87690dd2001c41c840d0c16106c5d19665073a05dc0b383cb1d2a019c09d851d00e604f417d93f680cf20d45e18bd5179a2f043f980668797018c04a8583018e4fe2176c0051e060a8402780d3000e20e420f840d05da204418d892514c6147c29d82eb2cca04ec73a80b317a10c6e41a8c17082a106c1e68bf70c2618642f68ad5181d0bb660a80050542013c781840d082a20d44928a6300c60bb40198095060f11dc2c6887085db001c20d840d073e05045f940d3800e103420d818d073a034c176814117d624949de831a85db063430c860b01a61734003841b081a0e7420f861d106e184c3f586af05da0c1c018813b0a5e48745e08bcb17922f1c56e848503063762183c40d0c16017c3098415106a025423b88710b1a19aa069c18d00be103430984150c1620d401b8167012a11dcab68870809f0a840028f03009e1e8c0698007083610340c6839d1d2a39446f1927b06fe22ec46091bd11de0c1c1d688111dfd0c1e72886c51d2a105420d936905463b1402993bd1b760f3c0a683e707c609cc50640d38f4620e4309841508360f3474a8e511c0a0eac5c388c923de488c93d8de317463ab40178081058e599477988b91db649b42288b8d124a0904069404f800e38a415080051e06013c37488351d2a061c41593bd1d8a37ac7568037266e07cc10481671bc6423c234857b10e1013e00282a107961054309841d009e14ec20a841b079a001c206839f106a3a547288e05030e3bdc36281fd075649e4649873d1921013e031841b000e10341cf88390c3a182c41a8a63006e013c36e8761030e148c18392fb0a5a054c04a430794c6513c1834523869a0252027ca63006e1ba430e882b266a013c70743cb800a0e0e74a81871ca23b1470281fd24ed061e0c38e948637106c003840d073e0c4e20d8415079e3a54728961f1dfd0c1e77982b9994e30ec38c8caa85433bbc7818005000e38a440e8007083610341cf8e951df60e045f941c98066017c0b581ed264e06ba0c3c3811df5052e0038e651c2a0e047404141800e050470c8e35070637320a0cded07020e146ea413b800e1cdc70a8d71059e39ea050c6d92935019e0038e3706fe37ba02cd475030d013e0a69352803746cc10a40058d3e006c0028059009e3c0c40f88190cba019c4da8eff1ca214ec3608ef70ee24cf418d4067800a01643098415027e242c228810913bd016600d8005009e3c0c02c806680f7499c4e789b704a6267202cc53b000e207c40c865d00f6147c05980591b2a39842938e3680b314ec059865d000e1b04376894d0142488c02c8e1081671dc477b40a18cba25344a59223237a4f4c003809328f214f46d040938c3a184c305861915f501ee32e832b083e10541908d331ab2354c6aa86c50ee2052c3e186ed17c225344a287a70e0e353a033c00500360cac0278f0300ce024c40f865d1a9224943fd855d000e00dc059807b1c423924765877b0dda25344a59223237a53249e98d7d1b66055428e92ee80f7249401b87fb0656001c30e86130c1618647148e5100f61dec376894d1296488c8de94c91b1a1f0457d82f700ba0282094c0071c520b2c03d40938ed2249203dc7d51249019e002801b009e3c0c40f88190cba15e44a5929100ce23b473040679a92001c2bc894d1296488c8de80671c423924a6493d312be35f46d98e0102aa00c402e820d0125019e7f08e5080b353246b6401b800a013c00d832b1aba184c20a8059077e273420e40598c2610548f68d49027e26d4485845113be041cae6401b8656184c20a801b00b204ec492841c80b3018420f841500b100160028e7480b30efc106941d2c0a398c3bb8098803704ac030841f0c3a105420d8619006e29241e5887f01f10016781804f0f46016423a87b3103e206403386c500f6006c0028d4880371b14266802109a63b14756853b1dee006c6cd80d38a7a36ea00dc8c9237a488c4a5828317320b1cb0e8ef2800b36a40ac81f3041a083c1b3836905ee0b1c06988c9119a488c45482830002006c002802b26a637bc6e58d9904820ec40e440d39b1a0a8402b80531c0214f46ce407b8d8a184c20a86f1129a252c4a89223237a224c03d890b083a0544032925f1aaa03d4695816b0416231c29e8d4080f7013401085bd0cfe494c17b811d2471019e781804f103225fc03386130c32394403d8b3112e23b1203dc0611b5205641068a4902762492033ce510c261054485841d00ce0c449d8404f9e061a7c0278059903e1972027cf03009e206477f404f8d3e3c0c027831300b2148c29281291f1a034c34f8f03009e0c4c02c85230a4a04a4362922300f62512069c52301a620d43f88d0080f73c0c027831300b2148c34f8525025220d468086c5000e20c4378894b12a246f444985bd0e7e0ae47728e331a3e0084142925300f610ac1834129800e20d47088e4d1cb638fc34c80210ede1afc23a8129129a253c91189271032494c73082c7028225143838e570f521cd443885010cb615ca0a0c7c3103e3972069c5250d3e148c781804f0626016400380d31c66396c34c804d2425034e292869f0a463c0c00380d3009a1e443c488191c6d034e34f86bf0a4a148c189804f1e06001c41c861d0c1638447268e3f00421dbc094894d12a2488c449925300f6) (ReplayFast.packedGroup 6 0xd824a5c75327051ece31992dd0f661222492c7df124924de2d4864f0976251a493c62f2add249631b92052369246642d8a4c834f47b40d349158f7a1c243df487b90d25452028c051013e21ea236c46d24d923b645194f90d5a51a436b84e10e0655843fd46f389821bca26dc03700c6136c04a45ab8b560ab2466c30d2d1d061e12582490c0a061a0f6c011001a07b2463c03527e522fe7cd852a9173246445acb7304a60974572483d907a3ec2418c3f11061176643485d8825320dc09441418c7205022fbc4310bed1f4e1ee90048c1f183c3e9474786b61d1a39bc62f0e6d225642b8894915718bc1d941a5806606921f1c65307c522a62199686802f004400b489788a6225a342c3f10d090a1e3528286829721840a548a38d5a5a4a445d50717150aa622d82a890ff10acb4d48739cce5282418c45b2c9d2036327954e9017190ca074809aea255a23fdce1729711fc620c94d68fab1184b2147d38c36381a3e8cd7b28e51f1e35393a88f830ff4b6f468990be1a221bac3750fa11ee62d483cc8f5306d41e6432788b2218c193479d86e60734982474781b21d1a3cbc40514051e4e21d888a8507009c6dc82828f2318fc44d427b896609ea3c4d27d03aa575c29e85ee8eef0fdc9d146458c8a19a23b4c1090e7f1634a1b464b8b32192a2cbc8690b2d1cde32386688e6318fc42243af90660adc39e83ae819b0dac06646f1916a18aa377c58525fd1b363668f6104063cc2366c207040240a2361c6c303f6080480946c39e6207d479f46bf840e07ec831469f8b3e4bfa34ac40d234d19fe3198ec68c9718c4a9e45f1a4564b322bbc6492a1d15662bb85588bb3167443943898fe60e222dec62f0cd115d62ba9098876719242c2866887130dac1d941319d9a04c41c48f27026a3e5a2bcc06500da4ffa2b9c5e513f514be80c832481cb004c00680e48183193c25980c08a5b1bbc912898c88f3004c006847887430db41f783a08a4f545c3f5431b88c25112189c8610c961ffc18995990ce2181c18d45258212516a291c461020e092228fc461060d1256196929488f319349ae810104950b0e21a86331e920b0c8d3441d8cae0fa68db95071a750f8e2d881df0bd9005e00b80151cd50f4640688090d1d0b0e16180f31ae50f3625984ae863f0aec18f91d7122a0baa1e5c2bb01920444ae14383914a1504076434587fa085218dc53b0bd10c4e328884c860f1934a2291b924d90bf62c2867085471d6c405404d80420134b0482a285f730bc176c85918110abea4f87c3117625bc3fa42a1811a589213dd439265103ce05280f283c346dc0c3c4050475059e604885d1855052e4008d2080ef1c241f440498f8e49343f5401d8092007403b4141892a0374294413d8afe50ba09dc5a70c7a1762094c41b081a001c1ce87ea81a7191ca1340b3a876543a049c65509fa1d5c2ab4073806e018c26d84bf0be20c74252406787e248fa02ccb3f04ce28da027c9951542288c1338b288087052411d401f806e128a004c27b07a20aaa002cc1500120a84002804f124a298c29d8e95003e1a540038e291d5a3bdc269802f0d7e3524a4f8043244639d44a680b30dd9013e00282a100123a5400f87d3000e106c206839f0d2a38a40c3804f03c21ac47798059008639d43b482fc80b3001c71484791a9214ec0108ef7293e1afc9138b98809f1ba476286c3166213246d18edb009e488c4a686ed17321dec77b8b651ce9013e76284c90dd22cc40038e290c3a184c305861925ee0a0457d812900e5007e00f8e948087359402c91ed1b5205640ed8ca2803f010c6a480071c523bec34c804f14c6249475686e503c214ec01786af1dee3bcc35f87650e0e019c4ad922325ee007c0498073a95e39d2033c0610e860bdc157404f800e38a434c86e9107220dc35a8ba303c24af43478de31b463bdc35e927b0eca57b2021c4cd09a63bec76289591d59002615080051e06002460a84791ca23a540278d49000e107c30e8421081a184c305841b0c32134c7148efb1d5a1ad45d1804328560e746f18ef305e62bec1bf82cf1781013e6a48007083610343e9839f099a38a47628021030e527c18988bb277a46f45c38e048013013c78180670f661ea400282a1081a184c20a860b0cd60024366890b031a05348d392968013107c30e860b14c600dc039818d1746002404a8097029a054c057852d2406128a004c0070c261864031805d0bd60e0c0044073806e187430581670a5a054c84f809880cf001400382a11e06013c033818d082a103423b876300e6034c74a846b1c2a38fc6e986990d8a57b493d40d3800e106c206839d082a2fd45f483cf10220502039c40d000a105423b8f0318120ea4206860b234e001c20d839d082a11dc74a83db15c221a41388bf080cf105420684770c26106c1e6926d00ce3a5472883ab1c09019e309860b17ea2d9c132826117f2276c2d1866a809f0a840028f03000e103420a841b009e034c176876900ce304c18d8bc710220e7c5f5814b067611dc5ff4067806e105420d80d3079a1034309860b106a1864033881100e617ac0318095060e11dc93e887080e7001c20d840d073e00dc3b48415079a20e441b8835266a203c34186db094a1cc4039851d02762f445e080b3029501ce20f841506423a5420d83cd000e1ba41a2807312ee)) (q (ReplayFast.packedGroup 6 0x49aa245c1cf0031091601f82451ac622da122c245091655246b7832717a935be01f848b048a552413183271adb2ef442b8bba9393097c4cf4245807e320412288b6932f265c12f89c8916f267c3d4c25f13a109162458d6b190229046408a0b09160ffc3d4803f19020c9caa489d10e7234a48d5844d149635bc45b8d6d048a15b26b7c9872b8e29326b6c92324d5091612280c909c51ea60e781890429091669485df132a0624303860909c60af405780ef0f5209126b1c26304ea29fa6add2d10845320601f8bdb84c62dca271c01905423202245c03f021a28b41f4c26513a10d3e13c8b9c821b09e4b94803f844a194caee8d5b087646ac1f48461057646dc936810d2bbe036ca7e8235132a00fc30582eb05e6108c1a794ff29d50fa66ad8d6308ae2f6c1f488550916138c9aa8bd5949a215c52543e987d22e2c52643e98ca646ac1f4971b0c7e282c51e8bd51106292a5edcd6308ae357c6ad827517b6215424584e326aa35a655f885715792f6e13a8d6317b6357c1938abe97b709d46b18d691ab5138e5ed84e29ad3194c22b926d03be138c6af8bd50c7e03bc21d8abd152615c43c8873d066e1c544ad82b5077a036c2ef803f05e5358e6b48d6325b135a66b192e497b7271c5ed4919923228b26b1cd5b1a7a28e21f1cd3d2bae07542f783e3264601a43038019014a265251cd5d5081e575c0ea810f2be22b9c51c4883912a15942c9468191061a026aec63f112a15ac92d926a9ab7356c6ae826f1ac309e459a4d5d9372356c1388a2c8937161c24d4d5b9abe49944c7c9a304d6263a6acd25b1129355600a800d035d19be019866e9aa7005425f4d5181b600626a6d1fb18f111b623082bb087634f42368bc120324d74ac291b688db072c0c4846c9a8b115c3c5c86b0f1534ae3f294d1054634aa6a1c6872861164631886650b222ce26a0c829105e1b544984d3f8c6634f421d8c51234e004c5734d3d88765bd269dc3ff23b934e639e895a9a6f558c1ff95f72b6109f6064860704fa57c225ac34b096931be32b96d50c72279ca2d8c6f03c1297621b822506da074c22e95d926c65cc452e42db87fe218c51a42d385a60b6c2114d3388ae34a4a6a4d31832e0852694c19501b6177a47bc86d2a351d0e3a1895d11ed1d4641b92488a3f18cc28f45c5912255f490d459d8b3a171229fc6a70a7d090e12185ad254d1d2e8b79751226d14bea66887928810c9621c8cfe82270d3c15d843b08c208943a88e8d28fe1d2c192852f0226043469491ca9a5b13fcabd4d2b9022394a694c60b24153496a8c8ed09a4709ac5ab4d2190d64d7a68fc45910c656ba681c8571a252e2e4318b8a85575734155806b2901220631995988d1b2204346889699ff18cc7a491a7007227ce22e89f3014a5112652c4352a5d328e431954492df53f48e4955b032e181c064935d12de103c0bb95f0992721a46ab4c9188c247fa637c0cb26b9316e380924098ab21843af4c4f90d65aaa616c91b2de5309635a84a08ce71fa4339437586ea1a3a610c8030ff21a3a60dc6570212160c9c741418c72165411184f70c9e03040a0862101fe04142d8801897cb115c3298be509c5094632995df04a112462d480c109ee12440799270983312f460bc0cb01ba0062609c4bd095d303e11c84052ba9151635a84a90a8a1faa606c79704712ffe0528213270200c400c4bfb832e1eb4aad891b03b2020c1094bf78ca616a431b8223049646dc0f095df082a4f425f7c2b712b5279e08789e697d710ecaa54bdd8ca62f341258bdd03c12f96079926c97bb030caef486588b221945c34bdba9fa0ef25ebc0ad17512f56435835926bd271e2d881df031e271a5e9c1cd03ae246a0c3c187179b0404a0f4bc7abb22efca0f4bc388ae53525e0c46120320922511cbbf08ba18dc12491b703ba184448d8a2317512efe08095d2975348149cc43e9886a115c1f44ba580c64f625ccc86b0bed2e2e2fb9354970f0d748fb4b658b324b725a3c647267d2cf6aef94709677215459cc0050c412cc623294d496331294a92451f887646a406491a701b6147a57dc4a3094200347184ae7831257c256ac4b32652205c2794ac58b3e510a2d7c633087646a407991a6893712cc2578e6f176216bc2d887952dd2385c24d83bc955b181c2574aa58c0e0f3254bc4ff09d613cc01b95de950b18cc3354a838c624832535c08f02b90eae1d590c294c710c49614a5d86da0fc4b1d8e1b2925294628a930b2479249649b864f0c6e088c2d485e9265212f400292f109fa13fc4924a318afe2a92514c0692481288e48d91e1015d20f67e7883c941b062448d49f38c9a5924936451b8a365d424f3c65709ee18e41de8953082a103493691b9234d254e11189530c41277e729845f2caa24424e6c2c1015d26d600c81a9035e0324b7c4995887608ea4c6c2bb065125fe20791da8fb719242bf93ea83031f6c0c08a5d03062ab20c0c17d03022cea3edcb19152e05fc65247098e1259ea17dc2fb18551b5636a830d19750a161c287db050925ee0a38fe68e171abc385868e80af015c9b54977944a26c412b89c892e308d411b840512df181493648bd917a03d24afc7ff1ca5256e22791ba92b310e443b4957882618544284283813e0a0a38fcba50e3e45f42698f7a92a3035c31c8657021207824a7d1fb13fa) (q (ReplayFast.packedGroup 6 0x392607e8103003139165ce885b1779390e01880969c832d8442b8b5c9c7f163c8fe4e3d82c2058c01880ea9c771c6453ac56511fa2364acd4997932e098c13a8a749c73097c5bc48fd8c4e248c47e95a09c6f097c5de4e3593fa3082716c5650fb937b613a8dd784d630b46cbc9fd137134c65498275141534861ae8d209323295c137899083c72a3c0f1827513d5347e12f8cd584ea27420f1c1e313fa30d65478c3184be2dca616c25f272d3086533826f133d3016645885719112f7638c8b5c8f272e1c2088a730f252e064fe8a7e912f0a6c44b4b7b92f229fa3c9c43501aa1e4caaf85de9653113c4198c048dbf1b7c84d4ae78e322dda3ddc0ef2c31078e0f187bb04ee2ad2558c85d1a151ace21d86b28f2b1e546f64aafa5a2375a2c8c8550b212a9e0088c2c9547065457341e38a02078a54bcc31023a30d21ccd34d1c59064621d8190871b0e641c64a7d87f234c2531c4371b2d26764349622906f114c53145ab906e16aa3c8c8570f210e26225838892f7373c93049698862347a307c05d12f517c630c860e8937193c2f840498d6a01220e4c20903910e260df8388816718bc05940258c9200920cfc1f3033d078e3dd81e30abe09dc55881e30aba157c3dd827104ee159c2b2826512d2126c53f4969955e299453e8587133911162218447088a2dea3ddccd703c61eec2af8ccc8f7738c40f1855d09363354551826b12d215943dd49699666161c51547bb965628942c3c653021214945c081e103be033c5ee449b89661c04b038587152e126c27587bb12d2388435887b695432a841358b28952f194c25987010aa62a5ca2e4aa39546159455345878b52193c25985870e024ca4b6684eb092e308470b91a49bab18a43138b0c9b2b201c6ea46f1856e1bc20f1cd9504ee09940f18a7e9c671c644f241e39b2a09dc5498e331b2a09dc13c899f2dfe0424501852517ee101420881df03c6246cae182352bbe00cc0ae858f1ad22afc31f8ab7157a35649354e339b2a09dc1388a66892b10a424a4d959b2a38c65548e2f84be2e726cacaa904ea4b645548e2f2bba196c0848a030a4a1014208843f03be078c7188e3317ee246cb9d957f047608d4aef8041006605742c7887119e218fc33189392362211439d94ef23f2402c86b914b1b2a0c0cb9b4e3384f62aa2718c52503c6077c5018411080a042413d891b1b9e55fc11a858f2bbe00cc0ae427b84d62cd20c2c185100609ea717d6ff28ed2fde31b865317ee033c0f04dd18ca6271c6e880cf01862f34aef824a9ba3194c4e38c49030e577c5e68d748de310bc10f836b0de1312621c81a1046928fe12f8b92947728ec51f873d140930c66248c7b067a30c2624c337065e31226bad1b7082235d40f04c35867e374419c8c349c5b4c0403b449b8e02126cb034e29903217ba712c81926f5388601b84a89ab71f346ad4de1907259720c2c4b3030a12cc327937f170250e46f046b39dba03843594e1d89160f3270cc6af074938567f58f57023e3ed21c0c381204d0ed641a83b49c231a9cb48449da98e12720c8c1911aa1383e15e80ae9c1b00dc01985cc9c13017c0319556970312cc9ff48498ed645c227ec64f0aaa154c9bd84fd10912a6654c825f1701212636d88489c0f20442e74dfda65a03946fe4e058c9e49b40ef83bc9c035a541784dd9884637643e685ec9bfb5ac40f34dc39b8644124a3c6070c0a251a6fdc803061a1c0a3a0c0370e81049609291309bf330ac42b8c2e85d31a0c174461b8c3637626f9c6871be31a2c3814defa92a17ba6f6d3010ba5231611388c49bd7540c1774de98c4e2ad2298d4530a61379e29a86209bcb40d47ba81f720e1378e24b84f09bc357943b04ddda5e601942714ce98c0e367c94585e88d670bac67482f10d660baa640c5a91901376630c96b70845375e00c8d51015d34b615e8d2c9bab30843e69362856747e440b86d9056617ba6e9ca2d10ba292a6e7cdcf10ba58026e7ccf110ae33b2657ccb31962121465747bb89d600dc27946f78f7a1eec37b87228fcf1f9c37e882e9b9b0754aeb97310689372e99692728937161ca02849a9013128435a88089b930cfc5dd4dc7867e0ccc64447918ae21e426e2d4b505dd370e80f85bb21d1126e2c384b30c9e126caef810f2801370624c84f09b7f00dca274dbb899a462a6dcc0350d7536de113963c9b670d9c78d4daf808206c21bec37d148136b627984ed1b571aac2544da580ca483a66ac5710ace33526d1ca41147a121451b4da19aa226526cecd9d1b69367e30394549b3b55d495d4d998b5212ba6cbc4171c491cb639687250d1d36567eb900b21ae3e1c6f291989b1f0e9440a839c871b001c1c64d8d888e113ca094d8b83c6577c96880ae9afb03246be428d851a0bba6c4c6fb0dfe1a3a25dc4bb100617ba6c2c8170bdd360600382f29afb036caef4d798d521c0a6bac609015d35ce24984ae891707642454d51819235426b8c1d90bd6018c1094c818876181c2d88995234e036c0d749c98822541c968493f8ca611848db926d03be406201fc03f127e096464089b8927f32046b9424584de2b62086c5a90c6a24fa01fc10d048a272401f89d1048b00fc6b1810d848a34ec0868d71021a35ce01f89d0821b091469d810c89c712f42f744b9803212e440c84e29ae309945164d6f8abe) (ReplayFast.packedGroup 6 0x5240ab941491e70afc9e0452391e611842914c2d810600625dfc36d2cd92ece04791c48dbf117c91f94930dbe214a5d6c18b03360062535c58914d50af615e957e970f16145c34b97866e256a5c4c63318a51ef662d87bc90170adc4054b8789662e16975932490f718cc43d4b7f8a4a04242bc941527b24ffa5b6c86101d92406acd890109292cbe514855695632a7c3f98aba90df21bc4464a998c9a545a543d221150d28fe31785ce8f7f1bf439487be8def385c37b4a1188120b0475a43879ba20e1a2fac0b90e3223542fa8568932f0f6c52c4975a98e0bca497cdeb082e3862475cd51235123a65588cd691cf196423293572a0e5162472c8e5046e239c13b82751449239e46d87931716078c61388e70f2608dc0f588e910c64202472c8e52dfe1e4a142c6a3050923a60df81bd1711239e13a8237147a5c0447247d384ee28fa3c9c2371a1a18fc3c9823703c6396413b826b04be09d44738cd117262cac5129701196234bc3e981bf0fe6260c64b88851af6473c66748e791ca09d411b89fd1479239612f823717551e4e3c982371a191e4e3c988db046e216c12f827510aa335c5d58a3d06ba4d7a3c9c277046e343446d88e5046e097c3c98baa91cb08dc0f18275184e239c4728c971a422842472c7d311ca32c46908a1a91cf078c11b825f184e2e4c5bf8997086a0d743e994bf171123965398cd691b708dc1358b4a8f272e6466b423784ee08da0d5c039035509268fd8c8a846f1e4c6188249046e196c4bd82752dfe374a3c9cc31049208dc6f68275171627f45ea45ff886a54721c4cd031a29092611b88550492245c1c49711123e09221c4c2490712219411b81e31532236c0f5827b0cc2163c8384043a716101498e858f0ea619542aa91a525d61bd437e80430f790e26124891f05fd09ee0df81bd1709092611b879304f630c41248b6d03c61e4c13d8c3104920e245978cf119ca35ec66f8cb9037e1fcc6ed88851306211c39d81090b1e1494a0a85551cce384c036904a87131e4c13d8c31049208dc1c48b6c880706fc3f991ce87132e1c3c9827b1862092411b81e32bb630d46728c9f19e210ac4198cb9037e0f741c4836b08961fcc47288e911ce25d4497873b0bb617fc594840318fa0ad44754b87846e1e4c13d8c3104922cbc5b6c27512312cbeb808c30849308dc42a81e308ae10d45c385f72a56309c1248275144229340df863d0fe62854520838923d2473a124c43508ae18dcac78ea710e6092213dcc2d165e09ea475c35511d52cbe13582751b2d1e4e11b88550f262234550c65b19a50e1e21d80d506b60e1c62482351afe063c3028bcd15411e4e11b8c2d0f262c7e12f8e448f27215468f83590f2508de13b82368d0b0cd41998a4a8b73200434285b90dbe394a54bc1bf171927be54b89ee908b0cd4581423784ea211458f8237171609ac6cb484584be21145ce81e3046e2cbc616825f123e1cd45bb843504be2eec38c88632a5607ac5c681bf21092cbe12f8bb4938706fc0de89c2908b211458fc25f145a08dcb7f8b9c908b08dc12f8dd7108a2e2c4e8484588b20d5c652423784ee08da1c3c0d5087653f44ca8235177e182c0c792d1070d08de11b8845159309d45164a23918a06ba422c237108a09d45264845846e211413a8d1f1446347c5cc81e3184e09d456487d314292b4e49c91b11a5e2882511c63f0c4e2b4c33191fb14452b4e2b28a4a944724e48d88a2314152b265108a73886a569a511c8951495211611b826b0abf09d44dc4237846e33c44fe8e36846f211411b862703c618fc2af8ac914e62b4c2b28b1f0cc624e48d888951a5e288a58fcd4d0aca18fc31388a695a733246718d2f0fe61f4c0df8983193a22146bd91cf19b929ce31f862714e6159454c825f0cc62e14a7889389593157cb808e2e9533097c5cb4a7384be2e6a2afc845046e097c2af89fd0c7e189c0f18a990aca2b243318939236229ca564c1e316d92a666648bb31a5e1fcc3e981bf13062a644428d7b1bb62eb22afc25f108a08dc4fe84350c7e189c5dd85650cc624e48d888950abe2de2539cd2f17192116616884513fa33c2422c8450c7a30b411b862713fa09ac59985650cc624e48d88d2f1cb5288e8fd8c6c908b078c2ee826b165d17764fe8c2c8abf0d44a5f4237846e33c453981e3046e288c67295db0c4e04242c7970123f6280c2928d8d080a06d42ee91a702d60c04b1981630aaa1cec3cc88451306261c44289231972198c3f987d30abe473c5648d7b19bd2b262798c948bbb50549ff873b095621144c1888519721fcc2ee4aa184960c040ad41dd88ba46dc124860503b929ce11b8e2e9447078c11b95db04d62cdc1358b2f05fe189c32b81090b1e5c042928b1f036a34bc3f987d31306261c58b8885124617746ed866309562cb42af85530fd22a8438084f3060254fa11bc25f03c60d7411b843510d629cc627935f16da2ef45c687d3170508de1ae825f04d6078c4358a7301360fd411b4523820e59042914237846e27f456d8ac70fa62b2211bc9fd15a507765df8a2303ba246c8e3815b006608da72dd701163d2fb61f08bec9cb3215c6854e4d8bce209261ace4d18cd24de38c8cec83c7078c8fd8c348fbf24dc3ef4e57890a450a72ad3711555393e4e98857139d393642d8c4a9c7f1d541aa810b1c7d)))) (q (q (ReplayFast.packedGroup 6 0x1b7e8d592092d9246ac64b85670cc6582c49c94f119190cbe00b832f142918ee64e8857194110561378b1686f31f3c1bc432f85b216e400b863b082a0ffc1b1832e8c770b642dc8457002e1e2c20a45b9802e16061c38c9e882b09bc58e42d9802e0e1c64f8e3705b20f1e32b84351266279cb0c432f88ae1c7216cc99104d609d44d44017802e1194501801705b20f1c16c8017070e5d7c1fe81972ab65bdc59842d9802e5bfc00b8969002e19642328835044a264c45293572a0e10e4b60810f03c6412c11a832f0b7253f4a10973905b2239c9508d8f103e259a197c65900ee21ca155c8e5155101de1f888010dbd005e1c3801700ee27f466183fd02520aac59b8cef176e29ac44b8cd9085e02ec38c8dcf14e90aae094865b10e204a46a695db07fa2b4c66182250cb623c40848657140614945db8a6b081e101420a81cb065e0aac2ae8d210fae03ac27f8557269a157e2da9086865f04a46e742abad920aac2c988951a5e32da155c44f19c633441448c468543113c5998af91656215c144c3311c8904a61fe8cc30212195c501858f0a4a2edc535840f080a34843eb80eb29b213fc104855701561f9cb088f0c80ef0e1c00b807702520a241378a4c8513115cae78d5f184e18f442a91af06562e641fe844f04de0cbc5e1800f0022066c144821b054200c4715871513d21cf44b1856b146d04a61c3801700ee0e1c06fc26f145901de03b831716c20c5c22b95cf1abe0fe421882250cb60cbc52e82ab01be2f0c32b800f0022066c9498289236e4c1c3f087e9102220741ce821b025216d431d96a70fe24efc71585470dce1c2a06fcb9907f22f0c0cd828901be38ac38a89b90f222d72197cb9908ae0d8c8d7431787f2472445081972ab625bc30287472c3101de59a896f032e556c1fe80772dee508203bc3fd2cd900ee49c91b11a5e32e200bc38717d6005c4fe803b15564dc401d8ab1155500ee3c989591669005e5f58387007621542fb838717d600ec72a838717d600ec59a8cf10f26373c48c885500ee5ccc61a832f1af6160432b8c2724a2337c2af873b0e9e58442018cb908ba0fc400b8f95077a06d43cc931480ef494403b8dce807700ec18b8aa88abf49444f3960c862f00ec5644077aac2271c3298076807710c41fd855f14ce2f9460d84570e3a10c432b961924da541c087904b0bbe00ec18b94588abf115c4728d250abd306e22b8d2497cb078c31c948317ca08ea5f5c491070e09ac4fe8aa8912f27f4626457d8fda225a248c22b04d6308218ec31d000a15f424887b88a8b1cec60d4319887a0c621c3c5451c5e0e1c1388b1d03a3042432b8a030a4a10140e581d112362a9c6ba95f093cb2fac6bf8d3d031218244f24d21940610442928a192afe348271bcca7046e2a6a717ce2f2dfe1512717c3871c6e38ba722c63f0e7a1c64ade4e3784e20e1c2a28951163938be3c98a9a9b63023c9f448f18cea10dc4784ad388ba0db41f7893c870f1514b7f838690b7217455e4845865a21121c3c54508d22b4c6d8885b1b9e0e1c1388b609b632b4c2a28db104ee2afc1388277156215125dbc437140632942078bb69b6310dc5018ca5081e066c14483fd07392b4e2a2827704e22b4c42d8b6119862afa569c27115a6330c5b082711b622b4a535d70914d536c66618d4d0cea2d5c5a896830a4a36c45924a6b8212195c29281cb03a229aa569c277157e09c413b8ab194ce37446bd8ab715765c042928a9f156206d45694799905e1e64380839b20b1330e8e4955b019e030c6614d4d9a9a066c6a681d50112084a535c583262a031c9c78a6b27b1373601893089b6306d46d3c7f315a734bca848dda8a8b09e43938545142a25bcbae454584f2285413c872707fa1514bae88a1032e556c8e4860515a630663a391b695a7119452645458e4e09e4234865b107618fc42d8c191b9a309cbae91c90c0a470c569854506ca27bc43887350ae6444a2a2d1c92ab610e411c976707fa369c3f096110a8a198cb3a855d282a4bac9998c5b09ea36c26d3cda72c6a508260cc27904e222844dc48f187fa1fa43e088f1105e20a41b8968a917f290c6978a1c8e9b31bc6534747a666086a393c27704f2267a03bc581077a1d1cadf93150e4e01da3a3c6390ca613dc1de874d1832154a395c59b01b21cac45f87468633089441a846501da259c452831926ad16862d084f481f3022410780f88e5b5c142d5872c9c3313dc31a924725f649fa70bc1cd2d41050631c814094f7004400681f086330c6453d4ded829a2292049c85f01261bd498e4dd79fb23dd26e9c0410949211e03681e88807100ca84884686030c0429246db8db61a3a4bad75112e9365e047962e9a9b575c3d68bcc99874d74303860524da092c2078101179a330c0bb4d2181124d72201c6430805347e2d081629a2b594c108487586aa1d5443a4d0396522602469c3f727090b4621782d0911f0cc44694529893e14a20a0c64f01ae088c27b85830282223a128c4ff04a1337640c90de920310a44804c4f994a02246274ccf868e2432291c34d0576148a4f2c0d5179a061c0e88aae8ebb041400c45078b121d72282c5050a0e2792652ca030a4a10440e581d126ba560cabf4905888e241264ac3f717a60862629c36b07b65b72627c5250212072c0e8958302b531268dc82189863) (q (ReplayFast.packedGroup 6 0x377c39e845112b62eac4c08679011e165407788af02f2554a1f9d1fb002d0a5e582826f13f508461088265181108464b4826504be084455482971af608441328cdf052e08441f9844d17f616041328cb90f823392226c26504c628b21f9c26519e10a5eba9821184be098c1bd843107f6084418b95c1133d084610883fb1af6190411f837b032e16e445085df052e56742c0867905b202ac22887d107e6237c66487c11a1d0fce688873518ce346c68683310ad61c6424290ed02ae44ea182c5d50f310a5e13189ea842310c411f837b07f6084418b95c104390846218825904c60dec10882970cea12c443580ab136626ec1f987c11355084612c867516a20dec108959d05b202ac12c87d729860cac5b095b5056e2d741bd82d9089a02ac3208ddf0e7a260c4c2895b110a237412083050afa376a3ebc259164a09643e08b608f9f089c2d683868f83071c6d347ada6ca5d5a385c0831dc6594a1d0c1970872088c1b6845b0e160e823ccc3fd032e177c450967501ce2efc0f88a7c8b030fbc2c0477b807a55d23b5c26f14410c7618e8c268e734dc455f47218996456a38dcf851e7e175c7b8470ba6de20c235bc33917a1166e01a974a8ad3526427dc4fb0ed61dc48c144fba31a1dec8c2431fa292175c8354107820e1184112834d057610dc48480d91d1a0c7a160c2c109f50c5e0558317002e1c2c38d86b70b3609642b48a670e1615a438d89691ad21c8439c91e70c7a37a4331856515791ce64b48d69127246c439c948915791ce64b48abe8e43479c55a471b8b36098c2b4899e8b2718f42b8859329111c2e2b4859b04ca2aa22cdca7f0ad3097c9cf856912d21e4c12f91e70dcd15a613b825f0cb65c440948237172514a63438683101d031e31a84f7020a03fc0638529003111de38d8f3e870f20d432a9206830b216c554410d977621745ce40ab8156166c00b8bb504be09641318a45021a2aec5b58b56821b2ed412f825904c6291455d8b5707f210c4086840f2cd50436aad80cf018647240cb83f908620e1a060ce190aad02ae2cd8317002e02ac28081e301820434258803f04c6096428081e30b7226e2086c50103c612c400b87210489030628081e307f210c406082590ad20434193870b06ae11dc20787c115e214040f1810d04b219045b08895130e248c720850103c62d446b781848e1714040f183f90ad20434060825916ba14040f183f90ad204340608259064e2c1428081e3021a0964720844d05122d822b4c0c104c60c9c525826317aa00fc28085730c8215944fd8e0b14990306218850103c60fe4060856906ae11dc20784590f821d3c0c2c18508a115a628081e3064e2ddc2b48449089e1ddc5c745699ada2eec246c2891779030601f8569064e12340608e4f10ae09bc56d40c1891a1594060826f0e7226fc3ee89d28ad300fc28081e30c4e556c38580b1064e2eec5de89d115ce15a2390c03f0a0216e40f1470b90aa0fe4a548d6c81832b0c56d8ad7089e0a22055c59b0156030413182590e162d2c1fc810d14791c2e450953a8423098c12c89b8821b1eb40cb955b0186033c48d848b01060842060c0ab0b36005c06081e323ce3aba060c25f12f102ae2cd8317002e1c2c3908bab07f21eb421880ab064e043406084510e9f35b45dd8bbd1aba2eba390cbab11420912246ccf5139d091612289d086bb022461640ab891a0d7423b8411015602240418019018e55fa38ec0f304311c2e2cd801703c61b9c8f3939e8dcf335453f459b802e1c7438580170b3609940f1975917f65c922cdc6e71739154642f859b09ee252c3a98655263a1ff408285510fee316c39087b48e8f0fc4b56470b802e1c2cbaa471d976a0994672470b92b23d4a373c1e304b2098c5168bfb1669061632783fd0f5a55842598589030a023c37384f3020a4eac1a38d892b06531c9fa8e2a8dcf12cc2c48185011e13b408280ff298e2eb41d146df885e1c6405d8a748cbf1cf45f7463b81fe154a18bcc6b05b30b6400b831712d20ff46458b7904b2098c5898a0b1142065c2ef86b716d62fec2c08c83016232246028c37190a31cc38c85651a5e23f44c345b988620ff40cb878b0bbe103ca6c458186da10e40cb955b17a634522afcdab09e510561ae91af081e0fe4218966a870f1c740a981572cd608442bc8ee28183023c1fc86790182066c07f8c48862f2de41328c7c85b32a4c00b8e388013002432f412992b2252200bc387002e0b6418b841513fa35345698cc3161631b463c86292dfe31fc197812918f50cbe31e8857065e151e2c98d2e865f15945358c74862f0e1c00b82d918d631f418b826f14150c5e18b8b1285b30e1c00b832f05b110564fe8c68865f27f463e42d9802e34c215ad357039619642329507114a20d41128b8b10c649bc1ff92692dfa151c2af4017802e27f42dc4017802e276419782d9002e0e1c15a863b082a160231dc8550dbe18ec1ff96a88dbf21544468c9e856b0cbc16c8017070e0ad464f84158866218c71342b5802e32b4197803f05b20e1c00b86e7082a309c31e83ff0dbe10cc22b86571786541c8db800f01de32ac2b8889b0e7a1c2c38a8b9727265bf415a974500620bca385c895130e248c31e97570cc51b7e16c832f070e005c01f8d33082b328464d95db0dbe1052373c32f05b2005c1c39549193d) (ReplayFast.packedGroup 6 0x195c0ce863d01be47ec8e1801703a6087c2168a4d049208744fc8a090662287a10ec0df052e15948fd8719043909264fa8a3b140a202c50d41d3937626dc4d289b11c5a269a0cecc6f033a074cb0580df0ed5087631e8e0b1415074e0ce863d01be074c22b865723f6582c8db89ab164e2bdc6648b0901de0cf432f41d381be0dca0ced1fb002e067401d80df03a60ffc5e193930c5218f432d826f252e27b44f488df13ad074e138821f05b209bc51589f110fe28020cec03b0c6a037c32b91fb002e0dcc22b83ff1786541c007849f02765bf40188f8b146a2e9c4088adf15ea0cbc578413b833a127c2e840dfadfe5a0c06f8c4114d6037c0e9813b2d0609c48fd8cbf18e6113c1448cc9096232e209dc03b181a47ec09d8b2483a7037c12482f70276332a06fc0df03a60874138803b181a5c2458041d394d6037c150863f07e6112c01d843f043e09c48fd84491652260442187ed2d1a074a224d709190910fe06f803b181a15f2150c0df05425c2463142a18076037c150843f049211342588cf0887f00ec06f827105433034b848b5881bf00ec60680df160a09c44fe8c4a81bf10fc6978981106600ec60680df05ee005c1b58449085621f4196821f054212c459a42a18076303406f844905ee005c1b5843f1a5e2604419887d043e10ac1968a6b13fa0a8221fcc670076303406f843f089a12c41388cf0889b0bdc00b842b06d61124535827113fa18a410f8cd919de02ec38c856505a2223c46c86010a2110fe6068b6081bf47ec5358dd5162609c406f84b118f9037e13891fb13fa037a09dc3f702750cbe3f9873d1e2a21fc56e42db884e060c1388844843b31846af8c4a83a3109c0c140df98fe0cbc63d403ba3f6005c06f803b18de2e2c0e88e93043a09e46258cd719da10ac05c8e3a843b09e463e41d181be00ec0e88b8b23f631bc74989ef06ca1cd42b99100807747ec0e880df007610d469b403b843a00ec13c8cde843b00ec0e88a408077074406f821d05b647ec01d8c2701be0d16aeb81d5147200440ca8bff12e100eeb0589eb04f200ec2b885671a16351466b403b84f218fc3128663127200ec8d884571a5e1e2c63985931991087610e82db03a2037c8fd8a4d002e33c46458c671a1a115c3c5842b017238ec68d421d83a2087216dcc6f01bd087613c8a4c83a3074406f41d399ca10fc683413b88ba074a06fc21d0276037c8fd82db04de09c45168a0b147a0a5c36f891f14950b6e8fd821d02760dcc122c91f05b5087609d80ab043a09145a8821f04de09c45098a271abe29148fd8546843b04ec06f821d23f6582c00b826f068a357c522842d043e28845058a4d052e112c1b58d2f056e20cc47d434584e209bc05582d913e2283c51288330cae47ec8e18a01142e3634378421d843a0d142c08b34868b087409d80df1cfa0d14b0584570cae49b40da856a868b0b644d68b2b0ace195c8e18344843b113409dd6ff0276140c138821d13fa5c2466d421d8a0609c409d859513fa087c0558c9923f65c0463b8cb3043a53b22cac9fd19c1140e09d8b532e122d3c28189fd1659140e0558b1b15fe10ac8fd9701161e2c8c196c32d03070f6c482413b81be39f409d827113fa060a21fcc8518c2113c25882891a25060e05581830a0620cc2ca91fb14065c24b80843f19a2311c63c86f11969165600b93731935140e0c1970919cd060e10f863d0b4e33c441983f303065c0429281b51b4e32c461e862b115a22c44578603125624ec2818662827727f409d45819abe2d5a2b5c56b16c104eeb8091fb01be39f409d857dae122bb209dc3f30a4a06d409d856b9b4e2b8a09dc63d169a2c1c5938b37162a0f6c24a88ff120624b4491813b0cc635bc255855d0aca2d046d88b5e81bf29ac579826f01be09c42b5891f145915ae2468a2c8a8f281cb058a43143a340c45f40df95e609bc10f8a6b01be357c52291fb002e0a5c5268a0b2c160cc451040df84e2037a246d1fb05b5105620a8b24889b09e44dc43739ac226e20e9c1d3043224f40448373178d0cc659494ec843b31145948cb284232b7c1968adc815702ac31486250c4e0844246844d043a35ec4ac833104ea097c4e5433194ee098c4cc421d8422113432d894906f60c5c2188331043912364728a5f1af62aca226c37b042212321a7d1fb15b1084633a87ad01570dec055834f062e08448fd971084230d3c22688e5042229fc1a7837b091b47ec18b444d86f60d3c18b80ab0cb647ec094434f86f60fcc1a7441596ae34bc5b0434f869e1054aad80cf0186065c21c83fd0e1643e2217cbbb0aca2eaa20ac21101560e82075ca7b126a485407543a1aeb22e721a7c0ab04220e841a789d087430dec1f943458c7a151cba1827104f226aa16cc2d9137609c451742d984de09e459b40ab86f602ac18b91fb06f602ac18b843105b20cc61fd95c085b302ac10886e6848b2bfc13789f681570dec1f980ab114208441bd8b7717560914ace858105b210545c68bbb089225a42464245815622841088bab16ee47243028607032e177c1fc843106f627442b389690b722ef45dd863f15ce0cf43c882d908aa0e843cc966b171a086c1a2841708964ccc0d3969f12c502ae1bd83f312d20fe4108837b048a5674258867505b202ac5bb8bbb15b22ef43a7863d056e0cc4217844f0512))) (q (ReplayFast.packedGroup 6 0x2aa2021d6ff018e5bfc4328b9d10ca215499d87532716010c2028239038e21543fe931d0cc2024a0e3c2390b1e023c25b8701063a2a9c5d087b48127163c2ea8451277a4cd425f800d020a128c04986fd038e3cf483984d320d1071e12081c7195e3fca0c1c8550ebe060a1aac1cd28bd0ade11b87d2830721542ff85d5056e1ce46e783550b1e21d408587550aaa060c6b242b790aa17fc2ea83511b9e160c43a810b06aa1d5471f82a70f7a155210ec07f043a005c54d810786d6041c055421dadfe0dac4a889fd056e01fc23482712e0214940da8a5b14d2087452c4419a5ce2aa21b5c07f057a2a3a15bc07f15510a26548827114a501fe01d828d06ae01fc1ff805b8a0e016c6cb407f80fe0964146803b06ae10cc6519563177a0a34258803b06ae10ccab182b700fe18a41448bba851b01fc12c828c85b314c46f887ea851b0b6414642a18caa03642c186352e0a0dac62c872505421bd49c7875b05461cb420c942885b300ec16c834d06b601fc31496ff03965c242ae82712bb631f460388a719e10b6601d8c4f051b2e74138807e839732940688d2080ff00ec03f835b15e637fcb8a410186b61a244529357020203ec39481cb26ba560c146415b8a5a202203fc07f007610cc1ab8af31bfe035411a8d2902b60624062875c852716c470e407f981201fc063c26516e501fe01d89e515ca00ec6528089021203440ae855d189e0cacb8497012dfe2794063807f05262d7c5aa81d119910a4e01d80c713ca148c16c862715da18f43318939128246c444482931bbe2b7a16cc03b13ca031c5a282d9169a34bc590407f807614048d5807e884f53344ba404390be010a147c427051d0f9621a8be485a7001c16943798b1a4f9a1b9c5890b0d0dae31a87ce862f0dec18b417582ea0de21a8c1f30f250af60f988e4846f140411b40c5818a0af2168c1f311b50a1628c8a508493181467440df83be362a015c02b050901fe03f8271180209641388a6b173901fe01d865b0492037c168807f16562d242918b0d05b22254b7f8b4c85b300ec2918b0d066a109c4c48889051e5c0459042d1966a09945358ad885272cdc2138b15164e0cd414740df818e037a124c03b06f6031c1248b34818f148c00b403b80760964168403b85b200ec6b58af28183195427b86350b061f3c06380c085130a4c5bc403b8076317c01d828906d60d4425882d886a30d4401d828906d7098c4fd43518076319401d82890c820d4416c83ff086a57048f3836b18ba159431286631ab230da1b5c03b06a20b6437c8c6686a300ecada828980760a22198c9d1149a1f04510403b807627ac13182d0865f0cbcb9782cd0e250cbe85483e5220108868a1903d0b76463a066c71d0435016e047871d0cf100ee16c805b064e0b64258805b05b20cc48f38351007602ac3bb832f044219045f9842b17fa30ac61780cd17c50cbe5d58bbd0c7e0cba1a9c3ff04310a4e31f88df08a1016e16c84b105b2016c37c8c2b06a6190414985650e320b6402d835117c6382c617435380b60a4c16c803b0df21d241978351886a0ade1ff95c080b702ac149803b056e54ec02d863d1769016e56c86270a0210bc02d8bae865f14045de842f17761f745bc42b7865e2e0a02dc05b0c550a4e16c84b105b20cc48f382931a0e0b648f3971b1a0a0b6437c82d923ce00ec1a983c506560d4468686411a16320c15b88df1a721144077808f0b1232540ae435385b2479c65f87c11a190a4e16c833123ce0a4a198d53b05a10cbe12c8b1c863b1c042d042d985b2302216dc3db1719074e0cc85a903a64e62147c441051d0b6613282d180762dca150c583018d0a5eaaa8550852700ec5d5428980762dda124c2650741091631588d705a1060e0478d1e81bf037c5be8259162d04ee1fb8a9d08b6385c00c40df84ca09c4563403b807647ec0c180df048900ee0c18e930276060c23280df007609242ae856d05120664452958729aa4ccc01e82950d36086a144c13b01be03a401d82490ada02ac0c18465114a0454087920329aa023414442498076037c0c1813b23f60d944f78248851312642e882930089092632d90f708ca535445285a50a8254d49c9413b8076060c11286590b5611946958465027653520c1c1830512092401d818301be309c60781d50f720a5cb7889ae852f00ec0c180df184e16a432981d50bd64dccaeb853d2e3a0d7c87b42899abe309a124c1830076089418e421d86d60f6cb4c41d3833218dc99085cd0fca07020c1c1830076074c06f95872cea08e420392d5080a06646b591fb1fde003c01e80312dfa174440f971d06be44220e9cc6f0307060c0cec26f15e5060e0c180df13f5060e06f8183033a27b422b80df07fe551c43583532b62005c203893d1346087c51083311415067606f8a2d01be09c41b9418381be00ec32d819d03a635ac438818304921cd410e827919d9087613c8c4b0ae245fc38c821c849308e420281990b4a195ca6a8499011a46dc2e8821b0a7a20846e0421d84f2335a0c1c1d3033a037c10e8a4b01be27ec06f803b0ae6561c0588239084a35ac31e88d523f6582c00b89ef1402060c4ff421d81be29320e9c1d304de2d745b0819d03a647ec00b86572386037c10e8297085617d4589421d802e18f457e8b0d16420cf439e82b705b6256c3dd8b2a83a7) (q (ReplayFast.packedGroup 6 0x215464589ef03a1040600b8c870183030401d803f2a5a0b0c3198d571102324c42a942f0aba040469f8c6f0666041c32181d1199231047198cbe820f346c6338ccb1a1a02e41ed80f0820333c46768643113604046378cd6820324dc07d8c4a81e31c6448040c1941600ec0558633192603040558633007654b46ab888114421a1442a81d11499030601d80ab058628b2055c017148d029e00b8bf8807700ec4f5807f84c22dca01dc03b2a6600fa01dc03b0af6010a01dc03b002e565c675403b8076010c5ce8a2d18fa335c67680f1066e01fc90495870e6a0d949008c4b0e323fb203fcced0e7a03c466b863319be19fc666852f090a49f423f8ff48087005c675403b802e00ec37c95331a3100ee00b803a807f005c614403b99d6220467840178086005c138826504ee00ec01f836b014e111c0558a4f00fe23fc8d885450e6101fe00b8271015609dc01d8265149e00fc03f8a61069229540838a572bba08dc52c804306d611a424a828f05120cd43958a648157010c01f836b12a200fc021836b10ee1034349807f0076005c13b82650281029e01d801704ee02aa03fc043007e005c13b8469043a067201fc01704f2302c01dc01704f2010c03f82711372059c00b8279008601fc1f44017802e00ec248803f13fa005c135803b155100fe1158eae8077005c021826f00fe27aa00bc043014e005c08e8275007e00ec61081c7166900ee08e803b0306047413a8b7b0252309c22b84350086195c20e926d156e06d46d38a73153d00ee021803b2a9204740b3972a807f005c0538af3007e09d4547403f823a010c01d9209235600fcb8d8c270182078c0b3826300862eec2c98b7881830474021803b007e309c8d592092e3633b4b95823f0b2631f200bc0430202005c0604093880a49b200bc23d0126096400b825f021a267a12fc259008634cc01d42598126005c02189d104be267c01d8d6b007e0d645208c27078a0cc211fc04308da00ea080c0a700860404060c9b9166a01fc0604101802e08f40498101133e0d4412f83c70dcd04060498a4b0c7e010c08081e32ece28f44418a0a847b010c516807f06d6254471840a7814e098c13a801716c22afc0b38bbc814f005c11e80a6820f010c03f8107062d08f6678809316c108de1f0899683c7010c69d803a838f552401d41299abe0f92086c3c706a102ae00b8abe814f293400bc1c7002e029c021865b015601fc094836a8157029cb964017815604340f1870d002d078e021810d00fe02ac0f1826504ee29b20f1c043021a01fc05580a716fa097c54a410d821a071e05583f2821b02ac053810d141e098c5be410d84ca09e44e040ab8156029c0868465038e280c4c941c78086029c14680ab2ec1043605580a72ea902ae08696ff015609dc08680a7033905060a08a78833b010c03f8418821b02ac08681670e4d061619c833f16e90436b9380ab81565bfc02180ab00fe029c71840ab814e010c0868651007e02ac01d86392e2211949ab88a52a0e257c0ef8c17284606142d48bd6830b010c01d837b247a150493f4183a4c628b2086c0a70caa060c2328167114a541c08781851752043406e89e6830b029c0c18e93114a4d5c0b384650caa088c41a810d0c7246ac27b838713ce254c44585b50f9603744ef8d432d7d060e053972a82cf010c07d803a821b010c1554101808646ac01d40ab8086078c01f803a814f568c02180a7057a02ac8f385dc8157029c13a80ab014e2e2c13589b88157029c13a87a9014f2a3caa080a71716010c01d8e35014f218c05340938086024a053c043007602ac48f8459106a1954ad695b906861d5c0808223086a029c23e84232b520d8c11e836a8203010c01d8eae814f10d405382c52b1e5b1c11a4093a3ce0daa021c093008637e207dc10103122a8c07d80131aa1040669e94d5081e10ec11a827d234d010e0498043154103ee32b819503122a8c1de8d748087010c13a8a8f01f635145ed804281f70674021c04313d5024e07d809302cd03ee07d8b8b00860404086827518410436021898e820303ec0498043091903ee07d81010df2358a080c043250d03ee02192870df222da06bc05f03d1024e48f8e470cb60a74021c04301ae37e2021c093008612c40f191e715e609ac547404381ae010c1c4804301ae024c2588abb06a2479c69140d781ae47d404940d781260c9c02180d71a0e08dc55d40d78126215432d86f92a8a554419388a51bda03ec15a409382ce2a84723809300860994aaa8bb48127010caaa8ce48087024c0219550812727f4049804301ae196c4bd82592dfe043206bcb3510ba2d72063c1bd152d024e04984b100860306579825904d62e02049c65b19a6024c060823f00860bfa060c2970086024c42a82d1122e29fa049c09304ca010c538809390aa1d7c42a80430126010c1d04093802e04041bd83188087196c02180c701ae479c4bd809305420302049c0930086031c8f381850cb625ec0c183170baa21540e3825f0219071e9ab948b0d2607b497a40c78126010c06383511ad1031e0218093018e060c18b885526aa071c5d5825f1569071e11b8a8e818f23a411b81848127010c6fc86f902ce010e0218093018e479c39c8951163d031e049804306a22a3a049c4b11542010e14b886500865bfc15b8a7f04ca010cb7f8865056e) (ReplayFast.packedGroup 6 0x2a32147c01718450a3600b8c1e8513005c67c41c7838e46d213ecb3304ba2b5a13cc9d315b609b45cf4277814a051cb53427581ca53820c1c6332392060a138c87900821712137c647150509ae1e69329100e372a056c64d288a02b418342658f0a1dfc3b991412286028c8a240b98946533401b8f1e816b02d405bcadd01722ba205ac0b5016e2f22131c5852885097e23194e284b310147114245802e2d6a11fc017190d08f600b8d1684731e9439a42378c66384a10fc01715dd03c600b8c29017756040e98af301e2087c1158cad177a5a0ca8881e31996322c68683db048a02ec38c8d1112022154a51422b84ae2bca10fd5671a3503c60e98af30456216410f825719522ed4b41951103c633146428d0707b602ec078421f90b210a4ab3864304ae19242c6857b074e4c3c3118237043e54445b9421f867621640e8821f2d0632fc660824518e508de1638b83046e0ae4a8880bb11aa31aa11bc57b194d08aeab38d130852559c12b954310aa2eec65596832a2233241968c8883a72bcc115825718c2074c5da422b8456319c579822b03a608ce12b8bbc845708ac579956704665444084858d03a60e9c5bf823586c2141a119c57b0466095c5bb42338466095c5c19539074e188c10fcbab10b2190c419821f16f22ebca4485a71302261c47a88af0a0a18b2119c34d0b1a0e9c08593ff286e141c0b1808327b108ae11581d32ace2f42115caf32ace579a0f1c63116c9074e2c681ca830b00ec613818510f6060c07d8a4b067615ec33f8a3d0bca1cd451b81d30a5e08ac5204185802e291c0c1c0490af60612024c03b184e0614323863324fa060c02481d2830700ec61381850c6603ec060887b020e19fc29784510e6a335c66f8c4b19da060c242833d03c506160838042818300ec61395d701825752083c03b184e03ec08386470c6619b4434857b0cfe0d140e9852f08a209840c2873517562ebc5dd8ae7045712140f1c36921d9012607d803b184e088c95d82392b0e36d424c840d24ba0122083c03b184e0d1408341c79bc21f7a0cec0171a3106661e08f828197066495d95871b6a1decb6a82132846032c24541978a3a53320b3c017179d04ee6eb813b22da13448a0413b89aa152a09bcf4f21ba04dc7d64129802e2dba07dc03b184e01fc064cb89007d01fe21d803b184e088c69e807f057611b4064803f0c8e18cc628866d002600540ec885510d212e40028dd901f612ec0cb8759109627ac6048129067e30aa094c26117060b6c66e40fb879636f424584e30031032669e843b100e076c09d8d9f019208ea03fc0fb0076309c03f88070ffe119c0ce887b0076309c03f88070ffe119c0ce96cb0ff2200c69e91ab087608e411187fb02525bac3e6816703b25b6c0e384a303c5059eb759275045504a601d8c2700fe201c69e843b1a5a122c0b393ed0252469c10986071826387404a41298252083cb684167802e34f401d8c271a5a122c03f819d100e1ffc10a82190252018c6098bf11762124c0b380ab0f362f7c66990e4833b00ec613807f0ffe10ec111803f0c66314400a8d952602065e0ec864f0cda12f460988190c2e5b6c2ad407f9a7a00ec613843b04460f8c03f96eb1bba065c4ca823524ea182c6cf81db041608ccaaa8467033908ce01d8c2707c601fc3278ddd132a181c2f48d9f0a7a10ec11a8209235236cc055407f8076309c69e843b1a5a122c2f795c51b3e469c25e807e84574bcc6c08d5a843b005c67d41e3861a206440a87b705a61aea0e3c3cd0966581c958861a833b108c3e48829105635dc8f9419783b201a42f741679ae61e7c5d84141802e1c7c60841298876088c0ca818900fe18746ad407f832a0624557403b807601fc0cb810d08aa22848e484b507f2177c3028c19007601fc08684b50609043603f8965021901fe01d803f187e01fc094803b02ce47ec0a0416780fe28520a0c261170504a664f807f807e00ec61f803f0c6655bc01f9559007e15ec094803f0c6600ec0ce881f00fe28441b48141033208e4ac385d1080a59d401e92ef2ba1050601f807f02822154094888102ce078c01f807f0cfe14bc119419d807e2154094803b0baa01fc0e391fb033a14bc115823303c7078c10e8261030a0742119c735199a060c66b8e5719bd06760cc95872cea0672115c03b007e47ec4408166833b510410a80e703e101fe01f88550252220401d851f181201fc0ce421d84c22e3203fc07f03c7288462989d0838f19fc01f4129807e04a4aac419d949a09845de418399da312c38c8cd682cf2ef46788261149904a601f885507ee00ec33f857b000a04a40b381992412086cb3a896082cf00ec01f83f7025215ec319927d0c9219fc2ea8167030504a6a208f490b6606540c48128830700fc319803b14220fdc22d85d50446039cb3a896104360654118925d0ea208ca0b3c64908b618cc111843b057631443a88423002a0a9c08b85b51bce25fa094c129003105068fd803a8253101cac8410d802e00ec0218a4704c25b4a01dc03f12ca00ec635803f2a66043401f88810c66259401d81291aae324c69f8cad263630ec42a8cab0bea1d32094c10d007e259401d8b8304c2327a086c03f12ca00ec50a4107802e2ee2080d47124da03062028ea6807700ec06081012a5a0b0c3198d571102324c69f8c7318fa))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c00b8c0880ef094c5954017807e55940b683571172005c0a6803f0e7e1cec0ac923b0dba0e9c306860b02da15ec5478649261e0f6cab2815306b60d34b808ded0a4a280c1278029260210441798073006a037c134850f169a2d145a184031641005e0b68a8f00ee1634338886100ee0e9c2c686710af6052408d835b069a005c41187951df24bac1dd9494802f01dc2c683a701b2005c324930f0c1a182c303811b029215ec40480c5027603540a0876908a105061ad835702da4c3c9628437069a1b742a693d90ec2057438880d12e7249cca3885ed100e119a06ac58d02f648ea03bc01706ae074a038c829126220ba00bc0d90292046c062835b06ae559406a904b020a05740388b63072a005c4388d40802f052406c8071072a0a2c16f8d7f0c0a55940b6834d06ae5bfc03b88f3028207ac00b414187a20922038cd7f0c0a181c0a480d9031e031482580d529fa256408d87d12aca05b41ad834d06ae01c40a0806d02ae5bfc03b82b903d624c4124415790e225ec091821c8283061c609801700ee21c44bd94ca802f0aac00b906280e3035406c80c50292412c082815d1afe18243028607031e53f4ab2816d06b60d341ab8141030e304c0ab80711d36156c1f8957280e301c429d81cd08be005c83d8fdd20ae0c0c11f41cd90a62064428415790e225ec84083f1002d050606c80c50292412c0828d7f0c1218140c780d529fa256408d87d1086e05b41ad834d00da156c0a096ff139200a41794141857224c41f882492ccd03660a484372a961b0c3668149086e046c0b680d9039a05040ab858307e21fa41d285d1081e392c501932d289d050608d8141039b5cf416f97048283050421b816d0fd20e941b6921103d615e48da4141886e280c084840f02ba1fa474440d98d861b340a4811b02da0d5c169826b028220242bd80d9143225220a0c437023603140b6835b069a0d5c11980d1043e5bfca1095df074a08d40e6882112f60502135c35704d50b4e366811b02da0d5c16e94b5046609ae2c681d284670574084821f88a22524823813a839b0fc440f83a5081e0dbc501962b2cce079c25e84fc829305b41ab803f2aca19242c6930f0291046e0b683570b12046c01f95650c924c3c5478149835a1b3420097011171046e2c4816d086e0734ab286491d8e15ec338930f0c0e1834547814906da0fc4b8086cd258a09ac981821f073e531c16984f50236205c1e9421f903a333a0a4c16d039a1624ab283570292057408488b882930734763860d0c161624a218671086e03141ad834d06ae034416a82dd029230c491d9301096e4ba4ac1973909ea119c411943f28b5073621b80c502da0d5c0e680d5052d074e0218269043d07362c4815d0212041496f894882db05b40e6803f04660d5c01f81cd2aca05b40e982bd9d8e181c2cf8ad50ce108ce1fe857b0579073601f835718120734ab2822a839b0d245b9418b8c5e00fa0b8c3a7007d05b61e2803f029a054c0ac808f0112020c33883db1c1e0d740b692030c5e16b42e785cd103e1f9410a84a502e2192a0b6c153029a056401f83c5011e02241ad834d039a00fc0a6815302b20f6c707835d05c6062c6ff834d06ae05b43bb81d381e230220b6c089011e054c01f864b094605340ac83db1c1e0d74171816b28e205b40b7818b044e19c41e283c11bfe0d6c1a6835706560b1c23382d30796074c22286470bda1fb46fd88110ff2200c35d868f0e7e4d8c39d8425046621044c4888908e208ac16d8b82846708cc5b043cb86ae3022171c14d007e0564041808f02a60f2c10a808907b6383c24582e287b7182456643cb8ce2023c0418819041a0b5c171d23b27b21cfa16bcd9f24f90736abe83c7005250da0b8c2e305ae023c1e08005029a054c044834d06ae0734304860d1c1e0d749ae8170839b0b8c16b808f0782001401f814d02a605641a6835725ba19ac30886151c1e0d740b8c1cd02e2153a1e3c6312cfa56221e2c03f02b2510a1e0c03f02b255321ddd301260e4d843e38c3114c50ebe4b28a8e8743207c2e8432d8c6600ec19641af8b5216c40d74389ab0638421c3c043066a08fa14bc043043e09a414b4349869200fa1b5c0af06b90d661dd8f5486a35bfc1a88a8f06d60d646808859043a072cb808443066a474c1c3847111fe32f41d78c56870f0d64b8083df19790dae10e9565167e09a41acc9fd19990d46b84821d046b163411a43498b1a5c2411a404585be01120cac4790c9a18cc5068195179a07821a1d7511b89072e4fe81ca8677163498741cb83962a3c60495112b6609a4589433390aa54520e5c7630b1a5c240e5823596fe0e9a0e5c58d039604244fe951104690cc643685f6819b051c066430f844e1e741878e16864f13dc2bf8649064d0cb6a8a8a44864f28c41cc8556863b18c4aca4205863a405483382051e810c7618e902b03ee3d8a18ec1ff03f23cca18cc47720c50c5e5738baa860f2c0c5ee8b48860b408c1008f5885870b0c01f42ff8c8622620d9d1ab03650b460788400858b010425442bd818a2ecc2c48679175a066c25b855f2cc50ae66798450856f14cc31042b59bf636f207cc20d01f10abe273929c83771b94a0b4001875a1f0c15787f5000225cc46892ce802f005c0dd42ab802e331a150c01717bd015600b8054853b005c6844297802e) (q (ReplayFast.packedGroup 6 0x7b4071414389ae050c7d382cb1f8d050e16482cd213904d60a181351f790546279817b00b100ae3e1802a821b121402cc10d08a227f40a88a8f051e016210ed6b32d71054610e92ff0b16114410e92ff0532551422b864d02a20ffca9184332db10a66436821c852f21a427c428f821a0b0c228410d821a3332145c8550b7909ae1b3851f06d10436228826b021a0d4467e410d88a2043408a828a821b0434145c1d5146d04362348c27021a2cfc1368a3684d7563410e42518c8e1912124c6c3151d091e308866c80ab3f6c82f906500aa418203fd56512ca01fa122c25d04d2268211fc4a50da2128a098c0e902610246048809900c613aa004c36d08a600220cfc59f033d059e0b38042839b09746044187839a2a3a07cc08301f105eea94817b030e3dc2119c773210507d631793492a1d06060858180839b06b4366419f839a023c0668162830316340b041238c6213dc14c40ed9856547c60e407180e22c62027c6cb27c9002e01f800b0aaa16142c694ef0ca6156c076800f009e101420781150fb62a3ca2d81232a2a38949bd881100e259dc0d6824882473d246be8eb4821f08040fd901680733cd40fa8f428017002c01f804f170e091c0848115151e0264361400b807e013c5c38247021203b422b84050066010401c8f490bde12bc3038b9110aa0a740058cf281db03b401f86530ab613fc59e40ed809e091c1de85b1095d013e0278e05009e194c128855a809f00fc5c291fb007e013c329926d288a162c5c38a03021e04543ed80ed024606042d7873504d5060601f8b8714060a72091ca8f058610c421981ad03021cd40918267167d048e07485730d423e82076c23f007e013c329858b170e280c0878409022a1f6c54780ed058610c421981ad0e6a3bd40919259006e067a091c58b0e6a06b454781232d9a21b43478235061a36e46794123ad9a21b429382350d52205412240ed940603b408a803f170e0262076c03f0ca649b4a22858b01da2e1c08787db04660bec0914233822a2a3c119881f103a1b340208cf28247048c92c828b1f0d08ce8fd823f044a00fc027840d0ca649b4a2285370b162e1c501810f0fb6045433386210bc608cc250870319e508ce54782ab104633cc2978041051e0a5c1b3823285571b34415804101e60d9c70889ef06b108fe01f804f0ca649b4a22858b170e280c8fd810f022a1f6c54786830942251c11f886d05d209ac04c836719e60d6441189ef0d9a10dc21d81ac84d70a742d789ef06ca440467e8cf70e32315a087c04f081a00fc112827d288a14dc9934071aa4a01049e5404f807e511401f826b0b1616142c694e703be01c420f84170fb604543298225021e0ef429b819904fa013c11a8099182a0aac0208dfb19e50aae54786cd103633cc9128d8f033f0a5c0cf8f30809f089401f841f0a6e09f43ed858d021e06640ef83bd022a194c33386210bc6013a14eca37199a09b459f404f90da16142c687db009e16142c68098852709cc1338b34809f105c0278a8f05261b3440f882319e648941d2828f052f01d41be9031099a40ea149c041035a33cc40e88232ced0a3e366881f104633cc25097510d223e0c7bf8f811f0a3df43e1870707d61b1c8d6428b9b76459213ec62f25e109ae5c2803e80e301c481b803f0b0a0014305833280e300fc3ed8653140651149368b87021e0664038827d170a00fc501826b10de194c93686070c5e199c2f4842708f6497c6fd828999e6305213ec03f0fb6280ca22865324da043c0cc807123f609f497586670b160d8c23e427d807e1f6c50194450ca649b4087819900e209ae436823f807e194c33641998c6616bc75a4071807e2e1401f8653047e2e1ca838a032bba47ec1128423022a1f6c54785d500e2034c2f482350c3657ac0278249071a0e449d2882b05660664135911b2b924472135c2071e8a081c7a58f8500031b3c000424981321b32038c225007e194c93694450a6e162c11f8b87140657742118115151e178c310866701321b341c88070848b0914101911b2252131488e4245a06240ec262902c81db00fc1128e5301da178c97685370cce0ed211fc03f170e280caee91fb044a108c3ed81150ca6013c04c840107260e2c9e592ed0b160d9c1198823103608d2119ccf304665c8a11ac9130cd908ce40489ee843f41b488e81ff1ee1077621d96c483ab09cc54740ab854202aa08ad5d703ba075410c82150066043caf882932e62045490183452e1255720eecd5f2e1207540ee8d9f0f120d1412280aa83bb20640ea95d703ba545433886070a7a12ba0eec3452e1202ac6af824483a71efc37b419d9a5e1cf43c6416d886e0bbc49782ea814f47ec0ce810913fa0e1c11f81d300861d8c41d88590e7a21c488a934d03ba029cb8489fd00861d8c0e9838710b220ec438823f0e7a4454980934d02120774053829702122fdc4a88373051a128414e86eb02d9029e053883b051e501c3f9911683bb074c4fe95d903ba0a5a0e9c0170ec6253a0ced6ff03390736047859f02c9061e2648f7c82f71354390416d86a20a2203bc077159e09a45c9415182a2167c48541578c0e4e6a0a4c7c30d01050642c8b608237430c86a85d720ad037e20293a681b3531c1d286b1058903560a693ff174a5052062c4510ac209f41348253173501de12e8076802f) (ReplayFast.packedGroup 6 0x24607080ab023a0cac15084272e3a192443487010172249c2cb859d03a610043f0843706e2036409d859b012103e61bf903881c300fc0559311041d02e638085d910d2267441687bf122a0f12055c447191e04fc09a80f9080202ac0d98447027e0cf40708a8f00ea04741958139028a09cc78d826701723d9405282810c6610e49928199285e309c13d8f3c85032cb40868b2a815703e408e80ab23f625520d9c447027e03e464781b3080204d20d9c44701f22a3c03a8c8f1ec21fa41bd85b701c25cf409f80f901c22a3c03a84471eea0e1c1c482ab1f063d1435182811182488c4b6894d0fb219f43e186ed1f0a206c7be413f81f22a3c195813f047a109c15d87d504b6111209fc58b01f2038408e832b0156059c2d2875519224b82070c0f9023a03840d98166826b04fc0a28f5e81c315fc14b823d084e0aec6478447065603843ea80f925b5038635980e102690f761a68bf507ba2fa2223c11d01f20262222cdc916d10cf609f812d028a3c9a07cc03f067a060c214958d01f1110e0868f66864714f41914441904619b221fcff51ff20d8c8004323a3da14ec19144359fa23f041b18fc4884b00ec61342df85be0984212442f807a147496b42eb823a0bac1ca442d8c9202a49ec8a328153192498a80a9256d10a6214842bab1a00fa214c33d23f6109e08e8dc702ed0cf6443803e847b08f419e833f178908f635b8c06841f109c19f820f030608f2213c4270306010a213c11d02ee47ec07c420f867e585a07cc20f01f20cfc212c26d15ad107e448803e883b00fc41185fa883300fc39b864714de4962059c0b3007d105eb268a8e881b19c401f43b18c8e48ca02bc05707624df2203cacf04c226c2201c6dd0a9a12fc1fcc93502b90fceadb803e87db418c88e85d7225d0fa683f81fb1f090f061e0916087cb024409d43e3a7e200fa1f0c6330076545461343df8b0a12cc27543d188620fe443343cba0ee41ac02c8f3e878f116c03343c58f8a1b6a1e0c67b23350ef61ff808884b31044b4b82588777367ca8a423f806e08fa1dacaa51d8d0c06175830113950bae12a82ea845f25dc136822e874b40bc1168fc2873f08bc1308ace872b2cb45688261136502ee32385eb1c52181c33640b79582268c1308ae4811302ec04480b707230e441c9c393041e352a1c9cad904da27421c8ca2d01f3083c07c8aca810b18bc042438d8c9218ea05dc03f016e0ff41c680bb18110cb69ec832c871b00fc10683370ce2206416b43378b1a00fa196c0ff0e7d0bc621b82f0848f1824123431f8af600fa175c26d172909be18f9134841f098412a8b3481f309b45ce40b7807e08341078183288200c407c803b016e0cb4613826f2cd238a207cc20f0c66469c203944102aa030c0ab80f8816f00fc1079441006201fc0c1820d007659d41968c27012a38a426f8906811300fc106820f0c9a51c49368405011202dc3198d3f0af63a9a0bbcc0713ba0cdc5ec40b7841e083401f80890c9a49b42308411080a563418c8c0902ee00d401882eb0af6275439a814f016e14e48114177807e0834a38820f01120e349a940b78ae609b405b414f8e6a03b47db40898c9a49b420794710112053c5e6815702ed0e36326926d081e3b1cb8b957687171304247405989a601621c4c56300b10e1e2b7805886fb134402c4375890e01621b9c4cd00b10dbe265805886cf132402c4365898e01621b1c4c500b10b562618058853312b402c41ed85aa456a087c1ed053100261f680088073043c01c40d582b203520d1c599078d02ee23480ba815b068c0564343802e0e220cad4cd068506260c481948093047402440f188d203c20c2c4690309041e08e810680e7266c039424583e609121b0c1471b99013e029804e855f550c01f40a38f1e028a0c1c11d0305072e35582ae814f072c05342ad8082129425385c1055a001442a835b8bf600fa1acc053009e232c4ae83030d961c1c3a24357933639da1a8c3e107be2f9a1a6ca8715110d263558dd2868b24449894313862600fa19cd5e3104d0c661b0801706cd0c160768304862f21843ca43019366095c51342e39376095c51742df966609545cd422f97260954595419f8d3e559c37d86ff0b3e19c440b881d011e208c10c867902d6067c00b873506c247ec2cf8157011e49f415e93c90af20dd40f840b18b3e19c442a808f043219e40b58179033e005c1ed8ac52ace054427a806d0906531c0208347003212a441587ed0bce14a4324927d01fe56cc1e485570c4605740d8839f0e7602c4076842515e6307411788ad116646c449085130bf220fa16dc6ad1e0d0b5683b85d723110b4e116898a8597089c09142c59ee2081c88e41e782d6079c4039302846b191c11a407580ea016215cc31717750ace9749324826f08645474135826e04d478e42ab86723002122c223044a07e696d8245138a094c4d641b784361b345474173836e07e418c416f82de05cc1094249a49a3092109c21304910a760088015012d0a6689991230eea438209dc13b09ea01620ffc56100b107b60ff81ed21b907fe3c38771224907e60fc81ff1e610a3e3c08ea884675c04180837883db1dbc8714007800e4894a5a8515246505fe0bf8785046505fe82e876d20b505f60be817f187105ee3aa85d881c746dc936888b01c603cc34a40e39cce))) (q (ReplayFast.packedGroup 6 0x2a080d11b040e3d9a07dc03d02c9039e0fb8fa481bb07e454740cf8c663b1c067401380260252067d5b3019e109406e801f006e367206ed5b3019e030c319956f0c9219b439a842512ca36d40738469020e06142b989f501ba27da073c4251b6a030c39a886d030615cc5128a2701bb043487640cfab660262061c96501f5030687490ff026a133c29e90f6815b07f47b0407f80fe00fa049ce1b07ad01fe09e82c3015a00fc03f864d0c6603040c49441234e033c061935d012502b601f80ad046e055407380ad046e068419284391e920b0c11080dd020221cc43d873501da4402073c0ad08723d2411b818f0586068419280e7022608841af4155802e374411940e7858609aa071c35107b90376b8e92ef063502b60aa8221058602b48fd971c815b088401f8101039218cc54782c301c63a9c056823101ba4c441b487350609037601f80e30c6607243268a8f01ba110407340e3844200fc0e48a8f0586093c18d8cff06be100419640dd81c6088401f8101039218cc54782c300ca3a9c05682312d9e077c06e942f03c210041d4829f040240b214fcf511ed23d1c1af83690f561e7c36282f71ed63db414f92a507d507867ae82012049077e01f81c903be2a3a071c221007e04040e48a8f058602b407181df87b2039a080c6330c9a0402073c03f04420cf419640dd815a00fc0aa8221285e037407340e381c6577420091ed2b560784188831a81c721cc6b2845d077e51140f0831106bd0376319864d01ba305c28b89f302d6077c4a180e281cf055411080ad01ce2a3c241803f039218cc32682c306d619b414488550a7a4ef449293b48713162c01f40ad807e51040b5832b015a0cca1b5c36b021a27841398c0086f32fb4600436b980609cc4f14355979204345e54333891200fa0f0d0db1e9e0dcc87040ad807e51047a48405015a193431981e102aa0724110833d066602e429e8288867b0b0c3d98368815b48f42e080ac8667208c547832da1be081c7aa432ba85e00fa0e4c1c900be06947f3944083931934a38926d00ba1014a7d4155807e18cc3cb8cff1e92469c14681550c1e0724a38428d807e005c1bc4221807e0b0c03f8a8f044209061398c08844355944f5418d81ca5acc0f441299f2600fa021c337061e1534195803100c6025c19b830f0a9a005c880900328d2575c1de912b08d60cb409480430482026c83c881d031a1744110828c865b4404895846b1de60c3c2a1854928d23bc413e867102ae511c40e88170bda300c0c682208657005c0b0430fa2de450c16a915c8613005c0b24307a286460c1b1915c86030e1c1c48d0a854348ac1cd4257909243da11ccf6122360d9488e41d786ca45920cfd14722c20d947c140578d9e015a0cdc53b2331057689b8f7506ca455209fc13f21e10566180839482a721543338b38829b06e40758103a4b2460a07ec633066503c676c81b91dd90356603825d16e102c606a8f7e802f005c05883f3039903561b7915c816302c41b8830715b102c600b8269054102be00684be802f00fc2bd803f151e0354057858d007e19c442a83db01620dc41f980172ace0fdc18c843d01e2054c0a680fd02065bf4195415388b605744e6808f06ba001418740f1807e054c849832a81630dc4058815311a603c415040b187e600fc19b86710f5e0c6422d803f07b619c41fb88170612385cb2f814d06d502be06a8a8f0162020c0ac8153029a00fc00b815707b602bc1ae8bad06a902be1f7836d015e273420884092ca60824b0140b1951e03541f7803f075e08640db91c503b6075c5d680b12866095c0cd8783286d066e01f86710336005c0a882390f5e0cf41d38dab033d095e0db8017007e167c2d195eb065a0a2411c833d074d02c61f7803f0432075c0db8bad03b647141f980b10b3e168caf5832d051224c41e3831881630fbc01f821903ae06dc5d683db071a0fbc01f8219036e066c0ed91c504ae067c26c80b0833f00fc0cf890c84af359401f801704ae12fc32483c50dc203fc9eb83d284af01a41fc40d5807e56cc547844501aa095c01f40d5888a035401f8a8f0892208caa14449807e0fccab3831901121634993813b299a597a223d18322ba0dcc7bf41a78c8e47b40d384ee888b035454783f307fa0b446044437904604ea201cf7f07e3450c02c9182874f21e415e433d860e005c19e42bd9efe450c1b2915c81d70df48a140d5807e2a3c06a80eb04af023c15e40eb86e200fcab38337002e1cd418380ed183a0a84579825716e207fc8b740d5951e0c1c00b80d502a608640758371ab6600fa06aca8f06e2023c01f80d5074d0dc654783f3007e559c18c8307043206dc53d816b1c920dc21e2c15d08062ae21b8c58d02b90cf615082b904ae0aaa195c219036e04ec0b58dae860f00fcab383f323f60c62155c307160a1c645a542a187e630220bec17d16090a5e8c581b922ed08f68a5917706fa3e1a107c6050c0e50220e9cbaf04a6097459641b3a99a007c0b24067900e019a0ccc3f10fd25b0a0bdc6311aad059e15d845b239a288a0a2c5150b8d04fe7aa836521d104d687f90e906c643c2089c113178224fc43940d988b60aecaf040ab8c8e453a048c091015602e62c2803e8123038419580910172059c15d87d525c102e605580e1065602440bd823d05761f54763863325b5) (q (ReplayFast.packedGroup 6 0xefe542803e8347068c01f42b3856600fa1dccb6d007d055e0ab803e876f0f6c01f4327864e00fa131c263007d0ece39f803e84e309c401f43afab1200fa0f1c1e3007d097e12f803e8307060c01f43a9a63e00fa1d3c591007d0e7e240803e872b315401f438d8b5e00fa1c5d56b007d0de63ed803e86eb4c9401f436b924e00fa1a8c769007d0d3639b803e867b22ac01f433b8d3e00fa196cd57007d052e0a5803e81a7034c01f4025804a00fa194c527007d0c6e18d803e864b549401f4321aa2e00fa18bd2ff007d0c56a51803e8623259401f4305986600fa180cf49007d0bce82a803e85bb545401f42c5ab4a00fa161d50f007d0aeeacc803e85632e4401f42a9aa6200fa153d565007d0a7ea1b803e8533510401f428ba47600fa144d327007d09ee93e803e84d74b7401f424fa61e00fa126d311007d08ee8f8803e8473191c01f42378c9200fa119c869007d0886326803e843f15fc01f41ff90c200fa0f6c86d007d079e336803e83bf19ac01f41c38cd200fa0d7c667007d0696332803e833f18cc01f41678c6200fa085c03f0ce248ec976810b062d052687480591ea9046e08d87750f0e461208dcfcb023643248bd824d1eed046e3b8917080e71b740394101aace00fa07ec33b007d038e1008f7e809b00fc30c860b0c26108430e804c80d70aac1338572808f14cc9bd4015807e18cc21d91a7007e5594061804703fe0054200803f08760aec11181c30c3a184c30c86330cd601363368ec702a5005601f851f002a5594061804d260610eca7d806a81b71a9c357882a80d700fcab280c301b1013601f956501862a3c01f9565018607fc02382a708020184035804c802b00fc21d8633234e00fc023956501860054006806f00d606bc2774015807e23ac02380150b6205ac06d82b1100e4fba06dc03f0c8e1b8c37285f281b3013454740ad8bce0202048c3df007d015692080ac808f00fc06d809101c6015402381ff2aca030c06c81df1ec1036e01f80db008e5594061843b0a3e04046d280fd190200fc3198223277e13ba07ec03f008e147cab280c30876036c07e81011b4a18641e68004820355c401f40fd807e03f406dc03f0a3e011cab280c303d607fc0718055151e040401f956501862a3c28f804703fe309c06d89c282031afc06c8f3881c700fcab280c303fe011c20040db84e609ea048c03f2aca030c5474055807e011c0ff95650186036401f804701b619240ff9565018610ec28f86330802026490f94fb0766161402e806310aa4c54a2e80cf151e309c04883ed13861df402a40db807e19240ff9565018610ec15d851f0446100404c9685243e53ec2c2805d00c6154ca2e85550c3a309c18a84230f9a0fb206cc0e306990356915944a815b17bc10f8c270e360d941374047807e10ec3198047234d02ae4ee825d1379024e1808199147902062788288808f00fc06d803f2ab200fcab280c301024bd4434804704460aec22d843b0ea2147c0498d77015a17046c386ab01564c0c032964b065102b601f8817103a55940d285b702d621a415d845b03fe030c28f82c72a4a309c981884700ca0ca48d58a8f014602b408080d52122081c7a240d5805e4142056c19f04720af41628101040e0de414c80d51f0a3d141ba87170291024e01f9565034a215422d80c308760aec28f86330446024c1e7882b083617242e183e50cca16bc31085350651024e22d87510792079c9b78423055201b46f18004810300fc0239565018618cc547804d1d8e0262026c6bf0159011e01f845b2aca030c21d82bb0c66088c547804d0126059c21188c5077216dc1db8b47184e08dc41183e5047626d40f68047103e208c1d482c705ee03641f4811b044202020f6c2bb05ba51f419040819046020482781fb1e89020601786a5010222ec46191bd121e0a941c58f4b00b2433208dcf6703f641aa06cc04707520bdc04c80d900c60b742ba83c103da09bc08d86a3046508de01f95650446030c21d80930aee059a119c02f0d8a0a948ea838a84431b0436790cc812700fc026845b2aca030c31986190c26024c2e5881f2a1d024e41c841b0cde355497a809307ae1a0c1868819100e064425f828883230ecc01f404d807e116cab280c3087618cc111804d02ce4bd420d861307ae2064336404d807e46ac22d82bb0322184c02688192a1d013601f822308761d4441c822108360d1cab283a9058e0f5c0d2882510aa001424b868f0d7a35243d18e51009a1a8c32e8f0a844336241a44191807e46ac11182bb08b610ec3a8822103221c8c35893c72d6a0b948d44191807e0aec21d8223077217047cd83470c660bcc0c8823324fa00fc21d82bb0c66088c33281170c4214d479d4233807e2094a55867084633b1c01f4221807e18cc3418ec70949083e01f86130516001206dc0db2351077e0ef89ea83ff23dc01f41498d460524a4f41f9802e058a0fbd241001a503207dc017006e03ea056c0ad1e7d0786104967e83bf049c1038ff083b71ac471041c9a98e0bbc35893c68343335c42c8d0c833307fc1808a4a831f0cbc2878c5c83130b7c5254185821a059651e8155845e0e7a09ec15507ee2a2c09e88d282ab00fc0ed858d041e49f209ec4bd2366596a078c0f11a8d044e1fa8a9910da1fa433981990d1a20bc40288cd11561c0a083c5410a7a) (ReplayFast.packedGroup 6 0x5740418f6705aa3dc20c2c01728d228a40b14179831609ea09ec1cd0571024604880f9002e0c641b491fb0253030c1c840f981221b4c341868b002e0c5c0f683ff048e0f7c6a080f9046e0de42ad83291df209d409440f981220c5c1ff81ed1a821b4c341868b002e0ffc10d94cf043207b4123823706f2156c1948ef901e603e2099c167094104a6ba280f987a2037cae740b7846e0b0a048c7af0f621032043c21b02660b4a041c15d06de0df489a407d80fa44a203cc079033101f61b1911a80f309e41308255166d018611482f4808f2074192402d9026207411a4027830a0562007c239010607cc1de8027005a018402383cf001e01e403e8095099e46cc08a8035224240d416f90a480f3003c013807900fb1ba4048407980c2011c1db802701b604a42068239010601f2007c061008e0edc01380db0252103411c8083001e01e489c80910466024a03cc061008e0edc01380db0252103411c808300f2138403ec233012644da03cc23900c2011c206815700f1003e11c8061008e009c2068157001e02442708079902e17a2007c061008e0edc01380db0252055c11c83cf077a020c09e800f012a46cc08a81a72d4e00d410a80790bce01f48c18087012614241f18164810f448c8648fcd06b901f61db80db025208e4041840d077a20741198093224242941d18bf3070203e203cc40d02ae08e42f4881722b5018601383bd0472017cb6d8063010e018425795d7027a181c0f380791b0a456a03cc6e9087e4474836817929b9011e013802d077a08e404181cb011a00c401a80332822085403c90290532011c374911d0bce01f47dd822d06ae02da03ecfbf045a0b8a023c0470bce447c1c48dfa808f44a488e85e1008d01e61de81cb00660854a0880310532023409e8035004e00b411c808303e607842f091ed0bce011c03e82b300f20b7c17390cd06bb2b8c1d6918886af07b441642e7845a3f4216fc2e305be423a171caeb021a0c7c574407985320acc1718299229a0e9403c90be85c7423c234839285bf09b494c42b3a07e40741d689db16ce0954571407d85323ea480d9089045a42bc03cc3ad15c5011e11c86d7008e0c7c1c4807d0e06023c0a981ed081601e470f836883c300d484c803320620dfc01881e1045a3f120f0c3bd006650440188299006a08e404180b715c210c41ce840f0609072e013823901060254274809082f30eac836402d8472020c0c582890b52382470683dd03c20252013c2390106009c1448e091491009e01b80270d7200b415940278472020c26d90990472020c26d83bd223a08e404184db006e07cc0bc9031041212bc836815709ca29240cb91c100c23f148b08027218505e611c808309b6072c8ad8037077a05e493d92c1244613944a680db22aa45743bc86f2856b2874086821f14790a066fd808f1bdd09fe3c387812305004e36a90e8801f003c009422fa06240b41b1903a83b70d8c8c5410fa236133c894410b8b520f7206dc27b0512036c08581570472043c09d8083041217ac03180912365009e01394f28377292cb0b8c0683330b8c4e9410f881a205c16b80db041208cc13d81670512042c087416d821a2902087d3ab1df1036e2068281103a0ad40ab8239081a0a2414088110bd21abc06d810f077a504413d816703b6020c38a83cf03e60c5c11995610e6a4f1c0cc82df05120564163837b012220341c38277214a05b47ce81bb04fe230447782e7045e0434136840685cf446489e90bb075a0f9a0ccc3cf0472020c144941102b209ec0b38a3d01220664086874a856b0a04357840d01b6043c1de82152822596c13d81670c1a00d41c7848b062e08cc1e395610e6a0ba41ab82e70b66119a140c0db021e0ef410a827b02ce0a240ed82390106055c6b8840d07460a0401a882b0bce595a140c239102e23b42f440db821e09ec0b38239081a055c11980db102e17a42708ef8845f0564140810d045d036e144827b02ce103411996fb021e0ef410a81db01b620ac9de836681b71034119810f077a085413d81670512076c27585e71056036c2fe410f84f6059c144810f2ea25abc10d829f90461032087c21b086e1032085c041245d02966cb80a502c503fe00b8368819b005c0d9813a818308dc041408f8d520c344144083866e0404047810b0106033400b81610a9a0ebc12781b307d20ef406080171856323c08740cd802e020c0b0810b011e51a407f835d02020ad2041c08f0106042c14f93d9077a0334aeb83bf07d208ae604822b16e50a7e1de80cd053d0fa600b82a882170cdc1d7808f002e093c0d9810b06cd0f9688e912105aa446a1f0d0f121ee0b54874436787c244dc89a836722810f861f0915506c645b21f0c2d5099e456a089d0a505aa426201fc113007d0c7618e803e819f033c01f40c3818600fa0a9c153007d069e0d3803e847f08fc01f43df87c200fa05dc0bb007d0ed61da803e87770eec01f4085810a00fa1eed053007d0ec61d8803e87b710b401f40a9815200fa17ec2fd007d05ee0bd803e87b31bbc01f42cb859600fa1ebca3f007d091e123803e846b08d401f4181830200fa1e9d2ed007d0f3e483803e80e301c401f43cda56e00fa13ec27d007d07d60fa803e84a3094401f4123824600fa1e3d443007d0b5e16b803e878b16f401f43c1953200fa198c331007d)))) (q (q (ReplayFast.packedGroup 6 0xc0c0de81bf1bed020e0f98033010602647c24083a2c60d948a48349040240fa000c23700020cdc00b824f075e06ca019c0330002011e18f8d66808745dc7c3836f22c900ce0008337061205c4017c18b02ce5332000c337002e00cc20681570002020c0b18309030a08e440b88230bda03cc0db4001866e10340198101002e00040a381a3008a143c685802f07c2072c1878781059a095c369925703da208c17783e508d6310a017c001028e068c19b840d008a143c019801711da0cbc1778c5c8003030419b840d006600bc00b81cd02c206144768031103a17547f193f3102e208c8038fe5201200047f84033866e0d9c09d802f0202005c01990f71ffa45b40a3854d081a068c8b880450ee202f2019c337027600bc08082790066051c20681a3008500ce80084cf1fe900be019802e8087011413f80bc8067011c19b803306ce018c060950a805f0cdc017829b0066011c1b38063018203bc72181988067011c0178101002e025c92b809d28d21754157881d102e208c0199107220a423400090de80670404023803301de02ac1d9831f01460a3c02140ab866e040404b8047013a51a42ea9257005e4254055840c817b143c68540ab903a205c41191472292000488d409d81de0cdc145409781de0cdc36b946680670cdc077828b013a011c19b8097006640d204ec02f066e005c87b82f9008e0304547829b01de04748b681a70d8a232c4718371265e24a418f809d1c7a09741a04097866e0304547840d1046080c890404781de0602019c03301823f7a017c0ef066e005c05e810f218e058c1b886e500de35940808337002e03044638a8f005e4fcc0a180470e0634d414e803100660d0cae5832f02fa40d2017c337226e030446390a5005e1b940378d65023a02ac09593d5206a025c959907100620bdc0b480511f9502ae19b916d01822a3c1b88ed91db6448408990710bce17848ba81230d82063c018828924e602aa0c7c337214a005c87b916d226e1a9408e8fcb03de532414192230a1e253402286ed0f0a08a2089c0c103fa2a3a087c0bd01de0cdc08e8113099e06040608a8f031e433413c8d65118e0dc4853802f03f244a40f08fd100620a2408781fd24e641da0fcc6e500c604ac9ea903b012e4acc83b803105ee05a40288fd0831f063c41182ae831f02f40778181066e1b5c08088ed01822a3c00b81f9031e42e40fe905683f302f4077811303020dc419b86d728d2011c47680c1151e005c08e81f9216a422485c81e11f5600c493982032039078635282c903c107e608080c1066e005c0c7d3f30e0634d40188e110a56063a0c0c33703f1044e05e80ef066e005c85e811302c5050e9b3881b10460942089c6e500de005c874811d0182044c8a08787118e425404b92b300620bdc4708fc08227030400b93f3249600c40c040bd82020cdc00b836701060f840608113028642f4a1686d927e6425469a8031061e02f40e5414382260cdc04180c1002e0d9c08082d5218650b436c93f30e0634d401880330d52384429581430469044e19b80830182005c1b38101226e431ca1686d927e6044c3818d35006200cc41e86a91c2214ac11ac5d106a907367fa8ff905aa3ff20e5cfcb1f820b547e24199866e005c08e81cb0332095413c82c9039a095426786a5046909e600b90ff099e43a212ac255214d07360e691408453462c8a584cf22ed043e08782032076133c8164047808e0d320ebcf87231601648a541d3827a0a9c45a415da296075c7c34149969e1fcc59141298572094c15540458466011207ed0ff1eaa0dcc87840c59b7e01143d387a10189036e488928880fb01f488e40d9829243fa06ac53d24564ed203bc06d0a7a0352022c04500ee026402280d900e201dc0d28dbf0e6a07b406180db23f6470c77c8319026a03840bb81bb01f70cd44eb40db80ee07b4094873481b301dc02282e909560f54066c00f013101c603b804500e20ba41ea80db013102ae101903480e301146df8278808b01140db950100e23be409d4071835e01dc0d2804503da2154002807101561cd40db950102520ba439a8a8f01ba09141c682a10e1214fc04040ab808a06dc1749501035e01c442a8005044a0a8477c808080e3086406c4045904603140d282e900e2020429e8855000a07b403b81af0e6a0114066824b01f60e442128995151e0b9405f80aa81f714cc0d781a503da215400284bd1b6e36841c840cd84160a841228a8e808b1c54109839b054208941148223000603742458d93008901c641180c5103e2064174966f0a36540435885b700e2084c39793c707361c14066915b231240ec8c39185214e1b243e186a301f50336066837322c640c48b0802b213103367c08f831f0a3d140668f3081f70e144b540cd8d8e1a641c28c70818b04ec0bc975080ef0cdc39a82a703da0acc11b80fd018a149411b80fb02ba03340608077151d05760ab88170bda0612062c1ed03fe0ba4159823701fa03ec39a82a70736036c54782d300ef01dc0e980c502b90b4e8fd839906a109662028258818b031403b42b381f609e613c836681f703eca27427981460f4a12ac4cf212907360e690bc846b4504853900103c3142c14141cd899e1b14a368ff483973f2c8b690f71ffa349c86341a7a2da43dc7fe93d3218d06667e084cf1fa1057608691368107) (q (ReplayFast.packedGroup 6 0x994009405d855e00d41ef8391065a516c02e822124da1014b059357006a10ac18c808900c2309c1ef816704ee103410a91b309be13a404a8529105e533c6f580b502c1025601a842b06320fb4148846b02ed0246013913480c3003c16e84ab155900d601a8316809b059c0ef4035817200d418f8060806b0aa402683bd006a51a407980f91975018602680c1006a10940308091016a0aa402680c108660d2ca7484570609024602680c100c214f401a842504ea08dc04a843480c301340608035084a09d403083bd015a024499a8356815b08dc02680958642007a048c43f024210d2030c04d018227aa026c2a9006a005c212804d063e018411880b905fa182c306818b0276054423a84b7043608640b58041178606c40f8849d106d018618f804d03da0ffc1ab882f043608641a393bd01010136026842b03da0ffc154808f07b20244381404d809a137418b404d8dae00d41cd8352806b10ac01a83d903da0ffc0479495006a07b416e860708560f646fd88f8806b0f64026800f095607b416e8607095e08240ec831700c20ef4417945301820254a708035015a10cc182840f01be0e74b7140ad809a0c7c03083bd03da20bc3a0800f09560b7430384af03b20c5ca7084350182032405a4061801e12ac11c818b0b520b14a138d990412381a026c3ff0432086c18f804d07b20d5c43c80ac809b08640ec804d0472062c2d480612df90136305804d04f504c60c58231063e14b202dc01700b60002082c389081901ae39a806b1fa503ce354830d03da20a2051c33713d5022e0b381e6810f0684685403381a22a3c051873300660cec3808337081a208c043819f06560dd409e912b03fa081c08290791b063dfa043c337081a208c068803306761c040458a8f002e437c89581d3181247ec043408b81a22a3c019833b03fa041416d808b031608c2045c033066e06b40d5837b0612139c045927301e504161018017191e407a068c033066e005c14f805a814700cc3808337002e0414051936d01a1028e05180330e02098c19b801709c2030404581310c1e0a2a098c6d305de057c451814d0ec104160198337031604cc08284e70b962074206410580660cdc36980a30266055c27684990dfe005c1578817103a208c1eb805b02d21f8c0c9868f0e1e0afc0989583066e04141e6416987ae062c15381a9044e0ddc34782372bc9055e0c5803309b2172c40e819082670cdc0ab4131866e005c09982ef05e215347cd84ec81a30cdc00b84ed1b5a03440e440f38a1e41e4827906b1f4a0b3c07940e79f3e039c790411d823a0d7c098416186be5c747d9415f85de50d46bb415583b6452a0a6c2bf05e105260bc8afa828f000410d8037258102a696b80a880630c7c00080e5097e490434181c1027609dc01883da816b02d433b4143863e05e400f413784ce02c2099c01702bd04ae01e80410531048e0d692bf086250f204dc09b002e0262089c9eb021f096c1338ad882070754544825b04ce2da403f8ae481eb351c77680591d5503ce6c891e3050d038e1b4898d063102c60a48b52810f021cb898a80810f09a41084007809e021c003836f22dd001e003804f0162455a043c007009e02c47bc404f800e111c00382bd29563dfc19b8fd3009e40f411b80f310460a64071808681e71aac075c2c30266079a027c21f0691001e003804f0906100a027cf7f01e6013c36b80eb1de22154411800522560a84103813681e70ac4027c0eb0a7a0cdc0038483009e062c80180f3024e368a079c0eb03160cdc0038483009e368c07581af0a7a001c801819f0dae0e2419b8483009e04b42ac8f5901ca03a492082e101e62474a9587031bf6023c6cf83ff1bf903ce0c5819f05262a3c08a8155021a0baa075cf7f000e0df48b7404f82ce087caca40079de2001c075804f02ce08dc10f84f7083e0c7401e91830d561b5c9fe82ad25e20e6c20e8205042e2a3a027c007009e03ae7828eb30d5637d2027c00701d603cc07a8ef101de489429e853b1aca2bec0fb801d009d03d6778853304fa040a079c0eb01ea03ca080c2191036208c1dd40f58a7a3fdc19b812713d503ae07a80f301d644ea07ac0f3000e3bc408080f504fa49640a691788203001c08080f583ee460a027d0b3201a468486c91a32086013c8df80f4820318240038ef1230649641a481c681e7001c7788f6b1f12353c35580f3094212940c5800d24824bc4299827a81e71aac6a78ef1046e087c27b841f007a129c1d8835b0ba62cba003c0071efd03be61282370a664932055c21f0a664ef413e88790425007611b85330b8d001e055800703723bc4779916f01de14cc10f827d10f20072077cef31de208dc299821f15f6171c00ec0e32079001e0dc800122de001c6b290cf0a7a087c29d9003151e48948c684252152366c46488cf244600844499253003a0b1c0748fd2800f06e48b78ef31de208e4003818b0b520ada003c2391de2001c85481971fa614f410f82712006309481e801d117a463a05ec41f024600f425386870d06354c2da40ab8dd20fc204ec0010131025e10f84a281073e140198075147a020c8ba809306fa4524a069259007a062c1d48fd5008a14348c84083810600cc03a8533012e28f477e8eff04fa49640b69148812f14f403a86d7006629146b2839b0a76435483f91972012) (ReplayFast.packedGroup 6 0x10e21583131c9a0bec0104029800204541ef84ab019a0c4c01981d6802f005c215882306b63be401a802910360ff41de804305f6000411b8df3109e213412f840508220a8c18c8e010d565c7409f4043800200a400b882306b600d42158ef9077a001c11b83df10361b5c38186ad0086490451480e50096213c426825f01be14ec08e8572809700d421582fa8087000400b802910460f7c18981150067000401a842b0312018403c40298002005c1de842b104620840108023041602cc1ad8ef924b2001c0ae86d70a7a0e6caeb8048802f005c04e8823151e01d47c38823002e00a4547823703ce067c149402990460d6c023809d002e2a3c03a881b010608dc14f83f5072e0e7c1619259088600a448e8107026d00a60878a8e802f208c00b4019800227aa00bc0a30819000611b833700020efc19d80191172078c1a8833700020f1c19d824d0086182400c8a8f00fe47ec1108225006600a4980828d0212154c95a8073002e029c588826919d9005e000824d002e012c027910121d23a5c87f404f866e005c87b404b866e012c17c8ff520060a3c7fe404ba19e431c14790bc80870cdc1354021800200840098098807302dc25140218042008e021823d00460a5c7c3402388320d6c0fb4021a102008c0eb80391f0e462c010821f23160dcc8b28f01000a03bc41240219f0e0dcc8b28f010002001429e86e1043e02ac8058a8f244a359425f853b2162435c8cc80210d8a0c0c02540398046075c01c804103ae0e240008f8723160dcc03a91651496380c02787650335008e01184ab02ba0e2402b8c27012224c48cf40578d5608e40754051806a2a3a011c023001a459492180a50129008e00090811f0e459429e900b012e452c01180571aca490486b821f0a76466418186cb00960284547404b80960f7c61380e51fae047c04f80f700a2227c0e2934280af42041c486d7014a35e42ea838900ae37ec8cf4057a33a1b5c3f687c3105201bc02b90d680df01bc20b40a59f0e028603a80a2812f087ca06409582022a3a048c5d7210101de111851d06020a6421c8145050901b603680d480b300040eb8045000e0e24040853b149601647c087651ef901660008389010214f429d81d7008a001c04881af01ea001402c8095151e08040fd903b00ee41da04ac001010214f40eb8045000e08dc04a824b009102561c48081000214f411b80f50a66054c29d8045000e024402c809502de1784036820b07425d0204ad129036e081c54782190bc24ef42f8882a81233d9c8a08ff5228a049c3b28a4a811b3bbc6a483731d8901f67768ec306e6351a02fc05b016e2a3c04b803700822444361405b80b60204117809d011a0d9c19b8425012a023404083bd00fa11ac1b38337006a1094009805f01210256040812d027210fc21a821f04ed02464d6822d0121016e040805b01390246a708434811b0d9c19b808d010204d41c4809d063210948fd8390811b04d41b38081006a36a2043d4b51746048a034c25b04a626ca033c47503cd00ee01d90fe80c75414177405da58a4e92023c02d10aa0cdc1c4804700ba021c1c1816480bb00d45478337147a215411b82670476079a029c43107f6114c1b688070e8e019c19c9620808f215400fc237073d003e2158019063e003c01d801f0a7614f437480d9008e02fc5254047a2061ba43b68569018a442201dcf55037243da016c8550819007e00786e9003e03f2007c019001e1574215802d04d6004c0b38093011a4f8c4f5812f1fd100b6007855d00320f3c044400f801e02e487b400f801e087c87b400f877a43dc007805b028d003e01681350a7614f4007802d026a0f5435e8d65266a309c009820d008e00ec87491010d2e42d48818fe91ce6441c2b483590e0e1fbc3a1403ba1d644347f59111216e438488583ad00a60c0c15288c91196257401d404788560ba201dc69d0e0e25143f78744801f00b402d800f047e12ac09a402d80b6006401a83bd0076309c18f800f2822359c255810b019e05640168dc28077011c02e80190076016c01a90e900d20c7c031802680d301742ea946921d20ef486f83e1003200ec02d80350856582c05090b500d2370c086881d10264424196896702ce021a034d60b21d200d4034881d0ba2337c00c881703fe441c1d680b104da0ad2034c03522120c542378cde80c707d440e85d080bb13a487b855d00ba139c0a1405d80ba138404690e9003215741e7831f015222747d9405d803210ac18f809280b708240094019806a005c19b80c10002365c02d8163081a02940688151052a01a400c837107fa0fdc40c805d05a2073c16b405d806a302200fc0b902a1006e2e388788027030402e803501220ed4060801300c60ef400d40138026007c40b80c100ba00d42f78091884a0e4200fc013063e011411b80c100ba02446139557003e0c1c024c03508560e441888049018615ca048c0c100760174044c03507210176292831f28b60884936840500ba067c0618ea680bb088468e803508560c641de821528b609dc936973104b227bc05a814e8027017430f840d0172103410f801280c300d4176401380c20abc02e80130ebe08dc161801f01124cd41de882c81130f7c01a842b031201e404882ed02a9004e21582af081a08dc01a8061184e0f7ca348d6705860624013914b04de))) (q (ReplayFast.packedGroup 6 0x2c008800f123a041c18b4011a66a016a007c237000207b400e8050801708dc00081ed000a0e7c0eb813b0102011c29e8019123a01d42218069175d002611b81ed0115001e0f68007100e0d5c047882908560f6402987030dae034c16c400783da0d6c0f68007020a003a003c2370002002c003805103da0e7c01a80e901ca22a40048fe7043a05ca007c1ed2dae08dc005805103da0e7c39a800f02523f4a007c0010169002e11b800100a2114c0f6839f006a247400583c1066211ec215818708660d8405a806a800f004c0f6835b049a02e419e8015004a001c00893c7001d001e01a8006802b00040f6835b006a01940f496eb1152004c05c833d0e6a001c007c001046e07b41cf8035031a003c488805100220494254850f008d004e000803501b6014400786cc8023114c0f6808f105e0d5c35a83c9010204ec05c92d2801f08dc01a891103da0e7c1a2927307c600fa006c0130431001e000968501ad00160019259184a20ba001c017000600140a8814306cd0016000800d006a000c00b802f0102001c1c4801107be10940c180c30196003c09580bb000a065c160848a8023003400391fb00020222006c001000e003400880150636037200dcb3502822d7200ac011001a000c00b802f000e24740f6951b043e02041c48a8f004204a422340118006005c0178081002207b4179851d007a00e2008c003002e00bc0468081002a004403b8239034a017a00ac02f000e006c8fd80148037005c00187d1010100560018017005e02040068021000e005400d8a8e80430e2411b870926b5006e1c4813d088d00360018017005e001c007800c8023088403b400f811a087c0cf807d01020e2491282370a6e045c088801b0492003c00a81dd2541003e39a80ed088d003610f8003002e00bc00880fd01020034003845503da023403e8389046e14dc2a08119022e0924412937712fa003c39a84fa802300040018017005e020400683fb000e11541fa81ed085e023403e830b08e60d2c123842300222a3c01c80b523f6010499680e6801b0034003401182ea0e9c16587c90f9a2092006c1191171001e0008003002e008400383bd29ca1d9c083803700b5002e0f6817a800f087c00b800300420e2400680230442023403e80810a6e006c0018017010201f404680210712003401182210a6e09240038011094616b40424007802e000c0108389001a008c2a083b9020e14dc110807d0102001c25086870b6a054c412800b0786084a003c3890782001a011c001011a01f404097632dd608dc10f85370946062c97885c72a26084a010c389005e00340018017046e0084003400ba602002c294402180022a3c0f6891d003b0e7c089400f800201ea006c003002e00d4003c319004203f2002c001008a15cc00340038006003400b8005001e0e2404e8023043e0e5417d801c80470c6406c8021884e00a200ec09d02060162007c00500060274011800d0a7a005c1fa8051123a07ac61380c70795001600281ed07ea000c011800d0a7a24740f5802100a20e246b28017046e087c29d8afb0316309c03380c7064639cc0bf8be0800b000c0068023000a20d40ff814b06b6100429d8afb244a1fa44ab92cb003a5d3a002c023001a000c04e8005044601fc11b821f0a662bec01585c10b5a211c10940058a7a0e2411b821f0a662bec45c8225005616b417d818b000a0894036945a8007000401183bd07ee109401a800d0712005c10f800301ca12fc341942b001d000e000800d00460ef41fe83f7084a00d41c480170006003e007831923f608aa007c03507120c8c06c80e10051000e000853b0a66087c11b80350a7a0e246b28f9b15f6003c01584130816038c03180ed000500ae0c583890c4220d417d8004801f000410f8afb1f3614ec01a853d071235942df85c1001e0c8c07f80e301be380c17480ae801f00d418c802b01c2003c70a402b800200d418c8029211a003c4ec9021070a443a014c001149603ec0bb400d8002008c6b28017005e04ec078802b03e610ac01a83f7046e00c4025816709ee0124014854d001a010c12183190076038408d8a4a8097005c011802f029204ea024c23702ce0d6c27b93f918b20e2c42a8029064e0014b8180428063000421280308087003430c957d017900ae18f802a801b0044006849f2e8100ae0008017005e03c409d802315f62a3c91282370b6e0f141b5820f1032207c022809322ea45cc8528f75005601d481a8a4b0b8e150c97e402f877a0272014cb3b0385008e00084ab019a008c014831f022a01140248006805300040118029103212ac0668001035e2154002823303da08e418f84bd0a6614f429d8045151e36dc00382450936516c06e8da1027900a611c804d0002008c0f68029079e04541c84029800212ac0668023046601c400380170276215440c81ed005203b414488088053000400b8401005203fc18c81e5002a0372014c0070276489407880ed05de0654017803d124a4eb498981c68047008c18b80230a7a247401a8a8f0192043c0514023800200a425580cd0472005c1ad8a8f0086008c09d81c3078a011c290802f184a21e40038e4d1bca14340734043802e00041c4835b095603341898043009600140108e4d1e0203ba025c31307120bea021c2fb03ad00a61ad8017047200a402182c31849) (q (ReplayFast.packedGroup 4 0x44005800504c6000c006882c800b00540088017000e002c189885506b6000c002800d00b5001e00a93bd000d0036047800e800f000c003800d1171004601980071171002600080110011005e42a80b6802b02e40164009800e215419980090856006a004c26d00310006003801500120004215819f0375005600c80090316067c0b38015181209b45b0800100220f1c0ff80b9000a009c8a54015803200240cf8c0904da098456c8019181209cc547833f04da045461386432c16045441d80090316067c20a8b2516a2260c3f981d10b4e221458e83fd001a06d42ed40098012004e0038c0880130064215800904da09841398a8f00260cfc2148ad6802708dc00c8231063e0984136801303be0aec0048015069e0064130826d15b200641368b13003210ac1368b5d000200642158273151e0454613960b04da024c39e82ff164a0aac0e8819d163a1ba4098815b16a2016c086853b22890056a4880188027002418f8019000e335c1368b4a801300640048a8f000e090400c4011914a0ee42a083c6801f10ac381400b83fe1ff2004c0350305001e00383d90005001e11b81ed05860f6411b800100a2001c0f6839f006a0024215800b00ba06b496280870662483c140893100a9002e0f680510d9a00d404d400986ae01440f68009000a) (ReplayFast.packedGroup 0 0x1300022154004801f10aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38922 : (runProg 6 (evenMask 217) (s38922,get4 s38922 0) p38922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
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
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [12] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h80 h84 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s38922 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3032 124),(R (R Z7152 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u16 Z576 16),Z4815,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1460 u84 84),(R (R Z5364 u20 20) u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2309 45),Z6260,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R Z167 u20 20),Z3327,(R (R Z7382 u44 44) u108 108),(R Z167 u20 20)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z4937 u20 20) u84 84),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),(R (R Z5549 u62 62) u126 126),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6484,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z331,Z3617,(R (R Z7668 u44 44) u108 108),Z331⟩,⟨Z1165,Z5096,Z1165,Z1165⟩,⟨Z1924,(R (R Z5788 u62 62) u126 126),Z1924,Z1924⟩,⟨(R u124 Z2671 124),(R (R Z6650 u44 44) u108 108),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z475,Z3882,Z7816,Z475⟩,⟨Z1322,Z5243,Z1322,Z1322⟩,⟨(R u103 Z2059 103),Z6072,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2856,(R (R Z6865 u44 44) u108 108),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3093 124),Z7232,(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4847 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3390,Z7537,(R u1 Z206 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5002,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1759 u97 97),Z5607,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u49 Z2530 49),Z6528,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3675,(R (R Z7705 u44 44) u108 108),(R u16 Z355 16)⟩,⟨Z1196,Z5129,Z1196,Z1196⟩,⟨Z1967,Z5939,Z1967,Z1967⟩,⟨Z2763,(R (R Z6724 u44 44) u108 108),Z2763,Z2763⟩⟩,⟨⟨Z502,Z4751,Z7833,Z502⟩,⟨Z1356,Z5271,Z1356,Z1356⟩,⟨Z2075,Z6116,Z2075,Z2075⟩,⟨Z2877,Z6912,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3233,(R (R Z7277 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u16 Z729 16),(R (R Z4887 u62 62) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z270,Z3493,Z7596,Z270⟩,⟨(R u93 Z1082 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R (R Z5691 u62 62) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6572,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3764,(R (R Z7748 u44 44) u108 108),(R u16 Z371 16)⟩,⟨(R Z1222 u20 20),Z5156,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u103 Z2013 103),Z5996,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2808 u39 39),Z6774,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z524,Z4771,Z524,Z524⟩,⟨Z1395,(R (R Z5314 u20 20) u84 84),Z1395,Z1395⟩,⟨Z2171,Z6152,Z2171,Z2171⟩,⟨Z2893,(R (R Z6994 u44 44) u108 108),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u124 Z3296 124),Z7345,(R u65 Z117 65)⟩,⟨(R u16 Z785 16),Z4915,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1593 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u16 Z2455 16),Z6444,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z293,Z3546,Z7637,Z293⟩,⟨Z1135,(R (R Z5075 u20 20) u84 84),Z1135,Z1135⟩,⟨Z1854,Z5737,Z1854,Z1854⟩,⟨(R u113 Z2615 113),Z6612,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3825,(R (R Z7779 u44 44) u108 108),(R Z403 u80 80)⟩,⟨(R Z1249 u84 84),(R (R Z5192 u62 62) u126 126),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2042,Z6034,Z2042,Z2042⟩,⟨Z2835,(R (R Z6832 u44 44) u108 108),Z2835,Z2835⟩⟩,⟨⟨Z555,(R (R Z4790 u20 20) u84 84),Z555,Z555⟩,⟨Z1425,(R (R Z5336 u20 20) u84 84),Z1425,Z1425⟩,⟨Z2230,(R (R Z6206 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u124 Z2976 124),Z7086,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3037,(R (R Z7156 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z593,Z4822,Z593,Z593⟩,⟨(R u93 Z1486 93),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),Z6272,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z178,Z3339,(R (R Z7494 u44 44) u108 108),Z178⟩,⟨Z926,(R (R Z4941 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1733 u33 33),(R (R Z5582 u62 62) u126 126),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2511 113),Z6494,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3632,(R (R Z7672 u44 44) u108 108),(R u103 Z335 103)⟩,⟨Z1175,Z5103,Z1175,Z1175⟩,⟨Z1936,(R (R Z5809 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6660,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z3886,(R (R Z7821 u44 44) u108 108),Z486⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,⟨(R u103 Z2063 103),Z6080,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2860,Z6869,Z2860,Z2860⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 (R Z3101 u108 108) 124),(R (R Z7241 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4854,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3427,(R (R Z7547 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z980,(R (R Z5010 u62 62) u126 126),Z980,Z980⟩,⟨(R Z1763 u97 97),(R (R Z5641 u62 62) u126 126),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z359,Z3696,(R (R Z7712 u44 44) u108 108),Z359⟩,⟨Z1200,Z5138,Z1200,Z1200⟩,⟨Z1972,Z5960,Z1972,Z1972⟩,⟨Z2773,(R (R Z6741 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨(R u109 Z2110 109),Z6124,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2881,(R (R Z6952 u44 44) u108 108),Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3242,Z7308,(R u1 Z89 1)⟩,⟨(R Z771 u80 80),Z4897,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1564 29),Z5460,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6416,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z281,Z3500,Z7606,Z281⟩,⟨Z1107,Z5061,Z1107,Z1107⟩,⟨Z1824,(R (R Z5703 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6580,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z382,Z3774,(R (R Z7752 u44 44) u108 108),Z382⟩,⟨(R Z1227 u20 20),Z5161,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2020 103),(R (R Z6004 u44 44) u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),Z6809,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z533,Z4775,Z533,Z533⟩,⟨Z1402,(R (R Z5318 u20 20) u84 84),Z1402,Z1402⟩,⟨Z2182,Z6164,Z2182,Z2182⟩,⟨(R u113 Z2928 113),Z7008,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u124 Z3307 124),Z7354,(R u65 Z127 65)⟩,⟨(R u16 Z789 16),Z4920,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,Z5510,Z1606,Z1606⟩,⟨(R Z2482 u108 108),Z6456,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z297,Z3578,(R (R Z7645 u44 44) u108 108),Z297⟩,⟨Z1141,(R (R Z5079 u20 20) u84 84),Z1141,Z1141⟩,⟨Z1863,Z5743,Z1863,Z1863⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z7793,(R u1 Z408 1)⟩,⟨(R Z1253 u84 84),(R (R Z5197 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨Z2843,Z6842,Z2843,Z2843⟩⟩,⟨⟨Z560,(R (R Z4795 u20 20) u84 84),Z560,Z560⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5341 u20 20) u84 84),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2236 u108 108),Z6216,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z2988 124),(R (R Z7111 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3079 124),Z7177,(R u65 Z21 65)⟩,⟨(R Z612 u80 80),Z4829,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5377 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),Z6352,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3355,(R (R Z7515 u44 44) u108 108),(R Z188 u84 84)⟩,⟨(R (R Z930 u81 81) u84 84),Z4955,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1749,Z5594,Z1749,Z1749⟩,⟨Z2522,Z6504,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z342 103),Z3641,Z7676,(R u103 Z342 103)⟩,⟨Z1180,Z5111,Z1180,Z1180⟩,⟨Z1948,(R (R Z5852 u62 62) u126 126),Z1948,Z1948⟩,⟨(R u113 Z2720 113),Z6676,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z492,Z4738,(R (R Z7825 u44 44) u108 108),Z492⟩,⟨Z1343,Z5258,Z1343,Z1343⟩,⟨Z2067,Z6090,Z2067,Z2067⟩,⟨Z2868,Z6882,Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3105,(R (R Z7258 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z714,Z4859,Z714,Z714⟩,⟨(R u93 Z1527 93),Z5420,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2357 109),Z6386,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z247,Z3454,(R (R Z7551 u44 44) u108 108),Z247⟩,⟨(R (R Z986 u81 81) u84 84),(R (R Z5019 u62 62) u126 126),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z5654,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z363,Z3722,(R (R Z7717 u44 44) u108 108),Z363⟩,⟨Z1205,Z5143,Z1205,Z1205⟩,⟨Z1976,Z5976,Z1976,Z1976⟩,⟨(R Z2782 u126 126),(R (R Z6757 u44 44) u108 108),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z510,Z4759,Z510,Z510⟩,⟨Z1380,Z5298,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z6134,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2885,Z6974,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3261,Z7314,(R u1 Z99 1)⟩,⟨Z776,(R (R Z4905 u20 20) u84 84),Z776,Z776⟩,⟨(R u29 Z1569 29),Z5466,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),(R (R Z6424 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z285,Z3506,(R (R Z7614 u44 44) u108 108),Z285⟩,⟨Z1119,Z5066,Z1119,Z1119⟩,⟨Z1831,Z5719,Z1831,Z1831⟩,⟨(R u49 Z2591 49),Z6590,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z389,Z3799,Z7762,Z389⟩,⟨Z1235,(R (R Z5176 u62 62) u126 126),Z1235,Z1235⟩,⟨(R u103 Z2024 103),Z6014,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2820,Z6819,Z2820,Z2820⟩⟩,⟨⟨Z543,(R (R Z4782 u62 62) u126 126),Z543,Z543⟩,⟨Z1409,(R (R Z5323 u20 20) u84 84),Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z6186,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2942,(R (R Z7016 u44 44) u108 108),Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z139,(R Z3314 u126 126),(R (R Z7370 u44 44) u108 108),Z139⟩,⟨(R u16 Z793 16),Z4926,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1628,Z5528,Z1628,Z1628⟩,⟨(R (R Z2486 u80 80) u108 108),Z6464,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z308,Z3589,(R (R Z7653 u44 44) u108 108),Z308⟩,⟨Z1145,(R (R Z5084 u20 20) u84 84),Z1145,Z1145⟩,⟨(R Z1868 u108 108),(R (R Z5752 u62 62) u126 126),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6634 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3854,(R (R Z7799 u44 44) u108 108),(R u65 Z446 65)⟩,⟨(R u93 Z1287 93),(R (R Z5204 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2050,Z6056,Z2050,Z2050⟩,⟨Z2847,(R (R Z6849 u44 44) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z564,Z4802,Z564,Z564⟩,⟨(R u124 Z1443 124),(R (R Z5347 u20 20) u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),Z6238,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,(R (R Z7121 u44 44) u108 108),Z3012,Z3012⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u124 Z3085 124),Z7206,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z616 u80 80) u108 108),Z4839,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3375,(R (R Z7532 u44 44) u108 108),(R Z192 u84 84)⟩,⟨(R Z934 u81 81),Z4987,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,Z5601,Z1753,Z1753⟩,⟨(R u49 Z2526 49),Z6516,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3647,Z7689,(R u103 Z346 103)⟩,⟨Z1190,Z5117,Z1190,Z1190⟩,⟨Z1961,(R (R Z5868 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2750,Z6713,Z2750,Z2750⟩⟩,⟨⟨Z498,Z4744,(R (R Z7829 u44 44) u108 108),Z498⟩,⟨Z1350,Z5263,Z1350,Z1350⟩,⟨Z2071,Z6104,Z2071,Z2071⟩,⟨Z2873,Z6896,Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 (R u93 Z3151 93) 109),Z7269,(R u65 Z66 65)⟩,⟨(R Z720 u80 80),Z4867,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5436,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),Z6398,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z263,Z3471,(R (R Z7581 u44 44) u108 108),Z263⟩,⟨(R u29 Z1057 29),Z5042,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1800,(R (R Z5661 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z6560,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3758,Z7742,(R u16 Z367 16)⟩,⟨Z1215,Z5148,Z1215,Z1215⟩,⟨(R u103 Z2008 103),Z5988,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2786 u126 126),Z6768,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z516,(R (R Z4766 u62 62) u126 126),Z516,Z516⟩,⟨Z1390,(R (R Z5305 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2145,(R (R Z6142 u44 44) u108 108),Z2145,Z2145⟩,⟨Z2889,Z6981,Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3273,(R (R Z7336 u44 44) u108 108),(R u1 Z103 1)⟩,⟨(R u16 Z781 16),Z4909,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1583 93),Z5472,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2424 109),Z6434,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z289,Z3533,Z7618,Z289⟩,⟨Z1127,(R (R Z5071 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1847,Z5724,Z1847,Z1847⟩,⟨(R u113 Z2605 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z398,Z3818,Z7775,Z398⟩,⟨Z1242,Z5182,Z1242,Z1242⟩,⟨(R u103 Z2028 103),Z6024,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2829 103),Z6824,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z547,(R (R Z4786 u20 20) u84 84),Z547,Z547⟩,⟨Z1413,(R (R Z5329 u20 20) u84 84),Z1413,Z1413⟩,⟨(R Z2211 u44 44),Z6196,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2970 u60 60),Z7054,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z163,Z3320,(R (R Z7378 u44 44) u108 108),Z163⟩,⟨(R u16 Z797 16),Z4931,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1654,Z5536,Z1654,Z1654⟩,⟨(R u49 Z2492 49),Z6472,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3595,Z7661,(R Z325 u39 39)⟩,⟨Z1154,Z5091,Z1154,Z1154⟩,⟨(R u109 Z1905 109),Z5779,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2660,(R (R Z6642 u44 44) u108 108),Z2660,Z2660⟩⟩,⟨⟨Z459,Z3868,Z7803,Z459⟩,⟨(R Z1304 u81 81),(R (R Z5233 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2054 u39 39),Z6064,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2852,Z6858,Z2852,Z2852⟩⟩,⟨⟨Z568,Z4809,Z568,Z568⟩,⟨Z1451,(R (R Z5358 u20 20) u84 84),Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z6248,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3028 124),(R (R Z7138 u44 44) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3033 124),(R (R Z7153 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u16 Z577 16),Z4816,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1483 29),(R (R Z5366 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),Z6262,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z172,Z3328,Z7384,Z172⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4938 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1712,(R (R Z5557 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6488,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z332,Z3618,(R (R Z7669 u44 44) u108 108),Z332⟩,⟨Z1167,Z5098,Z1167,Z1167⟩,⟨Z1925,Z5798,Z1925,Z1925⟩,⟨(R Z2677 u84 84),(R (R Z6652 u44 44) u108 108),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z478,Z3883,(R (R Z7818 u44 44) u108 108),Z478⟩,⟨Z1323,(R (R Z5245 u62 62) u126 126),Z1323,Z1323⟩,⟨(R u103 Z2060 103),(R (R Z6074 u44 44) u108 108),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2857,(R (R Z6866 u44 44) u108 108),Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u124 Z3096 124),Z7233,(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4849,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,(R (R Z6373 u44 44) u108 108),Z2329,Z2329⟩⟩,⟨⟨(R u1 Z207 1),Z3413,Z7538,(R u1 Z207 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5003,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z5608,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z356,Z3677,Z7706,Z356⟩,⟨Z1197,Z5131,Z1197,Z1197⟩,⟨Z1968,Z5954,Z1968,Z1968⟩,⟨Z2764,Z6726,Z2764,Z2764⟩⟩,⟨⟨Z503,(R (R Z4752 u20 20) u84 84),Z7834,Z503⟩,⟨Z1357,Z5272,Z1357,Z1357⟩,⟨Z2076,Z6118,Z2076,Z2076⟩,⟨Z2878,Z6918,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3234,Z7278,(R u65 Z71 65)⟩,⟨(R u16 Z732 16),Z4888,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1555 29),Z5455,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),Z6410,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z275,Z3495,(R (R Z7598 u44 44) u108 108),Z275⟩,⟨(R u93 Z1083 93),Z5058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1819,Z5693,Z1819,Z1819⟩,⟨(R u49 Z2578 49),(R (R Z6574 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z372,Z3765,(R (R Z7749 u44 44) u108 108),Z372⟩,⟨(R Z1223 u20 20),Z5158,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2015 103),Z5998,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),Z6778,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z525,Z4772,Z525,Z525⟩,⟨Z1396,(R (R Z5315 u20 20) u84 84),Z1396,Z1396⟩,⟨Z2172,Z6154,Z2172,Z2172⟩,⟨(R u49 Z2895 49),Z6995,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u124 Z3297 124),(R (R Z7346 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u16 Z786 16),Z4916,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1594 93),Z5498,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2456 u44 44),Z6446,(R Z2456 u44 44),(R Z2456 u44 44)⟩⟩,⟨⟨Z294,Z3547,Z7639,Z294⟩,⟨Z1136,(R (R Z5076 u20 20) u84 84),Z1136,Z1136⟩,⟨Z1856,Z5739,Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6614,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3826,(R (R Z7780 u44 44) u108 108),(R Z404 u80 80)⟩,⟨(R Z1250 u84 84),(R (R Z5193 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2043,Z6036,Z2043,Z2043⟩,⟨Z2840,Z6834,Z2840,Z2840⟩⟩,⟨⟨Z556,(R (R Z4792 u20 20) u84 84),Z556,Z556⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2231,(R (R Z6208 u44 44) u108 108),Z2231,Z2231⟩,⟨Z2982,(R (R Z7088 u44 44) u108 108),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3038,(R (R Z7157 u44 44) u108 108),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z594,(R (R Z4824 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1487 93),(R (R Z5372 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),Z6278,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z180,Z3351,Z7503,Z180⟩,⟨Z927,(R (R Z4942 u20 20) u84 84),Z927,Z927⟩,⟨(R Z1734 u33 33),(R (R Z5586 u62 62) u126 126),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2512 113),Z6496,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3633,Z7673,(R u103 Z336 103)⟩,⟨Z1177,Z5104,Z1177,Z1177⟩,⟨Z1937,(R (R Z5812 u62 62) u126 126),Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6664,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4733,(R (R Z7822 u44 44) u108 108),Z488⟩,⟨Z1337,Z5253,Z1337,Z1337⟩,⟨(R u103 Z2064 103),Z6084,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2864,Z6873,Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 (R Z3102 u108 108) 124),Z7243,(R u1 Z43 1)⟩,⟨Z671,Z4855,Z671,Z671⟩,⟨(R u29 Z1505 29),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2334 45),Z6378,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3430,(R (R Z7548 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R (R Z983 u81 81) u84 84),Z5011,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1765,(R (R Z5648 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z6542 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z360,Z3710,(R (R Z7713 u44 44) u108 108),Z360⟩,⟨Z1201,Z5139,Z1201,Z1201⟩,⟨Z1973,Z5964,Z1973,Z1973⟩,⟨Z2776,Z6743,Z2776,Z2776⟩⟩,⟨⟨Z507,Z4756,Z507,Z507⟩,⟨Z1368,(R (R Z5283 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u109 Z2115 109),Z6126,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2882,(R (R Z6964 u44 44) u108 108),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3246,Z7310,(R u1 Z90 1)⟩,⟨(R Z772 u80 80),(R (R Z4899 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1566 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2411 109),Z6418,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z282,Z3501,Z7611,Z282⟩,⟨Z1108,Z5062,Z1108,Z1108⟩,⟨Z1825,(R (R Z5707 u62 62) u126 126),Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6584,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z383,Z3793,(R (R Z7753 u44 44) u108 108),Z383⟩,⟨Z1229,(R (R Z5163 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u103 Z2021 103),Z6006,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,(R (R Z6811 u44 44) u108 108),Z2817,Z2817⟩⟩,⟨⟨Z539,Z4777,Z539,Z539⟩,⟨Z1406,(R (R Z5320 u20 20) u84 84),Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z6172,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2933 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z3308 124),(R (R Z7355 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R u16 Z790 16),(R (R Z4921 u20 20) u84 84),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),(R (R Z5519 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6458,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z298,Z3581,Z7646,Z298⟩,⟨Z1142,(R (R Z5081 u20 20) u84 84),Z1142,Z1142⟩,⟨(R Z1865 u108 108),(R (R Z5745 u62 62) u126 126),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2649 u60 60),Z6628,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,Z7795,(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),(R (R Z5198 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨Z2844,Z6843,Z2844,Z2844⟩⟩,⟨⟨Z561,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z561,Z561⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5342 u20 20) u84 84),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6218,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z2997 u126 126),Z7112,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3080 124),(R (R Z7181 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4831,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z5378 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),Z6354,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z189,Z3357,Z7522,Z189⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z4977 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R u49 Z2523 49),(R (R Z6506 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3642,Z7681,Z343⟩,⟨Z1181,(R (R Z5113 u62 62) u126 126),Z1181,Z1181⟩,⟨Z1949,(R (R Z5858 u62 62) u126 126),Z1949,Z1949⟩,⟨Z2731,Z6680,Z2731,Z2731⟩⟩,⟨⟨Z495,Z4740,(R (R Z7826 u44 44) u108 108),Z495⟩,⟨Z1345,Z5259,Z1345,Z1345⟩,⟨Z2068,Z6094,Z2068,Z2068⟩,⟨Z2869,Z6887,Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3121 29) 45),Z7264,(R u65 Z63 65)⟩,⟨Z715,Z4862,Z715,Z715⟩,⟨(R u93 Z1528 93),Z5421,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6388,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z255,Z3455,Z7552,Z255⟩,⟨(R Z988 u81 81),Z5022,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z1796 103),Z5656,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3733,Z7719,(R u16 Z364 16)⟩,⟨Z1209,Z5144,Z1209,Z1209⟩,⟨(R u103 Z2004 103),Z5980,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2783,Z6759,Z2783,Z2783⟩⟩,⟨⟨Z511,Z4761,Z511,Z511⟩,⟨Z1383,Z5299,Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z6136,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2886,(R (R Z6975 u44 44) u108 108),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3263,Z7316,(R u1 Z100 1)⟩,⟨(R u16 Z778 16),Z4906,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1580 93),Z5467,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6426,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z286,Z3527,(R (R Z7615 u44 44) u108 108),Z286⟩,⟨Z1122,Z5067,Z1122,Z1122⟩,⟨Z1834,Z5720,Z1834,Z1834⟩,⟨(R u113 Z2602 113),Z6592,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z391,Z3800,Z7765,Z391⟩,⟨Z1236,Z5177,Z1236,Z1236⟩,⟨(R u103 Z2025 103),Z6016,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2821 103),Z6821,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z544,Z4783,Z544,Z544⟩,⟨Z1410,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z6188,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2946,(R (R Z7017 u44 44) u108 108),Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z141,Z3317,Z7371,Z141⟩,⟨(R u16 Z794 16),Z4927,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1643,(R (R Z5530 u62 62) u126 126),Z1643,Z1643⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6466 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z321,Z3591,Z7655,Z321⟩,⟨Z1146,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z1146,Z1146⟩,⟨(R Z1869 u108 108),Z5754,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z6636 u44 44) u108 108),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R (R Z7800 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2051 u39 39),Z6058,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2849,Z6855,Z2849,Z2849⟩⟩,⟨⟨Z565,Z4803,Z565,Z565⟩,⟨Z1445,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1445,Z1445⟩,⟨Z2241,Z6240,Z2241,Z2241⟩,⟨Z3018,Z7129,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u124 Z3087 124),(R (R Z7208 u44 44) u108 108),Z35⟩,⟨(R (R Z617 u80 80) u108 108),Z4840,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1495 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3382,Z7533,(R Z193 u84 84)⟩,⟨Z936,(R (R Z4989 u62 62) u126 126),Z936,Z936⟩,⟨Z1754,Z5602,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6518,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z347,Z3649,(R (R Z7690 u44 44) u108 108),Z347⟩,⟨Z1192,Z5120,Z1192,Z1192⟩,⟨Z1962,(R (R Z5871 u62 62) u126 126),Z1962,Z1962⟩,⟨(R Z2755 u62 62),Z6719,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z499,Z4746,(R (R Z7830 u44 44) u108 108),Z499⟩,⟨Z1353,Z5264,Z1353,Z1353⟩,⟨Z2072,Z6106,Z2072,Z2072⟩,⟨Z2874,Z6903,Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3211,(R (R Z7272 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R Z721 u80 80),Z4872,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2381 u126 126),Z6400,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z267,Z3488,Z7589,Z267⟩,⟨(R u93 Z1070 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5666,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,Z6564,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z368 16),Z3759,Z7743,(R u16 Z368 16)⟩,⟨Z1216,Z5150,Z1216,Z1216⟩,⟨(R u103 Z2009 103),Z5990,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨Z518,Z4767,Z518,Z518⟩,⟨Z1391,(R (R Z5308 u62 62) u126 126),Z1391,Z1391⟩,⟨Z2156,(R (R Z6144 u44 44) u108 108),Z2156,Z2156⟩,⟨Z2890,Z6982,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3274,Z7337,(R u1 Z104 1)⟩,⟨(R u16 Z782 16),Z4910,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1590 93),Z5477,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6436,Z2435,Z2435⟩⟩,⟨⟨Z290,Z3536,Z7634,Z290⟩,⟨Z1132,Z5072,Z1132,Z1132⟩,⟨Z1848,Z5732,Z1848,Z1848⟩,⟨(R u113 Z2612 113),(R (R Z6604 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3820,(R (R Z7776 u44 44) u108 108),(R Z400 u80 80)⟩,⟨Z1243,(R (R Z5185 u62 62) u126 126),Z1243,Z1243⟩,⟨(R u103 Z2029 103),Z6026,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2830 103),Z6828,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z548,(R (R Z4787 u20 20) u84 84),Z548,Z548⟩,⟨Z1414,(R (R Z5330 u20 20) u84 84),Z1414,Z1414⟩,⟨(R Z2212 u44 44),Z6198,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2971 u62 62),Z7057,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3321,(R (R Z7379 u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u16 Z803 16),Z4932,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R Z1655 u80 80),Z5538,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2495 49),Z6476,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z328,Z3596,Z7662,Z328⟩,⟨Z1155,Z5092,Z1155,Z1155⟩,⟨(R u109 Z1906 109),(R (R Z5781 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2662 124),(R (R Z6644 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z466,Z3875,Z7804,Z466⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R Z2055 u39 39),Z6066,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2853,Z6862,Z2853,Z2853⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4811 u62 62) u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 Z1452 124),(R (R Z5359 u20 20) u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),Z6254,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3029 124),Z7144,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3034 124),(R (R Z7154 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z579,Z4817,Z579,Z579⟩,⟨(R u93 Z1484 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z174,Z3333,Z7391,Z174⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4939 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1723,(R (R Z5575 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6490,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3619,(R (R Z7670 u44 44) u108 108),(R u103 Z333 103)⟩,⟨Z1170,(R (R Z5100 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1928,(R (R Z5800 u62 62) u126 126),Z1928,Z1928⟩,⟨Z2681,Z6656,Z2681,Z2681⟩⟩,⟨⟨Z481,Z3884,(R (R Z7819 u44 44) u108 108),Z481⟩,⟨Z1327,Z5247,Z1327,Z1327⟩,⟨(R u103 Z2061 103),(R (R Z6076 u44 44) u108 108),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2858,(R (R Z6867 u44 44) u108 108),Z2858,Z2858⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u124 (R Z3099 u108 108) 124),Z7238,(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4850,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1500,(R (R Z5404 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,(R (R Z7539 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R Z962 u17 17),Z5007,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1761 u97 97),Z5610,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z357,Z3689,Z7708,Z357⟩,⟨Z1198,(R (R Z5136 u62 62) u126 126),Z1198,Z1198⟩,⟨Z1969,Z5956,Z1969,Z1969⟩,⟨Z2770,Z6736,Z2770,Z2770⟩⟩,⟨⟨Z504,Z4753,Z504,Z504⟩,⟨Z1358,(R (R Z5275 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2082,Z6120,Z2082,Z2082⟩,⟨Z2879,(R (R Z6925 u44 44) u108 108),Z2879,Z2879⟩⟩⟩,⟨⟨⟨Z87,Z3235,Z7291,Z87⟩,⟨Z750,(R (R Z4892 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1556 29),Z5457,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6412,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z276,Z3496,Z7604,Z276⟩,⟨(R Z1091 u81 81),Z5059,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1821,(R (R Z5696 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u49 Z2579 49),(R (R Z6576 u44 44) u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3767,(R (R Z7750 u44 44) u108 108),(R u16 Z373 16)⟩,⟨(R Z1224 u20 20),Z5159,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2016 103),Z6000,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2813 u39 39),(R (R Z6799 u44 44) u108 108),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z528,Z4773,Z528,Z528⟩,⟨Z1400,(R (R Z5316 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2179,Z6156,Z2179,Z2179⟩,⟨(R u113 Z2921 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3299,Z7347,(R u65 Z125 65)⟩,⟨(R u16 Z787 16),Z4917,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1595 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,Z6452,Z2469,Z2469⟩⟩,⟨⟨Z295,Z3574,Z7642,Z295⟩,⟨Z1137,(R (R Z5077 u20 20) u84 84),Z1137,Z1137⟩,⟨Z1857,(R (R Z5741 u62 62) u126 126),Z1857,Z1857⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3827,(R (R Z7781 u44 44) u108 108),(R Z405 u80 80)⟩,⟨Z1251,(R (R Z5194 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨Z2841,Z6840,Z2841,Z2841⟩⟩,⟨⟨Z557,(R (R Z4793 u20 20) u84 84),Z557,Z557⟩,⟨(R Z1436 u60 60),(R (R Z5339 u20 20) u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨Z2232,Z6210,Z2232,Z2232⟩,⟨(R u124 Z2986 124),(R (R Z7100 u44 44) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3042,Z7158,(R u65 Z19 65)⟩,⟨Z599,Z4826,Z599,Z599⟩,⟨(R u93 Z1488 93),(R (R Z5373 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),Z6288,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z182,Z3352,(R (R Z7505 u44 44) u108 108),Z182⟩,⟨Z928,(R (R Z4947 u20 20) u84 84),Z928,Z928⟩,⟨(R Z1735 u33 33),Z5587,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2515 113),Z6498,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3635,Z7674,Z340⟩,⟨Z1178,Z5106,Z1178,Z1178⟩,⟨Z1940,(R (R Z5816 u62 62) u126 126),Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6666,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z489,Z4734,(R (R Z7823 u44 44) u108 108),Z489⟩,⟨Z1341,(R (R Z5256 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u103 Z2065 103),Z6086,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2865,Z6877,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 (R Z3103 u108 108) 124),(R (R Z7250 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u16 Z682 16),(R (R Z4857 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z6380,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3451,(R (R Z7549 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5014,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1773,(R (R Z5652 u62 62) u126 126),Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3716,(R (R Z7714 u44 44) u108 108),(R u16 Z361 16)⟩,⟨Z1203,Z5141,Z1203,Z1203⟩,⟨Z1974,Z5968,Z1974,Z1974⟩,⟨Z2779,Z6747,Z2779,Z2779⟩⟩,⟨⟨Z508,Z4757,Z508,Z508⟩,⟨Z1369,Z5294,Z1369,Z1369⟩,⟨(R u109 Z2116 109),Z6130,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2883,Z6971,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3258,Z7311,(R u1 Z91 1)⟩,⟨(R Z773 u80 80),(R (R Z4903 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),Z5463,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),Z6420,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z283,Z3503,(R (R Z7612 u44 44) u108 108),Z283⟩,⟨Z1111,Z5063,Z1111,Z1111⟩,⟨Z1828,(R (R Z5715 u62 62) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2589 49),Z6586,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z385,Z3794,Z7757,Z385⟩,⟨Z1230,Z5164,Z1230,Z1230⟩,⟨(R u103 Z2022 103),Z6008,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z6817,Z2818,Z2818⟩⟩,⟨⟨Z541,Z4779,Z541,Z541⟩,⟨Z1407,(R (R Z5321 u20 20) u84 84),Z1407,Z1407⟩,⟨(R Z2184 u108 108),Z6180,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2934 113),Z7010,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u124 Z3309 124),(R (R Z7363 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u16 Z791 16),Z4924,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1624,Z5521,Z1624,Z1624⟩,⟨(R (R Z2484 u80 80) u108 108),Z6460,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z299,Z3582,Z7647,Z299⟩,⟨Z1143,(R (R Z5082 u20 20) u84 84),Z1143,Z1143⟩,⟨(R Z1866 u108 108),(R (R Z5748 u62 62) u126 126),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z6630 u44 44) u108 108),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R (R Z7797 u44 44) u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1281 93),(R (R Z5202 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2845,Z6844,Z2845,Z2845⟩⟩,⟨⟨Z562,(R (R Z4798 u20 20) u84 84),Z562,Z562⟩,⟨Z1440,(R (R Z5343 u20 20) u84 84),Z1440,Z1440⟩,⟨(R Z2238 u108 108),Z6224,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2999,Z7113,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3082 124),Z7183,(R u65 Z25 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z4836 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6356,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3359,(R (R Z7524 u44 44) u108 108),(R Z190 u84 84)⟩,⟨(R (R Z932 u81 81) u84 84),Z4980,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1751,Z5598,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R (R Z6508 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3644,Z7684,(R u103 Z344 103)⟩,⟨Z1183,Z5114,Z1183,Z1183⟩,⟨Z1951,(R (R Z5862 u62 62) u126 126),Z1951,Z1951⟩,⟨Z2734,Z6693,Z2734,Z2734⟩⟩,⟨⟨Z496,Z4741,(R (R Z7827 u44 44) u108 108),Z496⟩,⟨Z1347,Z5261,Z1347,Z1347⟩,⟨Z2069,Z6096,Z2069,Z2069⟩,⟨Z2871,Z6889,Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u109 (R u93 Z3147 93) 109),(R (R Z7265 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z718 u80 80),Z4864,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),Z5427,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6392,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z261,Z3456,(R (R Z7571 u44 44) u108 108),Z261⟩,⟨Z1042,(R (R Z5027 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u103 Z1797 103),Z5657,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z6554,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z365,Z3739,(R (R Z7734 u44 44) u108 108),Z365⟩,⟨Z1210,(R (R Z5146 u62 62) u126 126),Z1210,Z1210⟩,⟨(R u103 Z2006 103),Z5982,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2784 u126 126),Z6763,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨Z1388,(R (R Z5301 u62 62) u126 126),Z1388,Z1388⟩,⟨(R Z2133 u97 97),Z6138,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2887,Z6976,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3264,Z7323,(R u1 Z101 1)⟩,⟨(R u16 Z779 16),Z4907,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u93 Z1581 93),Z5469,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6428,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z287,Z3528,(R (R Z7616 u44 44) u108 108),Z287⟩,⟨Z1124,Z5068,Z1124,Z1124⟩,⟨Z1837,Z5721,Z1837,Z1837⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z392,Z3811,(R (R Z7769 u44 44) u108 108),Z392⟩,⟨Z1237,Z5179,Z1237,Z1237⟩,⟨(R u103 Z2026 103),Z6020,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2823 103),(R (R Z6822 u44 44) u108 108),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z545,(R (R Z4784 u20 20) u84 84),Z545,Z545⟩,⟨Z1411,(R (R Z5326 u20 20) u84 84),Z1411,Z1411⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7020 u44 44) u108 108),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z159,Z3318,Z7376,Z159⟩,⟨(R u16 Z795 16),Z4928,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1650,Z5533,Z1650,Z1650⟩,⟨(R u49 Z2490 49),(R (R Z6468 u44 44) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3593,Z7659,(R Z322 u39 39)⟩,⟨Z1147,(R (R Z5087 u20 20) u84 84),Z1147,Z1147⟩,⟨(R Z1870 u108 108),Z5757,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2654 u20 20) u60 60),(R (R Z6638 u44 44) u108 108),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R (R Z7801 u44 44) u108 108),(R u65 Z452 65)⟩,⟨(R u93 Z1293 93),Z5218,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2052 u39 39),Z6060,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2850,(R (R Z6856 u44 44) u108 108),Z2850,Z2850⟩⟩,⟨⟨(R u16 Z566 16),Z4804,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u124 Z1446 124),(R (R Z5352 u20 20) u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2297 45),Z6242,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3023 u60 60),(R (R Z7130 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u124 Z3089 124),(R (R Z7220 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z618,Z4842,Z618,Z618⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),Z6364,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z194,Z3385,Z7534,Z194⟩,⟨(R (R Z957 u17 17) u20 20),Z4997,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1755,Z5604,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6520,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z3651,(R (R Z7698 u44 44) u108 108),Z353⟩,⟨Z1193,(R (R Z5125 u62 62) u126 126),Z1193,Z1193⟩,⟨Z1963,Z5915,Z1963,Z1963⟩,⟨Z2757,Z6720,Z2757,Z2757⟩⟩,⟨⟨Z500,Z4747,(R (R Z7831 u44 44) u108 108),Z500⟩,⟨Z1354,(R (R Z5266 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2073,Z6108,Z2073,Z2073⟩,⟨Z2875,Z6907,Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3216,(R (R Z7273 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z722,(R (R Z4874 u62 62) u126 126),Z722,Z722⟩,⟨(R Z1552 u126 126),Z5443,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u45 Z2383 45),Z6402,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z268,Z3489,(R (R Z7590 u44 44) u108 108),Z268⟩,⟨(R u93 Z1076 93),(R (R Z5052 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),(R (R Z5670 u62 62) u126 126),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,Z6568,Z2575,Z2575⟩⟩,⟨⟨Z369,Z3762,Z7746,Z369⟩,⟨Z1217,Z5153,Z1217,Z1217⟩,⟨(R u103 Z2010 103),Z5992,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2796,Z6771,Z2796,Z2796⟩⟩,⟨⟨Z519,(R (R Z4768 u20 20) u84 84),Z519,Z519⟩,⟨Z1393,(R (R Z5312 u62 62) u126 126),Z1393,Z1393⟩,⟨(R Z2158 u44 44),Z6146,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2891,Z6984,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3284,Z7339,(R u65 Z115 65)⟩,⟨(R u16 Z783 16),Z4911,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1591 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u16 Z2444 16),Z6440,(R u16 Z2444 16),(R u16 Z2444 16)⟩⟩,⟨⟨Z291,Z3540,Z7635,Z291⟩,⟨Z1133,(R (R Z5073 u20 20) u84 84),Z1133,Z1133⟩,⟨Z1850,Z5734,Z1850,Z1850⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3821,(R (R Z7777 u44 44) u108 108),(R Z401 u80 80)⟩,⟨Z1247,(R (R Z5188 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2030,Z6028,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z6829,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z550,(R (R Z4788 u20 20) u84 84),Z550,Z550⟩,⟨Z1416,(R (R Z5331 u20 20) u84 84),Z1416,Z1416⟩,⟨(R Z2214 u44 44),Z6200,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7061 u44 44) u108 108),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3323,(R (R Z7380 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z883,Z4933,Z883,Z883⟩,⟨(R Z1656 u80 80),(R (R Z5540 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2496 49),Z6478,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z329,Z3613,Z7666,Z329⟩,⟨Z1158,Z5093,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5784 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2665 124),(R (R Z6646 u44 44) u108 108),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z471,Z3880,Z7807,Z471⟩,⟨Z1310,Z5236,Z1310,Z1310⟩,⟨(R u103 Z2057 103),Z6068,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2854,(R (R Z6863 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R u16 Z571 16),Z4812,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1455 124),(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),Z6256,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3030 124),(R (R Z7145 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3035 124),(R (R Z7155 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u16 Z582 16),Z4819,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1485 93),(R (R Z5369 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6270,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z176,Z3335,Z7492,Z176⟩,⟨(R Z908 u17 17),(R (R Z4940 u20 20) u84 84),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1725,(R (R Z5579 u62 62) u126 126),Z1725,Z1725⟩,⟨(R u113 Z2508 113),Z6492,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z334,Z3620,(R (R Z7671 u44 44) u108 108),Z334⟩,⟨Z1172,Z5101,Z1172,Z1172⟩,⟨Z1934,(R (R Z5805 u62 62) u126 126),Z1934,Z1934⟩,⟨(R u49 Z2682 49),Z6658,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z483,Z3885,(R (R Z7820 u44 44) u108 108),Z483⟩,⟨Z1335,Z5248,Z1335,Z1335⟩,⟨(R u103 Z2062 103),Z6078,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2859,(R (R Z6868 u44 44) u108 108),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u124 Z3100 124),Z7240,(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4852,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1501 29),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2331 45),(R (R Z6375 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3422,(R (R Z7546 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z979,Z5008,Z979,Z979⟩,⟨(R Z1762 u97 97),(R (R Z5623 u62 62) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3691,Z7711,(R u16 Z358 16)⟩,⟨Z1199,Z5137,Z1199,Z1199⟩,⟨Z1971,Z5958,Z1971,Z1971⟩,⟨Z2772,Z6740,Z2772,Z2772⟩⟩,⟨⟨Z505,Z4754,Z505,Z505⟩,⟨Z1359,Z5276,Z1359,Z1359⟩,⟨(R u45 Z2084 45),Z6122,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2880,Z6950,Z2880,Z2880⟩⟩⟩,⟨⟨⟨Z88,Z3237,Z7307,Z88⟩,⟨Z767,(R (R Z4896 u62 62) u126 126),Z767,Z767⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),Z6414,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z277,Z3498,(R (R Z7605 u44 44) u108 108),Z277⟩,⟨Z1095,Z5060,Z1095,Z1095⟩,⟨Z1822,(R (R Z5700 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6578,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z380,Z3769,(R (R Z7751 u44 44) u108 108),Z380⟩,⟨(R Z1226 u20 20),Z5160,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2019 103),(R (R Z6002 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,Z6808,Z2815,Z2815⟩⟩,⟨⟨Z531,Z4774,Z531,Z531⟩,⟨Z1401,(R (R Z5317 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2180,Z6160,Z2180,Z2180⟩,⟨(R u113 Z2927 113),Z7004,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3300,Z7348,(R u65 Z126 65)⟩,⟨(R u16 Z788 16),(R (R Z4919 u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1604,(R (R Z5508 u62 62) u126 126),Z1604,Z1604⟩,⟨Z2475,Z6454,Z2475,Z2475⟩⟩,⟨⟨Z296,Z3575,Z7644,Z296⟩,⟨Z1140,(R (R Z5078 u20 20) u84 84),Z1140,Z1140⟩,⟨Z1860,Z5742,Z1860,Z1860⟩,⟨Z2626,Z6620,Z2626,Z2626⟩⟩,⟨⟨Z406,Z3829,Z7790,Z406⟩,⟨(R Z1252 u84 84),(R (R Z5196 u20 20) u84 84),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2045,Z6046,Z2045,Z2045⟩,⟨Z2842,(R (R Z6841 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z559,(R (R Z4794 u20 20) u84 84),Z559,Z559⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5340 u20 20) u84 84),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2235,Z6212,Z2235,Z2235⟩,⟨(R u124 Z2987 124),Z7110,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3051,Z7174,(R u65 Z20 65)⟩,⟨Z605,Z4827,Z605,Z605⟩,⟨(R u93 Z1489 93),(R (R Z5376 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z185,Z3353,Z7513,Z185⟩,⟨Z929,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z929,Z929⟩,⟨(R Z1736 u33 33),Z5591,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6500,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3639,Z7675,(R u103 Z341 103)⟩,⟨Z1179,Z5108,Z1179,Z1179⟩,⟨Z1943,(R (R Z5848 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6668,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z491,(R (R Z4735 u20 20) u84 84),(R (R Z7824 u44 44) u108 108),Z491⟩,⟨Z1342,Z5257,Z1342,Z1342⟩,⟨(R u103 Z2066 103),Z6088,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2867,Z6880,Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u124 (R Z3104 u108 108) 124),Z7251,(R u1 Z45 1)⟩,⟨Z696,Z4858,Z696,Z696⟩,⟨(R u29 Z1508 29),(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),Z6384,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z244,Z3452,(R (R Z7550 u44 44) u108 108),Z244⟩,⟨(R (R Z985 u81 81) u84 84),Z5017,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5653,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3719,(R (R Z7716 u44 44) u108 108),(R u16 Z362 16)⟩,⟨Z1204,Z5142,Z1204,Z1204⟩,⟨Z1975,Z5974,Z1975,Z1975⟩,⟨(R Z2781 u126 126),Z6753,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z509,Z4758,Z509,Z509⟩,⟨Z1375,(R (R Z5296 u62 62) u126 126),Z1375,Z1375⟩,⟨(R u109 Z2121 109),Z6132,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2884,Z6973,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3260,(R (R Z7313 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z774 u80 80),Z4904,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1568 29),Z5464,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6422 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z284,Z3505,(R (R Z7613 u44 44) u108 108),Z284⟩,⟨Z1114,Z5064,Z1114,Z1114⟩,⟨Z1830,Z5718,Z1830,Z1830⟩,⟨(R u49 Z2590 49),Z6588,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z386,Z3795,Z7758,Z386⟩,⟨Z1231,Z5172,Z1231,Z1231⟩,⟨(R u103 Z2023 103),Z6012,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z6818,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z542,Z4780,Z542,Z542⟩,⟨Z1408,(R (R Z5322 u20 20) u84 84),Z1408,Z1408⟩,⟨(R Z2185 u108 108),Z6184,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2939 113),Z7011,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3310,Z7369,(R u65 Z130 65)⟩,⟨(R u16 Z792 16),Z4925,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1625 16),Z5526,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2485 u80 80),Z6462,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z300,Z3585,Z7651,Z300⟩,⟨Z1144,(R (R Z5083 u20 20) u84 84),Z1144,Z1144⟩,⟨Z1867,Z5749,Z1867,Z1867⟩,⟨(R Z2651 u20 20),(R (R Z6632 u44 44) u108 108),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z441 65),Z3850,(R (R Z7798 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u93 Z1286 93),(R (R Z5203 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2049,Z6054,Z2049,Z2049⟩,⟨Z2846,Z6847,Z2846,Z2846⟩⟩,⟨⟨Z563,Z4799,Z563,Z563⟩,⟨Z1442,(R (R Z5345 u20 20) u84 84),Z1442,Z1442⟩,⟨(R Z2239 u108 108),Z6228,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,Z7117,Z3011,Z3011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3083 124),Z7187,(R u65 Z28 65)⟩,⟨(R Z615 u108 108),Z4838,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5381 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3373,Z7525,(R Z191 u84 84)⟩,⟨(R (R Z933 u81 81) u84 84),Z4981,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1752,Z5599,Z1752,Z1752⟩,⟨(R u49 Z2525 49),Z6512,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3645,Z7687,(R u103 Z345 103)⟩,⟨Z1187,Z5116,Z1187,Z1187⟩,⟨Z1954,(R (R Z5864 u62 62) u126 126),Z1954,Z1954⟩,⟨Z2737,Z6696,Z2737,Z2737⟩⟩,⟨⟨Z497,Z4742,(R (R Z7828 u44 44) u108 108),Z497⟩,⟨Z1348,Z5262,Z1348,Z1348⟩,⟨Z2070,Z6102,Z2070,Z2070⟩,⟨Z2872,Z6893,Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3150 93) 109),Z7266,(R u65 Z65 65)⟩,⟨(R Z719 u80 80),(R (R Z4866 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6396,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z262,Z3465,Z7572,Z262⟩,⟨(R u29 Z1044 29),(R (R Z5040 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1798 103),Z5659,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6556,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3756,(R (R Z7741 u44 44) u108 108),Z366⟩,⟨Z1211,Z5147,Z1211,Z1211⟩,⟨(R u103 Z2007 103),Z5984,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2785 u126 126),Z6766,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z513,Z4764,Z513,Z513⟩,⟨Z1389,Z5302,Z1389,Z1389⟩,⟨Z2136,Z6140,Z2136,Z2136⟩,⟨Z2888,Z6977,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3272,(R (R Z7325 u44 44) u108 108),(R u1 Z102 1)⟩,⟨(R u16 Z780 16),Z4908,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1582 93),(R (R Z5471 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6432,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z288,Z3531,(R (R Z7617 u44 44) u108 108),Z288⟩,⟨Z1125,Z5069,Z1125,Z1125⟩,⟨Z1845,(R (R Z5723 u62 62) u126 126),Z1845,Z1845⟩,⟨(R u113 Z2604 113),Z6600,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z395,Z3813,Z7771,Z395⟩,⟨Z1241,(R (R Z5181 u62 62) u126 126),Z1241,Z1241⟩,⟨(R u103 Z2027 103),Z6022,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2827 103),Z6823,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z546,(R (R Z4785 u20 20) u84 84),Z546,Z546⟩,⟨Z1412,(R (R Z5328 u20 20) u84 84),Z1412,Z1412⟩,⟨Z2209,Z6194,Z2209,Z2209⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7021 u44 44) u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3319,(R (R Z7377 u44 44) u108 108),(R Z162 u20 20)⟩,⟨(R u16 Z796 16),Z4930,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1653 u80 80),Z5535,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2491 49),Z6470,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3594,(R (R Z7660 u44 44) u108 108),(R Z323 u39 39)⟩,⟨Z1148,Z5090,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5759 u62 62) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u124 Z2659 124),(R (R Z6640 u44 44) u108 108),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z455,Z3866,(R (R Z7802 u44 44) u108 108),Z455⟩,⟨(R u93 Z1299 93),(R (R Z5220 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2053 u39 39),Z6062,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2851,Z6857,Z2851,Z2851⟩⟩,⟨⟨Z567,Z4806,Z567,Z567⟩,⟨(R u124 Z1449 124),(R (R Z5353 u20 20) u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2299 45),Z6246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3026 124),Z7132,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u124 Z3091 124),(R (R Z7231 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4845,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),(R (R Z5398 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3388,Z7535,(R u1 Z195 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5000 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1756,(R (R Z5606 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z354,Z3672,Z7699,Z354⟩,⟨Z1195,Z5127,Z1195,Z1195⟩,⟨Z1966,Z5938,Z1966,Z1966⟩,⟨(R Z2759 u62 62),Z6723,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z501,(R (R Z4749 u62 62) u126 126),(R (R Z7832 u44 44) u108 108),Z501⟩,⟨Z1355,Z5267,Z1355,Z1355⟩,⟨Z2074,Z6114,Z2074,Z2074⟩,⟨Z2876,(R (R Z6910 u44 44) u108 108),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3232,(R (R Z7276 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z724,Z4875,Z724,Z724⟩,⟨Z1553,Z5444,Z1553,Z1553⟩,⟨(R u45 Z2385 45),Z6404,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z269,Z3491,Z7591,Z269⟩,⟨(R u93 Z1077 93),(R (R Z5056 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u97 97),(R (R Z5678 u62 62) u126 126),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2576 49),Z6570,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3763,Z7747,(R u16 Z370 16)⟩,⟨Z1221,(R (R Z5155 u62 62) u126 126),Z1221,Z1221⟩,⟨(R u103 Z2012 103),Z5994,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2802,(R (R Z6772 u44 44) u108 108),Z2802,Z2802⟩⟩,⟨⟨Z522,Z4769,Z522,Z522⟩,⟨Z1394,(R (R Z5313 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2170,Z6148,Z2170,Z2170⟩,⟨Z2892,(R (R Z6985 u44 44) u108 108),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u124 Z3295 124),Z7344,(R u65 Z116 65)⟩,⟨(R u16 Z784 16),Z4912,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1592 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u16 Z2450 16),Z6442,(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨Z292,Z3545,(R (R Z7636 u44 44) u108 108),Z292⟩,⟨Z1134,(R (R Z5074 u20 20) u84 84),Z1134,Z1134⟩,⟨Z1851,(R (R Z5736 u62 62) u126 126),Z1851,Z1851⟩,⟨(R u113 Z2614 113),Z6608,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z402,Z3823,(R (R Z7778 u44 44) u108 108),Z402⟩,⟨(R Z1248 u84 84),Z5189,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨(R u103 Z2833 103),Z6831,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z551,(R (R Z4789 u20 20) u84 84),Z551,Z551⟩,⟨Z1419,(R (R Z5335 u20 20) u84 84),Z1419,Z1419⟩,⟨Z2229,Z6202,Z2229,Z2229⟩,⟨(R u124 Z2975 124),Z7082,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3325,(R (R Z7381 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4935 u62 62) u126 126),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1657 u80 80),Z5541,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2499 49),Z6480,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3614,(R (R Z7667 u44 44) u108 108),(R u103 Z330 103)⟩,⟨Z1160,Z5095,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5785,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z2668 124),(R (R Z6648 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z472,Z3881,Z7811,Z472⟩,⟨Z1321,Z5238,Z1321,Z1321⟩,⟨(R u103 Z2058 103),Z6070,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2855,(R (R Z6864 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z573,Z4814,Z573,Z573⟩,⟨(R u124 Z1458 124),(R (R Z5363 u20 20) u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2308 45),Z6258,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3031 124),Z7151,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38922 ok38922)
