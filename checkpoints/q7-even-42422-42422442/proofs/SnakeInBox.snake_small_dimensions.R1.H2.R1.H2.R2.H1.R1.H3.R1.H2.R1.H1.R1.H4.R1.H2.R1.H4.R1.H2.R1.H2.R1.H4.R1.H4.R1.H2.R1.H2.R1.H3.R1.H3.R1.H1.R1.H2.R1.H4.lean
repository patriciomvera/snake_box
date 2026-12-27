import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35435 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975227967) (lf 7674485122781442850828) (lf 57349)) (node (lf 466981) (lf 107214061289518) (lf 466981) (lf 466981)) (node (lf 48933703852101) (lf 123159664394326) (lf 48933703852101) (lf 48933703852101)) (node (lf 15101305041) (lf 936826793187565582) (lf 15101305041) (lf 15101305041))) (node (node (lf 1140924423) (lf 3309863) (lf 7674584203072756809742) (lf 1140924423)) (node (lf 4362461201) (lf 11543085072) (lf 4362461201) (lf 4362461201)) (node (lf 130306155323533) (lf 8855301941074556616748) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781927) (lf 1098968479434702884) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 3195245) (lf 9076843001849941131286) (lf 44531361898505)) (node (lf 135802102669463) (lf 1144024264971190288) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929188018558074372242) (lf 9298059838636526469184) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203907735783) (lf 972891879123910736) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14832345237) (lf 13087522846) (lf 9076689898154307928120) (lf 14832345237)) (node (lf 8523341855) (lf 109962840309806) (lf 8523341855) (lf 8523341855)) (node (lf 15101272265) (lf 1130494775062216712) (lf 15101272265) (lf 15101272265)) (node (lf 16980549813) (lf 8559955857719852957704) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1597575) (lf 7584096321) (lf 6789140486433576091660) (lf 1597575)) (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 7379562406379015110684) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876131) (lf 1130504671472320532) (lf 1876131) (lf 1876131))) (node (node (lf 11476787339) (lf 3178821) (lf 7969930266636251168782) (lf 11476787339)) (node (lf 12282405043) (lf 918820090991050768) (lf 12282405043) (lf 12282405043)) (node (lf 52232104501263) (lf 9371900847131911159852) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315742795) (lf 1071947981182058534) (lf 7315742795) (lf 7315742795))) (node (node (lf 1220629) (lf 3277175) (lf 9002839860469435924516) (lf 1220629)) (node (lf 12416639157) (lf 1135039055815114768) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 9371864833728054919240) (lf 134704738771141) (lf 134704738771141)) (node (lf 7584211049) (lf 1098997064589541464) (lf 7584211049) (lf 7584211049))) (node (node (lf 15101075615) (lf 14228414548) (lf 7969930296323065118788) (lf 15101075615)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 2056403) (lf 1130534357481406472) (lf 2056403) (lf 2056403)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 7969876222341210996748) (lf 9463472261)) (node (lf 1062952877763674276) (lf 1144024269602144328) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 8855220868584682405918) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315693637) (lf 828747553654112278) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3539277) (lf 9076626827968315326484) (lf 112711552835723)) (node (lf 134702591025331) (lf 94563234840592) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412305) (lf 9371846805035894243374) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016824881924623630434348) (lf 1130533261190987832) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 954862087519248516) (lf 1335312) (lf 8781587017975575740452) (lf 954862087519248516)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 48934106488855) (lf 9298239989218691383372) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192107217) (lf 1130538762238869612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351717) (lf 918841536836894748) (lf 9076734941847163109446) (lf 1351717)) (node (lf 112713432342661) (lf 116561118134336) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305045) (lf 882790748511567884) (lf 15101305045) (lf 15101305045)) (node (lf 16577667257) (lf 7305793433487435923464) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 9003074034455920082956) (lf 2617368583)) (node (lf 131404458746023) (lf 1135023667417153620) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 1144001175227056158) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944167) (lf 1098963531296833558) (lf 7449944167) (lf 7449944167))) (node (node (lf 81604190059559036492267526) (lf 3391835) (lf 7674584207470803320854) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 1144013269854748688) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 8265042163909842763828) (lf 132505178579145) (lf 132505178579145)) (node (lf 130307497500845) (lf 1130534361507938372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269787) (lf 112163272884240) (lf 8560172046994641551398) (lf 1269787)) (node (lf 12953559197) (lf 95669054717996) (lf 12953559197) (lf 12953559197)) (node (lf 1777753) (lf 9372081028500401651824) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 9076428662987640897544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 127005338427527) (lf 918828887084204067) (lf 9076861048134287851600) (lf 127005338427527)) (node (lf 1035945575462789314) (lf 117661435084876) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6376054815) (lf 1107970729880502284) (lf 6376054815) (lf 6376054815)) (node (lf 2056435) (lf 8707800026287440527368) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 90119) (lf 1148555360443547838) (lf 7231790286609372577804) (lf 90119)) (node (lf 7046897701) (lf 1080959579020197934) (lf 7046897701) (lf 7046897701)) (node (lf 48933166948361) (lf 131956428636256) (lf 48933166948361) (lf 48933166948361)) (node (lf 876645) (lf 972862741193359374) (lf 876645) (lf 876645))) (node (node (lf 9195012228) (lf 3162419) (lf 9002749776382260445198) (lf 9195012228)) (node (lf 368657) (lf 12885426192) (lf 368657) (lf 368657)) (node (lf 8707854109071898132676) (lf 7896107278036934131756) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7047258185) (lf 882796796832153638) (lf 7047258185) (lf 7047258185))) (node (node (lf 5435957261) (lf 3342701) (lf 7305658340891777351716) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1135019264605519888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 46734814781461) (lf 1080969471202017344) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452463) (lf 1062963871671484496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10551816850382935736334) (lf 13087653934) (lf 8560262128882793775160) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 117659421818926) (lf 17114341567) (lf 17114341567)) (node (lf 680011) (lf 1130511267736879112) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 7969669054559328321544) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1335443) (lf 3195139) (lf 7969732107153134878732) (lf 1335443)) (node (lf 7315234859) (lf 1135012670153392192) (lf 7315234859) (lf 7315234859)) (node (lf 119311039013061) (lf 7822338307344378200092) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892515) (lf 1130522263658627092) (lf 1892515) (lf 1892515))) (node (node (lf 1155085) (lf 3293509) (lf 8781623034677966864398) (lf 1155085)) (node (lf 16308953267) (lf 1134992876326060048) (lf 16308953267) (lf 16308953267)) (node (lf 100949364581849158054887438) (lf 9372026947921477763116) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040943819) (lf 1107976778201088038) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981059645083369476) (lf 3187075) (lf 8560172045895129923620) (lf 10182981059645083369476)) (node (lf 516147) (lf 94568469331996) (lf 516147) (lf 516147)) (node (lf 121510330671253) (lf 8855392028460266979400) (lf 121510330671253) (lf 121510330671253)) (node (lf 925807) (lf 1130533264412213352) (lf 925807) (lf 925807))) (node (node (lf 123158188507292) (lf 15033983072) (lf 8560262135479863541828) (lf 123158188507292)) (node (lf 1663171) (lf 105565330604086) (lf 1663171) (lf 1663171)) (node (lf 9224371956932425629850) (lf 1130538755527983112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577781975) (lf 7969741112153366380552) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 7969885229540465754124) (lf 10000375941)) (node (lf 1062952877763625100) (lf 1080976073842098252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 7527082316872943042590) (lf 1663051) (lf 1663051)) (node (lf 15906709733) (lf 891797948437413910) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552966797) (lf 3178833) (lf 7674737328758622568468) (lf 112711552966797)) (node (lf 103916265447573) (lf 1144008871808172048) (lf 103916265447573) (lf 103916265447573)) (node (lf 44535388905489) (lf 963865983540903982) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 1130538758749208632) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10256632915856606773254) (lf 94568939094032) (lf 8707836070477622345764) (lf 10256632915856606773254)) (node (lf 2056347) (lf 98966650126366) (lf 2056347) (lf 2056347)) (node (lf 103367511432038939215151126) (lf 1144030862041055310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507124990184) (lf 1130538762775740532) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 125906229502117) (lf 1144021518205829148) (lf 8707908146763358076998) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 138551351017536) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832804045) (lf 936833944040112140) (lf 14832804045) (lf 14832804045)) (node (lf 15638143161) (lf 8707745983091911983112) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 6124994650483552600078) (lf 9597689991)) (node (lf 1071961176664260774) (lf 1080987068958376032) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 7822203208151649861676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449927751) (lf 828752501791981604) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 3318163) (lf 6789149499130388987926) (lf 96217938911371)) (node (lf 65424633159703) (lf 900825483422728208) (lf 65424633159703) (lf 65424633159703)) (node (lf 131955422757064) (lf 8855355988668131672116) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 1130517868967493702) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302683) (lf 117660831105040) (lf 8560226090190170095654) (lf 1302683)) (node (lf 16980091061) (lf 109962706092076) (lf 16980091061) (lf 16980091061)) (node (lf 53332287332425) (lf 130852286586990) (lf 53332287332425) (lf 53332287332425)) (node (lf 64328208916533) (lf 6789041405042750504968) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1035927981061849222) (lf 107213927071788) (lf 8781713147352444665944) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 139651667968076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101321431) (lf 675618017685717006) (lf 15101321431) (lf 15101321431)) (node (lf 68727329366077) (lf 8781623031379431981064) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1106053) (lf 8523849825) (lf 8781316788803793485836) (lf 1106053)) (node (lf 860169) (lf 1144009973803499566) (lf 860169) (lf 860169)) (node (lf 57729796874249) (lf 139654083887216) (lf 57729796874249) (lf 57729796874249)) (node (lf 942183) (lf 1130533258372415502) (lf 942183) (lf 942183))) (node (node (lf 13422895238) (lf 3359031) (lf 8560036925811680657422) (lf 13422895238)) (node (lf 7583670289) (lf 14227767312) (lf 7583670289) (lf 7583670289)) (node (lf 8707854107422429315212) (lf 7822338316140471222316) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132506789404873) (lf 936839992360697894) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1543675923) (lf 3309935) (lf 8707610890496253411364) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 131948912164880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610133) (lf 8855401031261475225664) (lf 64327403610133) (lf 64327403610133)) (node (lf 1144046262788374702) (lf 1130537660848177232) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 86441664369572064459407374) (lf 12886237248) (lf 9076770962947600744504) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 139649654702126) (lf 12819226783) (lf 12819226783)) (node (lf 1810635) (lf 1130517864806744072) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 6789140484234552836104) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 872488965) (lf 3318163) (lf 7305658327697637818380) (lf 872488965)) (node (lf 7315234829) (lf 918844280247222307) (lf 7315234829) (lf 7315234829)) (node (lf 119310502109321) (lf 1144000075715428380) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990851) (lf 1130533258775068692) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3227975) (lf 6789077440436839301140) (lf 42334217707533)) (node (lf 64325255864357) (lf 864777994168942608) (lf 64325255864357) (lf 64325255864357)) (node (lf 1712209) (lf 7896071250339426730030) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 891813891691561016) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 99516339626117) (lf 3441021) (lf 7969885242734605287460) (lf 99516339626117)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 9003002018649834406036) (lf 9371909869724328706120) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7584194665) (lf 1130537662458789992) (lf 7584194665) (lf 7584194665))) (node (node (lf 303139) (lf 16913031292) (lf 8707908145663846449220) (lf 303139)) (node (lf 55531042086981) (lf 116560447045686) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389402717) (lf 1130484879725854732) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 7231952413996934955016) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 8707800028486463782924) (lf 13221666949)) (node (lf 7449468967) (lf 131948912164899) (lf 7449468967) (lf 7449468967)) (node (lf 13758980235) (lf 8855247890182446678046) (lf 13758980235) (lf 13758980235)) (node (lf 16443613413) (lf 972862741730230294) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828892453707914) (lf 3539285) (lf 8781587009179482718228) (lf 918828892453707914)) (node (lf 134702591025301) (lf 95662746484752) (lf 134702591025301) (lf 134702591025301)) (node (lf 62128917192777) (lf 7896161322331974303790) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091621) (lf 1130517868833275972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171532435) (lf 107214463729680) (lf 9076843009546522525732) (lf 118208171532435)) (node (lf 4094074925) (lf 112160789856286) (lf 4094074925) (lf 4094074925)) (node (lf 135804653068487) (lf 8855401042256591503444) (lf 135804653068487) (lf 135804653068487)) (node (lf 132506990739664) (lf 6051162634893771505672) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1026915284114751620) (lf 900827138461597726) (lf 9076861042636729712710) (lf 1026915284114751620)) (node (lf 47834058006599) (lf 116561655005256) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832738461) (lf 1044920335097200652) (lf 14832738461) (lf 14832738461)) (node (lf 1108019664322756792) (lf 7674737322161552801800) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 7969669057857863204878) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 1135039058432458864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082885) (lf 7084360466799689891884) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040927463) (lf 891802894427799588) (lf 16040927463) (lf 16040927463))) (node (node (lf 95667109314694) (lf 3514795) (lf 9076626829067826954262) (lf 95667109314694)) (node (lf 93696104703966975552176150) (lf 1008911876090232848) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 33537050976269) (lf 131954482479120) (lf 9076843010646034153510) (lf 33537050976269)) (node (lf 1564735) (lf 117659287601196) (lf 1564735) (lf 1564735)) (node (lf 1549291054346960968) (lf 1130481580922486792) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 13724904574675183108148) (lf 8559928836122088685576) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 2617548809) (lf 1135014320024813612) (lf 9076861061328427384936) (lf 2617548809)) (node (lf 57729259987013) (lf 16107044942) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038111) (lf 747682759824424974) (lf 14967038111) (lf 14967038111)) (node (lf 1139548161054703836) (lf 9076842994153359736840) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1597573) (lf 8523620417) (lf 7674521151578461880332) (lf 1597573)) (node (lf 11745468587) (lf 900827140743299136) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 9297933718055750565916) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892581) (lf 698140415546802196) (lf 1892581) (lf 1892581))) (node (node (lf 5033271307) (lf 3391803) (lf 7969885230639977381902) (lf 5033271307)) (node (lf 7583834129) (lf 16912449552) (lf 7583834129) (lf 7583834129)) (node (lf 44535523106831) (lf 963864884029276204) (lf 44535523106831) (lf 44535523106831)) (node (lf 15638241481) (lf 1044926383417786406) (lf 15638241481) (lf 15638241481))) (node (node (lf 12013723795) (lf 3309941) (lf 7674674287159932289060) (lf 12013723795)) (node (lf 3825655861) (lf 1080980466318344208) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400632852) (lf 918844280381472840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946281) (lf 1130531064315183192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 105014031999119) (lf 13691543628) (lf 7969885260326791331908) (lf 105014031999119)) (node (lf 532537) (lf 112162266251316) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 1130531058946473992) (lf 1827019) (lf 1827019)) (node (lf 13798700558169410289718) (lf 7969732104954111623176) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 7674674273965792755724) (lf 1409392645)) (node (lf 130303739125901) (lf 954873085252239432) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 7527046288075924013086) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315726437) (lf 1130538756333289492) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 7674584206371291693076) (lf 81000834017446539126980612)) (node (lf 93091568025198314593337380) (lf 783720896249823248) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523155985) (lf 7822320302841473335342) (lf 44535523155985) (lf 44535523155985)) (node (lf 68726792233005) (lf 1130522266074546232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954848892909928580) (lf 3441023) (lf 9076689887159191650340) (lf 954848892909928580)) (node (lf 1564843) (lf 116558702215196) (lf 1564843) (lf 1564843)) (node (lf 1761367) (lf 1080976068271784012) (lf 1761367) (lf 1761367)) (node (lf 925801) (lf 1130534364192292972) (lf 925801) (lf 925801))) (node (node (lf 1351843) (lf 878296495806578716) (lf 8560226107782356140102) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241820701) (lf 747682759690207244) (lf 6241820701) (lf 6241820701)) (node (lf 16577896665) (lf 8560117987306438590472) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 1543577607) (lf 3277079) (lf 9002983962463372509196) (lf 1543577607)) (node (lf 96218744414351) (lf 963886874261880867) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 7822338308443889827870) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443547813) (lf 1062934734277804054) (lf 16443547813) (lf 16443547813))) (node (node (lf 25840603766799) (lf 3277145) (lf 6125057705276382412822) (lf 25840603766799)) (node (lf 9002857885867424759956) (lf 1080959575597105168) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553901283135817486237712) (lf 8855256909476329340980) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 139104396091565) (lf 1130531062973005892) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 963857191810515078) (lf 109955994902544) (lf 8560118003799113007142) (lf 963857191810515078)) (node (lf 8389107757) (lf 123155906297886) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 8855446079352376918102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443662515) (lf 7674476113383164837896) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691372583) (lf 878297596391964716) (lf 8707908152260916215888) (lf 3691372583)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523620447) (lf 1071941932861472780) (lf 8523620447) (lf 8523620447)) (node (lf 1024123) (lf 8781541966586139164680) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13355901063) (lf 3326245) (lf 6125057700878335901710) (lf 13355901063)) (node (lf 7583686701) (lf 1144052854756982908) (lf 7583686701) (lf 7583686701)) (node (lf 112713566560397) (lf 7527136367765052981292) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577847527) (lf 972867689868099620) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 3178857) (lf 7969930271034297679894) (lf 9346855575561)) (node (lf 105015777091751) (lf 918844280247222288) (lf 105015777091751) (lf 105015777091751)) (node (lf 16309199059) (lf 9371954895824997842998) (lf 16309199059) (lf 16309199059)) (node (lf 69826438094895) (lf 1130534361642156102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478164998020038606860) (lf 139651063988240) (lf 9002893914660080746552) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 139649520484396) (lf 4228309023) (lf 4228309023)) (node (lf 15101272279) (lf 1130485978969063432) (lf 15101272279) (lf 15101272279)) (node (lf 16443662517) (lf 7231790284410349322248) (lf 16443662517) (lf 16443662517))) (node (node (lf 860199) (lf 900827139535339566) (lf 860199) (lf 860199)) (node (lf 44535120453641) (lf 123159530176596) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 882790748645785614) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 5460875833932270125068) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 7969633027961332547596) (lf 90117)) (node (lf 303113) (lf 954858784151855150) (lf 303113) (lf 303113)) (node (lf 57729796874309) (lf 131955757547606) (lf 57729796874309) (lf 57729796874309)) (node (lf 15101272273) (lf 936833944174329870) (lf 15101272273) (lf 15101272273))) (node (node (lf 1140924421) (lf 3326247) (lf 7969732108252646506510) (lf 1140924421)) (node (lf 7583834159) (lf 11677319184) (lf 7583834159) (lf 7583834159)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 15503777959) (lf 1107975678689460260) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957263) (lf 3244397) (lf 9076861016248450646038) (lf 5435957263)) (node (lf 100617327796375) (lf 112155421147152) (lf 100617327796375) (lf 100617327796375)) (node (lf 1744981) (lf 9371846814931498893376) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1130522267685158992) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 103914386137229) (lf 11544059948) (lf 8560226100085774745656) (lf 103914386137229)) (node (lf 12953575607) (lf 112161863598126) (lf 12953575607) (lf 12953575607)) (node (lf 1008925627905638600) (lf 828747552714588168) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443547861) (lf 8707529810309797806088) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204363) (lf 1729450434148171840) (lf 7231862344203410636812) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 7527172387765978988572) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 891797948303196180) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 3195205) (lf 8560226076996030562318) (lf 13624270987)) (node (lf 12148170899) (lf 85767141687312) (lf 12148170899) (lf 12148170899)) (node (lf 61028197523471) (lf 9371909854331165917228) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960235) (lf 1130534359494672422) (lf 16040960235) (lf 16040960235))) (node (node (lf 29139004465171) (lf 3309943) (lf 7305793448880598712356) (lf 29139004465171)) (node (lf 12953526455) (lf 1144046255204073488) (lf 12953526455) (lf 12953526455)) (node (lf 119311307415701) (lf 1080973869248528456) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 1130537661385048152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15101075613) (lf 14228676692) (lf 8560226106682844512324) (lf 15101075613)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 1728667) (lf 1098963530357309448) (lf 1728667) (lf 1728667)) (node (lf 17114783975) (lf 7231871349203642138632) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 8560172032700990390284) (lf 10000343173)) (node (lf 1062944631225090188) (lf 112161125417036) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262138234951729288) (lf 9297942726354516951070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315693605) (lf 1130504671606538262) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293049477) (lf 3359055) (lf 7305793440084505690132) (lf 95118293049477)) (node (lf 99517816152213) (lf 954857684640038928) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434513) (lf 7822338317239982850094) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623227781164) (lf 1071957876786708536) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1237015) (lf 1597456) (lf 9002947946860493013028) (lf 1237015)) (node (lf 2056371) (lf 139648446742556) (lf 2056371) (lf 2056371)) (node (lf 65426915254295) (lf 963886874261880910) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192074449) (lf 1099009161364930670) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3557138469) (lf 89620667285532) (lf 8560262136579375169606) (lf 3557138469)) (node (lf 125908377247941) (lf 117660629778496) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305037) (lf 891797947766325260) (lf 15101305037) (lf 15101305037)) (node (lf 16443580633) (lf 7674728314962298044424) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 9076861010750892507148) (lf 4764852231)) (node (lf 131403384938639) (lf 1008923977362178134) (lf 131403384938639) (lf 131403384938639)) (node (lf 59929625468997) (lf 7084333445201925619756) (lf 59929625468997) (lf 59929625468997)) (node (lf 7986815079) (lf 1130537656955863062) (lf 7986815079) (lf 7986815079))) (node (node (lf 81605370651179753903570950) (lf 3473755) (lf 7969732112650693017622) (lf 81605370651179753903570950)) (node (lf 31339772698647) (lf 100060793061392) (lf 31339772698647) (lf 31339772698647)) (node (lf 132506252353741) (lf 8855337974269622157364) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 237595) (lf 10939383824) (lf 8707745999584586399782) (lf 237595)) (node (lf 16980123837) (lf 98967589650476) (lf 16980123837) (lf 16980123837)) (node (lf 53332287348821) (lf 85221278965768) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007157) (lf 5534662808028219293704) (lf 2007157) (lf 2007157))) (node (node (lf 819750800901554310) (lf 918828892922937388) (lf 8707908156658962727000) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 123158993305676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523604047) (lf 1130538755796418572) (lf 8523604047) (lf 8523604047)) (node (lf 2056427) (lf 9002947931467330224136) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155655) (lf 1148555359906676926) (lf 7674512144379207122956) (lf 155655)) (node (lf 7046733833) (lf 1080971124630487086) (lf 7046733833) (lf 7046733833)) (node (lf 57729259970569) (lf 138553498501216) (lf 57729259970569) (lf 57729259970569)) (node (lf 942181) (lf 1044920335231418382) (lf 942181) (lf 942181))) (node (node (lf 109960357789828) (lf 3391797) (lf 9076536752677232869390) (lf 109960357789828)) (node (lf 925741) (lf 13422362640) (lf 925741) (lf 925741)) (node (lf 8117504253868195217548) (lf 8265042159511796252716) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161865) (lf 1130511269750145062) (lf 7584161865) (lf 7584161865))) (node (node (lf 5435957257) (lf 3162479) (lf 7674593222366639472676) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 1144026463994478608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133264076869) (lf 1135012667535769664) (lf 51133264076869) (lf 51133264076869)) (node (lf 1144046262788374758) (lf 1130533262801600592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10551960965571011592206) (lf 12080930868) (lf 8707836081472738623544) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 123156980039726) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608356753915930) (lf 891797947497889800) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 8559964864919107715080) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1597587) (lf 3219847) (lf 8560027917512914272268) (lf 1597587)) (node (lf 3020201997) (lf 1135014321366990912) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035269) (lf 9298077833243826683932) (lf 128107132035269) (lf 128107132035269)) (node (lf 1990891) (lf 1044920335634071572) (lf 1990891) (lf 1990891))) (node (node (lf 24740957888523) (lf 3342661) (lf 9076770939857856561166) (lf 24740957888523)) (node (lf 8929043885775664726162) (lf 1144000075715018768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929465358) (lf 9372080991117006307372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 1130538757541249062) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339626131) (lf 3219847) (lf 8707745998485074772004) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 95667980976156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 134704470204565) (lf 9298113886230101524552) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584211025) (lf 1071984265065775208) (lf 7584211025) (lf 7584211025))) (node (node (lf 123158188507292) (lf 16107462768) (lf 8707836088069808390212) (lf 123158188507292)) (node (lf 1728707) (lf 109963377180726) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 698136016963354636) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 3162383) (lf 8560181039900245147660) (lf 11074117765)) (node (lf 1433647) (lf 1135019269370642508) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 810734799580200990) (lf 5302231115) (lf 5302231115)) (node (lf 16443580645) (lf 1130512368188047382) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907278172292) (lf 3211601) (lf 8560181044298291658772) (lf 774704907278172292)) (node (lf 134702859493557) (lf 864786790262095888) (lf 134702859493557) (lf 134702859493557)) (node (lf 62128917192781) (lf 1080959575597367342) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 891820488761327684) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256777044238822162438) (lf 107213926793232) (lf 9002983975657512042532) (lf 10256777044238822162438)) (node (lf 9224227824150015983770) (lf 100066161770526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 135804250415303) (lf 1080981565829988430) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085498367919587536) (lf 5239505895649074839560) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 125905692565637) (lf 774708756708950046) (lf 9076843028238220197958) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 139650862661696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980353237) (lf 1130517865075179532) (lf 16980353237) (lf 16980353237)) (node (lf 135256306680024) (lf 8781532959386884407304) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 6789077437138304417806) (lf 10134560903)) (node (lf 1071952929991475342) (lf 1135030262339436640) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 7895990184446622285868) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7986798663) (lf 882795697320525860) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911367) (lf 3375457) (lf 8560036930209727168534) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 918839882200645648) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131956429430988) (lf 1080962874132250676) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368015970476) (lf 972886381565771846) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1269907) (lf 123156241842192) (lf 8560262118987189125158) (lf 1269907)) (node (lf 12684992669) (lf 112161729380396) (lf 12684992669) (lf 12684992669)) (node (lf 12691792317210438565960) (lf 698134917183275016) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 13724936101522781798484) (lf 7231763262812585050120) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 8486322024707295297670) (lf 1080958479508570156) (lf 9003074076237361938520) (lf 8486322024707295297670)) (node (lf 1646665) (lf 14227767374) (lf 1646665) (lf 1646665)) (node (lf 17114603743) (lf 1130485979371716622) (lf 17114603743) (lf 17114603743)) (node (lf 114852565098911132447113276) (lf 9002983960264349253640) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1138821) (lf 8523849793) (lf 6051207673089068548108) (lf 1138821)) (node (lf 7046897673) (lf 1144021519413788718) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745161) (lf 139654889193596) (lf 57730333745161) (lf 57730333745161)) (node (lf 843811) (lf 1071941932995690510) (lf 843811) (lf 843811))) (node (node (lf 13422895236) (lf 3408183) (lf 7674674275065304383502) (lf 13422895236)) (node (lf 532497) (lf 14362001424) (lf 532497) (lf 532497)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638257865) (lf 1130517866820010022) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 3482023) (lf 8781397866791225835556) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 138546787237904) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51132995510293) (lf 9371909865326282195008) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144046262788341934) (lf 1107999867945271376) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10671546511) (lf 13087801408) (lf 9003074058645175894072) (lf 10671546511)) (node (lf 17114325167) (lf 100067638165556) (lf 17114325167) (lf 17114325167)) (node (lf 2056413) (lf 972862740790706184) (lf 2056413) (lf 2056413)) (node (lf 13798732086116386390102) (lf 7231862342004387381256) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7969741114352389636108) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 918844288233209928) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 9298113862040845713436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1990819) (lf 1071941933398343700) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3260743) (lf 6125057704176870785044) (lf 42334217805837)) (node (lf 64325255864341) (lf 1080950779503951888) (lf 64325255864341) (lf 64325255864341)) (node (lf 44535523156041) (lf 8265006131814288850990) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727060930637) (lf 1130512370469748792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 3539325) (lf 8560181053094384680996) (lf 117108525670533)) (node (lf 1548443) (lf 109961632350236) (lf 1548443) (lf 1548443)) (node (lf 9002984002601856041108) (lf 9298239987019668127816) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194641) (lf 1108013062084804712) (lf 7584194641) (lf 7584194641))) (node (node (lf 319523) (lf 17046986878) (lf 8781695121958818873412) (lf 319523)) (node (lf 97926681115943860034904130) (lf 123157516910646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6510321693) (lf 698140415009931276) (lf 6510321693) (lf 6510321693)) (node (lf 140204310192311) (lf 7305739390291907379208) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 9002947933666353479692) (lf 13221798021)) (node (lf 7449468943) (lf 131954482479182) (lf 7449468943) (lf 7449468943)) (node (lf 1053954476615417994) (lf 9297969747952281223198) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676933) (lf 1130522263792844822) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 9076734914359372414996) (lf 7527046286980775231620)) (node (lf 134702322458773) (lf 954858784151683088) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750363153) (lf 8855392014166615818286) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823949) (lf 972885282054144068) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118208171532423) (lf 107214597963792) (lf 9003074047650059616292) (lf 118208171532423)) (node (lf 4094074909) (lf 10603839518) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 9371909876321398472788) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986913395) (lf 6124949611188743929864) (lf 7986913395) (lf 7986913395))) (node (node (lf 1026919682161262724) (lf 89620801503262) (lf 8560262142076933308496) (lf 1026919682161262724)) (node (lf 98531217821735768226848834) (lf 117661166649416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980353181) (lf 1130531059214909452) (lf 16980353181) (lf 16980353181)) (node (lf 135255501242552) (lf 7969885227341442498568) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 8559964868217642598414) (lf 11208351879)) (node (lf 385069) (lf 1135039060579942512) (lf 385069) (lf 385069)) (node (lf 130306155323595) (lf 7822230229749414133804) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577798375) (lf 1130512369127571492) (lf 16577798375) (lf 16577798375))) (node (node (lf 95668115988618) (lf 3162467) (lf 7674737329858134196246) (lf 95668115988618)) (node (lf 93696104730989123407757334) (lf 1080969471201902608) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5839167571) (lf 9372026952319524274228) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574799) (lf 1062958374113345606) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10478020865789331144716) (lf 138549404860432) (lf 9076861025044543668262) (lf 10478020865789331144716)) (node (lf 4362592311) (lf 123156845821996) (lf 4362592311) (lf 4362592311)) (node (lf 123709622509781) (lf 698139315229851656) (lf 123709622509781) (lf 123709622509781)) (node (lf 13724936101521842143284) (lf 8707502788712033533960) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 7046750245) (lf 1144008874291871788) (lf 9076870070726705397868) (lf 7046750245)) (node (lf 40136939708425) (lf 16912449614) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587295) (lf 1130494775464869902) (lf 17114587295) (lf 17114587295)) (node (lf 1139548161054703804) (lf 8781713103371979554824) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1138823) (lf 8389533793) (lf 7969669056758351577100) (lf 1138823)) (node (lf 11611234443) (lf 918841539252813888) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 9371720694350722990108) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925349) (lf 738675560972320788) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3506491) (lf 8560181040999756775438) (lf 9597722763)) (node (lf 11216124835161132335120) (lf 17046683664) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 52232238784527) (lf 1080958476085739564) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175145161) (lf 1130531060959739942) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3162487) (lf 7969822192339821985828) (lf 14161207443)) (node (lf 4362543159) (lf 1135023662652096528) (lf 4362543159) (lf 4362543159)) (node (lf 119311307530437) (lf 7822338331533634011208) (lf 119311307530437) (lf 119311307530437)) (node (lf 7584211053) (lf 1062968269717995608) (lf 7584211053) (lf 7584211053))) (node (node (lf 8191210140077751713934) (lf 13691805772) (lf 8560181070686570725444) (lf 8191210140077751713934)) (node (lf 12953575609) (lf 12080234548) (lf 12953575609) (lf 12953575609)) (node (lf 2056415) (lf 1062934733338279944) (lf 2056415) (lf 2056415)) (node (lf 13798732086115580952630) (lf 8560027915313891016712) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8560117989505461846028) (lf 4630618117)) (node (lf 130304812884133) (lf 1008916280780783688) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 7895981169550786134046) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852597349) (lf 738675561106538518) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 8707601874500905631764) (lf 81000834017453136398098436)) (node (lf 93091568025198314593337364) (lf 864785690750451728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412361) (lf 7896107279136445759534) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 1044936279022436408) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954862087519248530) (lf 3473791) (lf 7969930278730879074340) (lf 954862087519248530)) (node (lf 1564827) (lf 117658213859356) (lf 1564827) (lf 1564827)) (node (lf 48934106587207) (lf 1144026463994495052) (lf 48934106587207) (lf 48934106587207)) (node (lf 7584161873) (lf 1099008061853302892) (lf 7584161873) (lf 7584161873))) (node (node (lf 1368227) (lf 783715955829489692) (lf 8707800060372300988486) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 109964048269376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369933) (lf 1130494775330652172) (lf 8389369933) (lf 8389369933)) (node (lf 16577896633) (lf 8707691939896383438856) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 2617319431) (lf 3326231) (lf 9076770938758344933388) (lf 2617319431)) (node (lf 131403384971431) (lf 963886881576763476) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 963857187447881758) (lf 42336231399437) (lf 42336231399437)) (node (lf 15369543845) (lf 1130533258909286422) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3293529) (lf 6789140491931134230550) (lf 43432789811215)) (node (lf 9002839869819446395028) (lf 1135002771930857488) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298454544) (lf 7379562419573154644020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057627309) (lf 1062957274601717828) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963870386419851410) (lf 109962102112272) (lf 8707691956389057855526) (lf 963870386419851410)) (node (lf 8389107741) (lf 131951999451166) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 9371954913417183887446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880275) (lf 7969624018563054534664) (lf 16577880275) (lf 16577880275))) (node (node (lf 88859811120685952352403462) (lf 810742501865848876) (lf 8781695128555888640080) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 139651399532616) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510338079) (lf 1130534357749841932) (lf 6510338079) (lf 6510338079)) (node (lf 1040507) (lf 9002902895471056437256) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 6789140487533087719438) (lf 13356032135)) (node (lf 532527) (lf 1144052856904466556) (lf 532527) (lf 532527)) (node (lf 130305886871693) (lf 7822284272944942678060) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040911047) (lf 1044925283906158628) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973581) (lf 3211625) (lf 9076734915458884042774) (lf 1140973581)) (node (lf 135802505339063) (lf 1008916274136809488) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916691) (lf 7527172407557188288576) (lf 14295916691) (lf 14295916691)) (node (lf 110620845065368920025317422) (lf 1098987171132375110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85837127663780156267462668) (lf 10940022812) (lf 7969885253729721565240) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 98967723868206) (lf 8523341879) (lf 8523341879)) (node (lf 14564384969) (lf 738675560167014408) (lf 14564384969) (lf 14564384969)) (node (lf 139104664576181) (lf 7305577260705321746440) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3825524745) (lf 918829992434565166) (lf 3825524745) (lf 3825524745)) (node (lf 57730333745223) (lf 131955623329876) (lf 57730333745223) (lf 57730333745223)) (node (lf 15101321433) (lf 1130511268139532302) (lf 15101321433) (lf 15101321433)) (node (lf 2089087) (lf 5534662810227242549260) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 155653) (lf 1148555360443678942) (lf 8559928838321111941132) (lf 155653)) (node (lf 860197) (lf 954870335063883822) (lf 860197) (lf 860197)) (node (lf 44535120437257) (lf 138552827412566) (lf 44535120437257) (lf 44535120437257)) (node (lf 1013431976714764496) (lf 936826796073680910) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 4899086345) (lf 3457325) (lf 8560027918612425900046) (lf 4899086345)) (node (lf 7583686673) (lf 12080021520) (lf 7583686673) (lf 7583686673)) (node (lf 121509793800333) (lf 900814488709169196) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076870068535266164902) (lf 828753601303609382) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957193) (lf 3260781) (lf 6789149506826970382372) (lf 1140957193)) (node (lf 135801968418967) (lf 963882476215304208) (lf 135801968418967) (lf 135801968418967)) (node (lf 48933972369477) (lf 918839882334961728) (lf 48933972369477) (lf 48933972369477)) (node (lf 140203907735727) (lf 1044949473161969744) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8117414155484147122316) (lf 13087637548) (lf 9002947957855609290808) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 11677581358) (lf 12953575599) (lf 12953575599)) (node (lf 761931) (lf 1130504670667014152) (lf 761931) (lf 761931)) (node (lf 16443547829) (lf 7231799291609604079624) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335435) (lf 3162371) (lf 7305649320498383061004) (lf 1335435)) (node (lf 1417261) (lf 1080969474624847936) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 7822320292945868685340) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990887) (lf 1130512368053829652) (lf 1990887) (lf 1990887))) (node (node (lf 13624500363) (lf 3227973) (lf 8781587005880947834894) (lf 13624500363)) (node (lf 16308936883) (lf 954848888546885648) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465414) (lf 8855446056262632734764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 1098969578946330662) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509587) (lf 3342711) (lf 7674728330355460833316) (lf 46731190509587)) (node (lf 12953526453) (lf 1144052852273938448) (lf 12953526453) (lf 12953526453)) (node (lf 134704738771093) (lf 1144024264971239496) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 1130538760896692312) (lf 7584211049) (lf 7584211049))) (node (node (lf 12886196380) (lf 14362632278) (lf 8707800059272789360708) (lf 12886196380)) (node (lf 1614019) (lf 138550545711156) (lf 1614019) (lf 1614019)) (node (lf 2056395) (lf 1130537656016338952) (lf 2056395) (lf 2056395)) (node (lf 17114783959) (lf 7305658325498614562824) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 8707745985290935238668) (lf 11074084997)) (node (lf 1062952877763674252) (lf 112163272900684) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8560262142083443769480) (lf 9371729702649489375262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 3408207) (lf 7674728321559367811092) (lf 112710479093893)) (node (lf 134702322573461) (lf 963864884028997648) (lf 134702322573461) (lf 134702322573461)) (node (lf 53331750395977) (lf 8855355985369596788782) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091627) (lf 1130534360702631992) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 30238650327059) (lf 107212852920336) (lf 9076734923155465437220) (lf 30238650327059)) (node (lf 1400987) (lf 94568603549726) (lf 1400987) (lf 1400987)) (node (lf 65426780905495) (lf 1080980466318344270) (lf 65426780905495) (lf 65426780905495)) (node (lf 132507057856721) (lf 1130537662861443182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274414894044026257412) (lf 1080971123422527516) (lf 8707836089169320017990) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 123158187999296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980386013) (lf 1130512367516958732) (lf 16980386013) (lf 16980386013)) (node (lf 16443580601) (lf 7969876220142187741192) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 6051198666989325418510) (lf 4764917767)) (node (lf 131404458745999) (lf 1080981571400237142) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551661581) (lf 7527055302971760164908) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 81605370723237347941498886) (lf 3490139) (lf 8560027923010472411158) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 963870381587218448) (lf 65424767508519) (lf 65424767508519)) (node (lf 132506252353737) (lf 9298059832039456702516) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 1130538759554515012) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 253979) (lf 13086867472) (lf 7969885243834116915238) (lf 253979)) (node (lf 12685058221) (lf 100067101294636) (lf 12685058221) (lf 12685058221)) (node (lf 48934106603593) (lf 108862054031430) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727329415253) (lf 6051171642093026263048) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1035927981531652258) (lf 918841537910636588) (lf 8781695132953935151192) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 131955086458956) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6375989279) (lf 698139315632504846) (lf 6375989279) (lf 6375989279)) (node (lf 2072701) (lf 8560262102494514708488) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 9408965512754617893054) (lf 7969660049559096819724) (lf 548871)) (node (lf 466953) (lf 1135002774548742190) (lf 466953) (lf 466953)) (node (lf 57730333810761) (lf 139653010145376) (lf 57730333810761) (lf 57730333810761)) (node (lf 827459) (lf 1130531059349127182) (lf 827459) (lf 827459))) (node (node (lf 109960357789828) (lf 3424565) (lf 6789149494732342476814) (lf 109960357789828)) (node (lf 4362444817) (lf 13690830864) (lf 4362444817) (lf 4362444817)) (node (lf 8707800064226900869260) (lf 8855337969871575646252) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 891803996086911014) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10035389073414974177288) (lf 3244399) (lf 7969741127546529169444) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 116553870327824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327403610181) (lf 8855392024062220468288) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372026984762366017710) (lf 1071971070926241872) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10551960982613777399830) (lf 12215148598) (lf 8781623057767711047736) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 131953073193006) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 1130512367248523272) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 8707538817509052563464) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 8707601870102859120652) (lf 7158066364012550996100)) (node (lf 7315234853) (lf 1144019869408149568) (lf 7315234853) (lf 7315234853)) (node (lf 114912455598217) (lf 1080949679992717340) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925315) (lf 1130531059751780372) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3162439) (lf 8781695092272004923406) (lf 24740957921293)) (node (lf 1482805) (lf 774706000279355408) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929432590) (lf 7896026214343152943150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 882806692436803640) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 3391869) (lf 9002893903664964468772) (lf 117108525670547)) (node (lf 1564861) (lf 98966515908636) (lf 1564861) (lf 1564861)) (node (lf 9003002018649834406084) (lf 8265105225299742343240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584194665) (lf 1130534363923857512) (lf 7584194665) (lf 7584194665))) (node (node (lf 15033958558) (lf 16107724912) (lf 8781623064364780814404) (lf 15033958558)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 1130481581190922252) (lf 6510321749) (lf 6510321749)) (node (lf 16577650871) (lf 8707610875103090622472) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 3211535) (lf 9076689873965052117004) (lf 13221601413)) (node (lf 3154468903) (lf 1144026468625399884) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 7822230222052832739358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 936833944711200790) (lf 15638241477) (lf 15638241477))) (node (node (lf 918820095354028164) (lf 3244369) (lf 8707754996888236507156) (lf 918820095354028164)) (node (lf 101716973625493) (lf 900815587817930768) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750395921) (lf 1135002771931119662) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 1130512371275055172) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044239291965446) (lf 95668450738192) (lf 8707908128071660404772) (lf 10256777044239291965446)) (node (lf 1548349) (lf 105563719991326) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 1144031961552699470) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507124990160) (lf 5460866824533992112136) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 810742502000967812) (lf 878296495940796446) (lf 8781713137456840015942) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 112163608428616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14832803997) (lf 972862741059141644) (lf 14832803997) (lf 14832803997)) (node (lf 135256306679992) (lf 9002893888271801679880) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 7305586271203111387150) (lf 11208302727)) (node (lf 1071961176664260750) (lf 1135030264486920288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 8855220876281263800364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986798631) (lf 891802890870751259) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 3408225) (lf 7305739397988488773654) (lf 783713206178758790)) (node (lf 93696104730989123407855654) (lf 105558351282192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 131956429430984) (lf 8855392017465150701620) (lf 131956429430984) (lf 131956429430984)) (node (lf 9298226494919463764140) (lf 1130522267014070342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1269899) (lf 123158389325840) (lf 8707836071577133973542) (lf 1269899)) (node (lf 16980091053) (lf 11543363628) (lf 16980091053) (lf 16980091053)) (node (lf 1549287205854937160) (lf 1130480481410842632) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 13724936101522781798452) (lf 7674485120582419595272) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 319525) (lf 1080971124496269356) (lf 9076861052532334362712) (lf 319525)) (node (lf 44535120453701) (lf 14362001486) (lf 44535120453701) (lf 44535120453701)) (node (lf 15101321375) (lf 738675560569667598) (lf 15101321375) (lf 15101321375)) (node (lf 139104664527069) (lf 8707908112678497615880) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204357) (lf 8523751521) (lf 6124994649384040972300) (lf 1204357)) (node (lf 1400875) (lf 1080971125033140276) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 7379472334386467536924) (lf 114912455614661) (lf 114912455614661)) (node (lf 942187) (lf 1130534357884059662) (lf 942187) (lf 942187))) (node (node (lf 1006739467) (lf 3424567) (lf 8781532962685419290638) (lf 1006739467)) (node (lf 925761) (lf 15033171984) (lf 925761) (lf 925761)) (node (lf 44535523139599) (lf 8855355984270085161004) (lf 44535523139599) (lf 44535523139599)) (node (lf 16175145189) (lf 972868789379727398) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013707411) (lf 3195253) (lf 7231952429390097743908) (lf 12013707411)) (node (lf 1515577) (lf 139646433083408) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 8855446067257749012544) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144045712696983726) (lf 1130538760359821392) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12819095695) (lf 13423108168) (lf 9076861034940148318264) (lf 12819095695)) (node (lf 17114325151) (lf 105565196386356) (lf 17114325151) (lf 17114325151)) (node (lf 1810587) (lf 1130522262853320712) (lf 1810587) (lf 1810587)) (node (lf 13798732086116386390070) (lf 7305649318299359805448) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 8560036924712169029644) (lf 2483101701)) (node (lf 95119232770189) (lf 109962102161480) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668971721) (lf 6641602572536254922782) (lf 128107668971721) (lf 128107668971721)) (node (lf 8929278100447367282850) (lf 1130534358286712852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 6789140490831622602772) (lf 80999653353768227677749252)) (node (lf 64324987297813) (lf 1134993975837704208) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750412365) (lf 8855301942174068244526) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930605) (lf 936849887965347896) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 3359103) (lf 8707755005684329529380) (lf 117110136348821)) (node (lf 2056381) (lf 112160655638556) (lf 2056381) (lf 2056381)) (node (lf 9003002017000365523092) (lf 9372026963314640552008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 925805) (lf 1130538761970434152) (lf 925805) (lf 925805))) (node (node (lf 352291) (lf 17047249022) (lf 9076861041537218084932) (lf 352291)) (node (lf 97926090784102505085681668) (lf 131953610063926) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241820749) (lf 1130485979237498892) (lf 6241820749) (lf 6241820749)) (node (lf 9372058511608756486326) (lf 7674674271766769500168) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1105927) (lf 3277077) (lf 8560262104693537964044) (lf 1105927)) (node (lf 61026049810471) (lf 138551552344142) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9297978755151535980574) (lf 1679437) (lf 1679437)) (node (lf 15906676901) (lf 1044920335768289302) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828892453707908) (lf 3178841) (lf 8707836061681529323540) (lf 918828892453707908)) (node (lf 6936804533563976614036) (lf 963865983540641808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62127843385361) (lf 9298113871936450363438) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057823917) (lf 1130522266879852612) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782210711) (lf 105564055535632) (lf 9076861023945032040484) (lf 118209782210711)) (node (lf 8389107765) (lf 116558836432926) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 9298239993616737894484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577896691) (lf 6789032397843495747592) (lf 16577896691) (lf 16577896691))) (node (node (lf 8412526040113556504708) (lf 1080971123556745246) (lf 8707836094666878156880) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 123158724870216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338135) (lf 1062934733606715404) (lf 6510338135) (lf 6510338135)) (node (lf 134155989614776) (lf 8560181037701221892104) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 8707538820807587446798) (lf 13355835527)) (node (lf 4362461229) (lf 1144046257687216240) (lf 4362461229) (lf 4362461229)) (node (lf 114912724082829) (lf 8855247897879028072492) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257863) (lf 936838892849070116) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988614) (lf 3195235) (lf 8560181045397803286550) (lf 95668115988614)) (node (lf 101717107957927) (lf 1135012667535654928) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933395) (lf 7896107283534492270646) (lf 5704933395) (lf 5704933395)) (node (lf 69826572574767) (lf 1130533262130511942) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164980977407000588) (lf 138551552344080) (lf 7969876246530466807864) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 131952938975276) (lf 4362592287) (lf 4362592287)) (node (lf 14564384981) (lf 1130484879457419272) (lf 14564384981) (lf 14564384981)) (node (lf 16980549875) (lf 8781289765007005958152) (lf 16980549875) (lf 16980549875))) (node (node (lf 466983) (lf 1144021519279570988) (lf 9076897092324469669996) (lf 466983)) (node (lf 48933703852103) (lf 17046683726) (lf 48933703852103) (lf 48933703852103)) (node (lf 1843297) (lf 828747553117241358) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 9003074032256896827400) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1204359) (lf 8389533761) (lf 9076473701182937939980) (lf 1204359)) (node (lf 15772000427) (lf 107215269249088) (lf 15772000427) (lf 15772000427)) (node (lf 119311039013063) (lf 9297969746852769595420) (lf 119311039013063) (lf 119311039013063)) (node (lf 1990885) (lf 747682760227078164) (lf 1990885) (lf 1990885))) (node (node (lf 11476770955) (lf 3350935) (lf 8707754993589701623822) (lf 11476770955)) (node (lf 3691421747) (lf 864776894657298448) (lf 3691421747) (lf 3691421747)) (node (lf 61028331806735) (lf 8855392013067104190508) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 1062940781927301158) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14161436819) (lf 3211639) (lf 8560118002699601379364) (lf 14161436819)) (node (lf 4362543157) (lf 1144030862041055248) (lf 4362543157) (lf 4362543157)) (node (lf 134704470319301) (lf 8855355999663247949896) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946257) (lf 1130533263338471512) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12953313437) (lf 1335374) (lf 8707755023276515573828) (lf 12953313437)) (node (lf 12953559225) (lf 116560312827956) (lf 12953559225) (lf 12953559225)) (node (lf 1826971) (lf 1130533257969762312) (lf 1826971) (lf 1826971)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 7305793435686459179020) (lf 4630683653)) (node (lf 130303739076749) (lf 1080973874818842696) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560262142083443769540) (lf 7084333437505344225310) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047258181) (lf 747682760361295894) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 3391821) (lf 6789149498030877360148) (lf 95118293049483)) (node (lf 101716973740197) (lf 900814488306286608) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535523123217) (lf 8855337970971087274030) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630956) (lf 1130531062167699512) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954862087049461892) (lf 3506559) (lf 8560226089090658467876) (lf 954862087049461892)) (node (lf 2056383) (lf 123155772080156) (lf 2056383) (lf 2056383)) (node (lf 48934106587159) (lf 9298113888429124780108) (lf 48934106587159) (lf 48934106587159)) (node (lf 925777) (lf 1130537662727225452) (lf 925777) (lf 925777))) (node (node (lf 1400995) (lf 878307490923020316) (lf 8781587036667273412678) (lf 1400995)) (node (lf 117111747322053) (lf 112163071557696) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241755165) (lf 828747552983023628) (lf 6241755165) (lf 6241755165)) (node (lf 16577798361) (lf 9002839845076273135624) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 8707908114877520871436) (lf 4764803079)) (node (lf 131403384971407) (lf 1008922877850550356) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 1080950779504345118) (lf 59928820162629) (lf 59928820162629)) (node (lf 9003074085041038983332) (lf 1071941933532561430) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43433863553039) (lf 3342681) (lf 7231862349700968775702) (lf 43433863553039)) (node (lf 9002857884217955877012) (lf 1144009971319816208) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901350691461164236816) (lf 8855301945472603127860) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127590605) (lf 1130533261996294212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 963870385950048390) (lf 109964249595920) (lf 7305793449980110340134) (lf 963870385950048390)) (node (lf 12953559221) (lf 138549069316126) (lf 12953559221) (lf 12953559221)) (node (lf 9076798002144061472918) (lf 9372026971011221946454) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880243) (lf 8559919828922833928200) (lf 16577880243) (lf 16577880243))) (node (node (lf 100617059360903) (lf 900814494413422636) (lf 8781713142954398154832) (lf 100617059360903)) (node (lf 127007083520135) (lf 13690847308) (lf 127007083520135) (lf 127007083520135)) (node (lf 6376054863) (lf 1098963530625744908) (lf 6376054863) (lf 6376054863)) (node (lf 2072827) (lf 7969930263337716285448) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7305658333200028598407) (lf 3227943) (lf 7231862345302922264590) (lf 7305658333200028598407)) (node (lf 385041) (lf 10469212176) (lf 385041) (lf 385041)) (node (lf 130306155323589) (lf 7896071249239915102252) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911015) (lf 1062939682415673380) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898509) (lf 3228009) (lf 8560262110191096102934) (lf 44531361898509)) (node (lf 101717107859607) (lf 1080973869248479248) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309215443) (lf 7822320312737077985344) (lf 16309215443) (lf 16309215443)) (node (lf 140203907735787) (lf 1130537660177088582) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537312397) (lf 13087506460) (lf 8707755016679445807160) (lf 10537312397)) (node (lf 4228243487) (lf 100067235512366) (lf 4228243487) (lf 4228243487)) (node (lf 15101272277) (lf 1130493675550572552) (lf 15101272277) (lf 15101272277)) (node (lf 16980549861) (lf 7674512142180183867400) (lf 16980549861) (lf 16980549861))) (node (node (lf 7046897703) (lf 918841538044854318) (lf 7046897703) (lf 7046897703)) (node (lf 48933166964745) (lf 138552693194836) (lf 48933166964745) (lf 48933166964745)) (node (lf 15101321425) (lf 891797947900542990) (lf 15101321425) (lf 15101321425)) (node (lf 8523800687) (lf 6051171644292049518604) (lf 8523800687) (lf 8523800687)))))) (node (node (node (node (node (lf 286725) (lf 1148555360443678910) (lf 6051198665889813790732) (lf 286725)) (node (lf 3825508361) (lf 1008901984982138926) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745221) (lf 139652339056726) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 1130517865209397262) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 3244337) (lf 8781388847497343172622) (lf 9740205138888510980100)) (node (lf 532525) (lf 12214255632) (lf 532525) (lf 532525)) (node (lf 130305886822541) (lf 7822320301741961707564) (lf 130305886822541) (lf 130305886822541)) (node (lf 1908841) (lf 1130504672680280102) (lf 1908841) (lf 1908841))) (node (node (lf 44531361882121) (lf 3309933) (lf 7231871364596804927524) (lf 44531361882121)) (node (lf 135801968320663) (lf 1080976068271767568) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135158341) (lf 8855355995265201438784) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203773485231) (lf 1130531063778312272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302559) (lf 11678277678) (lf 9076734934150581715000) (lf 1302559)) (node (lf 12953575583) (lf 116559910174766) (lf 12953575583) (lf 12953575583)) (node (lf 778315) (lf 882790748243132424) (lf 778315) (lf 778315)) (node (lf 16443416757) (lf 7674521149379438624776) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597579) (lf 3187075) (lf 7674584201973245181964) (lf 1597579)) (node (lf 3020251173) (lf 1080971125838446656) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147913) (lf 8855337961075482624028) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892547) (lf 1130517865612050452) (lf 1892547) (lf 1892547))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 8707836058382994440206) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 1080949679992307728) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 9298239971626505338924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 1130537658029604902) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 3449251) (lf 7969876235535350530084) (lf 46732801187861)) (node (lf 105565532897460) (lf 86871887822876) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007206597) (lf 8265096218100487585864) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211025) (lf 1062977065811017832) (lf 7584211025) (lf 7584211025))) (node (node (lf 15033680028) (lf 14362894422) (lf 8781587035567761784900) (lf 15033680028)) (node (lf 1630403) (lf 139650057355316) (lf 1630403) (lf 1630403)) (node (lf 1663131) (lf 1107970729612066824) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 7674593206973476683784) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 7674737324360576057356) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 1008918479804039244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8560262142083443753096) (lf 7084360459103108497438) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3457359) (lf 7969876226739257507860) (lf 112711552835717)) (node (lf 103916265447589) (lf 1080958476085461008) (lf 103916265447589) (lf 103916265447589)) (node (lf 62127843418185) (lf 954858784151945262) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 1130537659237564472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 47832447049751) (lf 89620801110032) (lf 8560262117887677497380) (lf 47832447049751)) (node (lf 2056363) (lf 95668115193886) (lf 2056363) (lf 2056363)) (node (lf 103366625961301253300994070) (lf 1135023662652096590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919587536) (lf 1130538762373087342) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 99517413499013) (lf 1135014318951071772) (lf 8781623065464292442182) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 131954281152576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101304989) (lf 936825693675937804) (lf 15101304989) (lf 15101304989)) (node (lf 16443449529) (lf 8560172030501967134728) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 6051207674188580175886) (lf 4765048839)) (node (lf 855780147877691534) (lf 1080987066810892384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 783720898397323308) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274535) (lf 1130494776941264932) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723245044590043142) (lf 3539291) (lf 9002749780780306956310) (lf 81605370723245044590043142)) (node (lf 65424767508503) (lf 1144014369366392848) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159329734856) (lf 9371846808334429126708) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167084) (lf 936857584546742342) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1286299) (lf 116561319460880) (lf 8707755006783841157158) (lf 1286299)) (node (lf 12685058205) (lf 105564659515436) (lf 12685058205) (lf 12685058205)) (node (lf 53332287348809) (lf 138002668584987) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 6124958618387998687240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1035923583015338118) (lf 94568939372588) (lf 9076843038133824847960) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 138552156323916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8523603999) (lf 698140415144149006) (lf 8523603999) (lf 8523603999)) (node (lf 8389566573) (lf 8707836055084459556872) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849841) (lf 8559955859918876213260) (lf 77978150488493595035746308)) (node (lf 860217) (lf 1135014320159031342) (lf 860217) (lf 860217)) (node (lf 48933703852041) (lf 138554572243056) (lf 48933703852041) (lf 48933703852041)) (node (lf 827427) (lf 1062934733740933134) (lf 827427) (lf 827427))) (node (node (lf 109960357789828) (lf 3506485) (lf 7674593210272011567118) (lf 109960357789828)) (node (lf 7583834157) (lf 638992) (lf 7583834157) (lf 7583834157)) (node (lf 8707854109071898132620) (lf 918828887218683948) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175145191) (lf 1130512369261789222) (lf 16175145191) (lf 16175145191))) (node (node (lf 1204243) (lf 3285391) (lf 8560036937906308562980) (lf 1204243)) (node (lf 9076626847213796245654) (lf 117653516173328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972254741) (lf 8265105220901695832128) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1130534362313244752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10551960982613777399822) (lf 13087719478) (lf 9002983986652628320312) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 138550143057966) (lf 17114325175) (lf 17114325175)) (node (lf 1810643) (lf 936833943771676680) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3285391) (lf 9076536751577721241612) (lf 1089541)) (node (lf 4094009357) (lf 1144021520621748288) (lf 4094009357) (lf 4094009357)) (node (lf 128107668906181) (lf 1134992876326469660) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925283) (lf 1062934734143586324) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 3211591) (lf 9076861011850404134926) (lf 42333143965709)) (node (lf 64324987412517) (lf 810734797835190288) (lf 64324987412517) (lf 64324987412517)) (node (lf 100949364644899552838074382) (lf 864786791201767470) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 1130511270958104632) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 3416479) (lf 7674737337554715590692) (lf 117110136283283)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 8117540287063797563540) (lf 9298122893429356281928) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722695761) (lf 1099005862830047336) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15033958556) (lf 16912769148) (lf 9002983993249698086980) (lf 15033958556)) (node (lf 46734412161093) (lf 12214452278) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 698139315498287116) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421719) (lf 9002758780282980319240) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074183301) (lf 3244303) (lf 7969930265536739541004) (lf 11074183301)) (node (lf 3154436111) (lf 116561319460942) (lf 3154436111) (lf 3154436111)) (node (lf 15772262603) (lf 7896017198347805163550) (lf 15772262603) (lf 15772262603)) (node (lf 15638241445) (lf 1130517865746268182) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891447050372) (lf 3424597) (lf 8560226080294565445652) (lf 918828891447050372)) (node (lf 134702591025317) (lf 918829986595848208) (lf 134702591025317) (lf 134702591025317)) (node (lf 62127843418129) (lf 1144009971320078382) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 936856485035114564) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517546408279781031942) (lf 107214061027344) (lf 8781695104366632828964) (lf 84023517546408279781031942)) (node (lf 4362575901) (lf 109961766567966) (lf 4362575901) (lf 4362575901)) (node (lf 135804116164807) (lf 1144046255204073550) (lf 135804116164807) (lf 135804116164807)) (node (lf 132507124957392) (lf 5534653800828964536328) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1026919682631049378) (lf 783715955963707422) (lf 9003074066341757288518) (lf 1026919682631049378)) (node (lf 1630279) (lf 13422411848) (lf 1630279) (lf 1630279)) (node (lf 16980353229) (lf 972854493581082636) (lf 16980353229) (lf 16980353229)) (node (lf 135256306548920) (lf 9076680864566774104072) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 7674521152677973508110) (lf 13355786375)) (node (lf 1071961176664227982) (lf 1144037461594194016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 9371729710346070769708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 6912794663) (lf 891802896575283236) (lf 6912794663) (lf 6912794663))) (node (node (lf 86871016292486) (lf 3473761) (lf 7969822184643240591382) (lf 86871016292486)) (node (lf 93696104730989123407855638) (lf 954868679756480528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 9371900851529957670964) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9298240007367613317292) (lf 1044943975603830854) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1286173) (lf 131952334995472) (lf 8707908129171172032550) (lf 1286173)) (node (lf 16980091037) (lf 116559775957036) (lf 16980091037) (lf 16980091037)) (node (lf 1549291054346977352) (lf 698136016694919176) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 13724936101522781667380) (lf 7969633025762309292040) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3825524773) (lf 1135001675037114412) (lf 8781713156148537688168) (lf 3825524773)) (node (lf 48933166964805) (lf 15033172046) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587351) (lf 1130493675953225742) (lf 17114587351) (lf 17114587351)) (node (lf 139104664527037) (lf 8781695088973470040072) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 8523751489) (lf 7305586270103599759372) (lf 1335429)) (node (lf 3154485291) (lf 1080971125167358006) (lf 3154485291) (lf 3154485291)) (node (lf 119310502125765) (lf 7527046286976412385308) (lf 119310502125765) (lf 119310502125765)) (node (lf 106994141370981130044981282) (lf 1130538755930636302) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3359035) (lf 7674737325460087685134) (lf 2885787659)) (node (lf 925713) (lf 16107044880) (lf 925713) (lf 925713)) (node (lf 61028331806791) (lf 9371864818334892130348) (lf 61028331806791) (lf 61028331806791)) (node (lf 132506789388489) (lf 1130522264866586662) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14161191059) (lf 3277173) (lf 7305739405685070168100) (lf 14161191059)) (node (lf 35737953558581) (lf 963886874261880848) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762089264516544363790356) (lf 9372026958916594040896) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974385) (lf 1044953871208480856) (lf 1974385) (lf 1974385))) (node (node (lf 14966579343) (lf 13423370312) (lf 7674737355146901635140) (lf 14966579343)) (node (lf 1581121) (lf 109963242962996) (lf 1581121) (lf 1581121)) (node (lf 1827027) (lf 1044920334828765192) (lf 1827027) (lf 1827027)) (node (lf 13798732086116386258998) (lf 7674584199774221926408) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 8707610877302113878028) (lf 4630585349)) (node (lf 130303739125925) (lf 109964249645128) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013001) (lf 7084324430306089467934) (lf 119311039013001) (lf 119311039013001)) (node (lf 1876069) (lf 1130537656821645332) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3342663) (lf 7305649324896429572116) (lf 81000833945388945089052676)) (node (lf 93089501971846011145191444) (lf 1144001175226662928) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843434573) (lf 900815588220796974) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722466349) (lf 1130517868027969592) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 810733704834072708) (lf 3383707) (lf 8781541981979301953572) (lf 810733704834072708)) (node (lf 1564851) (lf 10469621788) (lf 1564851) (lf 1564851)) (node (lf 9003002018649834291348) (lf 9372081006510169096264) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7584194641) (lf 1071986464089030764) (lf 7584194641) (lf 7584194641))) (node (node (lf 417827) (lf 774708756574732316) (lf 7969930297422576746566) (lf 417827)) (node (lf 97926681079912863791333380) (lf 138550679928886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369941) (lf 738675560435449868) (lf 8389369941) (lf 8389369941)) (node (lf 16577896681) (lf 7969822176946659196936) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 1006706695) (lf 3162391) (lf 8707836057283482812428) (lf 1006706695)) (node (lf 61026049777679) (lf 139651063988302) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388921925) (lf 864777995108745246) (lf 44535388921925) (lf 44535388921925)) (node (lf 16443547845) (lf 1130531059885998102) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3211609) (lf 9076861015148939018260) (lf 1171471)) (node (lf 9002857885867424759972) (lf 1008901980485435408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192721) (lf 9371900848231422787630) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091597) (lf 1044942876092203076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 819742003734659206) (lf 107215269134352) (lf 7969822193439333613606) (lf 819742003734659206)) (node (lf 4094009373) (lf 117658348077086) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 9372026969911710318676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662547) (lf 7305541231908302716936) (lf 16443662547) (lf 16443662547))) (node (node (lf 1368103) (lf 783720904101576748) (lf 9076770976141740277840) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 131954818023496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338127) (lf 1130533258238197772) (lf 6510338127) (lf 6510338127)) (node (lf 2056315) (lf 8707754990291166740488) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 9076473702282449567758) (lf 11208417415)) (node (lf 3154485265) (lf 1144046259834699888) (lf 3154485265) (lf 3154485265)) (node (lf 130305886871749) (lf 7379562415175108132908) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257831) (lf 1130517866685792292) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206178758790) (lf 3342691) (lf 8707754997987748134934) (lf 783713206178758790)) (node (lf 135802102669491) (lf 1144019866924613648) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430150867) (lf 1080963973643878454) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 1071965573368102982) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10478164998020038606868) (lf 139648916504592) (lf 8707746009480191049784) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 138550008840236) (lf 4228309039) (lf 4228309039)) (node (lf 123709622509769) (lf 698140414741495816) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443662549) (lf 9002650693891923230728) (lf 16443662549) (lf 16443662549))) (node (node (lf 319497) (lf 864786796906020910) (lf 319497) (lf 319497)) (node (lf 57729796874311) (lf 117661971955796) (lf 57729796874311) (lf 57729796874311)) (node (lf 6510288977) (lf 1130504671069667342) (lf 6510288977) (lf 6510288977)) (node (lf 1139548160517701820) (lf 9076861008551869251592) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1335431) (lf 8389402689) (lf 6125057699778824273932) (lf 1335431)) (node (lf 11745452171) (lf 954870336271843392) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 9371756723147742019612) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876163) (lf 1130494775867523092) (lf 1876163) (lf 1876163))) (node (node (lf 13624254603) (lf 3547567) (lf 9076689875064563744782) (lf 13624254603)) (node (lf 92487031301390908245950482) (lf 900805692213133328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 43435743043599) (lf 9298113870836938735660) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 1130533259983028262) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 8707691955289546227748) (lf 7748434236364146507923)) (node (lf 106115288719541) (lf 1080987063388209168) (lf 106115288719541) (lf 106115288719541)) (node (lf 117112149942421) (lf 9298077857433082495048) (lf 117112149942421) (lf 117112149942421)) (node (lf 7584211053) (lf 1130534362850115672) (lf 7584211053) (lf 7584211053))) (node (node (lf 15100797085) (lf 1597518) (lf 8781541999571487998020) (lf 15100797085)) (node (lf 106115624304824) (lf 117659824472116) (lf 106115624304824) (lf 106115624304824)) (node (lf 1728715) (lf 1071941932593037320) (lf 1728715) (lf 1728715)) (node (lf 16577880279) (lf 9002749773083725561864) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 846771849111306380) (lf 1135017070347386952) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7969930299079227113608) (lf 7379481342685233922078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7852630117) (lf 1130494776001740822) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 3457357) (lf 7969741118750436147220) (lf 112710479093899)) (node (lf 101716973740181) (lf 918828887084204048) (lf 101716973740181) (lf 101716973740181)) (node (lf 62128917192783) (lf 9298059828740921819182) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016382146554406048989228) (lf 1062950677531951160) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957683957892) (lf 3244417) (lf 8707800041680603316260) (lf 7822230220957683957892)) (node (lf 1466539) (lf 131951865233436) (lf 1466539) (lf 1466539)) (node (lf 65426915254343) (lf 9371900864724097204300) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 1108015261108060268) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1466531) (lf 900827138327379996) (lf 9002947965552190685254) (lf 1466531)) (node (lf 125907840344261) (lf 12885540928) (lf 125907840344261) (lf 125907840344261)) (node (lf 8389369885) (lf 1130504670935449612) (lf 8389369885) (lf 8389369885)) (node (lf 16577798329) (lf 9076626821371245559816) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 9003056020057410568204) (lf 1543626759)) (node (lf 105015105872015) (lf 1080980471888609364) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 1134993975838097438) (lf 44535388872717) (lf 44535388872717)) (node (lf 1892455) (lf 1130534358420930582) (lf 1892455) (lf 1892455))) (node (node (lf 43433863667727) (lf 3359067) (lf 7305649325995941199894) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 900818886352863248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709085556937) (lf 7527172400960118521908) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104127590573) (lf 1071964473856475204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419851398) (lf 112161125400592) (lf 7969876236634862157862) (lf 963870386419851398)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (node (lf 9076798001593970114710) (lf 9372081019704308629600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16309182643) (lf 8707493781512778776584) (lf 16309182643) (lf 16309182643))) (node (node (lf 127005875364007) (lf 900827139401121836) (lf 9003074071839315427408) (lf 127005875364007)) (node (lf 127008023044231) (lf 116561923440716) (lf 127008023044231) (lf 127008023044231)) (node (lf 8523604055) (lf 1130537656284774412) (lf 8523604055) (lf 8523604055)) (node (lf 2089211) (lf 8560226073697495678984) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1122313) (lf 3260711) (lf 7305649321597894688782) (lf 1122313)) (node (lf 925743) (lf 10603446288) (lf 925743) (lf 925743)) (node (lf 114912724033677) (lf 8265006130714777223212) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577781959) (lf 1071946881670430756) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973577) (lf 3309929) (lf 8707836062781040951318) (lf 1140973577)) (node (lf 135802102669479) (lf 1135017065582231568) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 8855337980866691924032) (lf 14430134419) (lf 14430134419)) (node (lf 132507192090799) (lf 1130538759688732742) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12684861589) (lf 10940039198) (lf 9002902921859335503928) (lf 12684861589)) (node (lf 8523341871) (lf 105564793733166) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 747682759421771784) (lf 14564368585) (lf 14564368585)) (node (lf 16980549845) (lf 7969660047360073564168) (lf 16980549845) (lf 16980549845))) (node (node (lf 7046750217) (lf 95668451000366) (lf 7046750217) (lf 7046750217)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (node (lf 15101305049) (lf 1130512367651176462) (lf 15101305049) (lf 15101305049)) (node (lf 69826975227999) (lf 7305550241306580729868) (lf 69826975227999) (lf 69826975227999)))))))
set_option maxRecDepth 524288 in
private def p35435 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bec4748910a6a701741d1854107ae22b44598929121e20ec42c8087000a052a9a8c02301a54b3e28192cea69f1a8c374534d84a21bea9a5c2ff03d14d261d0803707714d1e351870ea68b1cfc338870ea6871cfc92d5333874a4cca9a0c73f0e1d4b3e2868511224a4b3c85c533f90be21aa99ec22106954cee892841907c94b7e96f88a28f37060c09f47978f3618443cb5339806e4b4a999c05126654cde33b929ea66b442c33b8526a66710bc1e552c182fa01249605331874619ac29f83d6a65f0fac049532d8e5a1a32995c43101254ca691c88aea64722d4991868ca64f166424453258cf21ed43158714a64723a447f5321a59a23e298fc30122894b4e1d086450a1a0ee22aec3a708364b4a2adc55b0b2e157292cc07b24b14c7627b8558a637143c1dc53198cae148496a4713874a1c4a5e9c54117a54c5e335854507ad0c4633f806f07cd0c3e187833706214c564048714909f247c4275313802a00440ab5311802205621f0c3a707c14c3e4878858a46f10ec04942df80ea0f9216dc2df065e0b6a0afc07b246d056e0af801d02b54a763d3929ca61b198c31d87530d1a23e4494891b0f294c2e0dc804b03994c2618c831d17511bbe08981368dd71bbc30d86eaa60f137c2e18492910b244c4425305a60a2fc425c8be4a60b133c2618bdc8a3f147c2d442fb8136032a17bc2fb05ee0d2a981c11302b14c0640a8b5ea5ff04d416c52fda4260d2c3ae82aa88df0e1423752fb874a17042e183cc927324e444ac92711294be604d80cca5ef05b40b380cc89f313e43b052f5a5e222ba979c8fb25e324ac48a52ef813603ba15fc2bf026d4bb60de821b00594bae00f8634a5d319bc1eac3a307a9245e4878916a5cf014409c52e5837619f431a52e38cfa01b40f352e1849e2b4296fc92b1079221e48f8886a5bb4b3446452db915a24a441d5291803a4a4296cc41107ee363296bc21904cd233e49388cea5ab0e9421892d3808e0f2a968c6350fc21d6c2d452cf80a20f2a1dbc3a1076d0f4e1d183d2a59b24a445652cb8b2a169c24552c980d6022a963ca93150e051c53f47578fc21d5a962c3a10c7a100c1db47578eae16a2961c78b0fe94b0608981389017112c2d7846681ab17cc1ca880a81a3034400980d4a57f17241de848a8f671f7c2f787b310114af60b2837d01be063a95dc69b09c21d4295cc3890fbe1e7440447f78fbe0e242f588090cf20d8c2e287f70d464ab295bc5eb256511be10c826c88d311a42c2846ea56b1f742e5877f0ff14ace3ef8389101515262a48835906a21b2958cc09181620745e252af8b9e1fda956c7dd0fea1fdc3aa86510c6904ee09d801502814aae0dc80450cb20b3c0e940938126004404852a980a20f1a953c4ff005600742ac85570cfe0f92415c023003a17c40774829801e20ac414455380f2154a937c7df0f3a20242cb876080030034000926e8aa70e9c2a9867f07d14a961c9880ca54719341e252a18c9e1a7294fc1bb253d49d61d39274a53f0bf40f4529d871e488a94dc1bb0d06079a293c1bb03d1147628e85270b514a662fa81aaa52f1a043e95295837619dc0f3529386c2069a948c02301dd4a3e0d685c703494a36154834aa5171e1c3e848d9874e107c33a83e6905f20bc46c856ca51306ec0f3480d8fbe20321f1c3a707c54a1e1d281b900a600b2942c4f70b514a0e20c9276a44f2f2c40a8bc68017002c000922690a724ac429490b9252242a418c83112314a0670a8e130b5149fe32d8053079149f647488a883c706ec0f152278252489c2b6527b90560fa446b85390ad90f8e2a6841d07c549e620f92778cea49a293ac54d083a0f9a939c50f17a149c608a834a9277013c169813c90f3064c49d4833906621e2053c16d014d49be2b69229077149b648788d8a4d70e9c1f15269874e0f92933c67b24cb1a0c1345259874e4962931c8151022329a928c385073d21a69288868a4c3129c92fc83710dd24ee077802302ad231e49d88c6a4bb1f7c405525b8d461c2a92cc68307c9495e34081e883d706ec0f552558226055a929cb4d033e2cc2928c93711d5493e099812d005949362e4852ea497304440d8c12a4930e9c1f452478342068c5935245874e1a0c1f4524383761a0c0f552418b86137c245522fa45e2d7a91fc8a51093247c42448c3926e230a42ac90f10a9240e48f8902a47b170c2455227a44e214a49fc91f127d48ee3ee87f6a47324ac45152378d0607a291ac903123e2292469c85f11d920de41b88c6906b20d4469523396be48c65e5922f833a2d0a916c35f242148ae2b692299146489e49588d6a44b22344938860a3f3185c8fc88a0a4471f7c4035221914624ac47d521f82d205b4077521d8d461b9a90dc6790e15486610c8268a42f1894315870aa42b186430d870aa42706f40df834aa4230864122520f8fba0db437187f8a41b004c077485f925e217a445c92f1115482e1d483ab0b51256e4ae895b0059482606381c7048d481e15e88f2a40b0e9c33d807907c9480e15088f384320d941a5487b82c616fc0bb47138cae0f2a388c92910f503d638886230e2503ce079801b01e9209e41388f30c2d24ee489893aa40313dc298492d925e24b28ffc93710d147f649e887191e221c249ac937126947ee1b28240a3f324a44794839907221928fbc44f0911) (ReplayFast.packedGroup 6 0xf428a83b9115223a447f891912461a343b5880f0f294e463e3911890b701ac9c74793a23242e4002912f0cca02440368901228a216c89d83fb0a7e4cc445a88b311d2243c47f892310b21e4c17082fd26ea43823c9c09100da24048a281bb000a07a433e91410e421ff4346860b0f25216e048806d225e00149c883eb07e2216a9c8d119217244bc048806d120245140dd80050cca0e8c9c890e10222151498b88b5116623a448788ff10b2052c17081e90cfa4e5c8a05391812201b40dd80050cca0e8c17e81e90cfa45049c8853907ae22d447488ff272f1f1c8a193958c764e4e390868ca72302449c7c15d002a0222952c5ef25494e360368088a71701b4047525783760c1c92b5119a232083c002520da41a02229c4c829115d4e1e0dd82ff0d0207920a0c2c902fe0502480c1bb12014c6e1d0863d26354dee0c381aa9f2f0b849c1452987463e5a28fc5290a3d4da61d083b8a69706ec9a54f978a820f5a048c0911f2d4d2e17e815ea27b01d492449018d024d2a1f2c23906950f2e03d924481230844002c3cb227a024433a83a7000a0fac0fb83e51f2d153e2a8854e879744f40488675074e00141f583cb221521fe2e4853087cb01bc1f243cb80f60f92048d13d225e024402a83cb1f2e01ac036806921c2442c84081b30cde240488c87c90f7e1f1489d91452286150417487530f322484487887f049e076a480c091079624047cb5357a59e1a721e5c09100220084897800507d644f41fe83f3227644943e487bd0f8619340a683cb223245148a190b905b615d415981fb173e442c2a2807721c1240603681f5221515be4958900812344bc00283eb227a02443e4856e81234d5c0488f96a6b7191428a8770812300141f58090a66b061c0ac484b9252212a486c91f12194cce118864108ca4dda2b7d13b07de44941fe856f1f2d24962fa839703590536326814c912f064c0ac488180264dc242dd1250adf011c045414d8a464cca040c937112e0caa002d13d010201542b7807b00f201bc03a910b21c23e5c84081b311021f243df87c5227645148a182e90cda150c3a9879912422494487889d10fe210442d81db0296053400280d9010d220603d910b00de3e5c0fd91188adf020402a913d225e22042b7806b00da4384885866f0f921efc3e2913b228a450c2a093310ea6020e17480828adf44f40408f970ade4d6a5e9c36505b915be7cb8881225e01dc8709335227615043df87c5228a156c8a193650cd61d4c5e988b5115a1a6c47489291806248c46a8793102a15ba99ac7c9110344bc1d1805522324cd4035806d00d24384885908105c606cc3379237227615041eb88b5116623a4487888110b2076c0a680d926f62a1a99ad119041a3e5a98fc6490d461cfc37450278cd2128c1ea41818c561c3a040d13d01023e5c9c281808a6f0e8446d418181023e5c89e912f074614dc91b8089227600540c09337263e442c033866f07ae22bc49588a3204e1f148a1418181023e5c89e8537011202442199125005e44bc87080650f8a4da40c04537a25e446499a90e10a6e024299ac0650122022499a843b0866010c89d91252172150446e533585c20b8c99a5385874e19d421383e4a70706ec0af5027805e011c96991248a6f1a4c21d843322764494813910b122a449489d91192172143c9c191450f6e450c16d82b3173a14ce299858f0a6d4e0e33783a30a7e0b9446d5027874606ec0f482e1060e4514335853f204e236e287803d0ada235c46d892b11d2228c49183b90c161e629c0c04301154dfe46e9026a6f74dec549537d86be08fa46ec1110a1e052c2b6885b113a23729bdc7ad0ab54c7e29c853f263e05729b6d32925a54dae1d283caa6c30f5499dc0e5109e22c2967c61b0e1d44fe19f8266a04f42e448ac0430111215e0208088900f0cc4133476d8082022a3b4c03d0a1e04441dc814b114218364948856810344f499d876901024d5c3e291430c7e191489f912526da18323b4d12f00ba020431b860b0c0e1db489d93570f7e1f148a29143266214fc32288b5115a44944748929074a248c46a87930ade15b440c88150ed24b3c34d8bc7064a2e8a3b6c0810c6e1f0c8a1863f0c8a44fc892842f05ce1836082902685cf0e94026936a84bf183430586070a8a4c5c1738083916a4d843cc40818102020c9ab87bf030244bc33a91451cee0a4c0fb80ff221642040dd81e703d2097c1318323100e45043fe8bca83031efc8a287c522861d4c3e4913b1cee4cc4335853f115e22d4456892b11d224a445189151246235496987930ada15bc89285030a2220644088815074a193485c876d259e0144156869b178e0504607839d03021fd29bcc8a30a1e24ac46b8570a6ef1a7c35f51f98d3e47e29bac11102954dce0be81a4a6e3064c077536f8c4e18a4016536d874e1924026841926d7121c1e44485890a11e42d4454f8a9e16a20cbc19701dd4da63229142a6cf1e7431a536580ba4cc29b1c75906954cee89e9363041a446499d935b83ee442a9a9c4190d394cee3e291430f9244ec8a281bb0cee07a494f82e121c24d4c89783a7267601649ad53538cd64d4a9b1c7bf26ad23d649588f50c2d4d864748922a6bf00dc28692d30ed620c641888a8923724a448d535d907a021a9adc03725a64d6696f8086a6af083488c5355916a)) (q (ReplayFast.packedGroup 6 0x43c99a53a98b8214ba9d3c18705c24b1a9d1c54115254e862189122a71f05f4281813aa2271274924867b22254dfe24e92490cf6453a097c12f023d44ee01d913aa6cb19149b4535f808e19341e4533789322a3a999c0472751436e86d81f521b14ca686c81f921c94c5e2cb8604925724ac88e81f922094ba630383b6a5bb00ec332913b25874ca41eb52bd8a82150c89c52af91722292954c49d093244da389c52b0e254a8e037926aa53f17cc0cd527f8bd61812053c451014d49ee7378e730b5149d60318499203e441c907809501c621344279239116221f61db860707a90c0683f9025012a0b84884927500c2093c18080e12272213c336887ca4eb44240fa9116a4af1f0c29a5253904a228249bc937222d490e89981f9221121f643e81daa41f407c22f9106a28b19941ea51438cf60f9a8a0c6650e760f5496e84daa277117c962512f8faa1d543e950878ca60f2249bc20f226524be24c8497210d24ae10781f5221d24a633e9288924f1cec899485585c2056a007c855001d248634183e6923f19d41f3491380d249a2487c40926bd23de02493a084bf019412f487980e221e2002c3a5000923a6034808891cf01dc8a148e38e3e4cca470c3a3262d0afe08a82be91bf1f7496147f78fee4ada405c4b51015227e923925282ef058c0bb418982ca06220c7c165031d1fae3ec87ea838b06c40e2417982c605e20bdc16302f505ce0b1817282eb058c0ba43b387420eca1dac3a107690eee1d083ba832305940c8418d82ca06320c5c1650315076e0d981da87af0e8c1eb48038fb6200a44ec407274521ce44f887290cf227c4334843913a210a45ac8e9116922fe48988be90a3244c428488d924e2232444c92f111120b6497882c917b24bc45e4899926e2262448c9371121233648789209173247c46648479256211a226c92908990a7e494829e904b24a4412461791ee185a2c5c8e70b15226e471858a9133237c2c5488991c2162a226c8b908990cae44d832a905b2264195429f91120a7a007c82d001d2096412800ea24b19bc033849907a9446633d83e0a04f018c813510b80d6215a870c3fd26c90b7e1d382de89f31f8427c50b980ce4ba2840c7dd255d39de2f292bc9ceb0e9495443e380f20f8a46dc3a52545235603b929e915b01e493a48a98cee4a8208fc16b023d1d863f08760844706f411148058fbe2012404c7df101107960dd81e488a70ea4229418582ce06120eac1b903a9074e0dc81d2839f06e40e741d1837207421e3c3a5078d0f361d283cc8d5b1f8c35647f58fba1fd23f9c7dd0fe51fc63ee87f087cf0e9c1f342ab837e0aaa280c3ab0a0107360dc81cc833705a40cd47f98fba1fe21e4c3a507910f161d283c4914701dc92b488180ee4cda3d9c38f0f6503563ef80d487d301ec9214311874a49fa048c5cf241d020e031806720f1001623f83c880030014897808301220004035806321022204044425989ee1552121c7170e15001600293aa83cf182437d40058122090c04884252276079c8858683000a106c89283eb074e000403590b90a1e4e8c93d88a284931d543da41e7849200042a99145000a199c0f380910836449431e83a1084a44ec1f583a700d642e49d188db115214e447483e911fe19ec34693a72281079e0f390b904930244121c8ad0001079e170800107d60244212913b08364494002806b0a1e4e8c451892b11ae15b429c938e8003000488c415f84860cc4124400d8f5a1f42000c09111aa01b4000913b02be0034041415f8122000489d88d500da4384032912f001b1a0c212926880030014870831100be420446a8091037601b4032912f0d06079c73b8e7502be0bd417c825906960b840069397228a150c93483eb08364dfc89290b90c7a0004021850302814dfe002866301220fac20d88db22490c4646a8091037601b4041815f05c24e5c8a290e10a860c441f5841b26fe44929d7c41b24d1235646a910aa75b01bc044531ba5a648a42b848f18e321a32472c58b065623c44724769880e4c6a188c0830622024403780052702023c85c8047224a0e8431e84070ed14eae049809086230e9c1888090a75301bc04543118a72150c1889144a74f1c8400253a580de49a29d1c03d26354e860be8137273f008c065539d80de4e6e33d9268a7334ca41ea52e38112011c21e42e78ca60b9a901c38b24052196432832b11e323c444d41e980da06ec971867d04b609840f451438226450a9cbc06d1201220e44e8882810723540415391872206b2041d10b012201b448a8082a2870c1c0ae48d583f20012456c0430f2507a60f4885985ea0d2a3c9c06b0111020e04187932216446485c912f10b24e448704859800a0fec33283a30a820f5c45688b31252243c46a88590ada4dd428882e922861eec8a25391800a44bc04183fb0ac2446485c80910d0e01ac9cb91450f76450c2889391087a14cc5e85397800a0fec048853f266222b449488d50ada143c8929391808e0222041c091265e020a491c06901151e5603480890773004c0784083a23244ec3c9910b225e0ee487080050cca0e8c3e087c7228a450c3a9854501064c5a1dcd12f2172446404880050cca0e8c9c891430c762464892803d0a2a0ee44508929115a0f5c29c885b05c20c043ca91449233011c21892c88f2b1d4c31d86650746) (ReplayFast.packedGroup 6 0x12d4547405f925247b41e7855b01262c3c8f8805f03f245ca02fc3eb22061504857805f161e47c433283d7115e48e40368b0523c210b48da889d122a435a582d1030a822c148574b0fa2061504857843923c22c1624c8103161d24a63b4906311bb010447447698ed2024a466c04501151e5e022815e8ed31e5c85780690152440c8f68769119a474420d8427084246d48f891e103d21cec22f8b070e9607e405b9172919b47b48818797215e01a43b483eb079e01942a0855b11ba47c433288cd26420f5a46ec0a9086610e48da91e103d2117c58248cd80d2083c0fc8205232a45cc8aa80b7255647cc9ca91f48ed30fac08491e1084215ac21c891523a246d48f890d700ca150401d866525861da2459c6770c9e212e293928903a6480c0e84797812603ec88191ed0f2e47442ad93a2905f196c0e947978152106c21091b523c207a422f8a8c8e4f09d454046ef867209122b8c437012515ae023842d011914a68b9850b80da215a24dc06f270912560878541092720bc459448d8222025401c83a32712043a187c04503990c0e03482388593215c8314239808a02220f4c48d0b22124a0bfc03d0e4d053e36d874a81c3098c33e81ea816f098c494400381c202dc001806d0002022402081091ff9050631e80612275043e032852881c71dd431a40e1816e000c04983eb061e41fc070906700ca08e4841854106064e5c84588e111664c3c93680e31bde37b4036867d03d2149c170937520ca010c164839d028205fc28181370ad6043c2fa937b029d0c0e05b830f20fe0384833823921061504000809320f6083c842869b0e7a300a11cc0010126000c05b830f20fe0384833806500da0fac21d8431210a41f411c907b272e422c2a292dd276508e605b80930876083c84240e1816e0c3c83f800301260004451908b01c2420c29f8a92845f1d4c9698799119a229a070c06d07d610ec218908520fa0384497867d0a4e0bf4107907a81c700044978b0e81c301b442b8ffd08be44ec45288b90e76136205bc0010206422400180e100da215c33b852705c24a240498433084e1a1c1f5800101c639b47389123204a025422f803b151e125424d90b304b6051489a873f0d461c2c3fd87a7227208e486f805f257a23743cb891d2472211c1da80b9016e142c282822f276205da11cc64900da215c8128e731cde19dc944852707160c0c1a5823902fe010c377920306d21b9a11cc03b08be42dc28785f70ae1027611c86a701390386425800109320382871c383073d437601d845f10fb136446588c924724b3443e50db80c6409c129933aa1134cdc0004937887a011c9c649278d024a22425c00300da024c1f5800110961584212908901c618f449b939710ae44e48128663227648e447d89270d1924de049884b084a24da86cc2210c690c0618084d8a16749149544ae58a861e6242ac8fb0d19212e001806d01260c3c971452b8a560f32187c00300da4912180c661119222e448588fd0df61824346409d813a088a071c0e3226610ec89840e3884a109c8a34061a4421a32001c00320f2024c071908308760182071c00320f2000404980e320fe020c1f581f9210a10cc83e85f70cde07d483d830107ae22cc936856b0a1a2b92180c53f0f7e422a071c42700c307e4842400381260fac00080610932018c00180e3221a10ec218910f220e199439d80e78c7a4c8c1ea40e38002000c08180610932024c07193b721b1038e08183eb00d6442c071843301ce443a071d01f00c61264883920f007649d40c393032166143c07183b50c264e62073c10300c61264332873b07aa22c445c85f709b5000e03080630002126404983eb0cde449445888b7109e220c187843b0206093c07381db0602000c9d390e280070184031809307d6000489288b7110619bc12781db0932040c458884f01ce000c0a38bec80070184031809307d6000489288b7110619bc1278499020622c442780e500060c041878433115e48e486d90dd25a61f14873471189322c3a187c09307d601840009125116e220c458884f0cde018c24c8103049e039c0ed8301274e4ca2180c85501cd018604983eb000201848848103084e01bc20d9113221e215c883873b241e407c26c82e3a55e44ea0a2c641012a00ec11880b9247e0eda070c103151d01860008093226e490c21d913102060184010801f00d60b8c18790de80c344dc921843322460e8421d9131049e040c03081b307d6215c81280950076117c18090df0e7a17dc26e88cb119248e4414884b0e220edc0708607028a076a180d02508be00ec04a83a102060c0485b850f076a22844258825266a0382180d3030226061c180815ca26f0fac213806f0836215c081806f03f2093c030937f225240ac04a803b08be0394426884b108e232405c828b09b121560c3885503b5445e22e92c4a113422421293a0a11344c420d912695cb1f1484445718ae248a41da47278a1e0ed2187ca930f7e4af2171d0df222e0b8c543830f0ce61a6c34c87a1152e18d43938733226e1a8c89a430f861e4af457253c18bea069a9dfd2170f694ef62e287f0a77718e43979322a77318e4397868ca76f150458753b58cf649229d9c8571ff94eae168852c81c70e8407e809508be038c9d553b1913221729bcd37911394eae45083b481c7212c41280e3266b))) (q (q (ReplayFast.packedGroup 6 0x5034a079411840a3742a07c5950b4e0e94248822d13ca50346e0845d281e3722a06c167045a26e4057940ca81f1d0c39a89eca81b08b44a554058c3e059ca02823128172794a04c9b9280f02bc4a5540386660d14122816b02da500c0dd802d040a187ca02c1d11b6d500e0fc8db893b305ac0b689d913ae00b2a00c22d1b6d4ffe90f8daa91bf172c1b488de892714fc2499330a5531a0c03d92a8a7fb0b3c0e753fb816605e29fcc6c70da618d29fbc4b50b5e02cc0bc922b27d54fd632986510a594fce1b785d3229a48ec3ba87888d531f8c35485a8a7e306f40dd8266a7df05440a9802ca7db0e941d48488a7d716bc9d147898da21b1431a477b8ef61e2431a53e9888e10fc33a9248a7cf1b5c24853e58b664f7a9f1c6570e264dac0628184a7c3167c2cc8558a7bf0d5c0568178a7bb468c7ef83f323714d3e3a0934ea76317343bf914d86de1fd22c4c5d32761145e7ce914d03fe444222bc58908ae145a9edc39304df1e942f7880884d709bc19c826aa7b31b5c24453d78e0a4f4a9eac5eb27a70e4c92e53d18b8a48ea9e7c68103c94f363b382baa7970d8c91d53c983860ada9e3c58f0ab147f62f383810f2247f29e2c07303c54ece32a81d0a55f0d5c957876710ce24cc9d94227844e0ada8fec147100647f40c853c38caa073a9dfc7a710114ece35c85bb0fd54ec61b7923aa74f1c1494e53a3889611aa9d0c7810fe94e6636a86c90c694cee1b6933aa72b0f3c2aa5389875a14b29c2c599091d4dfe329936aa6f7167c24753658b8a1fd29a9c89510d94cee2e292c4a66b195c1e453298cfa0792990c07304d94c3e47a88ae91a3219c4685303847e4b8e32a81d285db0764176417b8b7e05ea96ec44b09554b6e039802ca58b1b6491d4931a4be12aa447c679277d20e633f83e082f70a741aa8767024e0aec447888d107224c40bd87eb01521abc12252c38bca051c1e8926103214af616e833f04810abe19c824084670abc11952af86a216d4059812702f548fe90a8ff6a45722fc431520388a616a28fac8bf08d5421e0289086a3e3013c0e64c9b8c9e073a616cc9b1a7202cc61651ed80f249aa8dac50f007a48ac9b45195951e2a0c06f8a7ea2e713cc4725155822a0aaa070c07301c144de1ca85f31011440e2f58808913701d49cd48418a2a4d920bfc8371135001632d84290009017e420817f00be02de03980b6830318940c050d78e861a72857c659039d422632d805303a13fde338869c9ce319349a948538cb648fa420c84100bf45cc02f81f71fed210602f8ff7215e015c07f8853240647c47389195226e22043e2910323ea422486b820322aa22a41f587c9010e47b441e88410a2248e4936856d25a615048da5089a40647c4738919500be3fdc8449133809e44ca8e8c34b0eb31d6415551b5a36a10648e8479b80921e6a954c65b00a6212a901c05f1fee214c85780ff0e722a5a8f0cbf1096a302285bc04d078d418e32d805307993d0620e926890a71c5c02f8ff7215e05fc33e90b723e21d0c8f08e71232a214c944870521123d0479f817f0cfa149c17a928904c2096c1a591e100be3fdc85780ff0c9e22cc90182c7009646d40f481cf20c60d7c1b6845f16162c244098aea90a739c48ca8881220644dc02f8ff701fe015c008807b23a20fe424c820322aa193c89981d3010e435c15682cf107a20fc08891f510a622e409484d90a06145422a83cd236949d635582228227044c166813ca48b013c169907ca4870b3c0e9523f80a64daa914c415000948863018582a41f19342158004a407014c459471380a21c4a002c04d000947ce23588bf113545060a591398a72492289bc05f1fee00bc01a803322aa435c899c64f22270b340e9510980f249da883c44f0d59246633a869c91b30a84186417fa3e6017c7fb8919216e47c446c817f20c6012c84448d980be3fdc1068203232a455402991b50f9210248f6417fa16e47c4017801100be3fdc0fb820d040604148b9919522aa19dc4408053009e149c88191b521ae0b8402c8111010e20f441d92390c1a052c29c817f23c223648e88541220d05fe02f8ff72166474493c927723c2108c22f817f23d9441e3e491eca1cf01dc45950b780be08447fb50b38cd201740188497020e422e29483d49233017c7fb89192113080c8aa507f8bea06ba48cc05f1fee24640fb91729ce3017c1068ff6923347cc02f8ff71e823cfc10891f1116601ec03991d1215e128c07f8a8e8a534b6c043405f80be024c48c843b23e207e429443b98772022a48cc05f123215c48f0491980be39c48ca8919008e10c4047806d22e607e43e491f09233418c0848919220646d401d845f0126017c1f58425087647448f880650e7607e443e907f22e524668318e71232a017c0358919236a024c1f58425086e10ec8e891e123e2042422f913b0e76229445c81f909b245cc24b849905fa47cc07090aea10701140e84e719ce207d48b94e719ce2083c8f8507f80da125c24c91f3016e42ba83ec65903a539c67a08f3f1ce208048aa507b80da08e2833c58d0ab1419630c92689ce70d949084e71808a01b44594e6d8c9e07426f7c49922812c3e11582c988be2daa02fc2c900bd2c16287936885930b248aa8769808a1e4a164c20503da08048f891731102465202fc05f23a201bc3b482c89253) (ReplayFast.packedGroup 6 0x25407d80b8893f169c2ca83ad07de1244641444d936e278c4ec8333068a091463980b50362169c2ca849f075a1194248844c893f501c6c3842b08c308146cb444d936e278c4ec8333068a09146398231243e35bc07d8abe8363364c1188333068a09142d3859d0b2a123c6c784610c0a17dc64940b586660d1412289b713c6276463982310b4e165495a80b5091e363c2308ddc828b0fb46c540b593b20ccc1a28245136e278c95a8d630ac231cc118802f0b4e05840b3859502d212c405a83ad07421904232849113c2305c61c8603243e324c6b785db0b6617e404a80fb028a23ac05c83eb108a21249cd88a51b160eec43a882509ea2264350849f089902d61998345048a26dc4f189d9256a31cc118802f280e361c0e081b100a235cc32184292736362c1d18875243e35bc04a80fb016921d60b6806300ca35bc9b88d768c87190c11881c50402081415a8d831b2e1f146d140b59ae60ccc1a0887510ee209442480b5024a048c5b78b630a420b7295acc730b4e16540238491256a504c6d7c16702d236baa09c047046227a64f48ddd1d9d4ad62ca85a7008e1244752c23121ad37760848abe9b5f180c0d34c738b4e16546b58047008a010c24894011b6e08146e88c731b5e27a45b54daf9b5e37042ca85a308721d0c93c8dc30f863734297873507de143c6944c739b5e36dc6e083330b2a0d042d18ddd05ba14d463949d993b2278c1088dd10ce237441998345048a07dc101820d1b7236dc6de85270c9e0c840e749d993c626dc1998345048a3a9495a89d92826084490f8e0aa8270844a098ed700a650661018e7aa82704141f9814493b327641088eee992f119420583b693b304142d385950cf649a41f584150922276490f8231192e37e24ecc105028a276295acea5256a11841088f049d4b080c75252b5820a08c41998345048a169c2ca848f157d329e22a88db0666167419d87430f8a1edc95a839f10121cd46538c81102632a2752d41300fe505411889b706660d1412285a702d616542d1816d250e013c3278491041a50649fe853503ee3a2470e8ea508ca1454648541983ee3a12a09c20d13c619c40828231136e0ccc1a2824502d605b405b92890a4e50649438c9b28261bfc454832107d637d4756814588ca0512a0cc333068a09142ce85a31cd222044808e3b1d061f2473c85590a862dc2a09c01906660d04027864f19364b9493e877905b149f61a085a31202504a483c90724fa0edaa09d3fd0ec15026077826c98e7145415a8c72a80f501c02980471af5501e6c380451cd5325e2328abe93c70d1419d89e3191f487c1364c6585fa4c4a4f1c9e318ca323c6bd941504224a2433b8e7a991f31944f194150406081494486771b2d31964f18c651b6e08140f68dd1252a36e2632c5950b4e26dc023849106660d1412289e3192e500402394071cd611946328251191e3992a03c047040a07b4a0384651dae4a54744540798ca09f455f4c979cfe08140f68c96a80703dc94050d788ca2daa4f1c9b706660d1412285a702d616540b69287008a12444f18edf1bb2367c2328231020a2afa64bcea1252a3caa4f1c5950b4e05b40b59287092226dc0228333068a09144f18d6b03ee36e49448677042237424f1c16d02d208c44f1846518ca323c07b940a991f31942ce833b25121a044068c970df2323a4f1cd8703ee3a24944867713b3084476b49cd8a960c324dbc333068a09144e589b706660d14122816b0b3a0cec2ca816d21ae50044f189cd04d206ec01689d9280e3764a018dd124ba48ec4fa89f10ffa1f9c6f087b71bb9501e0b3940893b350040b389b9280e37524e6d40102da05a44ec89cd1e6e094c0768e0e939b27640b6816901ee05ac0b6940b037600b41d289cca803504ca008dd4a1af26dc1998345048a169c0b5833b0b2a05b424883a5005a06ec134940528162764a0990d71ba9504e11582311cf9502ea058253049e3a82a05c5a70b3a16542d18df104a24a02a02c16d02d203da86bcdb91b5636dc127822d13b1272e0b5816d139526dea058333068a0914a02816b02da26dc11682311b6e06e486b802ca7ff12649ff50d7846205b40b5822d1b6e4a1c2ca85a7092236e41a2833b243e099c6d590d7049e1ae44fe50d79b720d14199833b0b2a099c6d5824f2476283a4e5c1d10372187c01649b786660d141229405281626dc2ca85a70922487c4e549e382d605b44f189e5005927a64f4846108ba37024f4cdc908ca3b3a4e5c34502d60cec0b6816904ce27644e6802d13ce272c86b89e2939b05a44f489e5139a435e06f8df908ca36aa4dbc333068a0914a0285a702d6059c2ca816d074a4a1c01689e7136e435ca09848f13c6252425c80af1b91505ea078433282b50540f682031afd505673281f71af5504e215940fa81e08140fc8e64a81f39ec0f68e98a1af0ccc1a2824502da05ac1d2802d0c4250142d385950792123ca0786290c4208140f690d71d31503e0b6816b250e399490f816d02d60e94016928706764fc46f6824f13b15036387921f04cd502e1998345048a50140b5816d1d3a502c01681b92819502e1998345048a501474e940b281b07b473e540b8c3e0742a02c5a702d616540b681bb005a0e9430f8491280a3754a0581d11cf9502e0b3822b281550162ca85a7074a1244a02822d13ca)) (q (ReplayFast.packedGroup 6 0x113450f921f25292bce6348ac7157609e45794ac784ea0a0c5634c69957231a456c5295a8020d1419d826d016a1d149ba929528154dd655c828b15b131a61478aca982b080c1068e688d431ca465e444d8e8a19242ca85a308fa10ac84383c50dd61a842264a1f835635ac05a87450c9205ac0b68a1f0dce18b43178623005a30546348d7f03ea50549fe8d8298d306ac05a86490e8a287c3738623068a0cec6344c15868a0cec60a8c69a43e09b49444c159b3e0d1419d8d7f04d20944a028d6f01f650546d18d870b2a168c0278d730a6a14545694a1f9b0e367c3a28649068a0cec2ca85a3143e30546bf826904a24dd49fe91331b4635cc29a851518d20a2c66953758e8a30546bf82511dd7360c199833b073e1ca41cc8cb4982b0ccc1a086771936272c2938781009e0c8416c4a1f866616546bd82011b061f143fa41ab816a1a8c3a081ab143e3052769ceeb07fa0fcc7694eeb9d961024775527d806a00c46db4a1f8ce2167419d852708c34efc38541ab816a06ac95a84611b2d1dee3bd87f488c31a8c0fb8203041a3a6473d8ebb037619f432a89cb24fa006431a41ab816a1d0495a834502d60ccc0b6823f0caa4a1ca108a1f0356374476b8031020a118478b81f7041a509c74c8ebb1e6619f405b852711aa382c1708e5500ae150c043883d107648e430692d326ea3cbc9228e2a88c3118433e942983ee3a62230c4611dde01740828031284e3ccc0fb820d1d323aec46a8ca71ca9509e0fb820d1d32240475d540d8e824d1a0d5c1ab281a02d2a12c6710e15504e4b4856312cd50362ce86710e821a8c19d9412982b19c41a2833b281906ae33880b50d461d041998345047e19540b6816b250e169c0b3833b0b2a05a43df87b7073e1fd4372869d248206aa50fd2b5016a1a8c3a08333068a08fc32a942102da05ac94381b91b0e365c33892791b1630546c98a1f005a18d40278d730a1e509c6bf8067284a364c6c584931b4d509e6c98d8b0a4e02dc3d08d6f1b4e018c2494a1f982a364c93c867102da05ac9438d870caa0ccc19d85950b460064a138d7f0a4e074c1908d8328521edc1cf852d1b460e642868a1ea85305ac2ce833b0682168c0b4855502b20c32a13c019182a364c6c586550e8216742d181d3284a369c2aa853f14ca0a540fa8a21064a360aa12c7bf284707d46c14c158ce219543a08c14a84305b40b5928707d64e6ca0f8ff71b2d507e1f5941f07e63fdc777541f87d63fdc76b52b5816a0d140b5833302da4ad4a109423283e4a1c11f934ea83f0fac9cd94250826102c1ff941ea84b362c1f88d86a8474ad40b5816d28464a1c10893aaa847508c20584111d9d508e6c784031b0d508610893ab256a0fac1a2816b067605b494382111b0e0fc46c5926504da07e494d8d7ea4cb0d1419d816d02d203dc93282dea56b084495a541f9da61184765534f8ca64d3aa0ed21f1bd9506e24c921f1bf1501e08581051b91500607f81051b554ad695a8d931b5e5004a0d86870e9d5006a0e941b1b3e1c94a008d87256a364c6b5941f280e363aa0fc41d243e367c1a2833b1ade09b41298cbca83b506ca0092b51b261a1c6d78d8b1b3e361c6b585a70b2a363c245844108be125c68c50db812a03ec25190daa83702d43518d6b2802361c95a8d93280e363c3a0859d067607e41078d7f1b0619f4480941390121c2aa03c7390c7a44ec91c88fb0d1a197c33186651b4e362c2a59248a80305ac0b69400a56b05ac0b692b50422361ca00d287275708146bd534f88fa4d3a9b8c05d07ad4ad610892b4a6df05ac0b3804f02714ad6107863d1ad6360c01d820503f235ec6bf92b5113a4b4c6b992451b454ad64808da70cc615842ce85a3114248e496688fb0d1a1c946cf867d11aa35dc2ac810f2492362a86bc6a325c93a961998167067605a41cf81a49bbb0e941d384429ac705ac0b385950b4604e49d581369a4315649244ca78a522382649c653085231ce23e83c8987302242204c178a1a124a60ac4350d3927a63bf87f493c705ac0b6936e921f191448749e18ffa34824ecc6230dd926de33b869c90eb1d1434e46a1866616543a2847d0f861fd4375444d8efe14c20d8c50f17bd02d64db8333068a09142d38595016a37540d884911db611346cd8045280239f4350887505923c2421c82051e4d21d643a882492272af460a80af190521d677980fb10ea2af41f788779b5e3c6a43acef31e120fb424c8c848d4302d41998345048a26dc0d88edb089a366c02294010b2a169c2488dd50d42487c70780fb2736108455f845f1e111a8605a89b7089a366c02286a11cf9209690f8e0e8d430d1419d81ed040a3a7479386772512109c489826c8c8736bc784444d816a0ccc1a28245089a127e1088f2688c310749cd444d840639f432781f7041a073c74e8ebf0cee0c8429341b180a6011c73e82031b3502d64db8333068a09142d3859513c627646398231016a011c24881b11d4a501c4f48439040a3b5a0d8c595008e169c2488c730462435c0238231280e27a41028ed70e8613a205ac0b506660d1412289b713c6276463982310362113424f8465280e361c028846108aa16542d188db194e14c224fc9d913c626dc1998345048a31cc05a844d2736362c6c98231005e127ca038d8700a235cc3218877109213d490f8d6e89eb) (q (ReplayFast.packedGroup 6 0x370c1fc81ab280e025c22a80b5256a026432483330b2a06c432f86690cde19ac6ec8db91bc21a8c39f81bb0dca259495641b180ba422a092d2b5035600bc04c809708be049439e80ab1d960fe4a0380b516221cfc14d4125815606ac04b8455256a00bc04c80b5068a05ac199816702da4a1c11f931f024a30b43958161840639fa092c16d02d64a1c2d3859d0b2a168c05d8455263e0cec2ce925d02da05ac943816707f2049411580b31cfe30c43fe9415182a240474141258d363212055c09708aa4ad40d5802f013202d41a2816b066605b46b58d8b0212117c6c39287047e35ec98f822b0249025e05a92b5035600bc04c85a702d616540b680971ad602ac6bd92870916361c0d8816080130fb401d84d921ba232c0048847017106c6338873f0d4606e46c5870f036212646b782631afe1cf45248c8f284506c639f873d1a7105866c583ed007604240b681691b3e1cac24b866921b6052c6b788cb119203dc91c890b0496079c1db40ab812e0ccc1a281c1047e35ac1158109005e362c05581259b3e125c56040ab86660d140e0823f1ad608ac05a92b5035600bc04c864902d605b439f8671263e4b2c1d2869d078202ac0164097805e169c0b5859d0b2a168c0b6809707f2101476592870177080c93d40978356501c05a92b5005e02640b5816d012e370c02e81f7040608346dc8db71b7a4a1c0b88a1f1b821c5c39f887d092e376204bc203012d02ae39e89ea812f00c40d59407256a00bc04c85a70b3a16542d1809724f6017410685290249025e05d81ab280e4ad40178099015605b40b592871d963594018816103ee08347468eb10cee4a242938881226605c412582e11c92388c38b8096815706ac018940700ba14a405541499dbe05246fc40ab835602eca0392b5005e026405a820d0155052605b8e88815701740b6816b250e00c40a481b101560a7c85c83d525d23a2214fc59d0676125c24c829f0d4619c43df88090e7e1c2a14fc5a7068a167419d85950b4605b40b48269280502ae02e816d02d64a1c01881610cee4a24293888102e2092c17087170e7e0a6c86e8497015639746b48096853742cc76f41b180ba4d620b8c8a90f9210fa0a4c05d02da05ac94380311d5a07dc742814926b9052e395849709b1052691c8847076e13d43038df507aa02dc24b8ec2817700c40d59407016a4ad401780990c92169c0b5859502da089411580bb107a20ec41f9239259a22e41068125250e122c98f816d02d64a1c4e5804f02921cac26c84971d623b2c71193fd10823bea0a4cedf01563b0c42093fd1e8504962d3859d0b2a168c93d8e6900ba049444089011c76238474141259cca4494a0e40bb83564ad401780990176017402d80591d1a3924440820d1d6102ee01881ab280e021a055ce7f1d8644cc71940998b4e05ac0b3859502da37446cb8f051dde00c4a0383f90746017404c80bb045639ec0dc92870916110476b8c23146228cc055802d009e38ac9ae9239105204941da40bb9ba2365c7828eef280e026402e83f90062169c0b581670b2a05b41018e7b03724a1c24584411dae308c6418a33005a013c0e38e2b19be049c04392df076902660b5816d08be246476b402fa56a05ac0b6891f1b2e246495a81ab123e3c146cb940702da05ac1d381b1037600b401786831dae10141018e7b009e38ac05d8e551f2e026205dd34b18d1026602c8111010e20ec3069140812f01640888087107a20ec41f9239108e183444383b7076a02e405d814b02920a6c305860f0a2614240938099012e05c42f08375053e2392690c7750ec1247e0d881ab0b3a168c9418d2126961f24480855927d2247a690c1ab24ee108c199833b073e16542ce8cd18c0a08be0b38169035106c60d88d7f0356363c6b5822f0cea02d41d385a7068a05ac19d85950b4605b40fa94151b0606e494391330f92122c6c38d730a5e364c22f850f191e09a46cf82511985323e32483410b461a8c31a87c50f7e1d820d8c22f0356169c0b585950b4605b40fb820d282a36e47488e85250e44cc3e4848b1d1214bc70e8e9508be06c229bc7750fe911367488e891cca117c1158c82845f4ad422641ab8a6e4ad41178d9703560d1419d8c8f24ca09b40fb929b1d31323e2ce85a3083a07dc10694271d323aec341934b1a4114de95a822f03560d1419d8eef191e14da634c20d1d7514de95a822f1b2e06ac7958dd102da05a46348ed707e614da634c16b02da246694394188a6f436c07b8e0a889b50a46cb422f835602d41a283330c921d14226823f123235ac6688c691b16367c334816d02d64a1c6c3803b068a0ccc19d869d07d610d486d8d931ade5014134852705c208bc6d388a30f7e1eb46bb839f1b06150439483991a2108be34e83eb0a7e08bc6d192450a6e35ca668cd9f02da05ac9438345067619dc33a867313c635fc134804f04a233443e48eea99a335cc6d38d8b1b0e16742ca85a31b261554297850f0a7e334248cc919243e06ac9ba86770cea4a529bac919243e0d140d5833b04da02d43a2864918d24a2494ac1f71b723a8474690db1be131a620f869c923305b40b58333068a113411f9287016a1d1432483eb18d224647694c6986660d14226823f016a1d141f5816d02d64a1c32487c90d3a19d41068eb107e63ab250fc031006e3702226c1ab016a) (ReplayFast.packedGroup 6 0x52607d81031b9103de6d980fb1bcd0266017806901ee1504017806b0b3a168c0378557013103de6e680fb1c11026619d802f00d20d140368267010709f45c4402f816a00bc04180990177194c023842d18e5026601781610086011405d80990106059c0b4820501ee386c0a48daf1cf2069c2fa93788293503c07b82050292101c3418f411cf10586044802e8293081407b83f11cdd049606d8daa817700bc09281e70175049604c81b90376503a05dc0991dae02ec6e8802f0106487c70580fb016a1d041a2816b066616542d1816d1b5e245478b852f1c56143c58c8967051600b45618045047d02ee04c802f016a02ec90f80991e560d1419d826d1c16094c04c8f2b1ba200bc1a28333280a4a6c9448e0b1dde278c2518045047e39ec1158c6681773cac76b834502d60cec2ca85a302da3a641348251281e07d432a804503a63aec01692ab059a3cbc29a8e2b0a2a281204cc083005e02d41a283330b3a0cec324874508721a7433886770ce6278c134880d008a501411f940b068a0cec134809918de319c63686f31cfe07b4750409985160a2456c4083816a020c04c867d0176049478281610a4d049601780830176026433e80b50a4e049432a804503a6083c1908eb4824b052c05dc02f010606ec0f381b1053602ec1fb84031d9502ee14d81b10106026433e92890496049408486f1005e06ec0f381d701763b2c0a4866500c6025424c9360817705b40b5808303760a7c01681250212169c2ca802f03ce122c05d429f853606c439d80b5010600bc0dd81e7013219f42938161016e04940848045053e117c89d88a5117213641028ded093239ba14dc1b10e7602d4041802f0376079c04c867d0a4e0584092810902d6059c0b68169074e00b4022829b053e117c89d88a511724f0426e429f808a03da14dc40301ed06c605a80830b4e165401781bb03ce122c04c867d0a4e058405b812502120d140b5833302da3b5c22f81b1074e00b4022823f1cf608ac5b541b19c163bbc24c8b0282c319f4351859d06760582092c083013219f405a86a30b3a0cec29381251ba2058639f8460824b020c04c80b71b56040c01781bb02d605b40928045005a0e9c6e1849912c904961028db681330a6c0178083037605ac0b680991e0a04941d3802d008a052e1028000824b0a6c04c8f051e1a00bc04181bb03ce3b3c6e4816d02d23b9c1f890db01de380a04cc02f01060d1419d816d02d2026402289e3036102660178083053602642d385950376079c2458345066608fc14f82c901ef3b5c1028e6a8133089404c81610376079c09280f7080637441158e7a81ef06ec2ce85a3029603dc341829f045639ec1078e69269624049249269084a15620a5c1e7024a052c14fd4111b6d052e084822b08be39ec73f82e302950a6e0418345067605b40b486770363502494441619b9208ac000412582c23702004c45f0011020e90f808281ef169c2ce85950b46370c115927a81070d1407b80b50676099c041940b012e049410281719c16093c74c41259cca093c6f640978d464d12041c12506760d141338083066603dc11f802f02ce025c31489d7137608ac0598e6f13f64ebc9654097812e0494084833b068a099c041833301ee08fc01781e703620fac0b88ab9045639ac2018e7a82e3169c2ce85950b4649dc0b841e782d605b41d28047005906c6092834501060ccc07b823f005e169c2ce85950b46122ca0781b1084e05c60b88e8c8363503c2d3859d0b2a168c93b844d02e307b493d412581ee36e40f68db68107025c1a2833b243e099c0418db91b56040c24c92e081070cec1a2921f04ce169c092833301ee08fc04b802f016a16540b881e7091606c458781091cca020c6f6866f09320254127936083cf0cec1a2826702e205ac0b68047005a0a6c4ee81e714690a6e2ce81670b2a05a42188605034d079e11584991bd905c60b5816d07da06c402389e3005a18bc0b893412816275c4ff822b125d06c67358df91d1208ac24c824f18cd06ae57c8a9f01662af20b8c33306820fac1fb83f526fe39ec78b85210a4608ac7978e2b05ba0ad44ed4125a43e04920b0c22b1cd50496199834501ee08fc05a85a70b2a0e9424580970676099c092816128164c7ca0740f7812e00bc05a85a7068a05ac19d859502da06e494380450916278c01680f7243e099c092810902c2502c9a387170e7e05c474c8df11d120fdc24c806321b905c612781f91c1505864fe8a0108be12646fc41259b7236ac24c824f140103de1d38dc31d96042405dc45f12c102ae0dc80450059025e6e4809701f6487c7014099808a272a04bd21f1d223724017834502d60ccc19d816d04ce380c127894f129a00b4022823f000208ac55c402f868a0cec0b68169035600bc04b8d8f1dce501c0558f0d013209a474880f704a2380c2518ad0813306ac95a802f0132025c6c78ee7280e06c402e816b02da080c10680011d6a4a1c44089011d9e393478983f3194d02ae0d580971b1e02d495a802f013205ac0b6873f03ee080c1068e9100023ad49438170812f02ac0d88097005e049405d816108be4ffc6e14161a8363b2a05dc097015606c409281ab08aa4ad40178099016a169c1a2816b066616742ca85a302da4a1c11f931f0176125c0b041b182d605b493e9287143d0496055802f024a))))) (q (q (q (ReplayFast.packedGroup 6 0x59c4658d9b01f206ac54f8959048e013c0e38e2f15be049c091936900ae494a465c0ab104a3b6c2ca85a7108a12446ea805b1e120d1419981670b4636bc02180451e3614bc71782470a1e309468d80b3190d02ae90f88251db621146ea84611e4e0d140b5833302da383c47283f108163bcc6cd83a7273600b40558247119523964228dd502d605b44ad80f90116366a465ce0f03763a741a2816706763cdc1388257129a26ec05689d6904b20946cd88cb01152096412816d02d60e94465802d03763a744228dd508c23c9c1a2833b01ae03e44ad83ff1de64e6c79b827104ae2532465c16d02d64a1c73e84611e4e011c1058d9a91933c6c321c05b0c8521f6026847f25ed21162308f2704221db46cd466f868a0ccc0b3816d019a0344025824088c3016c784866f08c2366c93c8ef30b3a0cec90f8e0f09463cdc3388743247e1a7432788091cfa1efc1038ebe90770fcc1ea466f80b63c242308d9b24f23bcc0b5816d005e483c76d83f3146a28dc0168203009639f2230c76d0169075e1018e7c820f05ac0b681bb00f600b202dc10700b637542588345066609042d381670b2a05b406880cb009a1222083c05b1baa12c42d3816b0b2a05b402581070cde3bcc0eb8e9d068a0cec2308e0f0932099c08192e088c301a4230466f80de11866cd888703af016c6ea804b03ae01cc036807b00ee383c6cd8ef30932118432781d30cde083475f466f9cb23bcc2ce85950b4644cc16787c91c5e3cec2988f1b0aae15042888d42893f00dc89982cf1c5e3cec9ac884088c3127c6cd41d780b637540b6804b096216542d3816b020f4a1c24492f680b702a42308e0f020e016c43e4107908a19bc6cd84b10b4e1654054848f07d610141888eda80b719bc6cd805b03ae00c408384611c1e07ec3bd8ebf119201d40388ef31cb2021c41d92cd11c21efc79f48c988c2209245bc20b1e4d21162308e0f0152211443ece9d00e600ba422ce7d0cde07c46cd466f88c219bc70740ab82d605b405544618962169c2ca80a9091e05ac0b680fd10fa366c45b8e9d08c2127424c8f371de60e9c33d806f119249a476d842708be3c9c422895f005921160228844919301bc02381e7083618841e4446190fa366c07e84b10b4e1654054848f068a0ccc0b3859d0b462324037806b1de639644658edb08c2091c18884310aae4edc78d48c990fa366c07e84b10b4e1654054848f11923b6c465c45f16052326054834502d60ccc0b3816d03ce4a1c4e18a43048e02cc4f348b790fa366c054806d016921f607e84b10b4e1654054848f068a0ccc0b38887005e091403d887d1de5221e0fb8e9c90fb1264230484583e639f241ec5e7031d1dee74e81ff1e4d1c46736829a8cdf01a490f460f84d203ca306c1f71d4114a624e84991ded144e03d929a89b324042ac446195462b040598b02889b113423080f901fa363a230cd6b02023722226cd6f1b56041c70143b58b4e16742ca85a31c064a0424b8dfc82e305c474681f91ddd0b8e70581f91be105c61718f05093205c2171c1f905ba3a420b8c17117090b761fb8dee8593059c0b481a4853707dc1088e9884571f1c3fa41b182ce05a40d34129841a3a12007c02f0022003c6b7807302520ccc1a2822b025200bc0078d6f00ea01cc0388d7f068a0cec0fa8d8303c2367c13482510f7e06c20f0c01f004219c46474129805e003c6b781291b2d06c66bb8d7f1b16167419d83410b46369c189855f0a8a0ba4656412980e600e60fc8d7e801f00bc0d88d8b00f635fc00781f91b2d003e01781b11b1601ec03c833b01ae0d141338d7f049e00e40d98d771ad6025402a801106660a6c32481e1047e003c0e94039a84635fa007c2ad0b2a168c3e49133059e364c6b985311b46144408880391406003c094429b805e06c46c5807b068a0044199822b848a07867369414836306c46c98daf01324cdc6c741b18ac20f3c04c802f0b3a168c0d88d7f00ee35dc2ab854103c21c446c741e1805e06c46bf80771aee15042b0859d0b460f3c2ab8d6b068a0ccc0b481e10496094c6cf822b048a366c1188c3b01be3262115c67d2819078601781b11afe01dc6bb85610b3a168c1e7855705360784115429f8c921a72115c5411ad602641a28333048a366c1188ac483c30d1406b833b04da00bc03b8d6b00aa00440f0829f04564ecc6bd429fa69e361c1f78d770a8215842ce85a3079e155c644829f263e110a0f0c34501ae0cec13687410d4600bc0f080771aee15046b58055003e004401083330b2a089411f865503a60a7c3bd86e4853f115423e8d8700760fbc27a884510924b3445292e907ad0a6e01780771aee15042b0859d0b460f3c2ab809915a906c62b080d7013200bc0088345067616542d181d7049e099ca0a81f903ea365c6c1864f2266074c6b982cf1b4614c42888ad281ef1e942aa4099813203dc07d80ff1ad503de04c802f01ee35ac6d5807303ee36e207bc099005e01541998167067605a408481051b1e35bc03a807300e2362c6bf8d770cde06940d38603073e364c2a081b1116e220c13e80f703b60ba46d341b19afe19bc1a2833b02d20f5c1f583fb07de03cc6cb8d8704d2058632681498e863fda07bc0991afe07e43df8d96813300bc035806f00d203dc0a48daf0132370c07d8dfc829305246d581091c05) (ReplayFast.packedGroup 6 0x2641a2859d0676168c1088eef1c56374472a8e0b0066025407282e304da3cac2af8f3304a6075a04ac0951dde19541998595094612647958f050d461d043fa86e508aa11f405c941f108e4d72094c2112831044602c8003001e365c05a93aa81cb1a8c02c83410b460a6c33e80ab11aa08441018eef1c16395473d83a300ba03fc32a80b5005e374401080110062025497281d303a20b3416782251c561d84088938704960394426884f108e20a4458883f09ea184c41d808708aa3b5c1f583108157084463440599d4a1efc055800300b202d4007802f00ee01e4038812903c2183420f83b503ee3a3220fc1f71be10ed60178071067601dc1a282670946502c5c240ab8006016405a800f005e02ac6d9820d03ee390471e81e10cee01ec0398e5d076a39246f38e5107fa436a055c059016a00bc0018345067605a405586750cee19c4307807c8157016405a802f002239b432481d30042000c00781b90b2a0d042d183b508c244cc0f082cf0a621d8431a86c90d9e0a7c8318321064a127c20f807503ee02aa20fc02f0b3a165403e841f19a1127e1a2833b00e609b40f244618c92016405a802f0022074c0108003001e06e41a2833b0682168c186812900e6079413686a30c6a1de43b0412983ee04a21dac059016a00bc0088e6d0c92074c01087c90372192419983410b461f0c3b082d90c6a1b2414f857f26dd02d602580b480b3000ca0a867700b235ec1008d831102000c1008d831aee167419d85950b461f243e287bf0ab2364c6d18da71012150c1da87450e7e363c3028d9f0bee1ff46ad43b58006364c2a1859d0b2a0a7c1da84611b1d0ed61f5841f0856362c6c3806511c200fc9b640598006505433b85a70b3a16542d18203182a220471d80590f921f143df85591cf23a047418543076a0a7c1f5849f083e10ac93d8c171cd5127e73c859d0b2a0004230c6050e7a17dc6ac43b59cf216742ca87450d360004302840f0bee34b2171c34506764e1c9908900849f245c3b841e7849e35ec6bf81ef1b0502ee0f380bb1b2d0b4e418935a849f093c10381fb1cc9093e74281f11cd1079e0f38e9903e239ea0f3c1ff0416399205dcd7f03e635ea05ac655047a0742001c00302ce16742ca81690126069c21c843b0c09016e06d83b4800702d40018ebb00b607d474c40b58006016c10781f91d09016e036805a80070d1419d85950b46000c02d801100d201b4037806b04ce38f46f38e4903f207b41278e551c76078489992ab1cba02ec70c8e610a6a128c722808f8a2a331a02dc857005d000e0018041002200ba001c0b500b6023c044806900da01bca079237028616742d185571ac602ac0f68002811f02d402d82d3011e079c0dd941685a7050c1a2859d0676168c034806d00de099ca0781e10f7e157c00181ed28163a446f88e8d1d5214a40ebc545199102d602d8655016a07420b8c6790e1d02ee2ca85a308664dfc3e48530816b08f4017806906760d140368267013202d40f0940b150502d6017806900de0cec1a2806d04ce015404c816702d20b8c0d385f502e1016e05d81430b3a16542d18093011210dc21c842100da155c6b1852f015607e476b8e2b1dde016c78b40ab8b461654297859d0286155c74a8e8d1d12387402dc5410a1e2fda02bc16900b63c2402b83eb01563b6c05a8e7d007e191c0eb8d9b086e10e42108f1b1e4e3bcc33281f304123a7475f82d31cb2043c4579239160a38bc0218d6285a731943c941d783ae02d61698011009602d2169c461248a015c1f582d31e4e016c78484351e36107c77984391b3601742308e2f01563b6c28787b70926017a230c05b1e12015c1698f270872366c20f8ef301563b6c21a8f1b0c9e0fac19983411e764ce445092cd21c23cfc23081d30f7e0b62230c05700b63c2421a80ab0b461654296936e85a702ac02b805b1e1216542d184611b3610dc169852d26de016c784805708c2366c21b8f1b05a602ac76d84211de6199431e81b907d605ac199834102da05a4717803d160a2284966810f1cb201ac016861f03a60b64190815685a7015c02d8f0908c2366c2108ef3086e3c6c0558edb0c7a0fac9558ebf05a638bc8da81fd0a7e150474e8f3f11463962169c16b02ce0b4c09b44618d0e118477983a7020e1dea246c6592485118602b807f0d0e02ac1e78643088502ae02d8f090156016c7848057082a3bcc2168d9b00ba10ac793866508523c6c1f5816b0b3a16542d1816d08c239f494380530cb6127c717877b042601cc03b8ebf1c1e39642ab92430a82123479d85310a22296224fc4611cfa196c029805b1e12015c2168d9b08563c9c10981d3059a3afa230c05b1e12015c2168d9b085622da091c7c905b102ae43e8dd480af015c0498d9a80af084479380ab1db6015c008805b1e12483c1a28333048a080c7368e7c8157015c02a80110156048c039806d1c1e366c07f8211040608347938e7d1d7e193c24f81d28247048c74e81f71b35048e74e80ab00ae016c78483450b3a0cec2d1806900de01ac6d78e0f04ce3bcc72c8f1b0aae093c2a08cba815702ac6cd83f31de6015c0108011020e221a055c05700de3bcc1f788c880af016c78484611e4e209476d8057080e21da02bc8451baa118479388251db602ac90f8e0f012a18f401d83a10b2a169c24883450666)) (q (ReplayFast.packedGroup 6 0x20f277dc3691def0c941cf4dd19ba22f12779cda50fce3672777c3d9088939c610f80bf014d398606781849c3b387473083251ce13bae1de924c9ce339c470e8e6185260a2463f4a6f8d1e3982511ca23102629ba773c1bd037609a276fd35305d5078613681e104d13b6e07793f09daf19543734ecf8f22200a765c7e326793b0e31186e69d7f3ad403b82669ce339c41ae92509d770de452c4b058fc22c1275ac26d04ce3ac633e85269d5b0da49d04ea98b924a12752c0a124e936de90985d302ce16246db86a301a93a862e790810d9636da561cac301153a7648a885703093a664098c0c9d2b13fc2d44dd5871a3752748c78719590e3e1c793be9d1b0b5432c82d89d132b7c195c871065529a616b865514d13a1649e88029d070e7c1c381a69d0301c40ab4e71971609dc7384e7f8aea480217dc04d05f539f634d87d49cf702bc8054e798b9212220aac5f102aa066a738ce1d16e538ae4338e2a84133e847c782091f5539be2d085930a5d39ae42e837f23fe2b7a732c5f32415398634087cc8a9313cc2f085489cbb240c47e4e5980d201b41334db78fba44dc06a85f30cf236da659c29304fa32ca72ac6d9055f0abc1cf43e58fba0d942e988cb0b120b4416083e50309388e1b282bd1c453946313862d0e1539361c4839e82a717c40a9819a9c93370c0d34e3b8db21d2270ece1d1c760e149c84e4586b6190a720c20d042207dc8ac487b86b621ea71ec68f0fa538ee13e8b8a9c6713f43cf8779054938be1f88fd09c3b0a4c70e8bc4958701ac5614e1d864a3872715c9330fd5388e11b834a85c70b8c11f4e1d85262f141b2839e9c3736141078d989c33217c41441358b9a04d2707d3130f25382e28085a89c1314fc2564dfd8fce3ef26fccf770fce3dca6fac06b02b937c699493cf244537be0ef82689bdb09b4133867d1bcf01b42934de18f4e44da479c39111e5275e36a89d69bab1eb40aa830c87d34f3c1f481e300ee156a360c1210d81374618d8bb28d871b6441846c1815205ca304c6c30c121b026e6c6790f69370e3c088ca9b831b6c0af448381aa1bf42414dbd8db216226dcd33f0c8536de90592ac901b1a044064db38dae42026d7c6db04810d3e1a786429b4f1e143ea4da3837e31ba6cdc21907261c143098c2d0d0248626bfc58d270935ee19b82d49aef1f8c10e834a9ae70d940e4878505ad2b7e2f38ade98d303246344d6b8e8209026b4c4bd07a2129a6b2c37d031d358e0b582a311e5320e0758c829a3703641be89fc99bf13840a74cd18ea60b4a664cc6710d504c691a86be825704ac098802c998f16340c24cbb8d5e1222656c36725fd287e2dd86b9143d329e30987a30e0a4a741c98c99843230b2647c619259d32260548828990f0efc5604c85867e0cc41a28c16990703a401642a5854a1d82169c2d30df529a616b82d9009e0742533ca6714d218d2639c7a5254931be151802c98d317440c24c6790be276a632c7050e9d30ee5608011008e49242224c2d84d230541364c25809a111a60bd21321b20d2a60ac0730a4d2c6634d874e961f075c31a802701e12c16152834a95bf03640c74189828e062256ac34b2426087431a4a4386ca290a569c1c902bd2b1e3c98312958b01341e6475b8eb618d2561c06906512b06223843d00de4922551c21906ca0164903823e953f03240d74a5981b617940c74171a26e05c406a4a43848228d615e834a901b17cc1ca880c94631c2431a4a1f8162280e25c93a29403087488349fd8bc2063a4fdc36b019209124f3c14713bb17840c6413586ca04d4064818493b716fc9ef47658eca23d23d5c7a10f5618d24ebc3650392086412049cb8dfe1c0c31a49c386f24b0a4ddc3ed21b9257e21c938a92b7102493942dd82060b7222bc58508ad25661ab93f6909b195c42648458b9a21122d3c6610b4d24be1408ac6924312d49f5491f8b9e4f9a48cc3f92165225e0388896921700f4582488786ae221a418c369106120a61ad882891e319649fe48e18cea39c2420c40926711bee01e884080cb019447042c589461c7c33482530d3e1bea08ac2c5022914ae32b852a820f0e9c08348e586c64f42465c5d322992326219935e916f01ec49048878b7a4fea099c133030921f63d087ab27f121de2f5838f1011213e2e184e30c0921361e285d127c5211e2dc93de8c8716f43214845826a20fe3c3853090771c1406a45498a9206322dac44b0b6a162a418c7810fe5026e134826d01364b6a414c5bf02f120961c48bba8f3714fc838477b8dc64202364c5f50359190e05781788c270e4c38292228c1f1794404880506e21bc4498818e8c1b1e8c9b34483872a17cc06a88090e024d9a194c395253d0bce23b84830b510bc6179832905e117de2f292610315060e024818326a21e6a08ac1150eb114ae028852a8b4f18e4478459d8b3a08440fb90908b3b3d9c0fc8f708a533d9c0f68f6481cb05ac0b680e4893f1a8c33d870a88c315ec3e9441f802249a21dac47d0dc90d061cc8a2685c71b6c06641e180e64bba0ebc02125d504a609483f3080a3b9a094cecb07f23b3a088ca85024e29f2072c1b9009600b205cc63d076d02ae20a809588fa0c4202cc05700670164088829b025202d4017807b00b204440948655016a00bc00881d1044a02ac0e982cf059a0a6c039807700aa) (q (ReplayFast.packedGroup 6 0x511e7fa8fc91f3a3eec40d803f03de3eb498d83ef1fae22dc3d69382a637143498d54458c92193c34c87bf0f6e1ef4a2280932297463c8a582072875452e3f3914aa31f1f9c8c754458c92193c3df87bd229208048c55443a2925106103918a9e4f007479342af86be0abaa1fc35f1c9950f619c839ea8773f9c3f38feaa873234c2fc54378b864c9c30253f786c61fca99fc5c7030948062e0857324012a9e43d933f03192a961b18db2954316cc2d68aa527ee2a8455392e110422a72a1ac393244550ce0e18000a86319d41f04aa18b664fdc2d68aa5154250be36b9234a85b1b2c883542b81be24c2a14c35302ed0b7603182dca6bb0db49ae418986f20622a13c34500b21abc199824481373b9c04d5423840a07b48b454218f5a1552a0fcfc508063f92a0ec2d70e260b52a0dc37106955066107820d04023e6aa0bc5670ad2296a73cc5231cf1504632b83cca81f148416c540d80ee1a126b2c0d91ac93d6607f80fb02063d62a05c10b02123d2aa04c01b0022032aa01c6830c693dbea018f6f020a400a562c4871589501e4518554a80b082c0f89168a70f4e1ca02810b1edd50169c390a0a7cf330c9e8cfc527ce3f927d4d3d11fca07e47d4540381f603fc7ad54018046005406753ff822e04e29fec1ed04063e9a9f4c1b927d14fee2e987f8814302841a553f78b6216cc554412f89f604ba550c5b30b5e2a829f8c40b23414fae4b084c512b9386e70d820d04223af2661ccc323520fcc8e153e9837a09029f3c3f11fa5330e1ff840b233130de2d785ad19852ab661b829315594f8e32a86eca3134624106820f1fc946267db821123112afe55f8aeaa7a307dc108916aa79f19349b553cd9782158c5e14fa197fa158c6024c298b6616bc2d68c289eab3d540848fb49c8339049e681f9041e3e829e6ce411f5607d47dc53bfa77e3ea40f68f98a77f080c0fb910ca76f0f2400b8634825f0a8c09750838caa420a4ecc61913b130ae2d885b30b5e30aa556caad050e30da9d9c013002203b256ac36515a930ce2d885b30b5a30ca9d7d1b723a60ffc7ee52bd86ca4af29d5c65307892b163298ac4a20b01bc4664a3590d20632163c2c7146908269d593af220a07cc1058208a75f4eac10981fd041144167c881ff22094eae9d593af03de081c10453afa2b207c47dc53aba23a443c0fd8f9aa31b46349d581f304163ea29d5cf9903fe44328c6d1471fca07c48b54abf959e09d455f4cb184ee32c2393c72723194e8e1b3816718df484c637834aa70f03fc0818fdca31b2aec631828915951c9e9c38726986f30dc1448ab0a2af455c128918c85db0ddc17653918b6216bc2d68d3c8e4f1c9c1438ab8a70f0a041468b60957709f41398abaa70b3d0499f89e69e671ddc7994ea1872a3a8291ac5cb2469089e0b18127044e3d02182c169060a066a9bcd08927864c2c0f45375853a4b0a9b3c14720dd0bd61a582f504cd4d8694193610c690c16182834a9d034d9c7404db7872a059c3ef836f1b6d4d6e1ca8de104de0572182c30526b54836034920ca40f004c903536f80260044077536d83a6007430e82aaa6cf008c00e80ec8eb7482c3ad85a8a6c3075c01380eca6bf0aac1a5535d8dbe1df43f94ea182d21f7c9098ea085df0de418c829d05dd4d6e08c93598eba0aaa9a9c29d254b0de41774ecf8bc60374952493986f61e44767893905d94d462e5852ca69f19443c64191853a0c642f3837f0f22051c1769353032131a61b58c68826717341b580c30265302614b8c08a68b0614922823ea68307cc7ef533d86f63b3a56fc37f15bd4ce692f9264994b070c65250afa15e4f0c3f95337803a04f2990c7ad02b14c7e2758000a5ff0d8c975c38324e54ba614e82baa5c30d8c4f452df809e08fa96dc78f0f954b463b187caa59f1e7c3d49398a59719fc9684cf986f20e0467c52c3842e0d4441652b58db627ea952c6f924c94a7e1aa87eaa537030c0c24db99b72296229bc36d0a6d3b6e012801f1db54a561b6834a9e7f02a479f52878caa1b9215dc35305763d02942d33f1a354a0e012801f01d94a063ac92538046007407852258f4a494a7c7c3531e8248947c7527d8ebe13fc15542b9853a0ae2124c7d304921f5293dc023002a033293ac02301993b3e2ef8ece9f2f217c7a04a6b8f1e3e5a3bdc36d0ef5288e5118a6aa4e70c8c1cf49e98b9627a2932c44b097212aa15dc12705754986078819aa4a715d498e524d8dae1fc248fc3a507523c3448f46dd8b9e1b72921c3630fe91b7636e90818efa1fc2071c5cf21021fd436586dd01c548de33a8634a46b1dfc3f85207802203c20aac38d02a93a961a5825d1d49089e42e886101022234113514d8ec61f328a0c241224b012c86ec64f03a5436615490b38eee13e2845c6af03d141f6775859f257d3e5e3b187ce9f1f049c9e647838f061ddc5184f778cee30527a1c7830fa93d061a985b9024e05da4f3c37913cd3cfe10a82449e771e8c34e45e180a620ba15bc861111a0ada177c1470bc20bbc9a9818c8577489415d4f37802a00740444f338f0618d2715c5bf06b638ac4144f2f848a09043b9c04b20f91dbe01280170199182e3b9860b0edd28c63838a309e5719f43854f27802204e278dd0a1209e03e47ee4f1385b2013c16b4f0d804e00640654f098bce0e040c6483d8702) (ReplayFast.packedGroup 6 0x36441da8d9c99fb1f8c3ee805f1bc608f476b4cfb8c7a102c9a4400580a60d1c19a800499e71f8c1a3833d0fbe19ec44d82670e2900160028c93048933c6948889699cf28f4672ca3f101e2902671c7e30fc20e9c91b4c97a81e214a018c0310c72325a670c465076d02ae7498e8b1d1e02ac74f4cdb8a961ed2652cf1907fe365264ecda91dfe0fcc7724c959b023a3c1f98e8a991b32346ca8eed07e63b52646cc8d1b120ff47664c8d87de10246c64c798a06160a2a6c54d23d931de75980671d0d2bfe74980671dd12be63f187e103720e9432d863495d318fc286845d0765239e33286671d1d15ae7788ed907e636621ebc63d0c763b8a183c85309be418a036c4e30e86034463c806d191a3d72036cc7909c60344272806d060e0f5c7ab83fb0c063d6a183cc7909c6034403684e5060e3d5c1ebd259077307e47a9430798f2138c068874100da3d7c31c87170cca0ee47a581f900c63d4c2b586031eb61a3447c92cd07ae043c99885391e9e3d84183815a8ad701b463c84e5034231dc574828715790ee663c84e301a201b427283b903f23d4c1318acd18ee03ca1dccc7909c603443a0806d1ebe139412580f318ee2af457c827515fd01b603684e5273a138c068874107724e742b58311040a07e480f456b91ce0fc41fd856a91cf40f42038c948ad7180c82043b989c6034410283b903f240da1dcc3b903f240c21dcc6650c72139438b81f9203e01149918603259240cc087901480db13949ce84e301a21d0438b83b9119a01b42b58665040a3ff481680630c72180c814868d11f2239c9669023021e011c964901291cf23ec47c9239259a0f5c29c810f2662242c809902f11ce401a2b5c8cd040a4092036c06d193a0fec203856b207932760368c9507e2180c2b59040992b180c82448cd80da2332646c4e501250ee60368263077131e61088c789917219c7224c7989c61d0c0688c7903ee40d263dc657240131e627180d10e861d04272925918f12bfe57486b911ca2bfa63cc0b704224174802904b01fe080c106902b20760c44478904320be0fcc3f393bd15fd31de27180d10e8613947ae81a10c063d6c0fc8f5324b23d5c149828907f631da638c32524a10b0e1619154984f179c1bf8e770df221c47424c218db61d3258fc3690b8a4e82483c38910111dce167877291af12542a086110ada1dc497888d68aa3154441c48e3889e123a14ac5410ad9060e232803b120e238a01ac183184e1934324864f0d321efc3db87bd006a0a548ad8c9d18421024a238201163d30868a5944328750a563db87bf0d32193c324864d184e00d43de8c8d03063254204829507de10043398c21274a45f2610c7e7230a31c48bf42959bfa511a01ac295184200d45e44295852a309a0e2c03f038931c603792789843060c61380350c9a192432787bf0f6e1ef4418923526ba1b743f885c5052a0a2c6388c7b18fe31e42b483af235e45d415891268307309c01a86490c9e1a643db8ca5191634042c48831246a4d743f986dd1842336c67e8c7719f6049c0e180b30d6e42ec0c1902c99171ef43db87bf0d32193c324864d184e32946708821063a2f6491a935d0fe217146938c8b0386338a670c82119ce33949de8ce099cf20c45ec4ce3a2424454286911a99b334dc4188ce6994b309c01a8699103a2eea64ecf9f2256081c7e44c278f7a1edc3df86990c9e1a54324864d006a309c7e68c9d178e0c6c5da87a71026304264ecc9d0d321a545eb4c9d8f6e1efc3268c9d0f7a1edc3df86490d32193c34a864d006a309c7e68c8d0ce61f9c8bb83ef081245f49d28fba993b45e43de87b70f7e192434c864f0d2a193401a8c271f9a32341f784090f6e1efc34c867322fe4e947de4c95a2f21f9c8bb4c8da31e462a613c589106248d49ae87f30dba1fc42e28c271a2a341c66e8c8119fe34341d781c30ad2449a613cc95184e338c6948c8d1a3a0c7409381c3016642d40c19020992b325418e831b19e233643d3881919e5325664a8c9d1fb632942b48cec993b448488a850d050e327264ad175223644b40e18c9d075e3252896cced075e33a2652cca519e13f6e0e18ca50ad232727e6c695181d00d632486950f6e4fdc01a8c0f052e1edc324803527ee2a627d7cfb107de3eca7d2cfa507de3e8a7cac1210a650abe7c983ef1f2905de1f99126806b1ef43db87bf0d32193c34a86490c9a00d415781770126452c7cf8bd70a1a0fbc2048fdb163e3ef40f792591f5d3e7e3f38fcd225a081c8bc4177855e00d432686490d2a193c34c87bf0f6e1ef48ad914b02ee2fea58fc7e71f3d05de299812128922f5c54b8c030ace2c7c0d181a1167e2d6c2df835b02ee21748ff89e7176a1e9c608838114b22fc2a24c7a509ee14b42e08b1f102230422cfc59f0b2214b2157c7bf0d32193c32482aea88b170498b852ca3bf47548ef850d2349464e8c98afd098a2c1a8c9c4d3099a347258fcc09163d456e34c8092855f024c157511f97ca2dd40598b3ea22344447ce8fbb03de3eb2888d11f040e07ec888511fa23e07c48ad42af855e0834101911e855f3e741008fba806b1934324864f0d321efc3db9445055e00d40499446855f192432787bf0d6a0abc8a9c2971501134626884d715f100d601a912b22a6206c2048037263500d6103803522ee464c204881b2635)))) (q (q (ReplayFast.packedGroup 6 0x84c0fe8d89120a3a2a089c0451daa18f433580ab0b261684955852d1e461a3447d88f924724b3467f80651c52044c729425f91ae048c6568f191e5a048c76c825f1e521f8c3ef8cdb1e563a6a66dc1230e6a02ac3ee81f703ea366475e84370f8e34cc66cc7e71e61097e05587e30fba02d432a86e51dae374c22a82250076097c1db88a51982212474d84f5016e383212fc0ab0c8a3cc43e38ebd04be395c64a8e1a998302ac45092cd00ca07dc72b8c951b3132b646b866b01561f8c3ee8cad1e3e3b8431e8cc11e7202d432a86e51bb6115401d873900c20eda660c63d0cd602ac396868d11f24b340328e5f192a08446d040e79c223b7403180e6995b19ac05587e30fbe1c2c33e8cad11f207e4745863d197f1ce43464cbd83f23a2a656c0ab259a01940fc8e971c7e32541088d80992b011421b92c891af235c3908c94993b013c8894c958fbe1ff46084b0f9d82084c6ce4905808a10dc9c548d782463c6405587df0ffa241479888d71e5202d46e987291a6a10dc6cc81051645235e3fe871b11ad24163fe87c71d7a0cd419e87df073e1ca41cc8d1691af1f743ef87e71ac121d60ff8ea6824721d421a812311ae193c3f187e103721a6c34986350b360f3c2d0878f0aaa241429f85451ca607dc1068e9711023ae2482ca65052e25a246bc875086a048c32780ab0fc61f840dc86930c6a075c00c90dd11ae3b943df890491af0ab458787b70f7e235c451820d03ee3a1a46bc20d1d8e3ae472186450a1a235a587cb0f0a4e0c841068ec8961f07dc7554afd92ea1acc4b048a99dca017c2328de290eb2c3c327814901560d1c19e87dd0fbe3254454826910ea1f7c5ed86f504fa2bf264ac68f0c9e02ac3f187e10372265c31a4b0f8c9e052409180ab0fc61f843ee81b9161e1d1479c81f7041a3a8c76286770f8a18d47a287e7147d2c3e454856b83ee3a8a091c56b02461d1405a87e30fbe35b464a94250c9e02ac3f183470fc20cf40dc8da121b635c43498635161e006461690dd0642361419a92eb0e520d0264ac64f01560d1c19e87dd0fbe05244548da11b0209a41288875998232f44078cbe824715ac0918d9c8ad710e404941239b1219040918da51b12193c3f187e10b261f742d081b90ad636a433987bd0c6a14b46ca8ef30a1a29822b5cda51b12193c05587530ad635d4027913321ba0ab43c787df0f9e3bcc21a8cd902921ff46d0456b9b4a1bec28a88a7122e3bcc3b541239b1202ac92287c31aea36543db8da90a7e46d2055c3eb01564cbc2b5864f02460c4464687bd193a3254652814910ea336c6d08d371b3a32b43e18da49a6f1f8c3ee87450dc932b63fe8cac99b74cbc1f58123062232542b580ab191a329443a864f02921ef464e87e30fba0fcc77087fd19b63b8c69b86e51dba32b638d8cac9a6f1c5c3a28cad1db9336e99783eb02460c442b580ab0f863232656c7dd0fbe1f9c3478d60994b32941fc83f31da132966c883ed1b1121d699783eb02460c4464a80ab191a15ac32787c90f8606e43f087e30c6a0cd419e87dd10ea0e7c6528d851de60e645154c95a65e0fac0918311015615ac3278c8d0f7a32743f187e10fba1f7c0dc8d8d1d9a101477481491df21ff464a86770c6a1f0c43a8a7b1dfa1f9c77a4c95a65e0fac0918311015615ac6468d8d192a1f2466d4ca587e624161068eae824715ac1f5932f0156048c4298c8d0f7a166c2d084890c06160c2af87c9194a4b0448288a9195a325266dc1fb1d6532b60fb81f51b0932962b5932f01560fac0918853191a12243018335067a1f241cf864f0f860d0c16c81cf18d206ba244c5a50b261222091c5a50b26336c0918489891602d42444123a65e02ac66d8c8d0c06048c2b5804f21ba0d0c8999245195a0cd419e8ca499b7048c2b59133248a2be40a686730f9d32961cf81ae920b16942c989052112122c3a28490824715ac99780ab0b26168409185e124ae3232091c3350b260d0c2d08787024614c2482c347066a1b6c122456b920a4cbc055856b1b323bc41fe83f9194a1a263448f06920b02ac997890519b636341fd83f11b2a1a246c44cdb81564cbc482840b07fe104c76686891dd9241696c8d9107fe3ba2344c005211102ae1f580ab220a336a0edc347066a07340e98655048902ae0ed8f4b01563b64127cf4b0372196c6938e848157076c1f584110d121a2c10981ff0156496474540ab874e0f3c3f185a50692166c2c981b900a6422432d85e115f20c4442982251a4e4b2c156867b08aa140c0558e871d563a8c24693771d4e24143a9824e8d7f1a7c38c86be99b706e40ed8d890cb6220e6938d811e9607e46cc41db9a6e102c0dc81db1a4e0fac882861783f236020edcd37080e102c1f586590caa186431e83a1067a0d0c16f906500aa01e403d806f1af236046ca8d9d1b4a35c43338cf31b421a7c12b81db1b521f041848cda83b706cc3a982e90c2e220c0ed4d379e9634dc6cc83eb22093d2e0dc864f19c534de204840507d63c1c78c8d3707c637f49c18e8583ee3a6a6fec7c1067a0d0c92c83129a6f0fac1f189cd9d7a0cf41a189cd1a5307ec74d4cdb8fc21f7c33f8cda939b4e0c4e688b69a4f1f8c3f083a728051d962b787650d751ac6358800711e934564298523281d341e027811299ff0fc437d43b58fc61f7438b873b0e62) (ReplayFast.packedGroup 6 0xb141eb8ed90c9e1f843f18671016e3a2c0eb81f70ed308e46c4466b87ae3b6432780ab037219ac32f86710cee3b84745869f269919ae3f187e10c6a28dc34d8a528c6f34e468c8a450d2218d2162c3d71db2193c0188ed1015606e46fd84990c6e0b14458463780c61f8c3f087df21720f548138e8b0cbe3b84972870b09b71a6c51b42c5820612643f187e10fba1f7c45c890d09b60b1477086710c6a182652a881114ad0f5e0188ed1015619943048dfb0a1e22d447f80ab041e084439d8eaf1b124aac1eb868c8c1318dc75782130c1118de31b868700620f3c05587df0606362422081ff1d1601cc48080b71dca3b84322c7fd1a4918de0188ed1092e12647708dfb016e3a2c0ff860986063622287c06309324512005c7e10fba1e343e187b7055a3c0c78a850f0015181e3f187e10fba06e405a86551ba618d434886e4852b1f8c3f087dd0372193c31a86730d221b9402f41238c7a1914798410f80763382030c45d08be38c405a8db0806300c42b08123079e0184221810f1db2366414a92451cde256c71642958246043c76c80611b3200c40558f310a1a210445088a7259a49b487082951e6a395c4518e84821f018464a81230062158403087e10fba386c0878659248a12561678e6f0f19043e091803100c215841e784430cca386c31e80ab0fc2164c2d0852d021e195464e82111b4a35d428681f90df628e46c0923921ae23ec9c98da0821f00c42b085a10b2614b40918061079e110c055810f04223692087c10f07a708446ce410f8fba14343f38d2a80c300c409180ab008a182492292ab092a043c030820f1c41043e05581230062011430492452556125475781fd271a3a2a030c0ab024600c40228609248a19642b092ab092a1994737863d113a143c4509239259a23ec087868d0c0e0f4c03081f91d0d0f4e2b083cf0fc61f842cd87df0b421554764853f2662296c6a983d318ee4b943798ec48c0f02ac0918031008a1824922820f092b3b64716850f0f26395c2a084950c0e46d2005c53f0016124a304c0310ac2048c2c985a10a5a182476c8f310c6e1da472b46378a1a15841e7859b0b42050c2a0855717ed182601885610b42164c2968045015619941eb86091dc618dc08787931cc518de05588af2472242c71b8113041e3b1a304d07b0c1200c4055866503f23a2c28684948c1341ec3b481f91c7d10de29f8eaa80c3228c9cb820f1c8500c6018863700c2182421b80310246386a304c60301561f743ef86088c6f00c409189051e3118265ed8bd910222f5212fcd990d0234a2030c20f1d7100c601880610f8e097c3e08f4884bf0184018825f02463cd43328ee50f8e164c3ee87df0b42180c3048e390a6a14545ff8bfd10222fe2304c5711b521f1c1eb80ab193a0b348f88655044a017c396805f1dca1f9c34688fb0ade48e43049349271e22a212fc7c100c300c409183cf1e323c9433280610f763c8c2d085930a5a3b5478c863d0156097c71486fb247223ec65f425f9e3202ac3ee8c9d0caa3c7439687e71a66044c22140619e32097c6568ed50156164c2d08045255614b479180611c524e04166933680c31c5c31e806084bf1c5c76a8f190c7a02ac2c985a108864aac2968f23022638a4030c0610df5044e02282cd1e6e04f2018c123079e097c38b88d718f200c478c8113088500c663c88d704be1c5c3358123074602ac3e3843719b600c46cc8da50c7a1a3447d88f924724b3467f80651aea35e464e8d070a0621d2018c25f11ae31e466d866b024602ac3b58c9d059a18dc32a8cc11a6e23ec47c9239259a4d2403285031a0e04ec72d803102fa36d2660cc9d0caa18dc166803701563ca46608e5700ca22bc91c9349076e140c232813b02fa374a660c57f1a0d1dae46b8c7919b61f1c3358123015608447988e2d0c8a1d4c37d85151142229c966891700ca4dc472b853905a61dac15687e71e52195466081d31d36005400882fd02b9336e21b81231db232561088d8898f3235c12f87170cd6048c05585930b42336c3e38c791db23b8c1eb868d0ea623ec47c92f1259a01947238c951b124dc469785030a6a1dac64e86550fce3b7263cc7c70e2e19ac09180ab18f23254696863d19f6140c6838d351b4a34dc47c92cd1a6134de38b80ab0d1934c63358d309a6b140c31e87170cd6145434688f9259a35d4698d3711a5f14e49104cfb9a5a048c38b8c79192a1f1c33583a30156164c2d08875193a14d45e848758156186432a88d50d6221d46d246b18c7a1d4c34688fb24724bc467d936907661dac3588d9c9a5b048c38b8c79192a1f1c05585930b423cc46cc86450ea634b445389171a5e2f4429a8c9d0caa3ca43f3876a9a5f140c28a8d071c5934b632280ab0df64d2471685031a0d31e63c783cf0156166c3ee87df0b42157c63c8e570a8a180c6978d31102234b263cc59b01561e3c2d083cf0abe19ac31e868d11f623e491c92cd00ca34d43018c7919f534d60498d789a2f4c8c0324cdb84be1c5c0918f1911ae044c656c2111b29235e12f87170cd6048c1e780ab11ae32b478c8eb90c7a07f43468e9711f24b340328e5319b6084c4668d9499b71da42214cad995a048c482cebd1c3607d44828e9a995b235c12f87170cd6048c055863d041e1a3447c92cd1c36019464a8e4291af048c76c8ed51d5e)) (q (ReplayFast.packedGroup 6 0x2477480631e220154768813103963d2c78381ff275a3642098cf4b1e0e199c0d9863d07420e9c05587e30b4a1f841a4859b0b2606e49658c9d0c6a3c54713867b0ea61bec8fc8f0e80c700247748f4b1e0e1f843ee81b90cb249146938063021f1f1c24a40639d2607f475b405580123ba47a58f07091202ac02a8dcb02623c2c03181411e21018e7688465021e3adc3f387dd1a3e018c10984251b2104c63f187dd27c5043e768863d08ca043c91c88fb0fce018c3e08f150cc64cb2031c7631da2164c3ee85a11e0614b42868d3c80ab00247748f4b1e0e3b4405580b500964c2c78581d1055a19647888031059a389c396800a806300247748f4b03b63c1a005c63d0df60b4c91c861110a900260558031058a00240058f070cca18f40318f1100aa3c2c09881d71b964c2c0ed82cd1c4e33fc91c88fb2659075e0188489058a00240058f0700c63c4402a81311e16199405581d723e20b340edc20f1d6d075e31e810f247223ec2328f110b261f742d08e270a6a14546488d3d0d6a1a3202ac0ab016a1954108820f03f2364475b8e93008a4e5c64e81db1e2a01547134131844a0b14018800900163c1c31e80ab1e16075c787869f0e320a546e584650262043a14ac0090062002c783804b042207e46c8938d1d25075e00480311e160b140058f070c7a19940558211041e07e43988d911d6e3a4c9cb867d1e2a235468b8e4e828319640e888f1008a3adc047c2131b21018e108820f1b224aac75b400b80120b1401880ab0c9e018c9228e2700161f0c73740638062002405584890c9e018c0328f0f016a372c86d8e070fc61f7437287e10372023c33b80730a4e18d400c81d306420cd419e81d6811f00240188f110912193c03180651e1e1abc16280ab068e0cf42c987df0b423a4c134825103ea3adc8998e270a6a145466b8cb9140a1ff414a40638c9e002416280310fc60d1c3f0833d0b2616840dc80631e1e050431a86771d2609a412881f703ea364475b8303255644cc7038f111c4e14d4251808e828300240188f0b00c63c3c38f80191cda0d1c19a8245067a05043a68eb7073e0d02031c00900623c2c32780ab0fc60d1c3f08335067a06e43388635003239b403182450282075e75b839f07321a6c50c414180120b1401885930fba168489987731c4e14d4788851501cf1f9c53040638fc619c43ef870a80130b14018848901561f8c3f087df03720024031864f0ce2075c31a80191cda01943858347066a0914073845d010d039e07380b71d3e07dc42b8d9c81cf384424c84da80cb1f8c3ee873f0dc9018e162806308ba117c0328f29016a374a032c009058a018c22f87e30fc21f743ef84dd00ca02d432a83d71b5a4b9416e84990c11019600482c500c61374332845d02821c5c05580650932039a0a0c031091200f40a08f2880c700240188489079e02ac3ee8063007a142c7948123016e1cdc74d8d411a3a07d42208ebd25563362285c0630012050626e81238fc60d1c19e87df0e1603d433e826680c7002416280ab0e2e018c0a080b51ba6048c26e8dac80cb19940558e1100c219f4108820f1ae237dc9cb88d51c2e37ac9dd806489bb02dc0fc8211060636021ebc1f91b7505060188750824718f433293230a1d018e0188751058a1c5c031803b001202ac32a81410212048c70680b71d35048e1628031091202ac2c987dd0fbe16840fb81f51b323af49558c9d02463cc429a8e2d076e14544528d3f1a7a22e440884dc80c7018c24c80fd1375018670681f91be500261628031091202ac3f187dd037200241eb871700c23ce405a86550dda376c22f850b1e5a050633281408a171f84043868f2731021e34d8a3280c3002416280ab0c8211740308da100ba00dc1db88ab1086042c0434061858a117435783d7001200c4244874b0e2e02ac3f187e10372193c31b849900c10f5e0048031058a122405587e30fc206e401e8f3908ba0f5c796864f0e6e292468e86930c690f5e16280090062122401e8f3908ba0f3c05586870e5e34e468e8499088201861818e14801300c41628489092e19ac0048645007a3ca43918d390062122416283cf0cd6125c00480ab0c8a00f479487231a46110422f8dd70a160f5a01ec7e30fba4a1a004c03109120b141e7866b092e02ac3f187e10b261f742d081b90e2e1da405a86550dda0894004803d273228dc522844108be083c6df8c9d255614d40308ddf0a2a293a01ec2c5092e02d401884890fc61f7432a86ed044a00240558627007a117c107821103f236fc6b68dbb193a4aac022868100c2377c0e98de300ab0ab4668403d858a125c05a803109121f8c3ee86550dda0894004863d079e02ac68c8441007a0edc91c80548013374c0848008807b195405a803d007636c43038c9d041e36fa02ac4970cd202ac45783d500aa08e23b4c03109120b143a3866b892e02ac3f187e10372193c335863509b61cac529466b8c9e125c3f187dd0cee1a3c372864507af0d1c19e826907ad191622e871d1a710f5e74f872b04a2332a162c031091202ac3f187e10fba1f7c0dc8ed107ae3b6432782c51dba1b9439f8ee1092e136c31a86730d22191477242c587ae3b640188ed10fc61f7c16287170e3a509477042c580623b441628ee1092e0b147708669015619ac48888b507aa015402e8768858b) (q (ReplayFast.packedGroup 6 0x44140464087800e002c57c865f01563d2c33886770e6e021c087c4330125039e24c84971c29021e6c68da11b021a7c24b825126aa42e2005c6af0016001c57c868f010d02e60fb8e8e810f12c43a8400b801601fc35784b1000e2be4108824f0e6e02e42228086817319c433986770ad607dc2cd85a10aaa3a3c74b8497086e352a043c0070cb616942c985a10622214c2478e1b0ee6327443f4061993a14c2005c00700c2002c57c867d085e00f2032c72f0e3a3cb2030c0070016105c258842f00fe1abc57c865f211202ac1a38335048a1d2c39b821103ee3a6c3408e1b0ee63bc47988f2d1e6a0e8c02e863f092e1a7c3a983d514a24c3a005c00710a615f4003833510a614842f083430b4a1abc25883111cf20b648448135064a06ba004c19b034d001e00584b1000e01fc0048f4b00c21a0c03d9259249215ec2234061800e00247a5803d84223a12004c009007a3bc41088006807b001c0048ecd006e002c2588489015606e4327803d1dea190422e83b7114a240c0308225010e3be43998064810f1c749bb406180123b34005803d1dea11740038037015619041db88a10c9e0e843f187e10372326c73680190c6a19dc0db8e8f1dfa07ec1678eb2800f002c2588489001202ac3f187e10372001c3278f4b1d9a3634030803d1dea11740328ef90c6e0c0c02240658fc61f843388635010e292201ec0091e963b34327800b0962122405587e30fc21f7c0dc80b5007a01946e28ef908be021c31a86730d22278477f40618012001c7a5800b0962122438b8737007a3bd2003c009000e36340048ef120f60b12022c49d1bfd00363a88122800f06e40038045001a367432a80319a4e185a006c06f0172043c03080b901ce00c408787e31e7219ec31e800b0fbe44ec91c88fb048601bc055868d0cce003474f410f874e1f8c3f081b90caa349c31a867b03f23a8a073c3a70fc61f840dc8edd1dc2195433d8634817306e405c8edd0caa349c65e40b98156198400587230c7a1a3447d9239227601bc0dc8061016a195469383d680c3215c6eb4045800e0e9c00584b109121f8c1a387e1067a06e47948ed9016a19546e98d270c6a117c74d867b02123cb41348251159d001e01d8006801b06e4693865927061a0c924800d0b3616849a584d880631094882400780620e9c00580ab0fc61f840dc8d991b42362431c872f0cf60e8422e86350cb2369402293b911f623e491c891b222e2ba41d980071b2a1d9430a86170cf64e0c03d82e1249214e42a587991b5101166cc86670cc636046d4807b1202386a018c00b0076362422e83a11b32198431c871d0de21abc1d384b1091202ac1a3833d0fba0d0c2d080b903061d2c6628d6d1a8200c4134804b1c3601d49a589010136043c08f8da91b4a0b34358876719d100ee02293ac80631bc41a3833d04da144c662825300c1002e00480310076002c07381d71de1039e3278f4b1b1a10e40a4808d1df1002e01d80310016002405587e30fc2164c3ee85a10372044c7668ef10742190432781412266043c71285351dfa1bec28a88a1036e039c31a41b78cbe19c433986771df23bfc747869f0ea606cc41341418012083475941319d6619dc0fd8e8e822700ec0188f4b1db2044c75e81fb1d361a0c0988f4b0372349c32c8f3100f61a0c05588410a1a229c93691390ad9044e018800b1e9600ec0898f2d0d3e3b64320810f1e62050478c88410a1a22944538903122e1c6c3f386bb0d7a182c2328225055a4c2c6e941419e9602ac20e87c107c63cd472b8dfd27063a6c1748baa82633c6420e88ad1399044e01d8f4b1db200dc018800b0c820e9c05587e30fc2164c3ee87df0b4206e433d863503961c2c32c841d0e2e3cc42968f190a1a1f9c969890f1636229430a828912061af201dc0310422002c3968687001200ec089820f1d65044e0988e1a807700ec08981408077002c31c80090156363401d923911f61a3433188e7272e3bfa087c7e10fba1964922810e811b011437880ab068e166c19e88cd124602347478dff04e201ac12b8cb7159a066c06d8c3e8227166c2d08683270601ec9a582ff24d2492420e85588173092c12885131b0100ee0048ecd0156164c2d092ab1dfa1bec71281130ae214b2005c009015606dc7668ef50caa076c77882951b1a01140e982ad00763be4392820f1d664aac1668efd0016389205bc8e91bfd00ee14a8d8d2106089405a8dc50076076c77880ab0e8200f422a80b9114a212427a8dff016e0b160fc8e8e852b076c1088ef083b702d46e286550fc61f843ef81b90e8a076c6c6810503ee3a3c33b86351ca225944b889790de63be20edc0ab068e0cf4022843912be05247478ef904d2094435041b783723d2c0db8f290caa349c74d81f703af04c46cc41cba4b233ca0dbc1b90282349c32a925908420f4a0a0c1f904223604098c421220900c600481b91dd23d2c78380311e161954693805583f23a4a018c0550061018e1078f0680ab00247748f4b1e0e018c7888055044a3b4431e8d6701561f5c0988e93270601ec9a582e105fe393c78a87530cc6050478787310d1a23e448d87990a72150c8a18f03084a06d61088d908283198c3a9863d07421a7c38c85a7261a23ec47c88010ffe15bc91c88f512361afc35e81b5000e06dc3cc845908c61fa48b993688263) (ReplayFast.packedGroup 6 0x1a4c57c400d80c200c434380070bc200341678e1a80bb1ea42aa40558bc21e1c4294031800e017401880070bc20034167800515f20154429842b00ca4a5c74d406583f6366202ac0070bc21e1c00640318062001c2f0800d059e2be405580611b0a015475e8f4b0ce619dc21581311d9231dc429850309250186003805d885a024a02ac0070bc20034167865b0372361402e8eb31a4e015202ec00d000e17841678d850062196c1d280ab0fc61f8402e80611d92438424988b50a0623fc83181ff08fa3a1c58792e50b4e3b12030c00d000e1784167806115f100c600385e1001a1e1c00280070bc200341678eb910a610b42158d9504263c62006c00721120014006865b193a164c2d0853120c611fc23e8347066a0912006c005000e2be40068853085a10ac0188ebd1b3201946944031800e0034429842b085a001457c80311b0a07f46c080658d021f42018c00715f2001400688530856084c03087d0801b00140038af90bc20ab40558503001a10b421584150062361475e8eb91d8e3acc31d805d010e3b24030c68100ab07fc7434031800e0034215842d15f200c43408055042607f46c04055800e097c57c4031800e003421585e1000a4a2a006c0050faa001c04a80930a06001457c865f01563d2c33886730cee00346c28eb31d823ae47628ec91d0e0e8c34f90e1036622bc763863f0ea623d2006c343067a19cc33b830b001a166c2d085551b0236a46c68d9505ca14fc67a400d8cee19cc09881fb00ba3a5c2498eaa800b001c2f083350686001400684291a290036018800b001a3c1a018c005000e178419a8343085e053464b400d801600c40068f10806300140058eb7000e4c64047400d8d0e001400385e10cb60cd41a1876305b2148c96a8e1a800b002c00385e1059e00c4788800d15f200143408f150c761d4c3f183a50fc2196c9728f0f0cbe0ab405587210d1a23ec97887710a064b540da4031801a001c57c80050fc60e943f0865b25ca1784167865f055a014c0558c930852214c28180311e723d1431c87e70e5a1a34979860a8063001c214831108aa014c649800d15f20014340865f21120894055803100be1cb431c86bf1cba1a32018c0ab000e10a43ef87fd17b500360038af9000a19dc0058688800b002c0039089000a00343e48f06801b002c0039089000a0152005c007001a4cac018800715f2018400586810171002e00580070bc200c4343928b00c3002c00680070cb6164c2d092ab00c1002e2cd80070cb600342ae92d50b422be403286810aaa422442980310d0e418c3f183a50fc24b9466f873b00a6002c0338d51011a3c7c1078ec5255632747a285111c690236006800b092e02da033c067092e3bb477f85430f26392a005c59b000e196c006855d25aa168457c80650d021554844885300621a1c83187e3074a1f849728cdf0e76352c00580679df23d1c29f8f1e801700c4003865b001a157496a906315f2019434087e3074a1f84972859b0b42155439d908910a61a1c66f8d4b0fbe353c22a800b0156047c12581df19ee1e4467e810906010196003908910a600c4343906300ca337c39d865b001a157496a81f901723a3c74b8ea32556327424b8ea70226387a032c0070cb6003496a803100ca07e474b4065800e196c57c867900620194033808d193a02e2032c59b000e196c006855d25aa168457c86790aaa418c01886870016197c84480ab02460192033c0070cb6003496a80310d0e14440338123a5561f4a05cc1f9041e3a1a046c1f91c3d019e0fc8ea680cb019c79e86db00c9019e31d873b00ca1a3436d88f91dea3a7c02f92cd00ce4cc2043c75326624bd43b840658e7635440fc84371d1d00c6006800b000e2be432d9089074a166c2c985a1007600c421984311e523bc478c80b51ba6042403292ab193a3cc42988e2d20c6144436d8087011a19e479a85550a7e2c5a046ce9b068e0cf41348f2d0e56094466940879e323bc43f187e10b36168497286811e5a3cd42aa84970a7e350a032c00d000e00c421984311e3200ec77884b115f2178432d9089074a1f8c3f0859b0b423af40fa8e9b25ca1a047968f350aaa1cac24b853f1a96053c94590628063024c006c007001a00c4032824f000e2be47788677017101961088031800e003432d81b911063632006c03109621f8c00383a50fc2196c00692e515f21a0433b87df0e9e08447968f350e560232018c4b10fc6001c1d287e10cb600349728af90d0219dc6cc8da11b521cec24b874f0fbe0192006c00715f2196c0068031076a1cac6cc86711b4100c6006873b0e5615ac003812315f10036055800715f200340188087024719c47424087801607dc74f8ea3016a24646dd4031868e0cf46c08d990ce209a46d0849704a232dc3488cca801b084430b400b800e196c0dc800b010e003401881231b1900c60188d988247002c043800d1b32185c043800b001a366439780070d5e12c457c865b074a1f8c3f087df25ca1a043a58da11b52023624b80658ffa353a006c0650d5e021c2588303001901963578347010e12c419e80650e960234181826d01ce047e665827d1621023601d8ef9010e12c4357874b00ca001c32d85930b42023420d84311de23bb405b820f1d664aac64e8efd1c4a14c4089c5111a8902de003808d0836014c24e80b6811b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c863429581ee1c5c27541b3815e02cc4a580f712da174c2e585ab08ca116c0ba897103660a5440a8978852b174c2e583630b2a164c2c686270056008400c863107120e3c29389531df604fc15590bf0696076410c894e836703dc4b68163024e14544a885f90f0223ac790889882eb00ac00c86c30db204fc4a8812721a9041e00c85cf004e174c06687e501ee021c1d383a5208241241d88107147625b460487170d36208c82a893f0cca23f434641078b5617e41d280190b9e009c2e980cd2082373c0b185ab11d623b444c885f08b2415c3f690590a2a05d207bc295020e03da0cbc9c7267626e2098c3a9074a4f62092c5c50fba0ea41d581b281ef049407b85c502620ccc019923a82631f7409840f7832e05041628627074e008400c83a501ee0a7a129c02100324bdc01741978c5a189c09282530e16171404386050bda065c1698a3d146e2904519895d13a21bcc25b82ce85bb50f411f4243898612dc4b041fd91ca0692092c12504861f7c043862d0c3e0b7417081fd02621b9457e805685c318b430f82430bd618142e186e50b820b7409282af058a00641d2802712ea25944a28967019a258457e84b720a2477c40e80b30f8a255ca1f894a85bb021c1628243024a0b7415785eb0c5a187c00c80270c0a170c37280cd05c228dc51f8a33137e130c35980af20a10b8612182c505a60b7615787df0262189c30f869d0042006401384df019a00ba092c243055e1f7c04380210032009c51e8a5314e61f644e2835b12e20b7426f8131149203340b4921f015e04944ea42dd92e20abc4e28163010e28f42f583a700320e94013843f0c0a01fc2e085c314be292406680af0972190c81f904f208e218c433850510a216d4250810c855f059c2e3808c8487021c1578ce5010e0b1412182d3874e008400c83a501ed0abe04382c504860e9c1d28a3d055e10fa167c0db2149090e316861f04860b4c37242438c5a189c385802100320b3c098816902ce487c02b82d309d24bdc21c82dd12e229244ea89c5015e090c6d542dd80324bdc010921f15fa1c6c6ec8e1301f2367a167c2cf05a7137c67342cf859e294c52a880f14ad0b3e167862d0c4e1c2c1698a7314ee0b744098a2685bb29240108019004e06840d180ef13aa03344e280db015e36b2169c3a70042009c1698a7b149a1acc77a8f39094620747088a2f034203ba169c6f30e6a3ce2167c1fd0c5a189c385896512e225e457e86f31e710b161d283a7052a110c157c0210032022214ac087132d097e4098a3e84af17a42aa42538b8a49fa0d9c169036509464ea80d91415090e06d8a52845b08b452486b913d908b635986b513c907f626f895c83eb08140f6916a83df204451541d7870a4b5a0d9c5ed0b51065e0108027032d05de2a2901a810f021c1f58122810f021c0d9820302ed06ce1d283a7010e187c31381b31da6323401080191096075c1f981f722c9075e1d281f722bd05de0d98087074e0e940bb9130839726d440a89ac838b1e0409f41b5836a289c40c8a76836b20840fa41b3810e10241fe83a5074e053c7698c8d004200640fb820322ba22cc891414f99860ff420984092335021e0d987e5036a1c5c043861f005600641d281fd029e3f1412187450e8616244188fe71fd2074c09f86410d3e3e647bf822d0d7a242441981c504020ad47db87c51fd5053e0d983a7074a06d4043861f0032072c3a2814f1062074c3e282af04023eba0e5c3a7074a072c0c1c3ef07f63f1a0a7c183036607f40eb81b5010e189c30f83a7004200641d283ab0e8a20c43f881d30b1a0abc2aa814f0f7e149c7d781ef1f4907f63bf81fc836706cc0c189a8836726c40d9824f902226d20d9c1b3071202e41278567134d093e0da808704861d143a1943b0f6e488a0d9c3a71022207c51780b91442159c7e983d11439021e04381b284870e9c1d293d0842718b4313861f0c62299c52386b314d907f61d283ab26a107d640a8a2e836b060c1f581b509da06ca0edc5cf0fe906d61f581b483af505c531856514b902e62f780b8836b021c2768183874a0e9c6468183010e06d41f783fd1b0e04c20e5cfc1036f101c7ea41b58306021c1d283a7191a06d46c58130836b060c04383a5074e3234769813083070e941d38c8d030606cc098c3a9075604c20d9c3a7074a06cc7e28fd307da3f720d9c3a7074a06cc1fc8405233106ce1d383a523420fcc8db4183874e0e947698d92829f0e9c1d594208283170c9f641318c0217f42d44087810e0e9c1d28130826b102c717413182623f041fa8fc2826310041f78fd0810f1024043412380420064045411f86ba31c2089c0db1079041e1d3802100320e9427280f7811210fa05cc3a7075603da05bc12110f502ae25c8a52811f17fc046c7df0bd6482a043c3a7074a103c1fe919680cf17ac427406580823092031c2f910b1018635186a704d900c630c86230dd10036100918280171714921400780a6001408392a8800b002c00680051d6e018c006800b000e001475b8af90cee07d47494005800a002c0068f03000e17841568af90cb6422405585930b420b3c64e8f110a62389c831851100623c1c31d80611e1e1c940a787dd0fbe0c946ab8d5510263432030c67b0cfa19e47748aff010e3c52018c005000e1784167865b193a164c2d0853110a6) (ReplayFast.packedGroup 6 0x26046819d038a090c004808d049e1cfc055424f86c64fdc00485f5011a3a0c3e2875084870024098808d04864fac26684d31465090e1d3802100320e9434d8c3884270d741724009811a09440048993103226d2004c08d04a218b43138715042602343a093cb0b2a16341b193f70bea0bfc3ee83a70056008431883ab070a494493988310f761f1c15585550696057412e80088427071404641ef83de2044167897483df25e413e8a1282630234128862d0c4e187c00c81310e821c541098243011e25d414481ef13e1090e2c483a2842709443f28811011e25e430f8019051227d40f7c35f043231c40e982408263023409881c584a2041e12789b0815700841d38019074a02241ea8441132d023e0478a7b103e28ba047c81903dd0236728808f011a041c4d4408d811e12c472880ab0b860504019808c8157023c0e28a49015625c20e2c243148a133c4b2408f838a023c728845b0032009c24b82af076e032c10943b78b8a1254199923a838b116c728808f0c5a187c37381c5017210520e2c62d0c3e0714374422d8bae17e2109c7df0bd617fc316861f0dce0ea41d2920b0922015c1168a7313e21adc525408f9ca2023c1578458811f18b4313870f1ca200640138493019a117424c808f085226a2047c2131ca2023c22d4213892618b430f84990dca3944313870f004e0064066845d0912116c0108595243e015c1db82130112180c22644999ca2124c24b82530929125e22c8e50892b1714046445d84320e4c3ef862d0c3e00641af8245047e1abc372845d1546074a244c48912ae125440e8974892b394424a85c508b11256728845b076e10564d485eb08290ede72883b72531124e728845b08b20ea41d285c3011a01643018cba8913394422c8e5108b6294c010802712e217fc1db80ef076e02344ea80db0c06380a232c5ff076d118e002824088bf00141a38335048111761b1839e88b7394407b8459817226a2217c6b712b107162e786e6817309442fa83a7004200641d2842f072a0edc22c839704de067422d92e10b9e13ac4d689a71346266c4be81c50baa158c05c83d71872160a22dc251086f10dc4d64459885e17d40d785f304a20b4c21441c589960712214c429144e207c5394429903610a221ac35d1ded10be4cf89430bea260406d81ad08b209442fa842f09da009c01080ef020e2604015838904de056422d89a7131e176c4f3814710de47fc40d883711d626c421a92e10ac6268a22dc3890f4e0c8c186832f25d510d683885f9086a161483987210955116612889ac885f09444d68981020e24944a1842f086f206c4d8442f804e0084077802b1326267c1c4836301b609bc0ac89a725d641bc0a3898e820f094408384bf09ae2592216d4391e8110a64108a2a88430de420ec1470a9110563ef920b06760ccc40487b90fe90f968c984cb09a10f561d383a507aa4f741f883e387fe3f0a1ebc7bd226d0f561d383a5232e04d48dc43d3917e23ba1dbc169076d0c0e1ca826e801b0814006429fa3fe279a128c94304460944010802701de0a7c13e8988853f0e243828613060609ac48083311c9909462fa81ad044700ac01080270be620ec1ca935b24c10646316861f00560064318802703a60aac1a582230db2057a076c8690bf1027673b844b01be12d4498408785fe021c013862d0ef6088c04e80ed25fe0642076c8cb06de059c3ee82c101d906461b781670fba00ac31882ab01db0e6c1a5409d8042162400c85d311960224313928906de0e9c01583a525c2370c09e81850902390414f87c3087d021e17f85891196174c1b781670fba26a431686270c3e00ac01080190c621ba40ce8087030a02741e992e125d60aac0f5834b07120e6c04480ed0042189c316870d03d600ac0ab83a70f861edc2ad819112a2504c4a789530632455a0c8c29704a2275450b8a77141628540c88a6481db008401380ed0b3a0f544a7827f12e10f5614b825087a716241b785d3030a08f40b382dd07360f9216ecd7b073d021e17f85890c5a187c374802111960dbc0be808705ba24541d383a509d610fa16ec02b0a4a1f1c49d82dc810f0bfc465802b0032021c4ae89f9050a28f217fc8cb0b121b641b785d305fe061401083d524a20f5c1f1891507a50f8e465836f0ba60bfc0c2802b00320f8a1ebc02b00320f5c043c08707c714946e1813c87af25744ef827713f10f564658589004200643e380870112265c1e9c3a7074a10fc3a28ddc876f1f7c73243b58dae16221d9c36d0db21fca1d8c36d25890e8e3bd891e8263173c09843a19e82234428c434985563a921a0c5cb063f1b649e543038e0a09b2180c38904dd0bfe00c8027154a36f406742f986de0612172c31f21c50a861ae82a085c3173c75642d38fba059c2e9920a85430a8418f82d8859f09f450742c587060c2214ac69b0ea1071626b896083674994461885c82eb1e3c2ad413f8d722562083c9710982294a05cc5cb134600642e780270ba603342e5899300560e9408380b920821424283900d038a416205cc4f30032173c01385d3019a172c07b80af016625b44b4894b017225e409f846502ea20544b8413f810e25741b1862d0c4e0e948d0829512e21a6c36c8e3b24221c52083c9930ba6172c2e7802b00320e9408380af0166252c0d991a1052a25c4361813f12a2)) (q (ReplayFast.packedGroup 6 0x25fc2f686050b2615740dc89831342169609381c3200d164e91a877f08fa14ca2b7c017004a032c3bd876e85af18bc31089e9246a0db43744255889647ca0f3c017037a06e401280cd047d0506465800b0349000e00181411322079c90987df0fba09364d98813135d079e0a0899106e625ec1a98163053a079c014801705aa04dc0dd801f04aa26cc1ca839302ae25fc4c382d7134227a44d787d906e226940a389e710d620b412690e886e317bc91242d78376049c9c290bd2162269417487a5218109560a0899112f60a740f38255130e0e4440989af13d2268415d876326ca06a212ac14113220a044a0414192f60d4c14e81e70052007c1cf8371070e0e141c48157136625fc2f389870376250494181411aca0364438908d20d624f412a82e91005079e18c82d51315000e0b382d505ae26344c581bb0372079c00181bd003e0c6473481c31306215c12342d7867605a40dd801f005206fc2b742d5802e00a40df81b905ae0b543c381388b23059c3ee836f242515c62f593d68adf0c242b6d321061515ae1c28eda8abb25ec05689828a971b142a5925d0b1a166491d83310d59152e1968339247616443564525862e4ba2291c4b725b9148633a913c8a3b3d64a058f6d020a400228cc0b1015e306a287c50f09ae12fc547450f952e13045f8450b8bea142c8f08be48a1712fc2658bdc85a709b416982668a1313d475a4191a7060642283c1831f81140e1368ee7074913d600d8011019906ce0d9864289bb177425e83d10959136e110942c89b31e8c384943489a306d4404415189fe05442ac44c98f621ebc09244c39bea005496444ab8bb63592013c21904ce4844013823e894717ac48344a18bde201224ec5eb0b8a20240da925c874350ac73b423b8b72049c1d04237846e08ec1a544998ce61d740924497981225aa24ac7f50b1a1654404921305c9124e1b6853726ba48ec3668124836b19e491d86a30369122e3d388768913086490c832d0481120e03a926a88cb1a8c33d812488c71d5c28e878c88bb160434d87ca86870f04062848a866b0d0c3ee8335000a0b543c6445b81b6112c25c85f684b317a412c44598bb628d42fc444d809a2b141e686570ff1027e352809f08a5002600493b6886f002456a44298012368a20ac00918dd0f5600493a28257002409543b780123cca1d5c009259d038e00480e28753002451843a780121e0a1d2c00919050e8e0048c16867b002464242ff8012120a04dc00901350b96004860c85bb002443e42d38012435a167c00927310abe00489ca84bf00243d5425380124fba128c00927e5093e0048788848700249fc42238012493a0f7c00925d907ae00492e4839700243fb41b580124ab2092c0090c6900b6004802c820f0d7416e40f78bde1e9440240e5808e0f1a069c927061a078a05cc6771bcd023e0028347066a08fc1738122810f07b41018d8080b713dc2b9852c805f014c8448e73105d00ae33980350d39009e004865521ad008600480e5005d006600a9310801300644d480b90012023c0da802b035d006600c812501ee00242fd82d30349006607b80210032016c3ef85810116021c3018026810f0024520825f1431016e07b85ff0c0617ec905816900b500ae1b78db3005501162f58804804f0e9c1d280d2801301144d48107044610dc0e580090042009c077846f010e069a0e5c009039617cc95941cb820e01140e589a883230e1490c410780420064044861f020e0c940e982230c4e0d7c975824303d6505402289a904a2009c1cd81ef0fba0bfc55280cd0321041e111835f008a26a41288e831b7a041a121c22306be4bac0048627070a3262111c9850512250a100c92b040208140f69158828b1a6c3e9414182ca1f6c1c08e8882630e24911412984020002091c34708c5011607b85ff0089039e1fb84111f81011607b86030012068407b8021004e17ec077805b2416267c02280e71e1e128c703404580120e9c77c80451dd1016e07b8581004e00840778009074e048c09489d1146e016c4ae4129874e0e940948d8f028a361a069cca51dd236342028ecc811b4ff40004009801226a404681a31326034c00489a9011a0abc40989b481a7023400489a901ee26c42fd82d2811b00244d4808d07520e9406984e30b86050424586db1e19034e06981310486023400489a901ee18b430f8019004e033412985ff0bf6088c90586ed067a0cd43a887c9073d090e00489a90c0603da0cbc20303da08147d541318032009c0cb8a1b137a03344ab80af001226a450e84b90261088e010802f24160cd41a381c5800a08fa069c009135203dc2fd85ff011a008400c80270fba4cec90580d3005d065e00489a90032009c0668197038a04c412180091352088c0d24243949a272405789788447119407b41c5832e250c04681c5149a088c0d241c5801226a40e280f6832f065c4a18009135203dc4cd81c5899216044cb4197804e00640668009135202344098131032e25844a2897501664cec4a54197801226a404681971382292c056933b13c9065e00489a9011a02bc0588196826303dc30180f71b92372c2ff85fb24150026004907f001204c4121808c805700ac00c80270389090e128802b0032009c04781c586de174c6e18dbd13d204f473040aba6722962004c5f50012069c04682ff0389) (q (ReplayFast.packedGroup 6 0xeae00184d08753000c30443a7800611921d2c003099106d600181b4868f000c24942ff80061272172c00319c50b76001875a8257000c09542d580060eda167c0030755038e00180e2858b000c1d442af80060e9a12fc0030749094e00182fe84a3000c172424f80060b72126c003059d090e00182ae8447000c12f41e78006094a0e5c00304a106f6001824e8377000c12141b98006088a092c003039500ce0018124805b000c0164029a6c61fd200fc0530919005e2258346801336dc0d640038066000c28b801f10ae000c162835f27d21abc02c859100121a2436d85170c5e18a431080170c6600a497c819d0ad64d82014c1b90376009400182c503ae0d7c9f486af00b21644004868903ce067412640258a5207dc10190788013000c30a8003058a0d7c9f486af00b2164423d82d5034609f413f81e712dd000e4c886a1052600a40018009004a25dc4098972804b005c0de801f004a1f7c1c983d48053183401484968d431a84149827b12991a864fb827d12a91a7e2f49248849b09344b1894701be253228bc1bd03724df4162408b8a2e022c8b781f11fd9022e10581f31f59002604580088adb17a42bc884e892f125c34f881f0ad91a7e514882114e11a2634484968d1b0dac0d7460d8c1a288a344c68914f2205453846899036204453a42d5941a284440882d5140d19ae2c0884e85ab068c16a80028c2b0c94001403380662502306c60d0c2a28b2334d383280d071e1b180e283331d3c35187508143071c214407180e2028474040f18cb63272050c0f103320282333c7a105520c32332c5990b2e4afc3608eea89f3172c3bf92350da21b143fa87cb065e1a3c27c81248cc700d47a146618b76112c2c5465f8bda0692322c36f27f5057600a801102b9190e40c864190222f222e8c15f03d317840f4400d801a000219ac7e1066908de0028236868717441a1463f82d223ca0c1c3fd030504d620181348c3f001487344998b82187a0dfc1bf093109662b9825882a317c40a8447b86be494202dc5c100b50cf619c833c813f11ec04f463d8376349a31dc6cf140118e60028e668c6b00146be422786ae089a17ac38b05e9189e1b593448c23001471143478bba35a2163c005058d0cf61a3833c8c1317bc26488088b570aa43b044d189a24aca2d3c0910dc60324634924502bd164e10c92b48b2306f40df87df07120d2a2b7c7dd252910de1c9834a805306ec0de8028849b093406e80db139d09364ff80d913a500ce04587dd058a0db41269213006608ba126c437058a0db404581b9049a0e6c72a8c090ade0a144d5456f870a284440a8a08849b10dc162836d011606f40dc824d0db2091c2c4856e886f0b141b68609011610dc1c481ac886f0b141b68609011610da126c24d181110de2c881a6849b184451688151449048e1a9864281172c7c00140298726189a004c08b0af2000c00482d5065a022c4d7881304de26ca004c009011626bc0018321102626cc2f4801f00520c0c0ab85590ab6163c2d58122826f4f1c30240098116000c3d287bb026e29e42d3808b0bd2005c014884f001218d409c824c826f17a400b8029102604dc427800902720a1c12689f2801318bc31486210c66170402d861f09ca00221c7d28513b509360df81b917a5022e1cb81a5049a022c2f5838f003e00a42c9815d0651022e12683950c66000c3ef86210c5206fc0b48437011518de279823a8c6b0a1c4f7463183e63602304c1690c1118b62e7924c8c4f1c14134461f8bd215cc30246178f8244da30ac81114511846410881914e9183640f881914f105ce05681728c170d9c99f46098fbe0e54909422d898208b217cc5d305f1022e0458949051e25ba2b6c81b1449146e37c80df23f90e7638a874c85c7146c24242c5858a250216bd10d03f2451a162c289130500ce0de81bf06be4fa4019834a83cf0d7c00b81bd0372009417193e8824718bc314880905ae2012045c28d053227aa001c9410006022c409881d050226cc4d58571130d022e04589ae8007000c0dd8017003e06e44c881a307360e74044941505120a5c90989831356048c36d81e68007262c30481a303422504162898d00060a241af8982858b06ec00f8029037e0e0c2b682c48c13264414989408c0f1e4495245ab8b5618122dcc4e516310b160dd81bf058916ae314801f09ca49a22d3c81714e1164e00f8025107603c22aec29d1f1d0b5e1c9870e826f204c40e8a74819f17042be86048117033c2c08017003e022c09b86290af20f9c2be862126d600a409e81bb0372180c4c5899505ae049c4bd88cb0f8e1f0c10442d785ae15748648405218515761f983f921890b5e7bd8f7907da3df209bc0cf0afa2682067c13727620dbc2e28017005204f40d18185019e26442d5894084ab05942f28254819f005c012933b1b66033a09bc98b002e00a409b859305ae25ec4d0856f024e061c3ee801f004a25047a0885d23fe03bc4ce85a701b60db42ae8ff88b4f06f40df80db14b23794a0d42d78b8a1dfc29882d7262d164e4bd85a712810b5e2c982d68b4f00a400b81370b4e262a2dac4df0c09169e2b785c50c42005c2d382d7079a25fc4d089990bda049c0578605201206841d78991132a13942d5c29913550b5e2e28621002e1dfc29882d70a66165c1e484e50c09169e2b785c50ef6) (ReplayFast.packedGroup 6 0x22d627e855891670aac6bb44d389a613042668d18916308641b5816705ae484411f8185046e163c45787ad26b122be2af88af0ab113fe27f85f102a2157c457c57b115b496444d92188087030c02182f88ec313f43b048ab804613fc90148a989ae33a2425c0bd1095229e2668bdc914b086411f48a38982133468248a18b5a16bc62c489d849a117a3f4c70518e51e265af881116b91dc63b88b2510362c8a3b8c811102a2c82389d24b102220546074083825e1c4c54986c309f2020a389c8750bea09a40d38de10dee0e2409783630fba05a41d185f3226e035495c88590e261aac3c44269825e1fa437b85d3063e1dc4549406380c60b0c12182689107232c0e587c510ef1c0c3a7413d803a004409e425184a21c0409847e98fd21bdc0d18877152521f610c86268fd31fa409781158ba6045243bcc0910eb300c40a8c069067090c3a646f7825e1bdc43a933b10662a4a43acc0317860a64549486986da27a23b9c0db0bca044c37993388def1bdc60044f986da1b6427c83b28a971c142a593d70b1a184c3d1879d109a06f484046f78dee1dcc0d74859a6ba09423b9c12f1526174c2c483b10da21b145e188190ee60a3465182510c251dce2e983b10ee521562d78569075e17e41e98468909b0944a1a484b818600b2421c0dd06a606ca1d1d35d01aa210489b411590920e4c1b781670fba370c42188cb0b121dd43be8031058a0e8c94e81150556500417c484386de232c36e80e30eea210a424d35d068e14dc421c2c50f4650d2420c79d058904b627d812c8dbf1b7c36680328def1bdc4208d0f1ab2205c6ad48418dee210441088191ab9210668888151a251bde0d681af1b6e04ba291c5d701ba1bdc291483385260a2463e47738ee620ca41ad217055520ce635828118f905e61a98178905f1f3c01587d4904f08641af922d047e195464e85e10a65208e27a92ee9003485c9af47ff89c635fa3fbc5db0fed1fe670c886a8fef175c62d47ed8bc212423ebce6b1c891d9640d8c08825f04bc60240ab8de2036c2f280aa825f1d94549812f102620746038c030ae20a045c442c38fc24a32123c3930fbe086463480c906d6059c16182470c3a2c1402781d28587059c1b580c918d20d2c16182468e3b1c749b5479989ca1e62097c76515262f0c09787d70fda068c2b881a11676301c5ab8bed022621ac42f882913b602a424e8b708fdb0a5c60147d7825e2f0c3b28a9317c21f5c0d18b3b06b615c460381a116ae0e043f647d797c22f0c3b28a9318061acc0d18b3b015e16ec5f68a0319162302097cbc30eca1fa45c48a930fae06845ab80d903462cec3f88c07107a21ac42f89db16e21dbc09747f189c617ac95b84a300ce1c0495c87bd03761d423ebca931712068c59d8be10fae0d6c1be87ed9b722fb23f4cc0317120a1454947d783422d5a0acd39f02b11cce3a886af049e1cca097c4e30342170c1af812f1c9a128c3e08066825f03cc1af86db0f621d343a8815b0ce21c541f081e501261aac8fb807d0a3a090406380c1224a214c097802c8fa3160473e47b186be4baa2dbc5b70ece4a7a3d7c11f06be1b6c10c849d22821d423d5c4e5052919f606b85c10afa099c136852d0cfa1bfc16a4503872205a436d83650432275c7398b0508be031c1218d630a051e9e2e184df0f33160493f47838db603246bf476b887a19fc56044d1877a15fc2684769819237023b2c76518010bb614e82ec8ecb1d94602876b0f0620ec3b4478b8e062b023c4cd77060a494c1554783980a204460347658eca06b23b9c28d19611d9660087650ed230123b2c765034e0d84549876b180e4bac6cd877185122dc23b7c6db25751dae0418a928ecb1d9460047699036300a3b2c81118091d6e12682a68ea7174c18f472f8bca1cba399d14d0fd51cbe37b80df1cee497c291472d8bb21c8e25a8721889639dc06f86f912611c7600a85008e3715f442747138cf24d1c418470f84320e4c3828613243207843ae8681049a4842096c12d1dd51afe33f86be8e1b195c1e246fb8d2e1d42360c6d127ed0a863c382a08d7f49242a98075065116ae3e686950b5600ca35ec2d50f9a1a5486c80328d771f74756883106d21e042c7858d0da21b1424a8251066e1d84402870103790ede91a8575076e1b4436286b18f521e7c01946a580624d1a344c6fd0a9519162f881e703350ea61d283a909420e4c33d870e818b0dbc322884d0d120be205fc0bf018a00b2350caa503591916028871326fe1912344cac50c8914ae38080f6875717cc1d5444d86de174c22682f900a214ac1e686530c890bc60ec82f08cbf1e2c0484547906a151a319c775048518be1f0926b0c3200441e4462980f249a2310c5c10c0a165c3bf9235288a421c29846158022419217fc39305fd18362e286048c13197c30245b58b8616d22c8c59101ba036462e45919996036c62042d782fa4b7c09e41f583ea0b5a2b5c235058d14a612f819a8a2f2c2425a8b12854f086419782a704824844025802c89f3086479744d18d36138422341398896063c435886f117a214441b8467021a0fcc2534049809249d409c44c988fa4eaa24ec6db24590eae1c483630b9e0eaa24bc32525c204ea249c5430a7e43b2232d0ed21e214fc87743d5972e2ccc0938bd0838f1d4c57240038006071a1dbc00309f1)))) (q (q (ReplayFast.packedGroup 6 0x125c08886df21a643443fe8a9a8eb32c5473b8ab68d0b17d40d385a70eb61d64342881516221cb4583475b9566205455b475995b2205456e468596462c5455b872f161519be53f872f151d19a663480c9125515d610c8e59043224a4479452f8b920f0c29741e583ca4ca433b87488abf1be40d9455792a648ca277c45f06be290c1cf44d387060b0a213c17d257907760ee842700420d2a11ac21906be08d204cc0590132127e357866e884f0aa40ef875a87cb1634993423da12603fc7da40719fbe03fc851400d8c820d7c2fa8301001a01c410c811f070a11ec97581a702d217c42d081910f82078c23781d7106a066c38188d483c721e4457419186be0864975811f070a05a42d085f102a2078c43c8191115e1dbc1678235a45a23f412041e38be20e140eb86690335064643c81910aad05461af8219023e0e140b485a10be20c044a68879115e155c3d48c2d242a127c48c8241002a074a038c00d0c820d7c2fa8e8300e215ec320800d0aea134c3bd835f06460c9411587c7092e1b7c3e4858f0b1a0ecc3f981510a26157c0f1415187ca17d42778093011a08f449f8085179a0f5473d8b3280e30034320835f0bea3a0c269935d0c820d7c19286df00e20c7c36c83b30b1e163479787750f8a155410e80330cf61d22038c64106be134c36f92eb07d20c943bd85f5118213ac03887c50fea163c2c688e70aaa442421388790a3a449404640718c820d7c26986df064a4d743ee92eb0f961dd40a880f324a6481c0b483870eb201c46bb856f0ab600cc1ef81ee82a3134c320835f0dbe1f2c3ba830101ea1dec2fa84eb11824bac1f4832526ba00340d3864106be05a41c381510eb235dc2b780330d0a0f64049851d046a02324a9cbb9174e4ba45ff46df8f3e1b7a08cc0d9023124964a980d91249254e63080dd1889248e011801524a61912315c45f0e921c54315861b123115661af81690be20e1c491894f0ab1235e707931311ad1b7e3d487bb0dbd254621e8445008e504236fc6df0fe5253e8848554920b1b3c482494d82aa20d2487c21906be4c0c916405d80ba30b2479c239047d168e2d185a08323226c0c848cd8c3a21f6312869c80c30e1410c835f245a249c03086e4905707e48ec872523b907e638f873123b5046606d8ccc808705ac938400d8c8207e4970877b1196174c226858911e61dd41a386cd001a15ec34983d90886010c2ad400d8c8207e42e988cb0b121dec6de835f0bea13bc1f281190f8e1f0c1cf83390c4e08f400641198c8207e41af92eb11961dd4479858926ba1dec6e18dbd033a059c43e8219070a0b4c2b785a1055620ac08c855890fb024c1f285f509de0fa448792e3011907e63208941033a1ec40fc857b0d36134c08f894d10f2233416787cb0ab6239c43e83db25dd23361c2821906be48b412080c312524bbc03a88cc929b0e1410c835f1d6a11bc0088e5907b611144668d6a89a7134c320494b8b6216bc5f348b18e9e066438a459f81b203745a941f98c820c040fc811f129507e6320835f03f24944269c301129507e632089410f6206742fa809303f215d4099859f09ce134c079838510f222b42ad82cf0fdb1efc3a8459f826617340648c690ed21fb492280f10b3d134e2e6857509ee139c28e817d0a5e4cd473f41f98c8225043d8819d02ce0c044a5859311621c0c26985f509ce190404987b1060225343e489430ea202149d58fdf07c607e492c8fa6929b190418084d30bea139c049894d04c64e0c46a851d0ab642dc4a187bf07c525361c2821906be075c0468879252222b400292fd0ab503b62ed80ed09550ee61dc8f5c929709f44a34949976e20445dc4947972225164088b8e92872f6c4088bd8928319041808712906b0e141af846f03ae20d490b92151d9607aa41ac38504323ad4237801d106924fe7d381f91fbd24ee1ef857b0d2650342ad492b847e249c64e49299cb2215a493c2450caa08fa458c38504320d7c23781e110f24a4445882d7198d16862d0927d0695249606d8cce924713f493e8d770065247e5c68b91168e2e143b98b8292331ac49ac8d76922f024c046490f81864ecc28e490d902a33ba320c90f12321902421c6f9108510b62d9856908591906364907f121a245c320816f2461246e20984071f85245e4878917123336f483f49179032207c4868c1286e30b541b8460f8896037c307490f921e24349134911902a2f2a487c81910423044486c5f512170c0c0d648ff921623fc62b490b81b6037461e4909887a011c22249078e9e1d34347824c920b0d94904455f80ee157a481cb0b096a2c52480c67f0ce611121b8c5750f4a1f2c34d83708943175c22584b5094d0dc62ba84f70bde1e941b884a1240a155247fc0d9195d23f602592f88ba3031c2e848fb82d63a5247cc32d047d0c5e18b855c8223044454844bf91f212fc25a8b0691f32c442658b0291672b2c73b8aec886f1f7c10c84368c5718ac45993148c571894315931491eb0a0414c8b8c91e7174c3d483468087010c3c948f18556189429348ef92522a32473c58f20cd235e1e684428d9f1b84367803280fb024c03e47eda5c61fb2468c4510371233686e85e10885230626b84c1099a34e2168c7cb05a21f4a1f1d3dd026a0f8c8cb4699864e1f52349c6930d3200ca45cc4c1099a34ea294c3910a51) (ReplayFast.packedGroup 6 0xe048ff89351e1220f40a180d708de075c378938302ea200a400c84316511ece5ba8887167d13f627e8d208e8b3d045b743a5956e2064558422ba5c20d8c11542338bea498c119422b834e49442e985890396220c11586d10e8a1ea41d284e68d23206454e45a5a5264baa1f4c7030d21018e10c88a5284e249c0028062835323ec016404b80960c040d4421791a60aea025c04b1706012c10b837f972220545c6421780962e440d482170f664b8402585d9001a0dfc5418b61170e02c42d2819d0b12072c35786d10d1e1ea442a83e9170116969708b8716f62d841b180d102762cac85785a486ff12d42668ad0842f251c025c04b0b5a16bc0d4821725c22f7a10bc94b009706a4180804b06fe09dc10b437f80962a6a119ccab0dca32a210bc00d16f102061ac86b90fb2221c059885d10c638ac04088850465029625a9438813b176c04e404b902a012c5f2804b035220043d988a3014a085c0ce8b50842f06a402588010f66228c432821706fe1f6c5468bad17322cd414e835109fd02960068b6b02ca2a345d68b99014a2b7a451c1a925fe2002432c00d16d52006025872390222f9a27fc16310ca4f7a052c0a510d5012e025800d102a2a5c262c27716e9012e27f872303961ea434785890da206a4970819d00960fa62bd87ad074b0f6446b855a809713fc39181cb0f521a3c2c486d1001a06a46e1804b06c2174c0ce85d90bea139c1d28001098a4bfc1f487d30ac217e447591ff038620021f4c22b07d21a12262c5d9098a22e2391c4ff03520674391484396c62dbc4518b68898b13142668abc89ff06a445787b3001a4f042f884ff14fa09dc59444ff801a17640b18843110e217442f8867126a230c47684ff118309dc547484396da2d8c4218a8091732db43908b448a2f133428b48af902200345bb82771531228e262842c8e47176440887fb17e61c8c3c440a586fe1f6c9ba40a386c61f742f8838702d213dc46f85cb24761fd42d486c508a6028c052815523a113fe2ec87db089612d42c585f909e2158427f47ad8f5a0c8c0a248358daa2b4a400cb9b1cee2d223d9c3630f0220c43618435064a0cdc534476597b60ebc5ff46918d221d3a28cc519155602cc564475b86fe2d1a39bcbf5172239dc5af46698996133454b4559924a1562330c36b0cd106463ec8660809f013c0c841f98e6e07e208ac54b02290946311825089f31b0c27c46e58e2e1d92041c00d010515a620d933288c7195c23142bb8b6617e20d4c56903520aec5e684bb17b915a60d482bb074b131425a8bce85770aec5ee82bb035213040068abe85770e940d484cd096a15a40d484b5074a20642bd850b17ea0edc35d869b0a561e943d98beb1736072c3e587d3175e0a7459b8763062a0aea320c8190b4322e44814569903e2c4a1b8c37101ed0e960d48151914605420eac4b5099634220d4c3a50ad2207c5c7856910320e945c8856910420e940ea85f503522e322b4cb7f074b07541d28819103e15a46098569103e17bc5ae8be70f4a183c5f94569904220642b48b5f103220846088be917ea39dc435885f0b4236f437245a1903219045a1888716f115a62d0826f065a27a43d285db0f6617bc3ad852b0d76072c61488010bf215a45ef860f17d515a62b08569106a2ebc5cd8b37179e149434d92d0906b39dc307886b166a3e5c5cc480191d623b48ff885f1cee2fac5cd8f41166d1d6e3d285ef17ca183c5f845a18bea06a45ad43a583aa0e921b8c52b0dfa0dc21d2cbbd169a0e943218bcb0bde1e942d043a5969a2ef41d28bcb0e5a2efa1d2cb4d2532232c2c48651074a2f1c397c72f177d0e962f78689074a16863078bbe835314ac0e581a8897f16bc2d68bde83ab12fc40f881903aa12fc2d08819172212fc40c85a10c821b9654d864584ee2de2315cb61110e2caa2d0cdb720fd13fe1bf86f9100612943c79394897f2dfc0068aba83cf09dc5b341e39032207c0eac3031825002600481ae8323064465a829118c5064614282771901054657584b515d9026e71987850065013e14c892f051a31b2025c1d5009e012c17c400d8c820d7c975800d0c8212fc2fa83850136164c24e81a7018e03042f881e70c8a14a41af8385073e06443e084fe813717d432084bf001a06c41af8385073e086418083250b4219a40d381511299003625f809b0c82047c27c800d0fd2157204dc64106be4bac32084bf0bea06c41af8385073e086418083250b4220d40a8929126de18ac487809b242a485c35182ab0ade1b920a8c3850be205443e081e283bb08640ee46dfa6da3ad2315c38504320d7c916845f1002078224fc059093e509a2accadd156e037c58a44bf8ab2190418084bf068200342ae45598ab2190425f85f50eb600341af84350d860c9419c83871d064ad4315881115b62ad4584872d162518ae0068a9a8ab317d42ac81a7001a12fc32087530eb6157654c8811153515662fa81b10c8212fc1af8387073e06742f892eb1246157434d86950f7e1f2434785588abb19041af84bf25d60e7c18a875b0bea15743bd831f0db20ecc36f858f0ea218ac3e3855507b2139a2aec00d0eb615744088a988abb2c945738b1d15c2157455547598eb22b723adc3010c811a16a118000897f0034320835f0bea0c0407a894125c21dec34284eb097e0e1c0ce839f086a)) (q (ReplayFast.packedGroup 6 0x120c21c409f853e00dc0ef84c701560db44f485c50a6e48ec36686930b0211341a387f5013e0d3c4a883dd1d39027e10c85c50a6e0db491d86cd0d2616044f4844d033e0d1c0b387f50ca21f742fe8627013e16a4267844322163cdc28086b10ab5133e33d83dd0d064bbc13544c786da27a4263852d0d660ebc1b689e9089a17141a384e90e521ce48d386712345131e26384cf15151b161d78bc083bf00dc0ef80aa8a0f4f9c0a785068d672f0440b8bfe83bf06940b485c50a6e0d1c1b689e9163e48ec36687f50ca21f7410c83910ade0e4410c85ed02d20b4c074819308a616a408e82ab0a02088c0ef85790ab619ec90c468996622f040938b948a5b2eec40b8bda887319ec215d25904d50d3e2238675087d0a7e01b836d05fe02ae0558b7f11ea2a0a055c283050a2a2201bc03700b7302454a403781560d3c02d803717ca2dac4078be90346122c1808b35175a2f8454689db0342217414f8b50806f02ac02d86eb069e00dc5ba8a9703461ecc43188bf0a5900de407803715360a445bc403789461acc0d1806101a21cf439c905120ba180c274843920ae0fac2158f5f208a00dc98d87b720c101860308469816202bc594406194fa02cc540405b869e016c03082f783422d42030c187151a2f944078be905ee0a145c1405b8346016c2ab805b152e0d3c59f8e4510ba47fc1af846918222b7c41e8b8d01ae0e1410c806125d61422234c18708d1155e0d08b5a88d30bdc2ab8b8c80b70d3c40781a300b611a434446c183422d7a344c66903420a145a34669834229fa234c1a105ee2d7a02dc05b0c8211a41428b2b1c8a122c180885d16fa0a7c5c4446984fe2a0a02dc1870d660d7c17b8a9b1686133c722811f25d602bc42e8863174e2ee471591ff117e1d9c4f3876308d22ffc60383ad00b519065c8828515350bde0d1847b093e08641c2835f0fbe4adc25184370e0e1c2417b875d0066249c27a88231d690d3e1a78c13181e2f9c54c81a116ba1dcc5f9434f981e2a641a7857b85222dda1a7cbe71532133c1a78519850a2e3a282c1a116b90d3e1af8a99256e1bc425187df17ce11ec10c81a1093e0bdc5f98b5d069e2eda055c505256215ec0558bbd178e16ec3598a890a322d340cf8b311c8a02bc2d0c863117e280c5df45199512133c2458ba90a324f545df86f1069f112c75d85e501b624c2055c81d01560d3c5ad452d943e2fc21a7c19f167e2f9454b834f10c622fc43383031806035447a819f167e2f9405781630b762fc4982844b0bba064423384f109e60eb45fd85c10afa0abc29640ab89162ed41b98be5152e02ac47a457b9792303c14c8a988aaf39dc5f840aba7aa02ac5f845198e5e2dfa28bc7a50089141627f8bcb1822207460944ff89fe203c40b8bc889ff2f1c4098c0e89971a5401942c38d120ec41d9935d10b2163416143a381aa44dc33c85f306c61f741c381691bc2089c42c83a3268e08746bb93f725020c12178c89505e112d62fa8008830b1df4360412b8256061224ad2e705b502f61c6836b02d2086405e43b790e224f499e404f809e2bca161c775100a1c0401942a78e1e10da115c5890ba6490c32882510395089e1b287df0f0220c49ae86cd0929078e1b28219038a18fa0eec33f06620b620ead3f5067902f605e82c30daa09341218dee817b08641c6836b02ce4844120845f017a07741a5826701d60a9a0a8d2e119d9028e2ea85d71a99012e02580a302a22ef440c93db17d105460a880a317ca0c0440a8be882a3012c3f480a317d220445f384f916d60a2454640a38146078c0a8804b27b6132c25a81d51032353a0a8c1e30146012c3f4864102a1078e051850b009608ac00680a3099a1fa40ce81e306c64944970822683c71fa42d088110a2d028e11580a303c60c0c114c22910422442114cc1110322f1a0f1c0a3009608ac00683910cd20674180813f25c2061c0f188150d6e48bc4ac8bf483c717d427580d10b5e2fc4608911f167e1ecc5fd85d708961f6c6e3885d10c6217c114413f96ea20545bc40a3801a012c3f480a3027e2a6c5bc828d179504fe05188190456012c3f4813f076e2f04544800d16ce02c42ec85f5035e162446585d306de072c22686af0d8a1dd4381868f0f5221545dd857b07b224ec74e8442827f190c0f18bca8147003402587e904560e440c38397033a034409f80a306c60e7c18a822709fe2fd45bc8b430a32175c4ac88870d5e218c42f93f7117e23b43b1880b05761d942b087ad023e155a27fc363073e176408f8497215e0a245948b6316de200405781270d36228a114c899117e23b440585050575089e18a8a81153629f454887db25fe047c5438a8506f60a74113413f833a00343f4811f110a15741148bf516f22d0c09f8c12845316bc3ed881116ee2fcc5a08ba5176e25641ab837b053a08a427f48a58de21bfc40182d525b5228e8038205201d028e3ee85f102d2172c05193cb0d8a22aa442c32325d6220e1978dd48cd309bc389422b80964f6c1158a9b001a0a245bc422b801a17d440c881504561c4c3348b75178e0d8c7248ba3215e070c98f422b8bea06b4006804b0bea16941158811153221961448b76904f0c94191835f070a509c452922d121e209c11b80150eee0aaa421c357175e2e6c5f5829d024e4f223a2cb7716522d8c970874482eb) (q (ReplayFast.packedGroup 6 0xd6c2f1855e80db179c1c0806d0b760a0c18e87d7166e1134390431d89722caa178c35b1b710a0e2f381650fb62a0c8ca8a8f150e20f42258c270df221bc439858b0f1e1e4441b84f1025e12bc2f48579272902060d0933b01020a0c923866916be2d1c5a9835b256e0c042cf86f1074204ba040c1a30f62068499d806d01020bc4722885d23fe12dc39b8d1b060204ba178c7b103422a0c5478a9b150e39dc251943f060221b43c78315258e0bc217bcbb70f223012141d33b0a0902065958b43166e113495b844b0bca0dba036ca9904fa2e3a02dc017006200a40d18283069a016c5b58a8d166a2f9c4ed885d23fe2f7408982f680b70a0c02d811f034601b45948a81063a2d8c1c083531b722db2036c05b03460d34141811f070a0e5c1b6888710c622fc036866903422d7450f8b5280db221c433893310c622fc42e893523fe0d5c2de816300c203442f38381107a035c1d78db917e62e6c35c92af253e02045f58763042a15f4136870300da229428e88c928890ebe49985bd02c62a645428a8f0d724abc94f844b03222a443b1846d09e217042be938886db29f45a08b37143e22ec8ff8113113d0d3602d811f03460d8c97088e500164bfc92886af0da21d8c3ba87c5062a090c3a784b106da0d3459a8b9917be4ba45d6434d80c20d321b6cb2916c62dbc9748b64869b0d342de888710c6218445f888d08d6112c421434d851229f2141c05b034615c45f48a9b16f20db40d185711686047c1b192e100164bfc9288763062a254a02dc34d0346016c1d78381050612945c78b2b150612e61ad8db9170912961398b2915021f5c5bb42838fca2c7c1418b6105122a0a141c2730e8a39ac540405b8506122c02d434d96d62e0c13b8a8c863b06845a2405b875e068c1a6806100b60c74414885d23fe12dc73b84a516d912de5c28b7d1d762a0a252ce771181016e594805b1655119e25b8a98889b113453e43af83422d145a3827714fd0d36092828396f20a0c5c8431d953204365c7803784ee2dda00bc03100520a1c99d80370ae208642968bbd17922f2c3ec85bb1512005c5a685ed033e0e445988bbf02c602bc722844b0bc612e442e8863113224d446188bf09e2280c357810d17520c74378921904da1d243478c14863b0dec2f184a5267a200c1e786f70f1e15e42aa410d9512067c59880af177e12e4225933b179216ec7228863117e119c1d68a030d5e21740b185711796178c3ec889909e221441c88219063a13945dd83af010a2f0433e810c863b12cc3a687510dfe090c34d822305522eec85986c4802f14b45de8a890ae22f2c1c08017069a0dac5988db9177d005e2b8852d17960e042f38165177a2a2499d8bc90b761f645df844b0972036c52c886b10de222441b84f124ca129c37883cf0b722eec09c8017063914b6296881326760a4c54c452d8ae20a4c54d431d81521bdc90885e90af20b3c2aa431b86360c745c945098b8214c21dbc3b713cd00de01b8bbd04f62e0a259c6950daa1d4201bc03100520a1c99d84b316fe2f245448037169a2efc2848bcb1d9e231442f8e45113d14265bf8a8901ba067c06a830316621bc437b835b074317740d9403795124cec5e4837d01b22efc22584b90bca29641d0886b0de21be442f8bcb1c8a17ac245925d16622ea42e380370f32209211dc767047512de25c8bf2896709ec1498a82806f112c2598036889b12e459b436f8de20e82143c28716ce0a24544436d98262d0c5fa88872456287a169c81315310a1e14382931501077e0ef83e0854f0a74303428384ee2a6a02dc27714f900de30789c30f4a1bda018c02917c600c401b805b070a086404f8c0b0b762a541418bef033a1ec459e82359c8a02bc43188bf14061abc91682350a110a0e0148031006e016c5f18a951c3a127c10c838516b20a0c60683810bce2fbc52c80db10de20dc93286f108de0784059428386be0a9a04fc219070a0d7c18f86d9076616542778f2e80b72e2c13e8a94806f2dcc1448a94806300a45e28031006e13e46538e99181500de5e2828716e500c65e28b8b05022a52014c05b006e027c018802903460a0c5f28b3f171a049460885bd11ca1abc0d08b5b152e2b7c057886b117a0db2141c1a3006200a40928b1f25c20a0c5c18be9166a2a345cc8bdf1e8221748ff8adf05ed0a0e0188029024a06841418285123d0a0e3378a828053002c472865106c617143ee8385043211ec24f856f005206840d182c105a6208c059d36f121d00c60188b7517ca23943578a970162068c59f87b30b7a1132018c8e50016194437486a30062068c0598b6b04f22e0a059cb1f25c204ec09280d100c202cc5b08b7916522d8c5b786f5024e4042059c279016500c647280310016194437486a30d4e0e1497f8c2c813f00dc04f8283051f2dd41478bc685ff2dd4147c28d152d0a0e17f828316fe09e45b3428385fe0a3c1418b6081671adc5c28b2b016618aa17fc34f177a2d9c35b8a8901620bfc59885bd0b42221a17fc34f15122ef41b7819f05fe2d345e58773177d0d3e1478299150102ce43185bd0166112c25b91f4813f0d3c04f84cf978e09ec5c644c7810a2f6a04fc34f013e2ef41418b82869f0d3c5e38293152d113643188bf06db280c5f8434f806e0db417f809f177a205c5f4429fa346474c2048fde83bf) (ReplayFast.packedGroup 6 0x2962b180a48dfb060c5d140a58b66029231bcba310362e920c8c5630c6d037e2ea80df03210e8618c83a08df72d0c5938b2f1656146c59b46f596f220445bb46eb92921e241138319054e0e845c844cb8376132a334c9e7175e39dc5be43a186fa0e82110d3a70cd2088401446e98e462fa236fc7430f7e04c2265c74d0ea21bf426546b18d62204436f46bf968220445a1445790ba218442f8899119e23b422b85f8847713cc11d45f78a7e17da29dc6bf226d12860dd8d7e8323064429d84a08dbf30640e18c1c8da34c045ad46b18d62306a366c9e717251b162598252806f00dc0048b488d4f0a7435340ab8e2e02aa310d42f0c410bde17b93c48d87142c00b436f8ac20dba2cfc59f002d12fe25f80168d6f0d8c92844fd8f3e13f226dc94b002d094630c8250806f0ab401b411d823a136a053c0c1014d0cfe19f86de85af0b5c09d46218afa1882359c29d17690d460908aa685730d440e1831905711ac60e18c1e8cd31c1463286690c92213215ad00b056a414a356d0fb23ae15048e046a7863224e20f3c61903cd1a9655584c118611a5e61784c115510d260c083488cfb0cf4356466f809a35fa1b9c37318a919a6382874c88d711ac603464596aa158c5ab46438b6216b45fe4183830617d40d682ad023e00da315c38106f22ee2217c821177a2d9c598842f177d183e2ea87f68c0f47dc38541c983920aea283c2430add06de32181b683070ab401b8391086a060c6e18643046620ec0dbcc13103e2f2a0c1c2ad006e0e4421a907e829f4f9c283814f030606da051c5d90145179e933913c8bbf0fe48e145dd8b1e4dea2dec7c305b516ee10c86608acf158c2b38bd0896f13841f481bb096e20ca2cfc8ef0b3e229a2d0d0f90a8a46da2cfc4c111dd13be277871f0e4a478a277d1e90e62479217bc263101a305201bc03709e20024277835d0b3e4bac17b442797fa20445ff42f78bea3924192835d0a7210d474183371d220bdc7d0881108d50bde192835d0bea3a0c21a83371d2216847248949028e109c8ff88eb06fa175417b85b1102217e454d84c117e90bde29c8c1317fa0bdc2a445a3976a20545dc45a18bea39243c4459f89de16361c4843488cf187430c87b4810302048ca442793ce12ac54342e18de20eda119c467084d00de04184f1006e2dc413b8a92806f13bc278823309e2012c552800d0602157401b88110c8900de0258aa5006d08ce180800d05c21dc413b823285c30b84025458ba20e00ca2b7c74d0e9e157e34781ba8a6f037c06c8b128a5738cc3d2852b01ee1bf404d80330d2a1f2a282c5630a0914b61bc8505828e1162278cb7b001217d4277835d064a39245c788111c9a2e42277c0090d9111b62d885ad19a9072646993e480130724004846d16f500260e4800916fd136e3af82aa89af1334454444d89ae1132269cba7102a2e8a25cc28504ee31d2187c201061e39020e4c1c904fa2a1210bc563042d089e5d28811174d079e34b8c868393079c11381c8896f138437d44a5952e206c54c4227872a10d20e4c1e70012072411384279792206c5e341c984a61e142fa81af0e4e072436a84271069079e00484a503ce2a6c40a8a970d8612be1398a8083cf129425786c308da079a257c46d04511296252846d0c8512962368bca893f2fd44088bf288db0e1c21a446b8ac62ffa1b4c6710e29089e1b483950f02089c3f980d51d421a92233c821103e303a053c21b014d11362608cea814b029444342758f424362004c821103e0e5c0048ba3171a303c1148395044e09d45ba4009872e17d440c8439089a00245d3444d8d761b0c5c8827516f110e654c8281171d0ee61dc81f7042240d21e7d3c319361d221d7d3470c3248720ffc1ff20f10e8614e81d913ce051c76f435986b20dbe1b7891b053d0dbe200840d081e3f1a1b6cfdf275e0fec7e84359a83e3f721a6c05107910c267f391e303fe45b2069c0d306110c7633c803285eb186490a8c2c85e310e493442838442486a11ac3930dba08d4071832f05060b1426d803285071dd493742358c461c2442641b3a27e0c4a0bac55b11ce0e9c91d4139872621242c693d310121c1c42c40818b3e2e1406d8b4680db0e043ad4063964e051c597405d86b60d64594405b8bbe178c5f6403186aa0d6c59640298e0a184c3d18c2c802f00a4018801700b64cec0d0806d0ae2068c23d805d17ce2d445f48bdd166a2a34089886b023e217c5cc88291e8202a45ef857d104d01760d0806d034611ec031849f04320e1499d805d164e29fc5ae8b530b7a08d202ec47b062a068c10c83850ae206841af933b0102179c1c0811f03660a0c02e80af027220a442e91ff13ce04bc2bc817480bb0e0414185e7166e1134596844b0226036c153886f025e20dc2f485790b46499425386f1079e0172141cbb7175e0bc459741b3823e179c23d831503464cec54c8a7d150e2a14153829d1f1e04bc548857902ea209c42e8c88827302bc2de933b06be06842b88385034611ec04083810bce08645f9846701b636e409c835317b22e9427283e9160a09342774063893e08641c2835f00c6134c41181e105ea1c0c44e408184322a6c5fa8c131686179406d835b036636e4378837903c2018c5dc406d80da2e0c13e8a8c80db068499d87b10102068c0368b47164e29fc5ae8b530b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x47415f8534831700a437a8289019904b605886b90fb2175450f825501b622ec45e91ff11da062c29e85f880db0764041802900da206409683b30db20ec43b185890b962d0c0c88bfe80db0764041806d025a0ecc36c83b10ec616242e58b3103222f02076c56301d907660148269103207645c841718baa05c2134c1d900da2dfa0ecc06d00520adc0bccb6710322de2096c06d005206da05fc69b09c213441de857f025a10f403780bf257e234483e406d83b209e403683410ea60ecc0418763165606445c3406d84f2076401482b502f20ae49708c3700962e445c18b8704d2176426685630bf223ac0ce91ff168e01b404089fc857309e40ec8029056a05e4970804b16562d845c88b83170e2e242ec852e83ab048c9f281d483b300a44a382ed033a0bb41c38029056a05e461582b906be020c1cf85d50dd21afc18a8323099a048c4a4885d10be0a741bb81d9112223b418c82eb0a8617e2176c029055a0ae404187b10dd50ae601486f5056f09dc0bc42b584f22a944a28029172109e613e817884a74f7c7a08c9e84374f7c7a08ca082f300a40668179043606140b1c02925c2012c5468a9b15222a4c3ed85d90ac613cc0ce8a91055a2a8453e811102c6115ca14421b819a17d40dcc3b5154a06ba0c2ca8910322a6a0bcc02902f22a0c53f8a8d15361cb45474179805203341da8aa50dae0e9491a8179030a3d0442e91ff0eb2206445941858d222aaa0bccaef10322c72098c6c7049e38f435e40cd8052157204ec53715b5018609c8115046a10ba014c02900c212d2014c061005208ca030c09d01aa44dc2f992b91bc206740b48301071200a43ef82ad0bea01841af83a3094a0334372851908f6086421b82c50a76185c3df8575124e0474155927b090a053c2218bd8819b00a404e819d1bc201841d184a506be035489b85f3257205a418083890fbe0ab4066847b043210dc162853b0c2e1efc2ba8927023a0aac93d8485029e110c5eb40cd84fa2e32030c09d0be64ae406a819d00520ab42fa80cd058a04c41b192e107561df409d80d10d8613ac8578001056a01840e18b6a826300a42fa84a5026200a4252810d85122dd2066c09d1bc20e2401482ad019a0d8c08641718ac60722086c0d5226e17cc0b487df02e21aac18292530691033601485f5094a029c372810c814f13145c6409d813a0a5c0538301278209a404e80290bea06e40ad8bb5019a04543bd859101e6142c275936716b5033601493c103722ed4180815b014e09a404e8389019a11ec18a85bb0a162d6c26d8be517e20de40a3935308b214fc22d40cd805237c42c880f316b6051c83481d91719029e04e81b9019a0a5c9e081150602056c134809d0052029c5da40cd813a17d406681318dca2192066c02916b600a40dc93c1176a0a741808269013a279c43791ff106e23ac0668315254a1e3c09886f10baa303c2878bf10b6217e406d8e08819b00a460785b113ce47fc475886b111617540148b750a1e17e415c82ef0ac229aa053c0f30b222d6c0a38de9171a2dd4255886b06fa059435992c2813b4f040bc80cd10360c045498a99022a174c3bd83470f4604c437892ff14fe029c546809d150505e6066881b278205e408a8a9882f3033454082791505033654b8029887200a41298185087200a441d8de104a61a5489b819d02f20bb41af943f0daa1b1418a86170f76033410d827d1655086e2d9827d16fa2e3c14e8f8f03822e1a066c24102be197410d804d08fe03320e0c353055a07042f08f95056d0bb60bc8029107609f42c14179887200a441d8de104a644dc3c7819d15420e841af943f0daa0c545418a7d06a6058c54c8a870fb20a741bb82ed1126217c4168f3f02f10e86014883b095e2a0a014c4390bea00a411581a683ab3d046484029805210e40dcc5f50b4900a62fa81a70372184c3c78439060204bc014836124a20c5453f9353150d06e621c8301005229fc541812f07422a1a053cad107422b8a014d3c108720d841c4825108da173497580a70c261c149eb92510f3a1efc3a4859700521f040ea40a788720c041b092eb014e04bc0dc858385122d820dcc583074209dc5b240a7887203cc23683010c1e04bc1c482510f62056c6f8807d0b3e14b4040827d17062e145a38b7d0896051c2fb82ee80fb029c3b78c6903720f8403e452d8b3e136c2fc88eb23fe19a413e8b4688db10e4180860f025e0e241b0825108da329c3098705274e49443c7879d0f7e1d2411081bb09624e4429685f90ac619141778bb08a5b23ac47691ff117a14b44f38baf175a2d9450f8bb68a5b2d445a98b5d143e2d12236c439060204bc1b0852d08da158c5c3446d88da10e4180812f25d6190c1168b848c8723ac8ff8669168d14b62968439060204bc1b092eb0c86158c38086448c87190c2608b5307422eba321c5830c8603b22c1c277168914b621c80f3060204bc3d885670b3e4e4413e8b8716fa14b45a345678bea1dbc06485670126160c7b7470187422ec2296c5630a5910e625a84388a5f158c26681c888731b2441d84391512141e13e8b7e8873207c21c431986320bb206fc1651cee21bc439883701bd13f65fd881517fd10b635f8943093e10b421344bb8a5e21fc3bb850682eb09bc19b84fd065a1e9407b817511ce1df43fa442d897610b215bc2b72851) (ReplayFast.packedGroup 6 0x29645ad427989162f6a134c58109be1832131c09f03090956051818482db186476140efa4b6181a01cc039181d01ce271875080732a5c5f88bb516b62cfc3fc8eba804301643578345066603bca13824111ba0084039811f007103be0b6816901de059c008807300d2502400787112829094e26f80168073505401c8011004100e6a0a90dd053600e46cb425186be36ba125c64d0ca61d420fcc1f910561cac39d91ee847b443c0fb8f9a84670b3c45a824c845b10cc023936a8013002467c422b80123742114c0091965089e0048b58844300245b9421b80122b5a10bc009171507be0048af083c700245fc41d980122f120eac009174107260048c00838300245d941b7801230320d3c009167906460048c0a831700245ea418580122a520c1c00917dd05fe0048d5e82f3002457d408f811e11c4231417386ae05ca0b8cac107b610f20b1c24302a30cf4136413f8fc21f8c01940178012005a09cc0090f4e005a08cc119025b0e4c881411990824f5208ac32d0ddd03b623f90b681bf0d641b780df053e10148d440df88224fc2066c2df085502c60048c7f05122bc2057c23d0206042c7b440a586d607bc425823e8147002470e40a182ca0d543ec829d0656062204fc009181102760048c0915e1020e10c836503c6028411f407d8de62c32036cb411e822ff2030c36b10964842006cab5001a310a025c119013900de1a782fe80530dd41b9400d81ba036462f40098096003411480091042012c01486fc8013060c036804b006e00340148cdd188e0184004406d80960034119404b8306012c014806d10322e9a036c029001a2e52025c04b0a9600a402584f10d7600a401b806d009601f4161809e80fb1aec557404b8096207c03680370052060c629404b801a01b401b80290306311a01bc1870d9200360c180370052134c0148037014a01f4025877b09ae003404185f525c204e41d188a109e203cc625860f09d631446268c4f18920374225852309e63804702817e80fb00dc03e802909a501f602592e1014a00dc014830100fa04542268b63173a2e7c0b88b2c813f09dc61a4083806e00a42ed804b014a027c3bd80830146158c26b85ad0bf223ac8ff92ff0d99028e051804b25c200dc014890d02a1028e052809f009600dc014813909e20a145d1409f8052027c03e804b030e17d408a81a6813f027c01b80291745027e40a8ba680fb029401484f1006e12e2025c037005218da01bc183015e01f404f8aa500524b840528b4900962e6401b8b9d01462e7c26684f9033a158c5b181c9165902be0c1807d013e2a9401480a500962e9c5cc8b9f070213342d792e1173a158c22c814725fe2e4a04fc18300fa00a4113407d813e060c115806d00522d24057802916c601f465384f080fb00a405780a5060204bc5b187b100da183c125807d174a14b45cd80df173101f603680f3013e0e2412883010f62159c0ad8df100f902be03680291692029404f8361071200a41808251025e02bc27886130e0a4e9c11092510f3a30b425886df067a1d243698ba509b62e6c0968b98815f09dc052c0291509027e9e0806d805220ec0044029805201b411480b1015e027c0368029014a033409f85ad001a1dec0ce887501461b0c36880ed0ac6058c2fc847b11d60c8c8ff89e70b4503b62d6806d0052012c36186d101da21d20b1c06d00520dfa057c0b1013e01b401480af0b6603347a0885f11da04fc00680830ef6028c2b186c30bf104fe0368029027d033604f92e100da00a427e40b185120292057c06d00522cfc40a8b42814b01b40148a97102a2a6a04fc06d00521c4a036c02900da029404f80af09f205e2057c09f014a00a406683b50b121abc9d88185009602c440c8bf517d211ac05740b180962efc5de93cd015f02c405740cd813e41fa057c5af12420f4c116409f814a01b401486b7154a027c18a804b01464b8419184bf015e03345bc8b6516d62dc45b782a7099a158c5a285f9033a23b4594885f03a9033614480af80da029435b8323154a012c18a802915362a1c0b18a93054e29fa052c029036e0334052808303810296057806d014a06741b092eb019a00a40c585930dd2136c2138789129218ac2668504814b01b405782ad0bea0334052812f0106012c09181910d3613849bc874f07d207620c8c02904a6175c24f412386464bac44185a4814b033405780290baa029412a876f0dd21afc213859f042e048a052c5d5015e00a40c886e90d7e109c37a80a5093d064612a8029055a13849bc81910d62000434b88110d49064612a806d09c20fa434d874f055a4de406680af1866086c42f886711da24cc0c881d983b200a434284c1093d07661318de70a4e502428e419186a64aec270869b0a7202bc0148323049e1ccc3e68fa10ec608b40c881d884ab17540578253805210b210dc02904a6204410d41d99a9220446a340af805206dc057806d00520e141b0839f033a0c540c580830b26033437484db0f1213343d8862b1292051c153935308b214fc22d8bf4838300a414486f4815f00a40c581b701061754036821900520ab42fa847b06be0c540d887b1019a0474374859f093e252414e86bf055a16cc09180af10c6217c45f88ed12420aec35785611e5e0704120411d8f620d7c1c28219093a1b6c2e487af018e11fc22f8f2f0696)) (q (ReplayFast.packedGroup 6 0x102c04a4361880e0252042c08501290d6625e809486af135404a434f880a02521a4c40301290d1e2078094868b159404a434187fe025219fc3fd01290cf61fd809486770fe404a433387ee0252198c3f501290c0e1f9809486030fc404a42f987de025216ec3ed01290b462098094856f104404a42a7881a025209ac13505f102861bc80a083cf13840f3426f80960a9a116c64d0459060658f825482eb0cdc19f4117827e0b7207bd2a32862037a04bc64d0699019e37b92e1025d013e37b8125025d012e3d2830105a205d42bc851727b609bc19c830301ee019c3d382b70302323c08b878d0f96025c4fd804e801b012c00640f7866205d42f785790606171c302848b060203da198c175066204e404a433182ea17bc2bc83030b8e18141f584e886070c0c18081a4856f05d4137833b27b6145c2f787a506e2170412c84f7191e0ada195c40101290c6e256858709510b46168825486334c7427b894e85a31e942bc831905a204e428b86710a564f6c9ab4319802e15e418093db0a560c0c0d28c69009d0c3e37b93cb025d0bfe3cf88b4826b04d487e854523cd0bf610c835f070a0d2a17cd0f52386150c8e5416b82d6170c2d485ed252101f603e8b1c85df137404a42bf8e9607e454b42b98d0601ec34f429982063d8a0e5c1cb1ea90a0e149829704fa32d206fc0df088e025213cc0050622214c2388ea883fb0f4404a41eb830a06742c980b082a70e44933828303be0b7c0a941dd872221e475f41cb8216041481c41bfa11250720dcc1d9102606da0dac445057e02520b1c66702c5039e22080e70129053e0a78094831706e413141758602242a095c3670255025604a81b4816f1b6c2719436812b062c0d08095169e062c5cb80b717b60494251878f02ea0c045d582ef025d02de54581eb1666072c7a08bd1002e062c05b8bd7154a138c5ec882913b602a45b486db1afe033a05bd2e1101e2f6204ac095039602dc0f58b33002e2f44545877b108e2da205bc09517b202dc0f58b33039620a4054801717a22a2c4238b69101e2f5c21a86db022902de2c68bda812b237c5ec8095039607ac05b8b32812b07ac59981cb012a048443d88df17b102565a78bab031617041ae81fd04f22f6c46f812f076e1bc43c383250afa1f5429885330f9e0b6416d81dd002e00d409b81bf012a441a13cc18b0f0e48020fec18b094617ac3c383250afa033c33187d5002e138c15c41cb8316072c0928278839721748ff818b03422d3c0fe83010916072c09741fd83fa062a13cc18b10ba47fc0fec1a1169e2f6c5458113179d07ae0da81a3031506d65dd81b517020a0454541cb93ce2eaa0dac1b517b6062c2b88299046a005a0dec6db00e506d60da881317b106d6056881717ad05d613c818a82cf15f42994141878a4dac337884e826f163c98b40d18bd204da056c0ad0dae005a056c589015a005c55280d10e8e138c0d7413d9ffe3fec2a0900281a31a3c34a80ad0c5a36cc3ba83310b1502b63f2871705da072c36b817502ce03442e282ff26762c7c0de8621223207ac15f8141027a1fbc0da87d30e4e068c24b83d5278602b20a0c5c50c0a17b40a041eb812606f60e586d702ce171406886050bda05043bf8775063206f20e5c5c511ca16240b380d10c1105d60b385c501a218142f6868f0e7e072c0fe40d182ea1cfc3e193bc815b02b406880931e9a403c105900682eb05d4316801682eb059c3ba877d0f8e4cec58f819903d60c3a0b3c7e50e2e0bb42718016815b02b448941578b124fdc9de81ae827b1df431940f78f4a03dc2958743064e1f4a08bc5c724fe067c0b3848b0bd61f7c58f88cb276216243ba84e908e612042d482f9022e04f4280815702e90a665eb881d17b1046e429941c80ef0bf403b811b0a4d05e61e48c7b078d046e14c817911020bf403b8eef0d061a0415f811b0be215542c785f10c0a062a08dc157023615542f4818a8533024c9a58881126d05e61e5888106360cac22283330e2e05e419e833306362204195844506820d1458081a10532340a1a2c5ed0342205c407860d1a0105e604f81788683220419584450636062c1a0927e8667220417e8077068a3ac4199434585fa056c2f686050683170c00b433d85fa056a199c74f05850cae17e885a8637220417e83eb09860afa150c089012601bc21e40b7816e0a82182c07527690bb61618191037306e400b42cf8966090c48340b1852602c2161c09f152d0afe15f82cf05860bb47e94283a4ce49a2112c267050609aa0d9c63903ee18d20d5c38b036502f605e81ae815b089418281ab015a308a18cc69b09ca19ec33c895108b909ee54b827b103a205c592430588d206aa13dcaf5101e2bda114c76d0f2d086e1b5929a82ff1f6c3ec817e83df08a40f7827b04350bfe2f485790c190ae615c82ba83ff07fc7b8909103e242120ffc1ff1ece07cc7b241ff841607fa176c2cf07ee3f92175c001280a4d047d342cf857e0b0c20683f51fa90b0e208840f0bbd0afe1b693af08260ff48dc42bb82723cec02242b982723fda15bc6a907510ad618d930917290ab62499180826b14fc2a0910081cf0ab41f1813501cd0ab61f182ad080a0fb47ea42ad9f8e0fe48cd42a787c220e433d8044853f3d04292885d23fe0a7c60193850aad0a7e04f8bc7060230441bd8bf10342) (q (ReplayFast.packedGroup 6 0x3f4a009c013011e094c12a806903de02c410c8013045e06b40d7819501d60dac0218015018604cc030823f05ae08dc63488f109d61d0490c4043816206bc1b5806903de06b407480eb032a0864016807102fa07140214071816206bc634801680d307bc05882190026095411781ad035e0e4412d836b1d6a09b42cd85f3069600740088175055609043a09216802701a40f780b10432004c08581ac8027004c03481dc802701a411580b103de004c47480af0395004e10c822b002600449b7824904721a3411f4069811e08cc0388f3705061bdc6fa80690112215c00980470b0201dc3ca936f072201fc1d282190106179c19382b512120ab405c888f243101fe2c0869b0f1616e203bc28300e201a442b89150472022479b8df500ee0694947821b0c160c9c03f40778bda066c1968339072208fc393406980e23cdc1418df50dee08cc047801100d201bc07f83270b02083c23387bf026e1dac97d86050bda069442283cd00ee058c084813d158a03243f683a482c70ecc850407782c616ec03b420f841e040c14cc6ad0b42150c29f90f2841f083c14c85430a8a426214cc79b20d903fe047858100fe03fc13042838bd2023c2bb85b5002d01c603880170ada098212fc9010f7e44f40da4071811e01c412f826185260a5c5e3425f8b021a6c2dc8305036908ce09c808e841f427c855854120ed07760ee8016841b18fc0d241eb8526141a0eeca9f016103fe34d85b90fa21f4c2598199063901fe047872700fe0e92047c08f002d02be12a8326811f02bc049808f03de02c410c81ad035e07ac276820c811f03fc1d282830432170c0ee808f041e180c0d286610c4e20ba107c08f01fe0e940a9c0c90349023e0ee80ff074a1dec14182190b86024c0b485ed0722054c12d80e901d6083c0638083064e180c417808f020a00ac096823284b70e4475f819a841f03fc14181dd074a08640a985ed02d21dec2e180af012603a4075825f041e020c193860310f220bc953808f0dee041401582ac820b04141d583b10601083e07f828304be07741d2821902a60e442f681690b8602bc04984750902117c6b188fb0b520c9c30188790dee13ec15683a300560d148c441dd81fe0e9414182190b8602bc04981dd041a06940b480e9072203ac0a98249018e096c107927f05ee0f5c720420f84320bd4107425b818e0864193856b06ca47ec21486e1086e083e119820e8493072c0418326846748fc7bb9218841f06d4073857d26d5083633080c9039503fe07f814b85260a245b34129828250da07fc0af0126138c07f83270396032436d85d108be01c41d081a50bda02147da8fb31b060cc419982dd1f6e3ee47d882e3279d03fe2718c210de215b437b8293175209f45bf85710a062f2c1db8b4c815f08ac15a8399002e2ea414b827d05122f1c5bf8b6709c615b42b8850318421bdc5e582e1169901fe05685710b0216e434d87d107d21eac37f8249225e026c16a934e80ef2ab406d8293177d01c610681dd00ee1d4408180710a3a02d40a5407783ba02b4106810300ee147403f87c90f8602bc7f1839917921f9c7f080b5025101fe0ee86950d3603fc10681030a3a01dc9c3820f046601341e4856d109e1bdca1885ed1fa2056c2a0807e846703fca1b8016841f1a3c34d873f05ce3f0c17c8fd1270603dc884826b0bd208cc393420d852601dc7b681dd041a02bc1078f710d360d645df420d80ee3db40ee851d041a1d3c34d87c9270e1d3419582e71ed5083614980771ade0774106859d1ee24e0c994820501ce096c13083751ec908360568f6d0d361cfc3e283591bf2342a0eec51d05060e9410c810b034a032400b410b872207740cd8ded0bda03fe12a83d280ff0a647c3407787aa01fc10680af002e170c1da938307a203fc085909700fe14749c38077036a0cfc837843f0a82121c18787bf0ab50ed607f810b07690f5604f808501fe042c34d821121450f4e1158327015d0f462c08084876b07dc84743b3a12e150483743a99f960d847f74301820a0eac7e283011fa504161d4810507650ea619e82f907510ece7e083611fa904160828095067e40f21d8c10506c641021d5d055020a3f921d4cfc7020a410a0b1c29311fd035e1c589fd13ba035c0a18162843f087c10c80ca814f0a5c05343a585260a5c1448c8087470a4c14b8d0c8743226c3a6439d80de215a1c4c5e91d510dfe008936a831317941a284f3028e07f42a3818886fb07f483642ad88ca0ab48bd854523210ab62a082ac86f748346f642a58542037a151c14700c62edc5be838f16c9056600c940902b10936151849482371f543e9831d0e9d01561958fe680930c9421a83371ae650fc08f835f04aa068c0a280550afa17fc301811b016e0124126874f054a1de41d3809301cd0a96192835f04aa15f408d85790c06068c16c87cd01263c9c33c83e701cd09363e187bd0d1e0b64789824d27fe0a92024c337022a1d4402487c305b102de0de86db23ee1a3c1ce4055864a10d419b8d7304aa051419c943f0f62047c00b86db04a202dc1bd80550f9d0dee271856d264a1d320a2c5b90b021f443d586a3063a05121bbc5810b690dd616385e086e7137c95f431d8eaa0c721b8d047209e150480c436f8a86405a1b6c1f50d0a0a9c195916103da44a204ac40901290d9e345809486c7) (ReplayFast.packedGroup 6 0x5ca036c017154a2d045fe806d108e2e940248b768187068c2be858100da03541098ba48167027400b80390142068427181a317da2cdc0598b6d151e005c5528bf30b7e0d6c5a98381071e4f7c5c2885d10ce47fc4998f0901860c8c399868f0d2a035a059c01703422d4c2718c210de20edc3d88bae813f203c03f8bf2807302840d080b3013e00e403f8b76813f0184148809e81670184407802881630a2411040a1814202be11082890309028600b80a10322173c18f8262814307240c1802704c60d7c00b81b725d61dbc02481c103aa061405082170b26494410c81a7062a06c40bd811d03c5028637c80dd267a231c1774087810e06ca04fc02900fe203c54c40618052018403f84fe80c30b0c0308a9700720432030c1a1058500e601080278ff600a2010c0170ef6027427f81a300c211ec0109217023e0c8c01380a90072203c14b8a98804f0e141af80b3004d00861c2821906be11bc0f0802126de484411f82c725c5018600b877b013a018440785191531018604080f301ea005c3bd809d09fe2e345ad8a9717e22b7c37c886f1c2a384c41b809f180617a42bc837721520d64030831b08920cfc19e82f907123dd4856822d2129027e5ad851b0f622ed2027c0810b3900a604e80b1013e005c05080290916046437082470096013c096878f0ae208d40d2847b023e48b418a80a900720a5c05740298052068c0508571006d03565db8b5d17e62ff406d8188805306940258017009e0284096878f023200d43d3826f27aa122c014857d055e198c1e18167062a0c9447b8093020a02be53f8a8726a62a12014c04b002e013c05085710f4e00a41a28a9117f60a445b74029872e012c00b804f014204b43c78119006a08d4245802901aa0c946d340298c060284096878f023200d400b87a704de15c411a85eb0916170c025927f019e15843e087b9015e00a41cb804f01aa0d7404980e7211209340df40d581b2035444f8b5516ba08ec5a440d586f2051c06a40d9965e2ec45db823b172503564ee854910d62a445b78b3918ce2ff2014c02917862ea45a68421178100a640e8028815f2ed45ad8c0308422fea014cbb716ba00a4602841d17f9028600b80a10ef6012c027848b02b61e9c079808104de02bc0d180d520da07f45478b8505022efa06ac017258e03545a68b5d16a60d640fe9097103a138c5ad40d5802e051c5d48baf176e20741ac81fd176a138c84b40af815e0692061cbaf028e2d4a057c04b009e122c05792c7002e1e9c137808101e6128c3f8802b01862d6c5a981fd06ce426a061c147176a0a145be40af802e1e9c137808101e6012c027848b02b641b40fe8a8f034a1fc414b8bf08143012c027848b02b6005c3d38727024a068c95b87f1014203cc040826f075e02bc05e906d20ea07f45f886b517e502f615192c6815f2d6c5ae8b530d6a07f484e40a18096013c2458b65168a051c5408b6101b2056c00b87a701e62db4137837c813f02c404e80bd044202bc1108017046a06441c9804b0392089c0c280c3013e136421a85a503061c140ea81c101b630b410a80a08187061414681d8817b02740618ca704c502c604e80b1072a05a402587df002e02f410c80ff09161e9c06a8119025a446426c861d0dc200d408580e101d603a40ba813304522b0a0bac365120a1052099c0b1091604cc32c85e101ce068430186988267005c370824106be0c9c100410b817a122c19480b104320e5475f40ff813a02f441d8262817b02f4061c21704fa061205ec017016202f427186c4817b0684055c0ab099d02c600b80b1017a0882058c0b1002e02f605e81a1006d02f61ca91030f461e7427184ca8163098c41d80af84e6085a04ec0bd015e2e9c0db80b116be17b404e8bcb002e2074608856d109e1c6c0cf8c070ac22ffc11d8b42815f02c45af80af071a03fc0db85ed013a2f2c00b81810642304c40e8c11109e064c46c824f0f7a01ca057c0af1822030c0568c12818702bc60880b116be030c04e8bcb1536005c0858ba70a060a345bc410b82162d0c0578c11013a2f2c5dc81b701622d7c2f68017062e1c6c5ff410b81622d7c0cf81b6818702745e580c3153503fe0db80b116be17b400b80af1822213c2c081b701622d7c2f68017015e304442784e315362fd41ac80ff01ba2e441c8819b0a9a024c0428fd103fa15b460340ff836e005c0578c1109c62a6c04984c71ed902f603f8c12816302c45bc809d1796061c00b877b18262a6c40e8c11017a164c061c281172102f60d2809d813a2de4058c289153502760db86c1013a02c491680a9036e2a6c0d18b43002e1dec6098bf50bca036c414885d23fe063c3d8862a813b2fd404e8b5f0bca2e440588017036e1dec609835f03462d0c54d8d6510d6217c41480a9048a087405e84e318420da403940bd8c823042058c0170db63044057c297153502760d081b6811f204c5f94083865a201a03fc0ad04c6005c0c0877b015a01fc970800b25fe068c3b18083176a2e8c5fd8a97053e2cfa041c28b22a501fe00b877b015a00da03bc6cb277901c6273806989c2005a030c5e301b624c40894037851e00dc544829116cd010e03081eb04c2005c2f6829305122efc5b386db109e1eac2b685610126021402186f680c302c40f58013052602f404e404383fa0d640ef8fd10c06)))) (q (q (ReplayFast.packedGroup 6 0x1ca48f741f3a4b204c206ac1f301aa0be410941ed81ca04cc31740e591b60f1407283c70c32107c0da41198126041e08c8107023207b47e282dd1fa5084e1818fe883e7471c06a80951fb107be43480e883db046419d834f233107962c88a96823700cc121867c811b023408d93be820313dc0f240fd85d607fc07e81011eba3d440f98f52808b05640ba4009808a00220f5c377001107a63358008828b0514004407780ee00220f2d3a90011078e1c4800883c30ae4004416b82d600220eec56d0011076691e800883ab142400441d38b6a00220dec1bd001104de09b800882830504004417982f20022068c0d10011033e0678008839709bc00441c9857600220e2c269001101ce0398008827304e400441c38fa200220e0c7a7001106fe22e80088373128c00441b784b200220d9d201001106c6a1b80088017002c00441af860e00220d6c84f0011069e472800883474bec00441a1a60e00220cfd241001106762f48008832315cc004418f8afa00220c6c5790011062e2bb80088313170400441878b0200220c2c5eb0011060e2f6800882ff0684004417d89c600220bdc4df001105d6302800882e7180400441698bfe00220b3c5fd001105962e3800882b3170c004414f8d0e13bc06182d10e320ea20a3c5fb0011050e89e83cb04d504ce24c8008819b19d406640ef8012170c33880ee825b095c00441298012213c27184a08193032405080170b2603a2091c06f2769048610782990e762a5a08ec603001103262d380168163110c0a740a38c6a18c46cc402180420022050c1a3001300240c240498db61da406481e8804f01a414a400984c61c5c00b8009044e05a409481c105da04840ce8387034e02c41af80a303aa0a741cf83151f1e078c08e827d042d00260138183036e04b40c8881303b2098c0048133042e0284091801704ee08843b780490db612cc1ac85d103ca074c48b413384c6005c3d780b0825b061c00b86a104c5046e1a3832b1f2607b47d14107868e0cc41958fc0815f02bc0838f0505a2363a083c347054e365a057c1071b2501c60cc811a801304b401380090e2e0bb412a8071154a05fc0c28165030607540e08ebb06aa0a74435885f105a085405786db06be4ad41228c89034d04c610c88ad04cd04a61318129025b048c0184129804e1c5c0dc82ec824f088c1894125833e0674090c18b03b2064401388130139043631283e08217042c086411f88e2014428f93ce808b19c434e923f006a011201fc03f0775046608c91a11f860cfc8cb41198232025418191b682333f4417c8fdc821b04348d241178a9e20e2089cf73012a429a086d1bb06063f82022c045025a323a085c10b05ba0cec7e4410ba33a0d3c7eb406d869a147c30c806d003649a2015c02b0631041e78082b71e2d04167c083331ef503ae0758fe681ff1f242de40eb86764712074c4ff005103868e28511219903768728f8b03e243aa06dd1d9069e3fb206bc34906c63f8206ad1ad233e0cfc7e540d381a6035419e83411fcd03567eb82d12389034e7f691e3067e4722061c0bd1fce3f241b08fec817b02f48d582d1236102f61b1809523c502de05b8fd71fce0be47e440b7816e46ac19f919c816f025418191c481670d3c1a391aa8153461c7df833b230101b630d83c308a5016e08b87570f9900e60348b18806300e400b80a10fe202cc04e801700722a9405081a109c6068c0978031164e2d7453f835b0b7e016c5a289db10ba219c49a893300da1d3c378933d16960c8c399406d8d3650c4031c1fd06b2024c02ec0851fa1016e00b81a109c630843d887af00921bc45a58b470d4e2d22018c01700722a94050812f0166027402d806d014200e400b84e30b8600c402e80630db606f43d780b70ede17449e740638142068c02e8031013a0e0400b803900b60684271806307060c8c975832f017a0c3418581430032056467880a914fa4e3428e40bd89c6093c03987ab0d2a1ef4094406380ba00c404e8381002e00e455280a1025e02cc02d81a1034602f49638063028e044c6648b64817b0634435892d015229f45968b39165e036c2db81890d5e1eaa054c18d10d6217c553811113b62dbc0938b6280bb00c404e8381002e00e455280a1025e016c0d084e303460d7421a8049023e0c94109833700ba02f433486fb154e21ac2df812110be24b4746810705b220a40a288530ec602a484587ea806302741c0801700722a94050812f00b6068427181a30b86033c2be85970062012408f8213107e02f41a886fa8063005c01c8aa5014204bc05980d703fa02740d084e3034600c454280c31502034c3a7856f079e50c413a81c302b64b1c86f40d38072028400b84e3154a04bc061857d019e06840d186f1076e2a1c1c1832325d609d4098832f00e61ffc34a81592812090c06940c3802e30843d886f1076e2a1a018c0310afa005c27180cf01b6044c435886f10be20dc06182ef01aa1bc461040d789c6033c2cc857d09a21a6c1de83730083010415040d596522cb400b84e306b20bbc37883cf2865030e2cb80170cca21ec4ed82ef02421bc437c84bb18422d82036c017154a068427181a30b862d0454c80db022621ac437885f106e030c427813700da03545d283530cca07f41ac82ef094e1bc42c28c2127be2dda06ac017154a012441f8b770242) (ReplayFast.packedGroup 6 0x37c7078069010a165404b409b803601a409b812d07b206fc34d8461010a165409981dd28224c4c04bc17f07220c9c04d82cb05823b2a04ac15d02b6068c0c1817480c7006c34d806900c6025c04e8095036902760df865700d2006c09b80ad0836011c09681a3025e05d40c1815b01e6083a04bc69b003601a421e8095812a19ec01c40958d3601a4458406380c601b60ee801680c74c9401c405ba31a025416880dc80af0d1c11082a70a863e2a026c1b50d2a1a3c08d87268037006c3e4806c807f060c0cd401b823a01343de87c30036025c0c3818d031e50c401487fb0dee015c5e08bbf151207f41ac9197237e470428a87fd219246f401f80c317921f9c8dd40578052204c04b818d0dee0134054818d030e50c40568bf300c62a62026c01b009a061c0c680e7116e3902028c0ad05a501360c38092807f063c0c088cb0275006e00b8187012600fc026811d030e063c42982090ea200fc0268169028e02cc0c3818d031e4dfc00d865300a2015c3128a6f0e3a0cd417940578d8e016c0dd403f831e015c96a86dd031a00fa02bc18d00ae060401f4057830e063c0c680570276031401f4057830e025c0c6818f00ae00fc06281a480af04740c3809d009a015c0c78097024a1a24054c029102e0182026c04d031a017a026c097031a02dc37b8125030e063c9e7804d029a214c07f822d0f7a1f0c0b4811d013a158405680290152035c06540a9856a03643c880a881971a3c1c680cb0cce157a06bc029015a02dc0c3818f279e0134116811d012e064c28e80348197123c2ee844f0b55030e3389342816f053404b81a518d20a1a059c097059102760c6818f030e044204bc18d006102567c48f8506c23e2a045c44f08a200cc1ef802c805706440ce802a810b06740c5817480e71b3c0d8406d831a01b202bc10500ae432c19d90ce80db005c018805f00da1b6c143406d80be01cc00b405f80fe00fa02bc10504360adc8644055813a00d654c88131511006e23b93aa8033006401a801b00aa46ec19f91d480ab006400d834701d5006602b801702b2006c01a810b00aa3f5c7f0833101d605347c1818d0f921ef4187801900be15147c64057802e056400d8035021601547eb8fe1066203ac0a68357031a063c3e487c30f7a0c3c42993cf1f760b6c7fa805f0a8a3e7402682b11f1a17742478ba302ba113c34785aa80ab00d400d80551fae3f841998fec80ab015415b833b239101568ec8341237500d600d8035023a034a01ac01b002a047405b4015823a00543db81570c9a19cc09f87bf00ae059c01a8055231647ac86a82b3002e00a403e817d0062018413c880f05b62e9202ac0570c9a047400a8673027e059c01a805500361edc0ab87bf067e43348be91cf05660384036807d802e05f4074406d82ce05cc01882791cfe0b6c5ce401580aa006c0368167002e05cc90790571e3a471402f805702fa11c42d48015036e48d427d830f03fa151487f8897214e03e454b8b13101e207458a81b915d900560b9885322920054187855b288222040f8916c802b4f3c00a864d0a7221f4280406d80aa0cfc00d807d00a6017c0368189036e0c3c2a190f700ae187c8b3831102fa02142f09089064a07ba042c1fb22f901f602a833f0036017c0368189036e0c3c2a190f7226a07c41039167110245f2036c33f0c9a0f149e7817d00a201b48e787c522fa07ec4db916680db0384042814903922a5c03e91cc80ab01547f9801702fa018401486f3013d015600d811d016e0584069403f806203a201ac11f012d006e00083ad0036030c08e801b0002035c06d401b8cea0b7c000801b0116044c01a8f6f012a03ec7af4035802e022c000801b0cea0b7c01a92772862067402a8173010a44247c6925900ae11540be84750a9e017c9508fad05d219b47f38f9d0c8e01b47fa81c70a1a247491c803e80db1f14888405580aa05d403680ca80ab0eb4059805481973f8404a8f1a81170634a18406d82ca056427a401b8036056400b401b8036005a01acd9d012a3c7200dc01b03ba50c200dd2770022006ca18819d0cea0b7c884925900020eb40e5818d02ea044c2748035092201b454b827b02fe028406581d70ab2203c006406d8022006c2c4877b01950006000806d24b2022c0fb916e8117045c00b80010116015ca18927700224f3c0f184710265045e92c8017000201b48d89163022e50c433a81dd0d39045e32781f1225500d60c6819d05fe113c9f080350065022e7948edd0c9a0b92036c0011f923fb4326867500da107c1e4406d82b219346ce8057286249dc0ce801126d606440f1847102e900060008fc904163f9c1538fe11b3a015c045805f0aa202f433f883900da49a40088178817b056423881168117082c7f382a71fc21a1c02b80bd02b24964113819d04f2022a113c30f23da150c7c640bd8d0e0c4405e420b844e06444298687017b49640454001800202f2036c06d1ce9000616886870002082c45b830884170b4415b800123aa015c0ce827904164522000c2b7023a089c0c8885304160002113c18f022349ac1f0861906fd02f615b8687017a04748d24105820a3df200cc147023a0534067818d0f864f3c429801905b604940884221854e0d1c7f8421b86820ccc7be421787160892109c73904250856061871f236602547f742138e6a)) (q (ReplayFast.packedGroup 6 0x19d4002817b02b2004401991f70d961a8c363801303c2074a009c1c1084619d424d817b02b2074c04281830a42050c00680248023108c20c817b0c9206c2005c00102f6002c0088675084601ca008c39d001600040bd801b01bd003e065806080170304063800102f605642b48417077e106423c80070796002c01e80a2801715a40028001083205640bd80c70182105c1df8479000e0f2c05d83bd001601d41ee80330152087431d8185001e075c12880f4801f060c0a9400b8ad200142438001083205640bd80c70182105c1df8479000e0f2c01693b50016165c0b5808b03fd002e000841703a5001e0ce8eef07b604fc0d44005801e422400984870002004400385e1057a03c41e083bf000a0074005832518d2009c0e0820d01e900760bd867b005d004e007908900020efc0bd801d07b20f74009401d82b200cc36788e28027003c0008011000e0f0420b85692492278c0bd80032112007c07885e10c220244634817b073606940e081950a3a0152007c001002205ec00783dd003608e406f400f800205ec0078011006619540d0801b02e20322007c159001d00460bd81590cea10643278033001f113c8fb80b503b1001e01d801b000205ec06f80071c81000e6bf81d28003003c92c8003220a0004720400b806618ec0e840018002000c882800f0016004405b925902fe0bc4027400b8002000c882800f091a002c0099259073605fc0de813101e616740e5800c8027000c000832503990006001800f000249648828e408003000c882800f000200dc029801b003a1dec06f8095039607cc1c5801280a7073c30a81cc806f006c06f8095003a001415e82cd006e18fc63481a4803b037c04a80aa8007003c000925902b2006c001926b254620e407b91ed003a02ec029812f061e019c3ee84730a0201c2029c05b231a026c2a1836105a23f3a001c01b03ba024c00183df0cfe19ec311819d00a6003c00092590402015c192832302fe1f2c03f878d0202495498e4057a4b2006c0cb80570ef60e9454b87290e72453a02bd25903ea0db40558057091207cc10c848111f1015e37383a5152e053c10a400383ba014c0e5800f24b205649d2926905be04fc01980bb00f207fc227854f000603d43558267010606ac1c280e30027004c13d40538396003c92c861907c24e9416f81dd03fe4854001c26b015605fc001800c801f4964a18849b0cea067416f80430c961924327800f012a00240e58157004a0334055817f0019010e061869c801f000424d925900360232000c0012862067406d40018ad2496404380010d5e11f423b82e70ca6039402c800f00a617840e888530cbe1b3c0c781e30cfe3ea406b91ed025e015c06c400fa4b215a417580cb077204243a78a968003003c000802f8e9607e40304001810215a41d6800124b2390404a9229008606bc02981d1091a03c4017818f022a07540d98597090647b42ce819b0e6a0792021c081245211c404a8569075a000492c80870176057c1dc8231014e077c135819d1d524dac9b7817f0086084c54b40a7814e2a5c13f8ab8810349642b486190cb60b7c012826b01160254055817f0101022e1758103057d003e92c8569010e226c2ce800f0c360f0c32d80bb01160bac065810304962a5a045c67b012a03b405e870b02be06e401b400fa736004400e9119033a49642b4808726d6022c7548191053602bc914800e81cb194c1d340e1829603760658a9681b7030c47040d9a2d207dc49f40d79f520a9c108893e81970bac0cb873b0479032642b80de818b50640628f9104224472062c203040a3ee2061c01b035902fe21f8106816f05fc9b740b386b2018a054c159027e4924019801d089e382a04dd18d01ba150c7f8917103e24542047c385043e09c2006c559001a203c0f24063811e05bc036809b004e006c04a80a901ca018c0d640a9811e05bc036809500c6033a04ec0310349026e013801b012a03dc08c408f813602b4014808f177d026e0508b368133060c0e9409789d202560be801680e3059c2d4406f81be07b40da406980fe03a2028c6250c520bfa01cc1a5064e064c0aa4027827200e40288323004e070c328814480a3014403480cf0306069405f801680a3005c01c869b015a006c03481dd03d2079c2cc8183034a0d0c02881bf0fa60c843c68625055222c41c5806f036a4e34563406f83c2492403c831280a30664111403980722a6c03780a100720144544406f802e07740f480638062025a01cc06d012a018c0378467013207a40c1869b003601a4037876b015a04bc013803900e2121c04d825d04ca0dec12f409b8a3a106c04d8371020604f204dc0fb0212058a04cc063012a01bc233869b003601a43b580ad004e00e404c819907d21bb4121813f187603243ae81a305fa05d404bc183034901be34d801b00d206fc03780971876026ca08819905a9026e00d80ad025e01a495d84870072026c1828299021202740548177209102a629f836e813b407482d85412099026e28e841b041d025e34d806910ed01be34d80ad003601a406f843d158201bc09186250e8e0b3c42b89d903d216640cf409580c61a6c00d8069012e05740ad8183035a033c04a81bf28220a9204ac467012a1daa04bc69b003601a404b855312121e4c0da409780d2006c09b869b08c206fc09683d90136) (q (ReplayFast.packedGroup 5 0x33c000400f8d1e0022006d10924ee01d401f4009800e069404a80930036060c0d6806e800f005c001859302960032000c0010036236c38687d48007001c0c18002800f005c00581a5012a030c3c187268007030c00b40018036000c0008007012606d2003c01b0002000c04980b1012a025c23e800701a500060048017021a0002004c093033a000c00d805100da0004274806e8007000c4668009000213a2004c01b00061efc02f8137033a253c06840038012024c04a80b300da000ca18805c801701b401840098012002c018800d815a00d4014400b919a002a004c009002d002e000801680131f143df8009001606040ed86dd119601dc197832d0ec200cc33b8039024e0c9a005c19d0036056403e81748013067400d800582b205d40bf804b012a0184014802100fe203c2bd8a988007005c00281fd00c50006000800900d10006004801b0006000404a81b5004e1a3c04a81b5017e19340ac80430376165c2cc81830252050402681a526e620fc0244009806200240bd800e801300c40ce801b02b2002c0d68175000600ac004800100c200a404f86f301aa132400380148017006c0018001016206d423e817b00320254003c73500c1000e0498003030607aa001c003004e024a002c6f7154a04ba001c0050006027405080aa800b00140c58092800b067400280448007002c00380470002000c0028093271a02244748431077e09ac0358243058a0034007c1590109003613586f7001a085c6e6400d824204d2005c385000e011c0008093271a02244748431077e12dc135806b058a08942ad8030800f024c00080050006006c21e4003800a043c001400582f6024a001c0070006001413580b90cee0e2c0a8400591ba07642cc80050125001e049864907ca001621d81d28007090c16280ee8003000400780070016003400280030ad2105c0bd81d3033a078489e80fd01b9000e00083d9006200040078007001600342b480050d0605ec00180110dc60382008c17b1afe0712001c001001e105c003817b0006003c00080070016003400283dd078219fc20b83bd02b205b4008801302564d3c3e5401380460292008c001001e105c04c81a4801f0004003819f0b3207aa006c419033e113c349400b804e0002003c001004e00040bd80050022004c003818b0796003a003c00102f60044002800b001a004c06f8479077e0194062815901c207841e5807b0d06144c31e88d5000e23ec29492ef1ce20692009c17b08361094020400d873a00040088027001600140bd8159003607040bf80df00ca02840e98085090e502417d81e1034e4ed40ff808f0019004600084230832) (ReplayFast.packedGroup 1 0x1fc001800101d1000e001801b0062001400b40038002067402f40018016009c0038003012a024c00d81a503060e44004800d017e003c32680950086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35435 : (runProg 6 (evenMask 217) (s35435,get4 s35435 0) p35435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h72 h76 h80 h84 h103 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35435 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3229,Z6893,(R u1 Z3 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R Z4392 u103 103),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1829,(R (R Z5042 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u80 Z2476 80),Z6137,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u20 Z147 20),Z3505,Z7087,(R u20 Z147 20)⟩,⟨(R u24 Z1209 24),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1966,Z5460,Z1966,Z1966⟩,⟨(R u113 Z2616 113),Z6390,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z3811,Z7386,Z360⟩,⟨Z1396,(R Z4867 u72 72),Z1396,Z1396⟩,⟨Z2133,Z5715,Z2133,Z2133⟩,⟨Z2818,Z6602,Z2818,Z2818⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4056 u12 12) u76 76),Z7703,(R u80 Z710 80)⟩,⟨(R u29 Z1569 29),(R (R Z4969 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u124 Z2285 124),Z5980,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z2985 124),Z6758,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3284 64),Z6948,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,Z5138,Z1851,Z1851⟩,⟨(R u113 Z2510 113),Z6192,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,Z7145,(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R Z4759 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1995,Z5493,Z1995,Z1995⟩,⟨(R u49 Z2687 49),Z6434,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z459,Z3855,Z7519,Z459⟩,⟨(R u124 Z1443 124),(R Z4899 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2176,Z5760,Z2176,Z2176⟩,⟨(R u64 Z2845 64),Z6643,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4094 u12 12) u76 76),Z7741,(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4986 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2323 109),Z6016,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3029 124),Z6807,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z6994,(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),Z4588,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1867,Z5231,Z1867,Z1867⟩,⟨(R u49 Z2528 49),Z6250,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3679,Z7246,Z283⟩,⟨Z1337,(R (R Z4805 u72 72) u103 103),Z1337,Z1337⟩,⟨Z2039,Z5550,Z2039,Z2039⟩,⟨Z2758,Z6516,Z2758,Z2758⟩⟩,⟨⟨(R Z511 u76 76),(R (R (R Z3974 u12 12) u72 72) u76 76),Z7542,(R Z511 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2198,Z5812,Z2198,Z2198⟩,⟨Z2869,Z6684,Z2869,Z2869⟩⟩,⟨⟨Z883,Z4156,Z7774,Z883⟩,⟨Z1751,(R (R Z5005 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2356 109),Z6062,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3088 124),Z6839,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7028,(R u1 Z100 1)⟩,⟨Z1192,Z4668,Z1192,Z1192⟩,⟨Z1940,(R Z5291 u103 103),Z1940,Z1940⟩,⟨(R u49 Z2576 49),Z6282,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z321,Z3735,Z7312,Z321⟩,⟨Z1360,(R Z4837 u72 72),Z1360,Z1360⟩,⟨Z2068,Z5612,Z2068,Z2068⟩,⟨Z2779,Z6556,Z2779,Z2779⟩⟩,⟨⟨Z618,(R Z4016 u72 72),Z7591,Z618⟩,⟨(R u93 Z1529 93),(R (R Z4952 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2242,Z5871,Z2242,Z2242⟩,⟨Z2942,Z6729,Z2942,Z2942⟩⟩,⟨⟨Z981,Z4333,Z7810,Z981⟩,⟨(R Z1812 u103 103),(R (R Z5023 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u45 Z2395 45),Z6094,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6858,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3260 u128 128),Z6907,(R u1 Z8 1)⟩,⟨(R u20 Z1004 20),Z4406,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1833,(R (R Z5047 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2491 49),Z6142,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3553,Z7092,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z1971,Z5467,Z1971,Z1971⟩,⟨(R u20 Z2644 20),Z6410,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u24 Z369 24),Z3817,Z7492,(R u24 Z369 24)⟩,⟨Z1407,(R Z4874 u72 72),Z1407,Z1407⟩,⟨Z2145,(R Z5728 u103 103),Z2145,Z2145⟩,⟨Z2831,Z6610,Z2831,Z2831⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4068 u12 12) u76 76),Z7712,(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2306 45),Z5992,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z6772,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z6952,(R u65 Z31 65)⟩,⟨(R u24 Z1099 24),Z4546,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1855,Z5158,Z1855,Z1855⟩,⟨(R u113 Z2514 113),Z6208,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z247,Z3639,Z7154,Z247⟩,⟨(R u93 Z1293 93),(R Z4766 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2000,Z5505,Z2000,Z2000⟩,⟨(R u113 Z2719 113),Z6442,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3866,Z7525,(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2180,Z5770,Z2180,Z2180⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6656,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4104 u12 12) u76 76),Z7748,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4991 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2328 109),Z6024,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3033 124),Z6811,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,Z7002,(R u65 Z66 65)⟩,⟨(R Z1147 u88 88),Z4608,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1871,Z5238,Z1871,Z1871⟩,⟨(R u113 Z2549 113),Z6258,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z293,Z3689,Z7257,Z293⟩,⟨Z1345,(R Z4812 u72 72),Z1345,Z1345⟩,⟨Z2043,(R Z5560 u103 103),Z2043,Z2043⟩,⟨Z2764,Z6528,Z2764,Z2764⟩⟩,⟨⟨(R Z533 u12 12),(R Z3990 u72 72),Z7547,(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2212,(R Z5822 u103 103),Z2212,Z2212⟩,⟨(R (R Z2888 u88 88) u128 128),Z6704,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z927,Z4188,Z7782,Z927⟩,⟨Z1761,(R (R Z5010 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u109 Z2360 109),Z6070,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 Z3098 124),Z6843,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7055,(R u65 Z115 65)⟩,⟨(R Z1196 u88 88),Z4696,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z5424,Z1947,Z1947⟩,⟨(R u49 Z2587 49),Z6358,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z3756,Z7321,Z340⟩,⟨Z1380,(R Z4849 u72 72),Z1380,Z1380⟩,⟨(R (R Z2079 u72 72) u103 103),Z5621,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,Z6572,Z2783,Z2783⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4028 u72 72),Z7606,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2253,Z5939,Z2253,Z2253⟩,⟨Z2966,Z6737,Z2966,Z2966⟩⟩,⟨⟨(R Z986 u84 84),(R Z4340 u103 103),Z7823,(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5028 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u109 Z2409 109),Z6107,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3176,Z6865,Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3267 64),Z6913,(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),Z4418,(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1837,(R (R Z5053 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2496 49),Z6152,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3572,Z7101,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u24 Z1217 24),(R (R (R Z4744 u12 12) u72 72) u76 76),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1975,Z5474,Z1975,Z1975⟩,⟨Z2660,Z6418,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z408 1),Z3824,Z7496,(R u1 Z408 1)⟩,⟨Z1411,(R (R Z4879 u72 72) u103 103),Z1411,Z1411⟩,⟨Z2152,Z5739,Z2152,Z2152⟩,⟨(R Z2837 u103 103),Z6620,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z750,(R (R Z4078 u12 12) u76 76),Z7716,Z750⟩,⟨(R u93 Z1593 93),(R (R Z4978 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2315 109),Z6000,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,Z6795,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3326,Z6962,(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),Z4553,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1859,(R Z5171 u103 103),Z1859,Z1859⟩,⟨(R u113 Z2518 113),Z6216,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3645,Z7177,Z263⟩,⟨Z1322,(R Z4773 u72 72),Z1322,Z1322⟩,⟨Z2030,Z5536,Z2030,Z2030⟩,⟨Z2742,Z6498,Z2742,Z2742⟩⟩,⟨⟨Z502,Z3876,Z7532,Z502⟩,⟨(R u93 Z1486 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2185,Z5778,Z2185,Z2185⟩,⟨(R u24 Z2853 24),Z6664,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4116 u12 12) u76 76),Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1729,(R (R Z4995 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u45 Z2332 45),Z6036,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z6829,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,Z7011,(R u65 Z70 65)⟩,⟨(R u24 Z1155 24),(R Z4633 u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z1906 109),Z5243,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2553 113),Z6266,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3715,Z7268,(R Z297 u72 72)⟩,⟨Z1349,(R (R Z4818 u72 72) u103 103),Z1349,Z1349⟩,⟨Z2047,Z5566,Z2047,Z2047⟩,⟨Z2771,Z6540,Z2771,Z2771⟩⟩,⟨⟨Z551,(R Z4000 u72 72),Z7555,Z551⟩,⟨(R u29 Z1505 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2232,Z5839,Z2232,Z2232⟩,⟨(R (R Z2892 u88 88) u128 128),Z6717,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4216,Z7789,(R Z932 u84 84)⟩,⟨Z1770,(R (R Z5014 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u109 Z2364 109),Z6078,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u124 Z3102 124),Z6848,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,Z7061,(R u65 Z125 65)⟩,⟨Z1200,Z4714,Z1200,Z1200⟩,⟨Z1951,Z5432,Z1951,Z1951⟩,⟨(R u113 Z2602 113),Z6367,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3763,Z7351,(R (R Z349 u72 72) u103 103)⟩,⟨Z1384,(R Z4854 u72 72),Z1384,Z1384⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨Z2787,Z6580,Z2787,Z2787⟩⟩,⟨⟨Z688,(R Z4036 u72 72),Z7621,Z688⟩,⟨Z1553,(R (R Z4960 u12 12) u76 76),Z1553,Z1553⟩,⟨(R (R Z2268 u12 12) u60 60),Z5960,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2970 u60 60),Z6742,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u20 Z992 20),Z4364,Z7835,(R u20 Z992 20)⟩,⟨Z1821,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1821,Z1821⟩,⟨(R u109 Z2421 109),Z6118,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3205 u128 128),Z6872,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3274 64),Z6924,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4516,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,Z5100,Z1847,Z1847⟩,⟨(R u113 Z2506 113),Z6170,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3591,Z7138,(R u1 Z201 1)⟩,⟨(R u24 Z1221 24),(R (R (R Z4749 u12 12) u72 72) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z1984,(R Z5482 u103 103),Z1984,Z1984⟩,⟨(R u124 Z2668 124),Z6426,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7514,(R u65 Z446 65)⟩,⟨(R u20 Z1415 20),(R Z4885 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2159,(R Z5753 u103 103),Z2159,Z2159⟩,⟨Z2841,Z6632,Z2841,Z2841⟩⟩,⟨⟨Z767,(R (R Z4086 u12 12) u76 76),Z7734,Z767⟩,⟨(R u64 (R u24 Z1624 24) 64),(R (R Z4982 u12 12) u76 76),(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u109 Z2319 109),Z6008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3023 u60 60),Z6799,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3337,Z6984,(R u1 Z40 1)⟩,⟨Z1131,Z4564,Z1131,Z1131⟩,⟨Z1863,Z5213,Z1863,Z1863⟩,⟨(R u49 Z2523 49),Z6228,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3661,Z7207,Z270⟩,⟨Z1329,(R Z4799 u72 72),Z1329,Z1329⟩,⟨Z2034,Z5544,Z2034,Z2034⟩,⟨Z2754,Z6508,Z2754,Z2754⟩⟩,⟨⟨(R Z507 u76 76),Z3883,Z7537,(R Z507 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2189,(R Z5792 u103 103),Z2189,Z2189⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6676,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4132,Z7770,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,(R (R Z5001 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u45 Z2336 45),Z6050,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3081 124),Z6833,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3427,Z7019,(R u1 Z90 1)⟩,⟨Z1186,Z4649,Z1186,Z1186⟩,⟨Z1930,Z5278,Z1930,Z1930⟩,⟨(R u113 Z2557 113),Z6274,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z308,Z3729,Z7307,Z308⟩,⟨Z1356,(R Z4822 u72 72),Z1356,Z1356⟩,⟨Z2053,Z5594,Z2053,Z2053⟩,⟨Z2775,Z6548,Z2775,Z2775⟩⟩,⟨⟨(R Z560 u76 76),(R Z4009 u72 72),Z7582,(R Z560 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2238,Z5853,Z2238,Z2238⟩,⟨(R u113 Z2928 113),Z6723,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z941 20),Z4316,Z7803,(R u20 Z941 20)⟩,⟨Z1799,(R (R Z5019 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u45 Z2385 45),Z6086,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6852,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3496,Z7082,(R u65 Z129 65)⟩,⟨(R u24 Z1205 24),Z4730,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨(R u113 Z2612 113),Z6374,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z3793,Z7370,Z354⟩,⟨Z1391,(R Z4859 u72 72),Z1391,Z1391⟩,⟨(R u109 Z2115 109),Z5701,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2807,Z6588,Z2807,Z2807⟩⟩,⟨⟨(R Z695 u16 16),(R Z4048 u72 72),Z7694,(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z4965 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2274 124),Z5968,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z2976 124),Z6754,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u24 (R u20 Z996 20) 24),Z4384,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1825,(R (R Z5037 u12 12) u76 76),Z1825,Z1825⟩,⟨(R Z2457 u16 16),Z6130,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,Z6884,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z6894,(R u1 Z4 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),Z4395,(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1830,(R (R Z5043 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u80 Z2479 80),Z6138,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u20 Z153 20),Z3506,Z7088,(R u20 Z153 20)⟩,⟨(R u24 Z1210 24),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3813,Z7390,(R u24 Z363 24)⟩,⟨Z1400,(R (R Z4868 u72 72) u103 103),Z1400,Z1400⟩,⟨Z2136,Z5716,Z2136,Z2136⟩,⟨Z2820,Z6604,Z2820,Z2820⟩⟩,⟨⟨Z714,(R (R Z4062 u12 12) u76 76),Z7706,Z714⟩,⟨(R u93 Z1580 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2290 u76 76),Z5986,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z2986 124),Z6759,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 (R Z3290 u60 60) 64),Z6949,(R u65 Z28 65)⟩,⟨Z1091,Z4534,Z1091,Z1091⟩,⟨Z1852,Z5148,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z6198,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z7146,(R u65 Z233 65)⟩,⟨(R u93 Z1286 93),(R (R Z4760 u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1996,Z5498,Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6436,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z465,Z3856,Z7522,Z465⟩,⟨(R u124 Z1446 124),(R Z4900 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2177,(R Z5764 u103 103),Z2177,Z2177⟩,⟨Z2846,Z6644,Z2846,Z2846⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4096 u12 12) u76 76),Z7742,(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4987 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2324 109),Z6018,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3030 124),Z6808,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z6995,(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z4590 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1868,Z5233,Z1868,Z1868⟩,⟨(R u49 Z2529 49),Z6252,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z290,Z3680,Z7248,Z290⟩,⟨Z1341,(R Z4806 u72 72),Z1341,Z1341⟩,⟨Z2040,Z5552,Z2040,Z2040⟩,⟨Z2760,Z6518,Z2760,Z2760⟩⟩,⟨⟨Z512,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7543,Z512⟩,⟨(R u93 Z1495 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2199,(R Z5817 u103 103),Z2199,Z2199⟩,⟨Z2872,Z6690,Z2872,Z2872⟩⟩,⟨⟨(R u20 Z894 20),(R Z4158 u103 103),Z7776,(R u20 Z894 20)⟩,⟨Z1755,(R (R Z5006 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u109 Z2357 109),Z6066,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u124 Z3092 124),Z6840,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z7029,(R u1 Z101 1)⟩,⟨Z1193,Z4676,Z1193,Z1193⟩,⟨Z1941,Z5420,Z1941,Z1941⟩,⟨(R u49 Z2577 49),Z6284,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z322,Z3738,Z7313,Z322⟩,⟨Z1368,(R (R Z4841 u72 72) u103 103),Z1368,Z1368⟩,⟨Z2070,Z5613,Z2070,Z2070⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4018 u72 72) u103 103),Z7592,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2243,Z5875,Z2243,Z2243⟩,⟨Z2946,Z6732,Z2946,Z2946⟩⟩,⟨⟨(R Z983 u84 84),Z4334,Z7818,(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5024 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u45 Z2396 45),Z6096,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6860,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3261 u128 128),Z6909,(R u1 Z9 1)⟩,⟨(R u20 Z1005 20),Z4408,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1834,(R (R Z5049 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2492 49),Z6146,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3564,Z7093,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z1972,Z5468,Z1972,Z1972⟩,⟨(R u20 Z2647 20),Z6412,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u24 Z372 24),Z3818,Z7493,(R u24 Z372 24)⟩,⟨Z1408,(R Z4875 u72 72),Z1408,Z1408⟩,⟨Z2147,(R Z5730 u103 103),Z2147,Z2147⟩,⟨(R Z2834 u103 103),Z6612,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4070 u12 12) u76 76),Z7713,(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2312 45),Z5994,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6773,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3320,Z6953,(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z4548,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1856,Z5163,Z1856,Z1856⟩,⟨(R u113 Z2515 113),Z6210,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z255,Z3641,Z7156,Z255⟩,⟨Z1304,(R Z4767 u72 72),Z1304,Z1304⟩,⟨Z2001,Z5508,Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z6444,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z491,Z3868,Z7526,Z491⟩,⟨(R u29 Z1483 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2182,Z5772,Z2182,Z2182⟩,⟨(R u24 Z2850 24),Z6658,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4106 u12 12) u76 76),Z7749,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4992 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2329,Z6030,Z2329,Z2329⟩,⟨(R u124 Z3034 124),Z6812,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3382,Z7003,(R u65 Z67 65)⟩,⟨Z1148,Z4616,Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R Z5239 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2550 113),Z6260,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3690,Z7259,(R Z294 u72 72)⟩,⟨Z1346,(R Z4815 u72 72),Z1346,Z1346⟩,⟨Z2044,(R Z5562 u103 103),Z2044,Z2044⟩,⟨Z2768,Z6534,Z2768,Z2768⟩⟩,⟨⟨(R Z536 u12 12),(R Z3992 u72 72),Z7549,(R Z536 u12 12)⟩,⟨(R u93 Z1499 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2223,(R Z5824 u103 103),Z2223,Z2223⟩,⟨(R Z2889 u88 88),Z6713,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z928,Z4194,Z7785,Z928⟩,⟨Z1762,(R (R Z5011 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u109 Z2361 109),Z6072,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R u124 Z3099 124) u128 128),Z6844,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,Z7057,(R u65 Z116 65)⟩,⟨(R Z1197 u88 88),Z4702,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z5425,Z1948,Z1948⟩,⟨(R u49 Z2589 49),Z6362,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z343,Z3758,Z7326,Z343⟩,⟨Z1381,(R Z4850 u72 72),Z1381,Z1381⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5628 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2784,Z6574,Z2784,Z2784⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4030 u72 72),Z7612,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2263 u60 60),Z5954,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2967 u60 60),Z6738,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z988,Z4354,Z7824,Z988⟩,⟨Z1818,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1818,Z1818⟩,⟨(R u109 Z2411 109),Z6108,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3183,Z6866,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3268 64),Z6918,(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),Z4420,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1838,(R (R Z5056 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2498 49),Z6154,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3574,Z7120,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R (R Z4745 u12 12) u72 72) u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨(R u124 Z2662 124),Z6420,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7497,(R u65 Z434 65)⟩,⟨Z1412,(R (R Z4881 u72 72) u103 103),Z1412,Z1412⟩,⟨Z2154,Z5742,Z2154,Z2154⟩,⟨(R Z2838 u103 103),Z6622,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4080 u12 12) u76 76),Z7724,(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),(R (R Z4979 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2316 109),Z6002,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3020 u60 60),Z6796,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3328,Z6964,(R u1 Z37 1)⟩,⟨Z1120,Z4556,Z1120,Z1120⟩,⟨Z1860,Z5176,Z1860,Z1860⟩,⟨(R u113 Z2519 113),Z6218,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3647,Z7202,Z267⟩,⟨Z1323,(R Z4780 u72 72),Z1323,Z1323⟩,⟨Z2031,Z5537,Z2031,Z2031⟩,⟨Z2748,Z6500,Z2748,Z2748⟩⟩,⟨⟨Z503,Z3879,Z7533,Z503⟩,⟨(R u93 Z1487 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2186,Z5784,Z2186,Z2186⟩,⟨(R u64 Z2854 64),Z6666,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4118 u12 12) u76 76),Z7755,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R (R Z4997 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u45 Z2333 45),Z6038,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3044,Z6830,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,Z7013,(R u65 Z71 65)⟩,⟨(R u24 Z1158 24),(R Z4636 u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1920 u103 103),Z5245,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2554 113),Z6268,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z298,Z3719,Z7270,Z298⟩,⟨Z1353,(R Z4819 u72 72),Z1353,Z1353⟩,⟨Z2048,Z5568,Z2048,Z2048⟩,⟨Z2772,Z6542,Z2772,Z2772⟩⟩,⟨⟨Z556,(R Z4004 u72 72),Z7558,Z556⟩,⟨(R u29 Z1506 29),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨(R u49 Z2895 49),Z6718,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4222 u103 103),Z7797,(R Z933 u84 84)⟩,⟨Z1786,(R (R Z5015 u12 12) u76 76),Z1786,Z1786⟩,⟨(R u109 Z2365 109),Z6080,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6849,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,Z7062,(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z4716,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1953,Z5436,Z1953,Z1953⟩,⟨(R u113 Z2603 113),Z6368,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3765,Z7362,(R (R Z350 u72 72) u103 103)⟩,⟨Z1385,(R Z4855 u72 72),Z1385,Z1385⟩,⟨(R u45 Z2084 45),Z5649,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2795,Z6582,Z2795,Z2795⟩⟩,⟨⟨(R Z692 u16 16),(R Z4042 u72 72),Z7625,(R Z692 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2269,Z5962,Z2269,Z2269⟩,⟨(R Z2972 u60 60),Z6743,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u20 Z993 20),Z4366,Z7844,(R u20 Z993 20)⟩,⟨Z1822,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1822,Z1822⟩,⟨(R u109 Z2424 109),Z6120,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3206 u128 128),Z6874,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3278 64),Z6925,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4520,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5101,Z1848,Z1848⟩,⟨(R u113 Z2507 113),Z6178,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,Z7139,(R u65 Z221 65)⟩,⟨(R u24 Z1225 24),(R (R (R Z4750 u12 12) u72 72) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z1986,(R Z5484 u103 103),Z1986,Z1986⟩,⟨(R u124 Z2671 124),Z6428,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3850,Z7515,(R u65 Z447 65)⟩,⟨(R u20 Z1418 20),(R Z4887 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2164,Z5754,Z2164,Z2164⟩,⟨(R u64 Z2842 64),Z6634,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z776,(R (R Z4088 u12 12) u76 76),Z7735,Z776⟩,⟨(R u80 Z1638 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2320 109),Z6010,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3024 u60 60),Z6800,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z6986,(R u1 Z42 1)⟩,⟨Z1139,Z4572,Z1139,Z1139⟩,⟨Z1864,Z5216,Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z6238,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z273,Z3671,Z7210,Z273⟩,⟨Z1330,(R Z4802 u72 72),Z1330,Z1330⟩,⟨Z2035,Z5545,Z2035,Z2035⟩,⟨Z2755,Z6510,Z2755,Z2755⟩⟩,⟨⟨(R Z508 u76 76),Z3884,Z7539,(R Z508 u76 76)⟩,⟨(R u93 Z1491 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2191,(R Z5795 u103 103),Z2191,Z2191⟩,⟨(R u24 Z2859 24),Z6678,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4134,Z7771,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,(R (R Z5002 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u45 Z2337 45),Z6052,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3082 124),Z6834,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3430,Z7020,(R u1 Z91 1)⟩,⟨Z1187,Z4652,Z1187,Z1187⟩,⟨Z1931,(R Z5286 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2558 113),Z6276,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3730,Z7309,Z309⟩,⟨Z1357,(R Z4824 u72 72),Z1357,Z1357⟩,⟨Z2055,Z5598,Z2055,Z2055⟩,⟨Z2776,Z6550,Z2776,Z2776⟩⟩,⟨⟨(R Z561 u76 76),(R Z4010 u72 72),Z7583,(R Z561 u76 76)⟩,⟨(R u29 Z1510 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2239,Z5856,Z2239,Z2239⟩,⟨(R u113 Z2933 113),Z6724,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z962,Z4318,Z7804,Z962⟩,⟨Z1800,(R (R Z5020 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u45 Z2386 45),Z6088,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6853,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,Z7084,(R u65 Z130 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z4732,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1960,Z5457,Z1960,Z1960⟩,⟨(R u113 Z2613 113),Z6378,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3794,Z7375,(R u24 Z356 24)⟩,⟨Z1393,(R Z4863 u72 72),Z1393,Z1393⟩,⟨(R u109 Z2116 109),Z5708,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2810,Z6590,Z2810,Z2810⟩⟩,⟨⟨Z696,(R (R Z4050 u12 12) u76 76),Z7698,Z696⟩,⟨(R u29 Z1566 29),(R (R Z4966 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2276 124),Z5974,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2979,Z6755,Z2979,Z2979⟩⟩,⟨⟨(R u20 Z997 20),Z4386,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1826,(R (R Z5038 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u80 Z2468 80),Z6132,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3211,Z6885,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3258 u128 128),Z6895,(R u1 Z5 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4396,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1831,(R (R Z5045 u12 12) u76 76),Z1831,Z1831⟩,⟨(R Z2482 u128 128),Z6139,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u20 Z160 20),Z3531,Z7089,(R u20 Z160 20)⟩,⟨(R u24 Z1211 24),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1968,(R Z5465 u103 103),Z1968,Z1968⟩,⟨Z2626,Z6406,Z2626,Z2626⟩⟩,⟨⟨(R u24 Z365 24),Z3814,Z7490,(R u24 Z365 24)⟩,⟨Z1402,(R Z4870 u72 72),Z1402,Z1402⟩,⟨Z2138,(R Z5717 u103 103),Z2138,Z2138⟩,⟨Z2822,Z6606,Z2822,Z2822⟩⟩,⟨⟨Z722,(R (R Z4064 u12 12) u76 76),Z7709,Z722⟩,⟨(R u93 Z1581 93),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2299 45),Z5988,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2987 124),Z6769,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,Z6950,(R u65 Z29 65)⟩,⟨Z1095,Z4538,Z1095,Z1095⟩,⟨Z1853,Z5150,Z1853,Z1853⟩,⟨(R u113 Z2512 113),Z6200,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3635,Z7148,(R u65 Z239 65)⟩,⟨(R u93 Z1287 93),(R Z4761 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1998,Z5499,Z1998,Z1998⟩,⟨(R u113 Z2713 113),Z6438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z466,Z3857,Z7523,Z466⟩,⟨(R u124 Z1452 124),(R Z4903 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2178,(R Z5767 u103 103),Z2178,Z2178⟩,⟨(R u24 Z2847 24),Z6648,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4098 u12 12) u76 76),Z7743,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4989 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2325 109),Z6020,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3031 124),Z6809,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,Z6996,(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),(R Z4592 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1869,Z5234,Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,Z3682,Z7249,Z291⟩,⟨Z1343,(R Z4807 u72 72),Z1343,Z1343⟩,⟨Z2041,Z5555,Z2041,Z2041⟩,⟨Z2762,Z6520,Z2762,Z2762⟩⟩,⟨⟨Z524,(R Z3980 u72 72),Z7544,Z524⟩,⟨(R u93 Z1496 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2209,(R Z5819 u103 103),Z2209,Z2209⟩,⟨Z2878,Z6692,Z2878,Z2878⟩⟩,⟨⟨Z908,Z4176,Z7777,Z908⟩,⟨Z1759,(R (R Z5007 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u109 Z2358 109),Z6068,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u124 Z3093 124),Z6841,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7039,(R u1 Z103 1)⟩,⟨Z1194,Z4680,Z1194,Z1194⟩,⟨Z1943,Z5422,Z1943,Z1943⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z323,Z3739,Z7314,Z323⟩,⟨Z1369,(R Z4843 u72 72),Z1369,Z1369⟩,⟨Z2073,Z5615,Z2073,Z2073⟩,⟨Z2781,Z6564,Z2781,Z2781⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4020 u72 72) u103 103),Z7598,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2244,Z5919,Z2244,Z2244⟩,⟨Z2952,Z6734,Z2952,Z2952⟩⟩,⟨⟨(R Z984 u84 84),Z4336,Z7819,(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z5025 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u45 Z2397 45),Z6102,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3158,Z6863,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3263,Z6910,(R u1 Z11 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4414,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1835,(R (R Z5050 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2493 49),Z6148,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3566,Z7096,(R (R Z190 u72 72) u84 84)⟩,⟨(R u24 Z1215 24),(R (R (R Z4742 u12 12) u72 72) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z1973,Z5469,Z1973,Z1973⟩,⟨(R Z2649 u60 60),Z6414,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z3821,Z7494,(R Z375 u16 16)⟩,⟨Z1409,(R (R Z4876 u72 72) u103 103),Z1409,Z1409⟩,⟨Z2150,Z5734,Z2150,Z2150⟩,⟨Z2835,Z6614,Z2835,Z2835⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4074 u12 12) u76 76),Z7714,(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z4975 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2313 109),Z5996,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,Z6774,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,Z6954,(R u65 Z34 65)⟩,⟨(R u24 Z1108 24),Z4550,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1857,(R Z5168 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2516 113),Z6212,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z3642,Z7159,Z261⟩,⟨Z1307,(R Z4769 u72 72),Z1307,Z1307⟩,⟨Z2002,Z5526,Z2002,Z2002⟩,⟨Z2731,Z6494,Z2731,Z2731⟩⟩,⟨⟨Z492,Z3874,Z7528,Z492⟩,⟨(R u93 Z1484 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2183,Z5774,Z2183,Z2183⟩,⟨(R u64 Z2851 64),Z6660,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4108 u12 12) u76 76),Z7750,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1712,(R (R Z4993 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2330 45),Z6032,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3035 124),Z6813,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3384,Z7007,(R u65 Z68 65)⟩,⟨(R u24 Z1149 24),Z4620,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1894,Z5240,Z1894,Z1894⟩,⟨(R u113 Z2551 113),Z6262,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3691,Z7260,(R Z295 u72 72)⟩,⟨Z1347,(R Z4816 u72 72),Z1347,Z1347⟩,⟨Z2045,(R Z5564 u103 103),Z2045,Z2045⟩,⟨Z2769,Z6536,Z2769,Z2769⟩⟩,⟨⟨(R Z537 u12 12),(R Z3994 u72 72),Z7552,(R Z537 u12 12)⟩,⟨Z1500,(R (R Z4926 u12 12) u76 76),Z1500,Z1500⟩,⟨Z2224,(R Z5827 u103 103),Z2224,Z2224⟩,⟨(R (R Z2890 u88 88) u128 128),Z6714,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4196,Z7787,(R Z930 u84 84)⟩,⟨Z1763,(R (R Z5012 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u109 Z2362 109),Z6074,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6845,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,Z7059,(R u65 Z117 65)⟩,⟨(R Z1198 u88 88),Z4704,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z5427,Z1949,Z1949⟩,⟨(R u49 Z2590 49),Z6365,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3759,Z7344,(R Z347 u72 72)⟩,⟨Z1382,(R (R Z4851 u72 72) u103 103),Z1382,Z1382⟩,⟨(R (R Z2081 u72 72) u103 103),Z5634,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2785,Z6576,Z2785,Z2785⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4032 u72 72),Z7613,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5956,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2968 u60 60),Z6740,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4356,Z7825,(R u24 (R u20 Z990 20) 24)⟩,⟨Z1819,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1819,Z1819⟩,⟨(R u109 Z2412 109),Z6114,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3201,Z6869,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3272 64),Z6919,(R u65 Z21 65)⟩,⟨Z1042,Z4456,Z1042,Z1042⟩,⟨Z1845,Z5092,Z1845,Z1845⟩,⟨(R u49 Z2499 49),Z6156,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3575,Z7133,(R u1 Z195 1)⟩,⟨(R u24 (R u20 Z1219 20) 24),(R (R (R Z4746 u12 12) u72 72) u76 76),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z1981,Z5477,Z1981,Z1981⟩,⟨(R u124 Z2665 124),Z6422,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,Z7512,(R u65 Z440 65)⟩,⟨Z1413,(R (R Z4882 u72 72) u103 103),Z1413,Z1413⟩,⟨Z2156,Z5743,Z2156,Z2156⟩,⟨(R Z2839 u103 103),Z6624,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4082 u12 12) u76 76),Z7725,(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R (R Z4980 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2317 109),Z6004,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3021 u60 60),Z6797,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3333,Z6965,(R u1 Z38 1)⟩,⟨Z1127,(R Z4558 u103 103),Z1127,Z1127⟩,⟨Z1861,Z5209,Z1861,Z1861⟩,⟨(R u113 Z2521 113),Z6220,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3649,Z7204,Z268⟩,⟨Z1327,(R Z4782 u72 72),Z1327,Z1327⟩,⟨Z2032,Z5538,Z2032,Z2032⟩,⟨Z2749,Z6502,Z2749,Z2749⟩⟩,⟨⟨Z504,Z3880,Z7534,Z504⟩,⟨(R u93 Z1488 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2187,Z5785,Z2187,Z2187⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6668,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4120 u12 12) u76 76),Z7761,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,(R (R Z4998 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u45 Z2334 45),Z6040,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3051,Z6831,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z88,Z3417,Z7016,Z88⟩,⟨Z1161,(R Z4644 u103 103),Z1161,Z1161⟩,⟨Z1924,Z5256,Z1924,Z1924⟩,⟨(R u113 Z2555 113),Z6270,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3725,Z7273,(R Z299 u72 72)⟩,⟨Z1354,(R Z4820 u72 72),Z1354,Z1354⟩,⟨Z2049,Z5570,Z2049,Z2049⟩,⟨Z2773,Z6544,Z2773,Z2773⟩⟩,⟨⟨Z557,(R Z4006 u72 72),Z7559,Z557⟩,⟨(R u29 Z1507 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2236,Z5848,Z2236,Z2236⟩,⟨(R u113 Z2921 113),Z6720,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z934,Z4240,Z7798,Z934⟩,⟨Z1788,(R (R Z5016 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u45 Z2383 45),Z6082,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6850,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,Z7063,(R u65 Z127 65)⟩,⟨(R u24 Z1203 24),Z4718,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1954,Z5439,Z1954,Z1954⟩,⟨(R u113 Z2604 113),Z6370,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3767,Z7364,(R (R Z351 u72 72) u103 103)⟩,⟨Z1388,(R Z4857 u72 72),Z1388,Z1388⟩,⟨(R u45 Z2090 45),Z5666,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2796,Z6584,Z2796,Z2796⟩⟩,⟨⟨(R Z693 u16 16),(R Z4044 u72 72),Z7690,(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z4962 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u124 Z2271 124),Z5964,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z2973 124),Z6744,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u24 (R u20 Z994 20) 24),Z4368,Z7846,(R u24 (R u20 Z994 20) 24)⟩,⟨Z1823,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1823,Z1823⟩,⟨Z2435,Z6126,Z2435,Z2435⟩,⟨(R Z3207 u128 128),Z6875,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3279 64),Z6930,(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),(R Z4524 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1849,Z5125,Z1849,Z1849⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z7140,(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z4757 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1987,Z5490,Z1987,Z1987⟩,⟨(R Z2677 u84 84),Z6430,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3852,Z7516,(R u65 Z452 65)⟩,⟨(R u20 Z1424 20),(R Z4888 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2170,Z5757,Z2170,Z2170⟩,⟨Z2843,Z6636,Z2843,Z2843⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4090 u12 12) u76 76) u103 103),Z7736,(R u80 Z806 80)⟩,⟨(R u80 Z1644 80),(R (R Z4984 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2321 109),Z6012,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3026 124),Z6801,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z6992,(R u1 Z44 1)⟩,⟨Z1140,Z4576,Z1140,Z1140⟩,⟨Z1865,Z5224,Z1865,Z1865⟩,⟨(R u49 Z2525 49),Z6242,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z281,Z3672,Z7216,Z281⟩,⟨Z1335,(R Z4803 u72 72),Z1335,Z1335⟩,⟨Z2037,Z5547,Z2037,Z2037⟩,⟨Z2756,Z6512,Z2756,Z2756⟩⟩,⟨⟨(R Z509 u76 76),Z3885,Z7540,(R Z509 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2193,Z5800,Z2193,Z2193⟩,⟨(R u64 (R u24 Z2860 24) 64),Z6680,(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4148,Z7772,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1749,(R (R Z5003 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u45 Z2338 45),Z6058,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u124 Z3086 124),Z6836,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7022,(R u1 Z92 1)⟩,⟨Z1190,Z4656,Z1190,Z1190⟩,⟨Z1936,(R Z5288 u103 103),Z1936,Z1936⟩,⟨Z2574,Z6278,Z2574,Z2574⟩⟩,⟨⟨Z310,Z3732,Z7310,Z310⟩,⟨Z1358,(R Z4825 u72 72),Z1358,Z1358⟩,⟨Z2056,Z5604,Z2056,Z2056⟩,⟨Z2777,Z6552,Z2777,Z2777⟩⟩,⟨⟨(R Z562 u76 76),(R Z4012 u72 72),Z7588,(R Z562 u76 76)⟩,⟨(R u93 Z1527 93),(R (R Z4935 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2240,Z5859,Z2240,Z2240⟩,⟨(R u113 Z2934 113),Z6725,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z979,Z4330,Z7808,Z979⟩,⟨Z1801,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1801,Z1801⟩,⟨(R u45 Z2393 45),Z6090,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6856,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z139,Z3501,Z7085,Z139⟩,⟨(R u24 (R u20 Z1207 20) 24),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1962,Z5458,Z1962,Z1962⟩,⟨(R u113 Z2614 113),Z6382,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z357,Z3795,Z7377,Z357⟩,⟨Z1394,(R Z4864 u72 72),Z1394,Z1394⟩,⟨(R u109 Z2121 109),Z5710,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2815,Z6592,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4052 u12 12) u76 76),Z7700,(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),(R (R Z4967 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u124 Z2280 124),Z5976,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z2983 124),Z6756,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u20 Z998 20),Z4388,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1827,(R (R Z5040 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u80 Z2470 80),Z6134,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u64 Z3216 64),Z6887,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3259 u128 128),Z6903,(R u1 Z6 1)⟩,⟨(R u20 Z1003 20),Z4402,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1832,(R (R Z5046 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2490 49),Z6140,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3547,Z7091,(R Z163 u12 12)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1969,Z5466,Z1969,Z1969⟩,⟨Z2628,Z6408,Z2628,Z2628⟩⟩,⟨⟨Z366,Z3816,Z7491,Z366⟩,⟨Z1406,(R Z4872 u72 72),Z1406,Z1406⟩,⟨Z2144,Z5721,Z2144,Z2144⟩,⟨Z2828,Z6608,Z2828,Z2828⟩⟩,⟨⟨Z724,(R (R Z4066 u12 12) u76 76),Z7710,Z724⟩,⟨(R u93 Z1582 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2303 45),Z5990,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z2988 124),Z6771,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3318,Z6951,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),Z4540,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1854,Z5153,Z1854,Z1854⟩,⟨(R u113 Z2513 113),Z6204,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z244,Z3637,Z7153,Z244⟩,⟨(R u93 Z1292 93),(R Z4764 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z5504,Z1999,Z1999⟩,⟨(R u113 Z2714 113),Z6440,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,Z3861,Z7524,Z478⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4904 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2179,Z5769,Z2179,Z2179⟩,⟨(R u64 Z2848 64),Z6654,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4100 u12 12) u76 76),Z7744,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4990 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2326 109),Z6022,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3032 124),Z6810,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,Z7001,(R u65 Z65 65)⟩,⟨Z1146,Z4604,Z1146,Z1146⟩,⟨Z1870,Z5236,Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3684,Z7250,Z292⟩,⟨Z1344,(R Z4809 u72 72),Z1344,Z1344⟩,⟨Z2042,(R Z5559 u103 103),Z2042,Z2042⟩,⟨Z2763,Z6524,Z2763,Z2763⟩⟩,⟨⟨Z531,(R Z3982 u72 72),Z7546,Z531⟩,⟨(R u93 Z1497 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2211,(R Z5821 u103 103),Z2211,Z2211⟩,⟨(R Z2887 u128 128),Z6696,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z926,Z4184,Z7778,Z926⟩,⟨Z1760,(R (R Z5008 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u109 Z2359 109),Z6069,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u124 Z3094 124),Z6842,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z7054,(R u1 Z104 1)⟩,⟨(R Z1195 u88 88),Z4694,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,(R Z5423 u103 103),Z1946,Z1946⟩,⟨(R u49 Z2579 49),Z6352,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z325,Z3741,Z7317,Z325⟩,⟨Z1370,(R Z4848 u72 72),Z1370,Z1370⟩,⟨(R (R Z2078 u72 72) u103 103),Z5616,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2782,Z6570,Z2782,Z2782⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4024 u72 72),Z7600,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2247,Z5922,Z2247,Z2247⟩,⟨Z2965,Z6735,Z2965,Z2965⟩⟩,⟨⟨(R Z985 u84 84),(R Z4338 u103 103),Z7821,(R Z985 u84 84)⟩,⟨Z1815,(R (R Z5027 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u45 Z2398 45),Z6106,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3169 64),Z6864,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3266 64),Z6911,(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4416,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1836,(R (R Z5052 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2494 49),Z6150,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3569,Z7099,(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 Z1216 24),(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1974,(R Z5473 u103 103),Z1974,Z1974⟩,⟨(R u124 Z2659 124),Z6416,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z406,Z3823,Z7495,Z406⟩,⟨Z1410,(R (R Z4877 u72 72) u103 103),Z1410,Z1410⟩,⟨Z2151,Z5738,Z2151,Z2151⟩,⟨(R Z2836 u103 103),Z6616,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4076 u12 12) u76 76),Z7715,(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2314 109),Z5998,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6793,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3324,Z6957,Z35⟩,⟨(R u24 Z1109 24),Z4552,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1858,(R Z5170 u103 103),Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6214,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z3644,Z7165,Z262⟩,⟨Z1316,(R Z4771 u72 72),Z1316,Z1316⟩,⟨Z2003,(R Z5534 u103 103),Z2003,Z2003⟩,⟨Z2734,Z6496,Z2734,Z2734⟩⟩,⟨⟨Z495,Z3875,Z7531,Z495⟩,⟨(R u93 Z1485 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2184,Z5777,Z2184,Z2184⟩,⟨Z2852,Z6662,Z2852,Z2852⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4114 u12 12) u76 76),Z7751,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1723,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1723,Z1723⟩,⟨(R u45 Z2331 45),Z6034,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3037,Z6815,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3385,Z7009,(R u65 Z69 65)⟩,⟨(R u24 Z1154 24),(R Z4624 u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1905 109),Z5241,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2552 113),Z6264,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3710,Z7266,(R Z296 u72 72)⟩,⟨Z1348,(R Z4817 u72 72),Z1348,Z1348⟩,⟨Z2046,(R Z5565 u103 103),Z2046,Z2046⟩,⟨Z2770,Z6538,Z2770,Z2770⟩⟩,⟨⟨Z538,(R Z3996 u72 72),Z7553,Z538⟩,⟨(R u29 Z1503 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2229,(R Z5834 u103 103),Z2229,Z2229⟩,⟨(R (R Z2891 u88 88) u128 128),Z6715,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4198,Z7788,(R Z931 u84 84)⟩,⟨Z1765,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1765,Z1765⟩,⟨(R u109 Z2363 109),Z6075,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6846,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,Z7060,(R u65 Z118 65)⟩,⟨(R Z1199 u88 88),Z4706,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,Z5430,Z1950,Z1950⟩,⟨(R u49 Z2591 49),Z6366,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3761,Z7346,(R (R Z348 u72 72) u103 103)⟩,⟨Z1383,(R Z4852 u72 72),Z1383,Z1383⟩,⟨(R Z2082 u72 72),Z5637,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2786,Z6578,Z2786,Z2786⟩⟩,⟨⟨Z671,(R Z4034 u72 72),Z7618,Z671⟩,⟨(R u93 Z1536 93),(R (R Z4959 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5958,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2969 u60 60),Z6741,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u20 Z991 20),Z4362,Z7833,(R u20 Z991 20)⟩,⟨Z1820,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1820,Z1820⟩,⟨(R u109 Z2420 109),Z6116,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3202,Z6870,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3273 64),Z6923,(R u65 Z22 65)⟩,⟨(R u29 Z1044 29),Z4500,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1846,Z5093,Z1846,Z1846⟩,⟨(R u49 Z2505 49),Z6164,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,Z7137,(R u1 Z200 1)⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R (R Z4747 u12 12) u72 72) u76 76),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z1983,Z5480,Z1983,Z1983⟩,⟨Z2666,Z6424,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z441 65),Z3847,Z7513,(R u65 Z441 65)⟩,⟨Z1414,(R Z4883 u72 72),Z1414,Z1414⟩,⟨Z2158,Z5749,Z2158,Z2158⟩,⟨Z2840,Z6630,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4084 u12 12) u76 76),Z7733,(R u80 Z759 80)⟩,⟨Z1606,(R (R Z4981 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2318 109),Z6006,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3022 u60 60),Z6798,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3335,Z6966,(R u1 Z39 1)⟩,⟨Z1128,(R Z4560 u103 103),Z1128,Z1128⟩,⟨Z1862,Z5211,Z1862,Z1862⟩,⟨Z2522,Z6224,Z2522,Z2522⟩⟩,⟨⟨Z269,Z3651,Z7206,Z269⟩,⟨Z1328,(R Z4783 u72 72),Z1328,Z1328⟩,⟨Z2033,(R Z5543 u103 103),Z2033,Z2033⟩,⟨Z2750,Z6504,Z2750,Z2750⟩⟩,⟨⟨(R Z506 u76 76),Z3881,Z7535,(R Z506 u76 76)⟩,⟨(R u93 Z1489 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2188,Z5788,Z2188,Z2188⟩,⟨(R u24 Z2856 24),Z6674,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4130,Z7769,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,(R (R Z5000 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3080 124),Z6832,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3422,Z7017,(R u1 Z89 1)⟩,⟨Z1167,(R Z4648 u103 103),Z1167,Z1167⟩,⟨Z1925,(R Z5260 u103 103),Z1925,Z1925⟩,⟨(R u113 Z2556 113),Z6272,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3726,Z7285,Z300⟩,⟨Z1355,(R Z4821 u72 72),Z1355,Z1355⟩,⟨Z2050,Z5571,Z2050,Z2050⟩,⟨Z2774,Z6546,Z2774,Z2774⟩⟩,⟨⟨(R Z559 u76 76),(R Z4008 u72 72),Z7581,(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2237,Z5849,Z2237,Z2237⟩,⟨(R u113 Z2927 113),Z6722,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z936,Z4314,Z7801,Z936⟩,⟨Z1789,(R (R Z5017 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u45 Z2384 45),Z6084,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3105,Z6851,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7066,(R u65 Z128 65)⟩,⟨(R u24 Z1204 24),Z4720,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1956,Z5454,Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6372,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3774,Z7365,(R Z352 u103 103)⟩,⟨Z1390,(R Z4858 u72 72),Z1390,Z1390⟩,⟨(R u109 Z2110 109),(R Z5683 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,Z6586,Z2797,Z2797⟩⟩,⟨⟨(R Z694 u16 16),(R Z4046 u72 72),Z7692,(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2273,Z5966,Z2273,Z2273⟩,⟨(R u124 Z2975 124),Z6745,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u24 (R u20 Z995 20) 24),Z4378,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1824,(R (R Z5036 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u64 Z2452 64),Z6128,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3208 u128 128),Z6876,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3280 64),Z6946,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4528,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z5126,Z1850,Z1850⟩,⟨(R u113 Z2509 113),Z6184,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z7143,(R u65 Z227 65)⟩,⟨Z1278,(R Z4758 u72 72),Z1278,Z1278⟩,⟨Z1990,Z5492,Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6432,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3854,Z7517,Z455⟩,⟨Z1440,(R Z4894 u72 72),Z1440,Z1440⟩,⟨Z2171,Z5759,Z2171,Z2171⟩,⟨(R u24 Z2844 24),Z6640,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4092 u12 12) u76 76) u103 103),Z7737,(R u80 Z807 80)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4985 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2322 109),Z6014,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3028 124),Z6803,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z6993,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z4584,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1866,Z5225,Z1866,Z1866⟩,⟨(R u49 Z2527 49),Z6244,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z3675,Z7220,Z282⟩,⟨Z1336,(R Z4804 u72 72),Z1336,Z1336⟩,⟨Z2038,Z5549,Z2038,Z2038⟩,⟨Z2757,Z6514,Z2757,Z2757⟩⟩,⟨⟨Z510,Z3889,Z7541,Z510⟩,⟨(R u93 Z1493 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2197,Z5801,Z2197,Z2197⟩,⟨Z2867,Z6682,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4152,Z7773,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1750,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1750,Z1750⟩,⟨(R u45 Z2339 45),Z6060,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3087 124),Z6837,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7024,(R u1 Z99 1)⟩,⟨Z1191,Z4660,Z1191,Z1191⟩,⟨Z1937,(R Z5290 u103 103),Z1937,Z1937⟩,⟨Z2575,Z6280,Z2575,Z2575⟩⟩,⟨⟨Z320,Z3733,Z7311,Z320⟩,⟨Z1359,(R Z4828 u72 72),Z1359,Z1359⟩,⟨Z2067,Z5608,Z2067,Z2067⟩,⟨Z2778,Z6554,Z2778,Z2778⟩⟩,⟨⟨(R Z563 u76 76),(R Z4014 u72 72),Z7590,(R Z563 u76 76)⟩,⟨(R u93 Z1528 93),(R (R Z4936 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨(R u113 Z2939 113),Z6726,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z980,Z4332,Z7809,Z980⟩,⟨Z1811,(R (R Z5022 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u45 Z2394 45),Z6092,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6857,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3503,Z7086,Z141⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨(R u113 Z2615 113),Z6386,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3799,Z7378,(R u24 Z359 24)⟩,⟨Z1395,(R Z4866 u72 72),Z1395,Z1395⟩,⟨(R u109 Z2122 109),Z5713,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2817,Z6596,Z2817,Z2817⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4054 u12 12) u76 76),Z7702,(R u80 Z709 80)⟩,⟨(R u29 Z1568 29),(R (R Z4968 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2282 124),Z5978,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z2984 124),Z6757,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u20 Z999 20),(R Z4390 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1828,(R (R Z5041 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u80 Z2474 80),Z6136,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3228,Z6892,Z3228,Z3228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35435 ok35435)
