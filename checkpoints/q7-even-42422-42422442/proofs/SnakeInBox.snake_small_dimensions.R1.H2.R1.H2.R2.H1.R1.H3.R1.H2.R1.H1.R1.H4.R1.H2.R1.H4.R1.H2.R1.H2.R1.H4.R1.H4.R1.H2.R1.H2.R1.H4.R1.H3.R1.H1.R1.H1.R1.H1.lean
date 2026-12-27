import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s37831 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306077785) (lf 9076770951952484466724) (lf 57349)) (node (lf 29140078338053) (lf 112159850332176) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 7896017206044386557996) (lf 17114341567) (lf 17114341567)) (node (lf 6510288977) (lf 882802294390292528) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 8121098337) (lf 1138699) (lf 1138699)) (node (lf 25841409253391) (lf 112160789856286) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827885064449117683724) (lf 9298122889031309770816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 1062963871671484496) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745353871) (lf 3506477) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 1130533257969762312) (lf 16309182611) (lf 16309182611)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650327059) (lf 3342691) (lf 30238650327059) (lf 30238650327059)) (node (lf 1405158271937331252) (lf 9150395795362336374814) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1117015867454570708) (lf 1130511268542185492) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 112434528969722038816768052) (lf 9076536757075279380502) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1409359877) (lf 136905641107641) (lf 9076861030542101807152) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 9150395787665754980368) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 869299194305118384) (lf 9372080991117006307372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990891) (lf 1107982275759226928) (lf 1990891) (lf 1990891))) (node (node (lf 80999653353768227677749252) (lf 3178761) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 1966192) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898083468) (lf 9150548943038434689100) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 1130533264412213352) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956877) (lf 3473723) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025331) (lf 136353804124246) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 792718755963994124) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856946225) (lf 6051198666989325418510) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7896026205551422750854) (lf 3195253) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564861) (lf 131952938975276) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 792718756635082774) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618382004) (lf 7231871364596804927524) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 11074183301) (lf 2072701) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 9371900831738748370960) (lf 26941055082509) (lf 26941055082509)) (node (lf 179227241136199) (lf 7822284277342989189172) (lf 179227241136199) (lf 179227241136199)) (node (lf 15638241445) (lf 1130538758749208632) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835717) (lf 3490065) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 98967723868206) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192721) (lf 9298276029010826690656) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127639725) (lf 1130538762373087342) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114910844559497) (lf 3227975) (lf 114910844559497) (lf 114910844559497)) (node (lf 31339772698647) (lf 94568469331996) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415315) (lf 1071941932861472780) (lf 135804250415315) (lf 135804250415315)) (node (lf 7583965233) (lf 792711604440793102) (lf 7583965233) (lf 7583965233))) (node (node (lf 12684861581) (lf 3178881) (lf 12684861581) (lf 12684861581)) (node (lf 4362575925) (lf 131954281152576) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 936838892849070116) (lf 8389369933) (lf 8389369933)) (node (lf 136905775538359) (lf 9002803831672416895012) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10134560903) (lf 8523849849) (lf 10134560903) (lf 10134560903)) (node (lf 97318390243469) (lf 98966515908636) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557309071496) (lf 9298276004821570879540) (lf 127557309071496) (lf 127557309071496)) (node (lf 7986798663) (lf 138002668585030) (lf 7986798663) (lf 7986798663))) (node (node (lf 9961376916589078724614) (lf 3473695) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106114751766673) (lf 136351522422836) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206733) (lf 747682759421771784) (lf 15101206733) (lf 15101206733)) (node (lf 9298226494919463764140) (lf 6493893502061884063756) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182981046450943836164) (lf 3424599) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135801968418967) (lf 9371810766343270563868) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526963769431) (lf 137998239318030) (lf 66526963769431) (lf 66526963769431)) (node (lf 1085497268139327664) (lf 7674584206371291693076) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12953313437) (lf 139647641436176) (lf 12953313437) (lf 12953313437)) (node (lf 16980091053) (lf 136353804124246) (lf 16980091053) (lf 16980091053)) (node (lf 8523620447) (lf 936839992360697894) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968232630) (lf 936838887815823396) (lf 9372063017957968232630) (lf 9372063017957968232630))))) (node (node (node (node (lf 155655) (lf 8121032761) (lf 9076843009546522525732) (lf 155655)) (node (lf 1315106070263537668) (lf 138548129792016) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 15101272273) (lf 936845489918836784) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 14167666970339222224960) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 136350046027806) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 1130537660848177232) (lf 16175145189) (lf 16175145189))) (node (node (lf 26939175854093) (lf 3506479) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089971177462849682) (lf 117661435084876) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972254741) (lf 1130537656016338952) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194287) (lf 9076536751577721241612) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256777031044682629126) (lf 3260777) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115288719541) (lf 9371810767442782191646) (lf 106115288719541) (lf 106115288719541)) (node (lf 1007709) (lf 1130522263658627092) (lf 1007709) (lf 1007709)) (node (lf 139104664576213) (lf 7674638250666331865110) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483134469) (lf 1121531563521802424) (lf 9076861034940148318264) (lf 2483134469)) (node (lf 100067236438150) (lf 7896026197850478526480) (lf 100067236438150) (lf 100067236438150)) (node (lf 1459221259950268420) (lf 8855301942174068244526) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7852597349) (lf 101165472202808) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743115) (lf 3293449) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040730767) (lf 9298239989218691383372) (lf 16040730767) (lf 16040730767)) (node (lf 59930564993069) (lf 1130537662458789992) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 97316511015049) (lf 3408193) (lf 97316511015049) (lf 97316511015049)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406084) (lf 882790748511567884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7584211025) (lf 6493992582353198022670) (lf 7584211025) (lf 7584211025))) (node (node (lf 221203) (lf 3309943) (lf 221203) (lf 221203)) (node (lf 2056381) (lf 112162266251316) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 1044920335768289302) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 1139548161054703804) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 9150593946049359642640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564335813) (lf 9371810779537410097204) (lf 14564335813) (lf 14564335813)) (node (lf 16443547845) (lf 1130517868833275972) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046280383705464964) (lf 3162391) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672337) (lf 116559910174766) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513271053890756624) (lf 9372063014101892137072) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507057823917) (lf 6493884492663606050824) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 139648446742556) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1107970729880502284) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507192074449) (lf 936826793187917838) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8117414155484147122316) (lf 94567664025616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 116561923440716) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 1130531060825522212) (lf 15101305037) (lf 15101305037)) (node (lf 136905775440087) (lf 7674674287159932289060) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 11208417415) (lf 8523817073) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 116558702215196) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 138004279394374) (lf 16577798375) (lf 16577798375))) (node (node (lf 9961448981879698046982) (lf 3227941) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 864788446912544912) (lf 112162400469046) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 828747552714588168) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826572574767) (lf 6493920523659648335884) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339626131) (lf 3293529) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 9298239962830412316700) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956297302) (lf 1044920335231418382) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16443662515) (lf 9076536755975767752724) (lf 16443662515) (lf 16443662515))) (node (node (lf 15101075615) (lf 7084252365015470014480) (lf 15101075615) (lf 15101075615)) (node (lf 4362592303) (lf 136354475212896) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 1044926383417786406) (lf 8523603999) (lf 8523603999)) (node (lf 2039929) (lf 1071946878650204196) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 1138821) (lf 136905775554793) (lf 792724798580326438) (lf 1138821)) (node (lf 125356406571173) (lf 6715389541134645952528) (lf 125356406571173) (lf 125356406571173)) (node (lf 4362543153) (lf 7822338316140471222316) (lf 4362543153) (lf 4362543153)) (node (lf 942181) (lf 1044931880975925296) (lf 942181) (lf 942181))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 131403519221931) (lf 1425454) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629957) (lf 9372026958916594040896) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1062968269717995608) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398543) (lf 3309873) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 138552156323916) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 698139315498287116) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114718439) (lf 7674674273965792755724) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 3195245) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 9372026940224896368670) (lf 105565532897460) (lf 105565532897460)) (node (lf 614427) (lf 1130533258775068692) (lf 614427) (lf 614427)) (node (lf 139104933028021) (lf 1107967979624644630) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630814725) (lf 1024123) (lf 8560262142076933308496) (lf 4630814725)) (node (lf 1035927981531652230) (lf 8265006115321614434320) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15369609413) (lf 8855392014166615818286) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3244301) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781442908838841073806) (lf 112161729380396) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855844003982) (lf 9298239993616737894484) (lf 130855844003982) (lf 130855844003982)) (node (lf 68726792233005) (lf 1099008061853302892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9731940489) (lf 3178821) (lf 9731940489) (lf 9731940489)) (node (lf 6936804533563976614036) (lf 139654083887216) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 936833944040112140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129722695761) (lf 7674584203072756809742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 2056383) (lf 112162400469046) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 1107970730551590934) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440148023) (lf 6789194542823244169252) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 4764803079) (lf 2089087) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 9372026932528314974224) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564237449) (lf 8855392017465150701620) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 1130533261996294212) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3391773) (lf 1171471) (lf 1171471)) (node (lf 11216124835161333678096) (lf 138550143057966) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16174948557) (lf 130852286586990) (lf 16174948557) (lf 16174948557)) (node (lf 139104127590605) (lf 6493893499862860808200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 3178833) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 7527082315773431414812) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878962176150) (lf 738675560569667598) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 132507057856689) (lf 1107963581578133518) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613777399822) (lf 105562780467216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 136353133035596) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 1107975678689460260) (lf 16980353237) (lf 16980353237)) (node (lf 140204310421687) (lf 882795691616272420) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1188959098322862084) (lf 8523751489) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 138548935098396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1925323) (lf 9150503900445091135552) (lf 1925323) (lf 1925323)) (node (lf 16577781927) (lf 138004682096710) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3211559) (lf 9731956871) (lf 9731956871)) (node (lf 1080969475564880016) (lf 136351656640566) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132506252353681) (lf 137997836664840) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995246) (lf 6051207673089068548108) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 6641602572536254922782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 1130534357884059662) (lf 136903762043093) (lf 136903762043093)) (node (lf 9224480056519836713138) (lf 6789140491931134230550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15101075601) (lf 9150287701274697891856) (lf 15101075601) (lf 15101075601)) (node (lf 4228309023) (lf 138554572243056) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1071947981182058534) (lf 15101321375) (lf 15101321375)) (node (lf 8121147497) (lf 8560226089090658467876) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 1204363) (lf 136905775456441) (lf 1107976775717666854) (lf 1204363)) (node (lf 1368103) (lf 9371720687753653223440) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 9150666019036560490540) (lf 12953575601) (lf 12953575601)) (node (lf 1925349) (lf 1071953478740197424) (lf 1925349) (lf 1925349))) (node (node (lf 42333143965709) (lf 3350935) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155279) (lf 1671244) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 7896161338824648720460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 1130537661385048152) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 3277113) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987297813) (lf 136353669906516) (lf 64324987297813) (lf 64324987297813)) (node (lf 117112149942421) (lf 738675560435449868) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372026984762366017710) (lf 8707836057283482812428) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 963857191810515078) (lf 3285391) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136352328261812) (lf 95669054717996) (lf 136352328261812) (lf 136352328261812)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 9076770944255903072278) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 13221568645) (lf 2072827) (lf 9076870070726705397868) (lf 13221568645)) (node (lf 15772000427) (lf 9371810759746200797200) (lf 15772000427) (lf 15772000427)) (node (lf 15369543813) (lf 9372080992216517935150) (lf 15369543813) (lf 15369543813)) (node (lf 6778560549) (lf 1071957876786708536) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479126669) (lf 3260687) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 131952938975276) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 139104396091627) (lf 1108015258960576620) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026940557) (lf 3293509) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 6641539521041959993372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 1044920335097200652) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129722499121) (lf 8781388847497343172622) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478164998020038606860) (lf 3359103) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1400987) (lf 138550679928886) (lf 1400987) (lf 1400987)) (node (lf 8389402717) (lf 882795697320525860) (lf 8389402717) (lf 8389402717)) (node (lf 113039213253971786519593046) (lf 7969786163542802956324) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 2617434119) (lf 1148555360443678910) (lf 2617434119) (lf 2617434119)) (node (lf 130304007577771) (lf 86871887822876) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077577) (lf 9298122882434240004148) (lf 15638077577) (lf 15638077577)) (node (lf 7047274535) (lf 1130537660042870852) (lf 7047274535) (lf 7047274535))) (node (node (lf 25840603766799) (lf 3522845) (lf 25840603766799) (lf 25840603766799)) (node (lf 132503030849709) (lf 112162266251316) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712273) (lf 698139315229851656) (lf 1712273) (lf 1712273)) (node (lf 9298240007368016167116) (lf 7674638242969750470664) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3391829) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9371756723147742019612) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 792718756098211854) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1085498367919587504) (lf 6493992585651732906004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12819095695) (lf 123154966773776) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 882796796832153638) (lf 16980353181) (lf 16980353181)) (node (lf 140204310192311) (lf 8707745998485074772004) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 145136608681988) (lf 8389599297) (lf 145136608681988) (lf 145136608681988)) (node (lf 1433647) (lf 95668115193886) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 9150539929242110165056) (lf 59928820162629) (lf 59928820162629)) (node (lf 1621357445551800420) (lf 138005219033158) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10671480971) (lf 3326247) (lf 10671480971) (lf 10671480971)) (node (lf 3557187603) (lf 116561118134336) (lf 3557187603) (lf 3557187603)) (node (lf 16309199059) (lf 1130522262853320712) (lf 16309199059) (lf 16309199059)) (node (lf 140203907735787) (lf 7231862344203410636812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 954862087049461892) (lf 3514795) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558581) (lf 7527055295275178770462) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272277) (lf 792718756500865044) (lf 15101272277) (lf 15101272277)) (node (lf 66528305913909) (lf 7969732112650693017622) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1008911880251736208) (lf 9371657637358869921808) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523341855) (lf 139654889193596) (lf 8523341855) (lf 8523341855)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183)) (node (lf 66528440295481) (lf 9076734923155465437220) (lf 66528440295481) (lf 66528440295481)))))) (node (node (node (node (node (lf 90117) (lf 66528306077753) (lf 8707908128071660404772) (lf 90117)) (node (lf 55528894341157) (lf 116557896908816) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 8855247897879028072492) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1130511270421233712) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 8121098305) (lf 1006739467) (lf 1006739467)) (node (lf 34637770711055) (lf 116558836432926) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947084) (lf 9371909865326282195008) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145191) (lf 1130533262801600592) (lf 16175145191) (lf 16175145191))) (node (node (lf 6420178585566483398790) (lf 3359023) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 138551351017536) (lf 16308936883) (lf 16308936883)) (node (lf 1089988771796639890) (lf 1071941932593037320) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192058031) (lf 8707601870102859120652) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836371475) (lf 3178857) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405189058262908980) (lf 8855301933377975222302) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 778333) (lf 85222083837972) (lf 778333) (lf 778333)) (node (lf 112434676557187076642734132) (lf 747680006213517334) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 2483101701) (lf 136904835801273) (lf 7969930289725995352120) (lf 2483101701)) (node (lf 100617059360903) (lf 9297969740255699828752) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7084369475098456277038) (lf 1613893) (lf 1613893)) (node (lf 133056612319460) (lf 1130538758212337712) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 81000833945388945089052676) (lf 3211529) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 2031736) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730827) (lf 9298122895628379537484) (lf 16040730827) (lf 16040730827)) (node (lf 1941613) (lf 1071984265065775208) (lf 1941613) (lf 1941613))) (node (node (lf 97316511015053) (lf 3506491) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916265447589) (lf 138552827412566) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704738771093) (lf 1130500272888872972) (lf 134704738771093) (lf 134704738771093)) (node (lf 7584211049) (lf 6051207674188580175886) (lf 7584211049) (lf 7584211049))) (node (node (lf 1269787) (lf 3211639) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 138550008840236) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 85222218055702) (lf 2056415) (lf 2056415)) (node (lf 9150688575524852891828) (lf 747687702794911780) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13221666949) (lf 8389566573) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 8265105194513416765456) (lf 59926672416805) (lf 59926672416805)) (node (lf 179226167271430) (lf 8855301945472603127860) (lf 179226167271430) (lf 179226167271430)) (node (lf 16443613413) (lf 107762541969476) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552966797) (lf 3358995) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695688721) (lf 100067235512366) (lf 62125695688721) (lf 62125695688721)) (node (lf 1513271053890756684) (lf 9372063005305799114848) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 130307900154029) (lf 1108019659154571380) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14027202705) (lf 3260743) (lf 14027202705) (lf 14027202705)) (node (lf 65424767508519) (lf 112160655638556) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 1130534357749841932) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107241) (lf 7674638246268285353998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14832345229) (lf 85771570872336) (lf 14832345229) (lf 14832345229)) (node (lf 4362575917) (lf 136352327729216) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 1130517866685792292) (lf 6241755165) (lf 6241755165)) (node (lf 140204444672231) (lf 9076590807967389319204) (lf 140204444672231) (lf 140204444672231)))) (node (node (node (lf 11208302727) (lf 8523849841) (lf 11208302727) (lf 11208302727)) (node (lf 130304007577765) (lf 100066027552796) (lf 130304007577765) (lf 130304007577765)) (node (lf 127557845942408) (lf 8855301946572114755638) (lf 127557845942408) (lf 127557845942408)) (node (lf 7986798631) (lf 118757658394694) (lf 7986798631) (lf 7986798631))) (node (node (lf 9961448974183116652550) (lf 3490079) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132504104607917) (lf 138550545711156) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 1130494775062216712) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007367613317292) (lf 7674485122781442850828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182981059645553156114) (lf 3178841) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105015642742935) (lf 7822338307344378200092) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769429) (lf 936833944174329870) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986913395) (lf 7969732111551181389844) (lf 7986913395) (lf 7986913395))) (node (node (lf 15100797085) (lf 85771570872336) (lf 15100797085) (lf 15100797085)) (node (lf 16980091037) (lf 138552827412566) (lf 16980091037) (lf 16980091037)) (node (lf 6510338079) (lf 1130517866820010022) (lf 6510338079) (lf 6510338079)) (node (lf 9150697582724241866934) (lf 972867685371658276) (lf 9150697582724241866934) (lf 9150697582724241866934))))) (node (node (node (node (lf 155659) (lf 8120901689) (lf 9003074047650059616292) (lf 155659)) (node (lf 99517413499013) (lf 139647641436176) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 7896071249239915102252) (lf 17114325167) (lf 17114325167)) (node (lf 1013431976714764496) (lf 1130517867491098672) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3162371) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122169870) (lf 138549069316126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323589) (lf 9371954901322555981888) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 1130538760359821392) (lf 16712016101) (lf 16712016101))) (node (node (lf 44531361898509) (lf 3178801) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 123158993305676) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1107970729612066824) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718443) (lf 6789194529629104635916) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136901614297269) (lf 7896125284738862252062) (lf 136901614297269) (lf 136901614297269)) (node (lf 778315) (lf 1044920335634071572) (lf 778315) (lf 778315)) (node (lf 139104664576181) (lf 7969786155846221561878) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 9187586568371679461560) (lf 9076861041537218084932) (lf 4630618117)) (node (lf 126456052433063) (lf 9150404794865009737744) (lf 126456052433063) (lf 126456052433063)) (node (lf 1459221260487139332) (lf 9150449847353957941294) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7047258181) (lf 138001057890360) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787531) (lf 3326217) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040681615) (lf 9298276018015710412876) (lf 16040681615) (lf 16040681615)) (node (lf 68727060930637) (lf 1108013062084804712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 3473729) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025301) (lf 139653010145376) (lf 134702591025301) (lf 134702591025301)) (node (lf 8117540287063797563540) (lf 1130511268005314572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7584210993) (lf 6789140487533087719438) (lf 7584210993) (lf 7584210993))) (node (node (lf 1286299) (lf 3424633) (lf 1286299) (lf 1286299)) (node (lf 1564851) (lf 116560312827956) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1130531059885998102) (lf 1728667) (lf 1728667)) (node (lf 69827109511283) (lf 8707610890496253411364) (lf 69827109511283) (lf 69827109511283)))) (node (node (node (lf 1006706695) (lf 1139548161054572732) (lf 1006706695) (lf 1006706695)) (node (lf 90673421238059478307651620) (lf 9371954874934276915216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077637) (lf 8855355988668131672116) (lf 15638077637) (lf 15638077637)) (node (lf 16443547813) (lf 1044942876092203076) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582794) (lf 3277079) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 117659421818926) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396716473473078755344) (lf 9372081028500401651824) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 139104396091597) (lf 6789032397843495747592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 82814444134824463330082835) (lf 3391821) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 6641602571436743295004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 1130538755796418572) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192074417) (lf 1044913185855422478) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302559) (lf 95667175669776) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 117661435084876) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 1062939682415673380) (lf 16980386013) (lf 16980386013)) (node (lf 136905775440055) (lf 7969822192339821985828) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 747680011046158471) (lf 8523817057) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 130304812884109) (lf 117658213859356) (lf 130304812884109) (lf 130304812884109)) (node (lf 1486246156249423882) (lf 7822338327135587500096) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 15638257831) (lf 129752774836294) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387275) (lf 3309861) (lf 96216999387275) (lf 96216999387275)) (node (lf 1080969475564880044) (lf 116560447045686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579089) (lf 1130504670667014152) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438324271) (lf 7231790286609372577804) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117108525670547) (lf 3342681) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 94568603549726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297300) (lf 1130531059349127182) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16577880275) (lf 9076861015148939018260) (lf 16577880275) (lf 16577880275))) (node (node (lf 12953297041) (lf 7526974222785304559632) (lf 12953297041) (lf 12953297041)) (node (lf 4362592287) (lf 138553498501216) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1130531060959739942) (lf 15101321431) (lf 15101321431)) (node (lf 8121147509) (lf 1098968476817080356) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 1204357) (lf 136905775554777) (lf 7674638259462424887334) (lf 1204357)) (node (lf 125355869642884) (lf 7822194185559232315408) (lf 125355869642884) (lf 125355869642884)) (node (lf 11806208975238779568176) (lf 8265060173910305767468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1130531061630828592) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3285391) (lf 24740957888523) (lf 24740957888523)) (node (lf 105015240155303) (lf 1474612) (lf 105015240155303) (lf 105015240155303)) (node (lf 121509793800333) (lf 9298276011418640646208) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 1130533263338471512) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 3424565) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638464533) (lf 139651667968076) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1130484879725854732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773452463) (lf 8707800028486463782924) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532423) (lf 3244397) (lf 118208171532423) (lf 118208171532423)) (node (lf 1116998273120780468) (lf 9298275992726942973982) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 104576584825608356753915930) (lf 1071941933398343700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641205941) (lf 8560262110191096102934) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 9463472261) (lf 1040507) (lf 9076861048134287851600) (lf 9463472261)) (node (lf 3154485291) (lf 8855301925681393827856) (lf 3154485291) (lf 3154485291)) (node (lf 13758931077) (lf 9150666020136072118318) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3162383) (lf 95117487743109) (lf 95117487743109)) (node (lf 8781505959783715651726) (lf 116559775957036) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071978771065159822) (lf 9372026969911710318676) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 110016824881924623630630956) (lf 1130537662727225452) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 97316510998665) (lf 3195205) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424759972) (lf 138555109113976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 1130517865075179532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129722695729) (lf 7969732108252646506510) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (node (lf 1466539) (lf 117659958689846) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 69826975260727) (lf 7231916400593078714404) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1543626759) (lf 8523800687) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307602444) (lf 9298275985030361579536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15637979273) (lf 9150539922645040398388) (lf 15637979273) (lf 15637979273)) (node (lf 7449944167) (lf 1071964473856475204) (lf 7449944167) (lf 7449944167))) (node (node (lf 17043571204107) (lf 3440925) (lf 17043571204107) (lf 17043571204107)) (node (lf 11216124835161333661712) (lf 139649654702126) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14027432081) (lf 698134917183275016) (lf 14027432081) (lf 14027432081)) (node (lf 139104127590573) (lf 7674485120582419595272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3211601) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091735) (lf 7896017197248293535772) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1130493675953225742) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507057660081) (lf 9076861011850404134926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546511) (lf 112159850332176) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 792724804284579878) (lf 14832803997) (lf 14832803997)) (node (lf 135805995245751) (lf 7674728330355460833316) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1188959098322862084) (lf 8523620417) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488486540) (lf 139648446742556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663115) (lf 9298077853035035983936) (lf 1663115) (lf 1663115)) (node (lf 1108016365787996326) (lf 134150821412934) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 96217938927759) (lf 3227943) (lf 96217938927759) (lf 96217938927759)) (node (lf 1080969475564863632) (lf 138550679928886) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839167571) (lf 936833943771676680) (lf 5839167571) (lf 5839167571)) (node (lf 13503584177088541573166) (lf 6125057699778824273932) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 810733704834072708) (lf 3408225) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 7527046288075924013086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272279) (lf 738675560972320788) (lf 15101272279) (lf 15101272279)) (node (lf 2007157) (lf 7231862349700968775702) (lf 2007157) (lf 2007157))) (node (node (lf 105563720745104) (lf 9297861653864642740240) (lf 105563720745104) (lf 105563720745104)) (node (lf 8523341879) (lf 139654083887216) (lf 8523341879) (lf 8523341879)) (node (lf 1827031) (lf 1130534359494672422) (lf 1827031) (lf 1827031)) (node (lf 8121147481) (lf 8707800041680603316260) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 80273610948740) (lf 136905775325369) (lf 9076861025044543668262) (lf 80273610948740)) (node (lf 56628540203047) (lf 7084360451406527102992) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559225) (lf 9298239971626505338924) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1130534360165761072) (lf 1990885) (lf 1990885))) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 131404458762415) (lf 1736788) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 9150539935839179931724) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 1108004265991782488) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035389090457605750796) (lf 3309881) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 138552693194836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007239381) (lf 1130493675819008012) (lf 134705007239381) (lf 134705007239381)) (node (lf 1974385) (lf 8707908114877520871436) (lf 1974385) (lf 1974385))) (node (node (lf 963870386419851410) (lf 3309935) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499755) (lf 105564659515436) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 738675561106538518) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 9076861016248450646038) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000375941) (lf 2089211) (lf 9076897092324469669996) (lf 10000375941)) (node (lf 15772016811) (lf 9371864802941729341456) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 8855256909476329340980) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1130534360702631992) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552868493) (lf 3375377) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 136350985551916) (lf 26941189365777) (lf 26941189365777)) (node (lf 62128917192781) (lf 9150666047623862812768) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057873101) (lf 1130538762238869612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114910844559501) (lf 3342661) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 7895918118056491204636) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254295) (lf 1130531059214909452) (lf 65426915254295) (lf 65426915254295)) (node (lf 7584161873) (lf 9002749776382260445198) (lf 7584161873) (lf 7584161873))) (node (node (lf 85837127663780156267462668) (lf 3383707) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 139650191573046) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1130511269615927332) (lf 6510321693) (lf 6510321693)) (node (lf 113038991888536552793096246) (lf 8560081973902582349860) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764917767) (lf 1148555360443547838) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 1277980) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638143113) (lf 9150666023434607001652) (lf 15638143113) (lf 15638143113)) (node (lf 7986864231) (lf 1107993270875504708) (lf 7986864231) (lf 7986864231))) (node (node (lf 25840603750411) (lf 3359007) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783057) (lf 116560312827956) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079633) (lf 1130484879457419272) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 7674674271766769500168) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004465171) (lf 3424597) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 7896071240443822080028) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 882790748645785614) (lf 1777753) (lf 1777753)) (node (lf 8892402629997261095088) (lf 6789140490831622602772) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14966579343) (lf 131951059927056) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 138552693194836) (lf 12685058205) (lf 12685058205)) (node (lf 9298167940976408625308) (lf 1130511269750145062) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 135805189939383) (lf 8781532974780047196196) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 9731907719) (lf 8389533793) (lf 9731907719) (lf 9731907719)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 9298113881832055013440) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621361843598311524) (lf 1130522267685158992) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11745222795) (lf 3375405) (lf 11745222795) (lf 11745222795)) (node (lf 7717953587) (lf 117660629778496) (lf 7717953587) (lf 7717953587)) (node (lf 14295916691) (lf 1044920334828765192) (lf 14295916691) (lf 14295916691)) (node (lf 16175194347) (lf 738667309400621068) (lf 16175194347) (lf 16175194347))) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 7822230222052832739358) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930389) (lf 1130500273425743892) (lf 136904298930389) (lf 136904298930389)) (node (lf 68727329169461) (lf 8560027923010472411158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 123158188507280) (lf 94567664025616) (lf 123158188507280) (lf 123158188507280)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 828759098861748272) (lf 1826975) (lf 1826975)) (node (lf 66528440164409) (lf 8560262117887677497380) (lf 66528440164409) (lf 66528440164409)))))) (node (node (node (node (node (lf 155653) (lf 66528305946681) (lf 8781695104366632828964) (lf 155653)) (node (lf 1315079681447600132) (lf 131951059927056) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12819292319) (lf 9150395803058917769260) (lf 12819292319) (lf 12819292319)) (node (lf 15101321433) (lf 96767425691696) (lf 15101321433) (lf 15101321433))) (node (node (lf 9597722763) (lf 8120967233) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 117658348077086) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114897932) (lf 8855446067257749012544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016103) (lf 1071971070926241872) (lf 16712016103) (lf 16712016103))) (node (node (lf 1187857) (lf 3408175) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 139650862661696) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1130534357481406472) (lf 1744981) (lf 1744981)) (node (lf 17114734831) (lf 8781388846397831544844) (lf 17114734831) (lf 17114734831))) (node (node (lf 47832447049751) (lf 3211625) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405189058732695606) (lf 9150449838557864919070) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 761939) (lf 137998641971220) (lf 761939) (lf 761939)) (node (lf 139104933028083) (lf 6789194535126662774806) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4630585349) (lf 1121531563521933528) (lf 9002947957855609290808) (lf 4630585349)) (node (lf 127005875364007) (lf 9371756716550672252944) (lf 127005875364007) (lf 127005875364007)) (node (lf 1459221260487196741) (lf 8855256906177794457646) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3227913) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 2064508) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027415695) (lf 9371909871923351961676) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930667) (lf 1130534363923857512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059469) (lf 3350935) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916265447573) (lf 139652339056726) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330671253) (lf 828747552983023628) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913489) (lf 675618014128947214) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237595) (lf 3252619) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 105564793733166) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 137998776188950) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 7674593222366639472676) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221798021) (lf 114852565098911132447113276) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 8855401004873196158992) (lf 59926672416781) (lf 59926672416781)) (node (lf 179227241013254) (lf 9150449850652492824628) (lf 179227241013254) (lf 179227241013254)) (node (lf 15906676933) (lf 138001863196740) (lf 15906676933) (lf 15906676933))) (node (node (lf 6346382602072256233604) (lf 3195157) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605713) (lf 105564793733166) (lf 35737416605713) (lf 35737416605713)) (node (lf 1513262256791060496) (lf 9372081019704308629600) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 139104396091621) (lf 1130538762775740532) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674638247921714299016) (lf 3293511) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 65424767508503) (lf 116558702215196) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804653084887) (lf 1098963530625744908) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192107217) (lf 828740401459822606) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607389) (lf 86871082516496) (lf 14832607389) (lf 14832607389)) (node (lf 8389140541) (lf 138551351017536) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 972867689868099620) (lf 8389369885) (lf 8389369885)) (node (lf 140204444672215) (lf 7231952429390097743908) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 10134610055) (lf 8523849825) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511117) (lf 105563585773596) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557846040712) (lf 9371810780636921724982) (lf 127557846040712) (lf 127557846040712)) (node (lf 6912794663) (lf 138003205521478) (lf 6912794663) (lf 6912794663))) (node (node (lf 9961448981879765196810) (lf 3178789) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 132503030833297) (lf 139650057355316) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432081) (lf 792718755695558664) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 3211609) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 9298077833243826683932) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498068) (lf 1130517865209397262) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577896691) (lf 8560027921910960783380) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953313425) (lf 6346382602065745772560) (lf 12953313425) (lf 12953313425)) (node (lf 1564735) (lf 139652339056726) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 972868789379727398) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957162926262) (lf 1044925280483328036) (lf 9372063017957162926262) (lf 9372063017957162926262))))) (node (node (node (node (lf 1161938600137375748) (lf 66527500640313) (lf 9076861023945032040484) (lf 1161938600137375748)) (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 972874286937866288) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 139648580960286) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 9150666030031676768320) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712081641) (lf 1044953871208480856) (lf 16712081641) (lf 16712081641))) (node (node (lf 26939175854089) (lf 3211569) (lf 26939175854089) (lf 26939175854089)) (node (lf 31339638579237) (lf 131955086458956) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130538755527983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203773485231) (lf 7674638245168773726220) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777044239291965446) (lf 3342697) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 136902151184567) (lf 9150666011339979096094) (lf 136902151184567) (lf 136902151184567)) (node (lf 680011) (lf 1130531059751780372) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 936831191234428950) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483200005) (lf 1121531562716496056) (lf 1071971067906097222) (lf 2483200005)) (node (lf 126455515504774) (lf 9371765723749927010320) (lf 126455515504774) (lf 126455515504774)) (node (lf 11953940565911115702276) (lf 9298023799943902789678) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7047258149) (lf 1130517868027969592) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049483) (lf 3178765) (lf 95118293049483) (lf 95118293049483)) (node (lf 7010555477762724118670) (lf 100067101294636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783577290) (lf 9372062994310682837068) (lf 130856783577290) (lf 130856783577290)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11879456911) (lf 3506497) (lf 11879456911) (lf 11879456911)) (node (lf 134702859460757) (lf 136355548954736) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 85221546967052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856716849) (lf 7231862345302922264590) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302683) (lf 3449251) (lf 1302683) (lf 1302683)) (node (lf 1564843) (lf 131953475846196) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 1062934734277804054) (lf 2056395) (lf 2056395)) (node (lf 69827109511255) (lf 9002758795676143108132) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 1543577607) (lf 1139548160517701820) (lf 1543577607) (lf 1543577607)) (node (lf 90673421184014633310388236) (lf 9150666003643397701648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027366537) (lf 9150503893848021368884) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 1130531062973005892) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 3326231) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 131953073193006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712333) (lf 9372081032898448162936) (lf 1712333) (lf 1712333)) (node (lf 139104396091565) (lf 7674476113383164837896) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 3457357) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 7527046286976412385308) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068439) (lf 698139315632504846) (lf 135804653068439) (lf 135804653068439)) (node (lf 132507191877809) (lf 1062927584633339918) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551816850382935736334) (lf 98965710602256) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389107757) (lf 123158993305676) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 1071946881670430756) (lf 15101304989) (lf 15101304989)) (node (lf 136905775308983) (lf 8560118002699601379364) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1122313) (lf 8523817025) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 131951865233436) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 7896125303430559924288) (lf 1679563) (lf 1679563)) (node (lf 16577847527) (lf 138004547862598) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956875) (lf 3326245) (lf 9731956875) (lf 9731956875)) (node (lf 1080961229026328720) (lf 117659958689846) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16175079633) (lf 882790748243132424) (lf 16175079633) (lf 16175079633)) (node (lf 69826438291503) (lf 7674512144379207122956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626117) (lf 3359067) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 131951999451166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1062934733740933134) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577880243) (lf 6125057705276382412822) (lf 16577880243) (lf 16577880243))) (node (node (lf 15100780689) (lf 7822122127965194256400) (lf 15100780689) (lf 15100780689)) (node (lf 8523358271) (lf 139653010145376) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1062940781927301158) (lf 1843423) (lf 1843423)) (node (lf 66528440393833) (lf 1107975676206039076) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 1138823) (lf 136905775554745) (lf 936839987327451174) (lf 1138823)) (node (lf 125356406513796) (lf 8855211853688846254096) (lf 125356406513796) (lf 125356406513796)) (node (lf 106115691389105) (lf 8855355984270085161004) (lf 106115691389105) (lf 106115691389105)) (node (lf 1594336947366314084) (lf 1062946279485440048) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 42333143932939) (lf 3293443) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 1490998) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 9372062987713613070400) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 1071975468972752984) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 3424567) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864357) (lf 117661971955796) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 698140415009931276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040911023) (lf 8781587004781436207116) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782210711) (lf 3162479) (lf 118209782210711) (lf 118209782210711)) (node (lf 136351858475188) (lf 9372062969021915398174) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 8707836062781040951318) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10000343173) (lf 1007731) (lf 9076861052532334362712) (lf 10000343173)) (node (lf 11745468587) (lf 9150449830861283524624) (lf 11745468587) (lf 11745468587)) (node (lf 15369674949) (lf 9298239972726016966702) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 1062950677531951160) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3211535) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715618958) (lf 117659287601196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783577230) (lf 9150666042126304673878) (lf 130856783577230) (lf 130856783577230)) (node (lf 110016382146554406048989228) (lf 1108015258624950299) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697043081) (lf 3227973) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 139654620758136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 972862741059141644) (lf 1761367) (lf 1761367)) (node (lf 7584194641) (lf 8560027918612425900046) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164980977407000588) (lf 3416479) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466523) (lf 131953610063926) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1130494776941264932) (lf 6510321749) (lf 6510321749)) (node (lf 65428660084791) (lf 792723699068698660) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617368583) (lf 115457101795695841518534718) (lf 2617368583) (lf 2617368583)) (node (lf 97318390292645) (lf 9372062961325334003728) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143185) (lf 9298113875234985246772) (lf 15638143185) (lf 15638143185)) (node (lf 7986815079) (lf 1130534361507938372) (lf 7986815079) (lf 7986815079))) (node (node (lf 25839664226315) (lf 3473693) (lf 25839664226315) (lf 25839664226315)) (node (lf 106114751783085) (lf 100067638165556) (lf 106114751783085) (lf 106114751783085)) (node (lf 1843409) (lf 1130480481410842632) (lf 1843409) (lf 1843409)) (node (lf 130307497500845) (lf 7674584199774221926408) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 3244369) (lf 14161207443) (lf 14161207443)) (node (lf 135802505339063) (lf 8855247889082935050268) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270019068054) (lf 747682759824424974) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132506789224625) (lf 6051207677487115059220) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12819095703) (lf 116557896908816) (lf 12819095703) (lf 12819095703)) (node (lf 12953559197) (lf 139651667968076) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 1130500274633703462) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 7969876235535350530084) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 145136138895364) (lf 8389599345) (lf 145136138895364) (lf 145136138895364)) (node (lf 8707709974640019669132) (lf 1294366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 9371864829330008408128) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 138005084799046) (lf 1908841) (lf 1908841))) (node (node (lf 10671497359) (lf 3260711) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (node (lf 5704933395) (lf 1130517864806744072) (lf 5704933395) (lf 5704933395)) (node (lf 13503584177088541540398) (lf 6493992581253686394892) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 954848892909928580) (lf 3473761) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 7895981169550786134046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1130493676355878932) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727597867093) (lf 738672806958759958) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 123155906789520) (lf 9371648630159615164432) (lf 123155906789520) (lf 123155906789520)) (node (lf 4228243487) (lf 138555109113976) (lf 4228243487) (lf 4228243487)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351)) (node (lf 8121147449) (lf 8781587017975575740452) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1089541) (lf 136905641238745) (lf 7674674293757002055728) (lf 1089541)) (node (lf 1324114368627269638) (lf 7527082309176361648144) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12953559217) (lf 9298276000423524368428) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1098975076504469552) (lf 1925351) (lf 1925351))) (node (node (lf 42334217674757) (lf 3482023) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403519221903) (lf 1753174) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 9371900864724097204300) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943819) (lf 1130538760896692312) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605734408) (lf 3359035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101716973740197) (lf 139652204838996) (lf 101716973740197) (lf 101716973740197)) (node (lf 121510599237781) (lf 747682759690207244) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946281) (lf 9003074034455920082956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 963870385950048390) (lf 3342703) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 112161729380396) (lf 417835) (lf 417835)) (node (lf 1810587) (lf 747682760361295894) (lf 1810587) (lf 1810587)) (node (lf 9298276040563618513108) (lf 6494001601647080685604) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 11074117765) (lf 2056435) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438154) (lf 7896161305839299887120) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117111747289221) (lf 9297978767246163886132) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1130537659237564472) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049477) (lf 3408145) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395921) (lf 9298240000213807661152) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873069) (lf 1130537662861443182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11879456905) (lf 3162439) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8855148809891132719132) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 1062934733606715404) (lf 65426780905495) (lf 65426780905495)) (node (lf 7584161841) (lf 9076536752677232869390) (lf 7584161841) (lf 7584161841))) (node (node (lf 10537312397) (lf 3408255) (lf 10537312397) (lf 10537312397)) (node (lf 2056347) (lf 116561118134336) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 90170355925028) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672243) (lf 8707655926492527198244) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 4765048839) (lf 1148555359906676926) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 127557846040772) (lf 9298239976024551850036) (lf 127557846040772) (lf 127557846040772)) (node (lf 7449927751) (lf 1130538759554515012) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603750407) (lf 3408159) (lf 25840603750407) (lf 25840603750407)) (node (lf 132504104607919) (lf 117659824472116) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101206673) (lf 698140414741495816) (lf 15101206673) (lf 15101206673)) (node (lf 8855504637150434525356) (lf 9076861008551869251592) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190509587) (lf 3539285) (lf 46731190509587) (lf 46731190509587)) (node (lf 100617327796375) (lf 8855301932278463594524) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 1130511268139532302) (lf 53332287348821) (lf 53332287348821)) (node (lf 1085498367919390896) (lf 7231862348601457147924) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191210140077751713934) (lf 136349106503696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 123159664394326) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 91269867552806) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968363734) (lf 9002893903664964468772) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 9731907717) (lf 8389533761) (lf 9731907717) (lf 9731907717)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 8855401031261475225664) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621361844068098150) (lf 1044949473161969744) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10671480967) (lf 3391789) (lf 10671480967) (lf 10671480967)) (node (lf 3691405331) (lf 123158187999296) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 1130531058946473992) (lf 16309215443) (lf 16309215443)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954862087519248516) (lf 3195235) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 66524816023607) (lf 7896017198347805163550) (lf 66524816023607) (lf 66524816023607)) (node (lf 16711885013) (lf 1130504671472320532) (lf 16711885013) (lf 16711885013)) (node (lf 64328208916533) (lf 8707601875600417259542) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 123158188490896) (lf 95667175669776) (lf 123158188490896) (lf 123158188490896)) (node (lf 12953575599) (lf 7084360466799689891884) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 828759096714264624) (lf 17114587295) (lf 17114587295)) (node (lf 8121131113) (lf 8707836070477622345764) (lf 8121131113) (lf 8121131113)))))) (node (node (node (node (node (lf 90119) (lf 8121032793) (lf 9003056033251550101540) (lf 90119)) (node (lf 1315106069726666756) (lf 136349106503696) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 17114325175) (lf 9297969755648862617644) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 138000521019440) (lf 15101305041) (lf 15101305041))) (node (node (lf 11476770955) (lf 7584096321) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 131951999451166) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130305886871749) (lf 9150593972437638709312) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 1130534362313244752) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9346855575561) (lf 3457327) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 116561923440716) (lf 16308953267) (lf 16308953267)) (node (lf 64327403610181) (lf 1098963530357309448) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203907735727) (lf 9002749775282748817420) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256632915856606773254) (lf 3228009) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1405189058732695604) (lf 9298023791147809767454) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 136905641320629) (lf 792716002487304214) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409392645) (lf 1121531563521933496) (lf 9002983986652628320312) (lf 1409392645)) (node (lf 127005875298439) (lf 7084369458605781860368) (lf 127005875298439) (lf 127005875298439)) (node (lf 1459212463857246212) (lf 9371765740242601426990) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 86321394720907) (lf 3260681) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 2080894) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966988943) (lf 9150666036628746534988) (lf 14966988943) (lf 14966988943)) (node (lf 68726792478797) (lf 1099005862830047336) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 3375425) (lf 9731956873) (lf 9731956873)) (node (lf 101716973625493) (lf 131956428636256) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 1130504670935449612) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856913457) (lf 6125057700878335901710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253979) (lf 3277175) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 138550143057966) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 1130517865746268182) (lf 1728715) (lf 1728715)) (node (lf 9298276040562678857908) (lf 7969741127546529169444) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 7231862348606289805445) (lf 1139548161054703836) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 9150548910053085855760) (lf 59926403915789) (lf 59926403915789)) (node (lf 1468229559387742214) (lf 9298023803242437673012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906676901) (lf 936856485035114564) (lf 15906676901) (lf 15906676901))) (node (node (lf 7526974222789667537028) (lf 3277077) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 112161863598126) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052884082704) (lf 9298276037806919712880) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 132507057823949) (lf 5239505895649074839560) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 131951865233436) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610110881943) (lf 1130537656284774412) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192107185) (lf 882783596988366862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506572181645) (lf 1179664) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 139650862661696) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 140204444672183) (lf 828752496087728164) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11208351879) (lf 8523849793) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 112160655638556) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766004360) (lf 9298239977124063477814) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040927463) (lf 127553751547974) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961448981879765196806) (lf 3195173) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 132504104607889) (lf 105565330604086) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 1130500272620437512) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826572574827) (lf 6124985642184786214924) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182981059645553156100) (lf 3277145) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802505322647) (lf 9150539909450900865052) (lf 135802505322647) (lf 135802505322647)) (node (lf 1549304248486510676) (lf 972862741193359374) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16443662547) (lf 8707601874500905631764) (lf 16443662547) (lf 16443662547))) (node (node (lf 15100797073) (lf 6641530507245635469328) (lf 15100797073) (lf 15100797073)) (node (lf 4362592311) (lf 131956428636256) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 1130522264866586662) (lf 6376054815) (lf 6376054815)) (node (lf 9372058511608756486326) (lf 1062939679261245476) (lf 9372058511608756486326) (lf 9372058511608756486326))))) (node (node (node (node (lf 1106053) (lf 113643491687329514818043960) (lf 9076870031144286797860) (lf 1106053)) (node (lf 98967590576260) (lf 6641602564839673528336) (lf 98967590576260) (lf 98967590576260)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1130522265537675312) (lf 876645) (lf 876645))) (node (node (lf 7453250302387237781643) (lf 3195139) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524510351) (lf 1409068) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 9298239982621621616704) (lf 130306155323533) (lf 130306155323533)) (node (lf 1117024664621465828) (lf 1130531064315183192) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 44531361898505) (lf 3244337) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 136353133035596) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 698136016963354636) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040943791) (lf 8781442889593360089100) (lf 16040943791) (lf 16040943791))) (node (node (lf 118208171532435) (lf 3178861) (lf 118208171532435) (lf 118208171532435)) (node (lf 136902151184565) (lf 9298239963929923944478) (lf 136902151184565) (lf 136902151184565)) (node (lf 1007699) (lf 1062934734143586324) (lf 1007699) (lf 1007699)) (node (lf 139104933028053) (lf 1071939182068809750) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630683653) (lf 1121530463204868280) (lf 1108015258624950342) (lf 4630683653)) (node (lf 126456052375686) (lf 7822284257551779889168) (lf 126456052375686) (lf 126456052375686)) (node (lf 14295867589) (lf 9371810776238875213870) (lf 14295867589) (lf 14295867589)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093899) (lf 3195149) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959783715651750) (lf 105564659515436) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059750981774) (lf 9372081008709192351820) (lf 122059750981774) (lf 122059750981774)) (node (lf 59930162339885) (lf 1130534364192292972) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 14026940559) (lf 3547567) (lf 14026940559) (lf 14026940559)) (node (lf 134702322458773) (lf 138554572243056) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 137998105100300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7584194665) (lf 738668408912248846) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269907) (lf 3187075) (lf 1269907) (lf 1269907)) (node (lf 1564827) (lf 139650057355316) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1071941933532561430) (lf 1663131) (lf 1663131)) (node (lf 69827109511223) (lf 9076545771971115532324) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 2617319431) (lf 9335178535360133824700) (lf 2617319431) (lf 2617319431)) (node (lf 90673421238059478307651596) (lf 9298239956233342550032) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143173) (lf 9298077846437966217268) (lf 15638143173) (lf 15638143173)) (node (lf 9003074085041038983332) (lf 1062957274601717828) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7527046286980976582788) (lf 3375389) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11216124826914795126800) (lf 136351119769646) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206733) (lf 85221278965768) (lf 15101206733) (lf 15101206733)) (node (lf 132507057627309) (lf 8781280757807751200776) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 3490125) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 7084360458003596869660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 698140415144149006) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 132507057856721) (lf 1071934784022298638) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960982613777399830) (lf 100065222246416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107741) (lf 131955086458956) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 1098968479434702884) (lf 14832804045) (lf 14832804045)) (node (lf 140204310421719) (lf 8707691955289546227748) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1188959098322862084) (lf 8523751521) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707709976289488486564) (lf 136349911810076) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 8855355995265201438784) (lf 15772262603) (lf 15772262603)) (node (lf 16040911015) (lf 130852286480454) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3162407) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 131953610063926) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 85221278531592) (lf 16174948497) (lf 16174948497)) (node (lf 110621361578709332567834670) (lf 8559955859918876213260) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 117108525670533) (lf 3318163) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 139648580960286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1071941932995690510) (lf 14564384981) (lf 14564384981)) (node (lf 16309182643) (lf 6493992586751244533782) (lf 16309182643) (lf 16309182643))) (node (node (lf 15101075613) (lf 8855139796094808195088) (lf 15101075613) (lf 15101075613)) (node (lf 4228309039) (lf 136355548954736) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 1130533259983028262) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393817) (lf 7969930278730879074340) (lf 66528440393817) (lf 66528440393817))))) (node (node (node (node (lf 1204359) (lf 136905775456473) (lf 1071947978161831974) (lf 1204359)) (node (lf 1026919682631049348) (lf 9150359758868735950864) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12953575609) (lf 8855446056262632734764) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 1130533260654116912) (lf 1892581) (lf 1892581))) (node (node (lf 24740957921293) (lf 3326211) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221927) (lf 1572928) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 9372081002112122585152) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 1130534362850115672) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398541) (lf 3178809) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864341) (lf 131955623329876) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 1130485979237498892) (lf 134704738771155) (lf 134704738771155)) (node (lf 17114718383) (lf 9076734909961325903884) (lf 17114718383) (lf 17114718383))) (node (node (lf 819742003734659206) (lf 3244399) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 9372080983420424912926) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 8781623039076013375510) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 11074084997) (lf 1007723) (lf 9076861061328427384936) (lf 11074084997)) (node (lf 11611234443) (lf 9298023783451228373008) (lf 11611234443) (lf 11611234443)) (node (lf 14295801989) (lf 9298276001523035996206) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 1130533261190987832) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293082253) (lf 3244303) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 123156845821996) (lf 1450033) (lf 1450033)) (node (lf 130856783528078) (lf 9372026971011221946454) (lf 130856783528078) (lf 130856783528078)) (node (lf 110016824881924623227781164) (lf 1108015261108060268) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11879456909) (lf 3260741) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 139654889193596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1130522263121756172) (lf 65426915254343) (lf 65426915254343)) (node (lf 7584194609) (lf 8707601871202370748430) (lf 7584194609) (lf 7584194609))) (node (node (lf 10478164998020038606868) (lf 3539325) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056371) (lf 136351656640566) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 792723704772952100) (lf 6510321741) (lf 6510321741)) (node (lf 69826975031351) (lf 7674638258362913259556) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764852231) (lf 1148555360443678942) (lf 4764852231) (lf 4764852231)) (node (lf 97318390292621) (lf 9372080975723843518480) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335753) (lf 9371900851529957670964) (lf 14564335753) (lf 14564335753)) (node (lf 7047274567) (lf 1098986071620747332) (lf 7047274567) (lf 7047274567))) (node (node (lf 25839664226311) (lf 3490077) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318524526737) (lf 105565196386356) (lf 97318524526737) (lf 97318524526737)) (node (lf 1974481) (lf 698136016694919176) (lf 1974481) (lf 1974481)) (node (lf 139104127393965) (lf 6789194527430081380360) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9150395794262824747036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101206) (lf 1130494775464869902) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1085498367919587536) (lf 6125057704176870785044) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14966579351) (lf 117657408552976) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 1130504672680280102) (lf 14832738461) (lf 14832738461)) (node (lf 140204310323383) (lf 8560172045895129923620) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 145136608681990) (lf 8389599329) (lf 145136608681990) (lf 145136608681990)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 8855392024062220468288) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044900) (lf 135250333057094) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745239183) (lf 3309863) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 112163071557696) (lf 3691421747) (lf 3691421747)) (node (lf 14430150867) (lf 972862740790706184) (lf 14430150867) (lf 14430150867)) (node (lf 13503584176538450182190) (lf 6789140486433576091660) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 954862087519248530) (lf 3490145) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 9150359766565317345310) (lf 1515577) (lf 1515577)) (node (lf 16711885015) (lf 1130494775867523092) (lf 16711885015) (lf 16711885015)) (node (lf 68727597867061) (lf 7674584207470803320854) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 123158188507292) (lf 7084261372214724771856) (lf 123158188507292) (lf 123158188507292)) (node (lf 8523341871) (lf 139654620758136) (lf 8523341871) (lf 8523341871)) (node (lf 14967038111) (lf 1107976778201088038) (lf 14967038111) (lf 14967038111)) (node (lf 66528440295513) (lf 9002947946860493013028) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 872488965) (lf 136905641238713) (lf 936845484885590064) (lf 872488965)) (node (lf 1324114369164140550) (lf 8855247882485865283600) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12953526449) (lf 9372062976718496792620) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 1130537658700693552) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 1835104) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1062977065811017832) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724190736521) (lf 3391803) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 131955757547606) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704738771141) (lf 1130494775330652172) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946257) (lf 9076861010750892507148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963870386419851398) (lf 3482023) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827027) (lf 1130494776001740822) (lf 1827027) (lf 1827027)) (node (lf 9298276040563618513076) (lf 6789149506826970382372) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 13221601413) (lf 2056427) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9150539902853831098384) (lf 1417261) (lf 1417261)) (node (lf 1026937276964839556) (lf 7527136372163099492404) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241477) (lf 1107986673805738040) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093893) (lf 3457297) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622097) (lf 139649520484396) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843418129) (lf 9372026976508780085344) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127639757) (lf 1108016360619688046) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940553) (lf 3211591) (lf 14026940553) (lf 14026940553)) (node (lf 31339772796967) (lf 9150296715071022415900) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1130533258238197772) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129454063665) (lf 747675608167006222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 123158187999296) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820701) (lf 137999715713060) (lf 6241820701) (lf 6241820701)) (node (lf 136905775538391) (lf 8781442902787499622436) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 9597689991) (lf 9408965512754617893054) (lf 9597689991) (lf 9597689991)) (node (lf 103915728511141) (lf 95667980976156) (lf 103915728511141) (lf 103915728511141)) (node (lf 118761216049288) (lf 9372026952319524274228) (lf 118761216049288) (lf 118761216049288)) (node (lf 7449927719) (lf 114359611818054) (lf 7449927719) (lf 7449927719))) (node (node (lf 81604190059559036492267526) (lf 3440927) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 132503030849681) (lf 131953475846196) (lf 132503030849681) (lf 132503030849681)) (node (lf 16174948497) (lf 738675560167014408) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007368015970476) (lf 6051171644292049518604) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46732801187861) (lf 3359063) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 85221681184782) (lf 66526426882133) (lf 66526426882133)) (node (lf 1085498367650955440) (lf 738671707447132180) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10671595665) (lf 138548129792016) (lf 10671595665) (lf 10671595665)) (node (lf 12684992669) (lf 131955757547606) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 137999849930790) (lf 6510338135) (lf 6510338135)) (node (lf 9372063017957968363702) (lf 9076680879959936892964) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 79174032212100) (lf 8389402689) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060943) (lf 105563719991326) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 9150548936441364922432) (lf 59928551661581) (lf 59928551661581)) (node (lf 1621361844068098148) (lf 1130531063778312272) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 11745222791) (lf 3457325) (lf 11745222791) (lf 11745222791)) (node (lf 12282405043) (lf 131954281152576) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1062934733338279944) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735783) (lf 7969732107153134878732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 8855247890182446678046) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711950553) (lf 882790749048438804) (lf 16711950553) (lf 16711950553)) (node (lf 112434676557187077582389332) (lf 9002749780780306956310) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1351717) (lf 105562780467216) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 7822230229749414133804) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1130504673351368752) (lf 1843297) (lf 1843297)) (node (lf 8121131065) (lf 8781623046772594769956) (lf 8121131065) (lf 8121131065)))))))
set_option maxRecDepth 524288 in
private def p37831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12a480b428f851e013c02881c5022640440828f41009e01440258f3f03a60124081808b094e1b946ef8ddd217a0f541df885d06c23d4480c43d588320f527a0c113009e01440e2901100963cfc0e9810507aa133484243d589aa07ea147c28f0092012c028804f020a071482f8f3e851f013c028804b038a044c1479010838b044c028804b00920f547a081c51e9e3d2e14b8f478cde08b20e2c3d500a2012c0e281131e8201247a390c31e96135c3918aa09e8f012c028835d1ac2357c082828d083a135426b8f46838b071454a43d5820a012485f83d5052a42a2861c66b0459430632987230cf942fe024810503a642ec02890bf07aa0a54081905f217a06c41ab836906c60d741df8e790fea38aa85fc049020a074c85d805107aa0a5408184a9094e06c482f836906c60d7442f90bd077e16a47388e790a9e214c2bb8b34a17b10740fd81f309b60f7c17743d5809204140e990bb038a044c0288e051c0e2a541b1835d077e13541ea81faa177022c14f810287ab0f5485cc4d503e942de1ea81f4a16b07ec2e681f2a13b000484e5085a10a026c54c50b3860e0efa858c5cf093942be3ca882aa153074c8548102a15b010c0bc50a980320662449c89312ce159a7a8c853154d3d1e0fe83df05e52c2e4378aa0923305340ce485f9076217a14cc9991231071619e8113009a013c028804b009207147928f871f060a5411441c5867a044c08a8105009e01440258049038a3d2480f9015052a417a0e2c33d020a013c028804b0092071479f905f0226013c02881c52022012c19e828f820a02440248f3f051e0a640e98ddf1bba4254585841d077d236e022801a838b0cf402481c504511296266843e838b236c0898051009607147a38f4105260a5c224804b00a20cf402484a5009217cc25b85a72132153a252c19f03ae358419e822f153a19c47a8885f0f6e2a9a0e2c33d02260414028804903a60a5414f82a51c0a381c0cb9095094a129c0aa83bf0b62071430381f489231914248843ea147173c2d84f45801200047a250a1936223124cac9af132942266b88d6f0b613d3655b898491b70cf4026804f00a2012446d90891e9924e64b78938a113236c19e8105009e0144025804920be08a479f505f83a6065c00c81029e9b08a47c14f4582ca417c2b34ab79362239a46dc33d009a013c028804b156e428c844833d156e428c08a804f00a2012c850833d156e428c0828091009e0144025804916160a5c14a88db1e9e357c30481fd03f617ec25b859908da11c423984551e963d340e4814d033a006c2bb90a902da0e4c7a24f4d87c60f7c26b84550dbe3d2c7a6847f0e3a2c32585cddd16163cfa46dc29511b542ae1bc8a92a153014402585490aee3d443fc8aa291b7013c028804b1e7e108c036804911b542962ff8568a147044c08a8105009a014402580491f0e407c0488f411c0a2c2e0e984a5094e07ec0f98197212217340aa8b0a91db081c44cc89911d9023e0d8808e851b0a4c14683bea0f341e421550a19e920a5480a509d8c5619ec84bd05d0855422679282951f05404e4cc89669f130c5c6294b0b8b620ea40e44ab788460cf40898115020a0244026805100920ff484e8b0b156e06cc04c908503ea41f455883d3046a135470490971f11236e117866b08c505be0b788da956f2c2c84e83fd067a044c08a8091009a013c028804b009242148448a5b03560f540f78ab71c163d0c7c49013212a0a7c1df4ab783562adc11a8f87212242540e4859b077d425e84a8e07077d2ade55b84d710de2ae2844d08507fa0cf452d81ab07aa422411a8aa71076425a844d0a1157d2c2e84e8113022a041404880970136428c0288423211242940f7901f099a135c58590a790de2c32852ca6720fa07d2851c04b009e422485190a107aa06ac0248051009a0cf48448b130bae07248488f86a1470ff453381f514e617bc270883b10ba3d0c1549012a1431c5c2fc83fd213f20ec42e508985ba422452d8aa103de21bc54f508987fa422284ec113213a4214028804b1e82013402881d31f0d42760f0809714b5426e41d82310cde19c442f50998ce208ba84bc3bf1f0e42560a98196a1271db43115091829a065a83ec46d20f9423e53f81e314c9423643d8c2ca1170404159416f937625c20b5c16f02d6006a844d07f154d421e2e78532a10b0b545475083899a11b438b8101096542060f481ef14b141fe41d85f90e2e217283ec5c909c2126283dc9351163269445848c7918e059283cc165126e41de4cc88c6932726944c950758b92126282fd05f118941ce2e5907187ba41be41c884ca0c315ac8308426a0db26c4499506b8852264c4d2893492bf26ec4af5069918225ca833c97311fb26d447e496191362582832c93912de23aa831c3d320ad4186499905f93622592489c913135a234a42cc83b10b1417649989b11309416e34b86daa0b308d41575057846a09ca44ec89d117e046a468c929118326d4468489f913e230282ac7650f41414e2af84f30a254146279853ea09f0c74825504d85fe412e11a83d9077d41260d285c5036d25ee4d788ee911b22344bd8614920f267c48349039376240a4d9c9b51365411e49390459376236a471c97911c526e64dd89b8a0870f641375041913e235a81fc1a5012e06e408d88d1136a22f281ec4710959) (ReplayFast.packedGroup 6 0x230446e51cb84760efa874d0e9126546de0129178a3633fc47f080512362472403988ab115224944b7894711ee477c19e91e11f4a46dc7e4835906ae3fe48ad8f76a36f3fc402891c900e622a44b788f723be0cf48f08fa52396246c4558925128e228c4d88933236e3ddc8ad8ff923a219747fa91ad23c63eda8e8d1d11fe147562c08505089e47528f1c7e90ffe10447fb83810c7a1d9418591db8f46141428f91d4a36f01448e48073115225bc47b91df067a47847d291b723b54786332821ea3bf01448e48073115624944a391cf21f63e928eec66b07a9472e8e491cb23b73fe48ecc66121fd475e282852123ab10ac7e951cba3963e9402891c900e622a44b7891b239e0cf41ac8fc9070a474432e8ff5235a474e2088fb6a3a3472487f51cf8cd608ba8dbc66b236d473620882d0a39701448e491b900e54726012844f1fa543c61a090f100ed471e0e98f30a38b09ec10e51c386d246bc7bb51c18cca087c223833d0a6a1f8a8dfc945231e08728d8cfe123623e948dec051237701dc8dcc8ab124a251c87d51b19fc201447f78077115624944a391b31ff219ac8d88f77236f0da411751b5837a00ec84251b38cc214dc22351b19fc201447f78077115624944a391af8a72110a8d6c297218546ae403867aa35345dc03a51a7927a26bc8d2c8a100e9468e0de800f002e46862908174a33f1ff47fb519d84ca095c1df519ba0da24fa8ccc925128d465e00780170a4646561958178a327107c1cb51918fc21f8c3368f8ea31f25bc47b5181928a460433b518da23a24c28c5c7f11ff146263978678a30f188438c518584ce125406451838c4e19ea8c0c96f131545fe33d917d888a456686889828a4b01a47d28fe10cca01947988003000209ec8a6821d039623e44928947088e14d429b819b0a330d6c7fc408980423d840a680251fa6458400e8dc31b8204140de81750a32149421780c7011216c42a69158a2f709f410e51798c6a141c2155177915645d6492894708891e860df87a0a2e73edc082810d1e624434154829f224e1254244826f095a0f4c2f681f88aaf250c22145558aaa167c2ab51718eca1924311516f8a1210aa8b6d15b22bb45740c5516b809a062c0028074a2d300ec8b3c1bd221945961a48058a2c7107c0f951618046007c77e515f888e06248aec33b1285456e330853d088d45660eb9122a2af44b4028898b22ab01d41b9c96f11510dc61b883ab06e5454e019811f2221454602980830019453e1a1821f21c219f28a6c27b043a037c8a5c8f32293269445b51478026003c0cb5145801e06628a1d0ef00e9016632c8059043d45063b288150fc544fe0a48341043e062c47a833b9332232a19bc33b07460cda89ec5f30a9d268e30a87b912fa26c44d1513b8bf21c1442b507f881641fa5f5cbeb227321fc5f6c87317f12fae5f5886717d944de2cd8595080e216a0cfc03300fe0054064419b833e005c0cd51358f8e0a3a899c03d041d1e9e23684ae8f4305340b946e38f4e186c3d046df8dc6186436f513187520e8442e48ff933e23fa897c7770ef231ea046c4b5095a0234081512d8cae19ea895c233051544a634b8718a24f0214062512588060daa891c14d0331448630b911f8c321c624c6c9251319416e322905aa23b26bc88dc93d088944660148247040d445e0a68178a22b05c419a5113810a040a888c08501911f963b287a28fc31f8430f87e4935b19c4118448587fa121248ac9ad1229443e3d887ad15e908de1378277046e031a886c085018d442e0d881ab018d442627c8770a20f24fc882c9b11341440e18f8172a193432438c5101846e006a86cc44521b201da87fc05121b943f61a1821ea1f719942225093a1260efa87cc05d088d43de17f83bea1eb0e9c1dc826ca1e719bc31150f1843e43be4bd88a08a8705542a18502a1db19bc031822ca1d701cc473c8e721d326c445150e7930e243e4d2890ea1cb19e4871c21d21c325ec4c1495792de255a485c9af1215434e86990d7a1ae01ca86fd0d112a1437622290db80e6436649e90d7935e228286ac2350559256e4d6895aa1a723bc49e821f0f62111a4d5c6670d1d226e44d89aaa1a326bc49e50cf8b3a16bc24c50cd93ae273c0c289c48ecf20f43b350cb8c5610a2864c235077d1d9e3b385b0a18f0c4c316802d04114316315867aa17f08d40458102a17b1e6c4255085829a05d2816c5fd081a2172065c0cb0022033a80fc4bd02351f6641d85f50fb2216a80cc68d202f138c3b050158f2e1e243115011907610042f7885b0cda0f5c2e5884d1f231a5c7a74f8f8bde3e32242c23505aa0aca240c4810b0e12127c6c83b080221727c3c53f12c3258446f4b29964e2ca443e8afc9f0717544264f5188e220fc2fc870b10ba0eb43504f4f9072212c42687650c86188a0bbc177002605f27a4c0370c963d06194821491230034448888e9e7f20ec3de885b0b3e1dc2792c40b10bd129e39386530cf91066316820687ab0d5c11741c5822a0134028804b038a3e3479283d509523e3a1eac1c5009a0144024804f1f06044c7c3804b1e4a0a54372822d045219c47c88853154e0a3e2038858838b044c08a8105009e01440258049038a3d2480f901503a60a54081801908e60a3c7a3902c851f012437284ad0be606620e2c04f00a2012c0e28f3f051e)) (q (ReplayFast.packedGroup 6 0x148c3d1449386b60e5a0e0c41f072e0cf41cc8dc31b823fe442682790806088482688f905e6249438d874b133a1bbc7fa40899fc204146e18dc1038202247e4829f004245847b08365883e47f40de81f307320e5c20282a5864a0c7c1df429f80a2033c30691a88113033c31286110c1a0a7c00291c91fde0a947d285571eee02247fc87fb15450a968e48fef004a3f4c028866b06ca485c7fc429f80a201d491688ab1f4a24944a3921e83b746cc8ef90fc83833f8402880cf0c1a01b46e18dc11f6e04340898f311dfa02140ed8fef12363f242498fa50cd60f54116822f1eee0a9414f834d08be14e41df803f03821bda249c10d1e6201443128105237201d4012802123a63f4c7b08ff30c5e124c7fb8ff90eca480248dc0cf1fc23edc0868f3102263bf40ed8fef010a0144308860d00da370c6e082ab1ff219a49188fa5045a08bc14f836906be117c7bb81c1007e14e437bd1730036072c0a3915e855701448d985370ff6251449e896f135e26a445087bb00ea0cf41a280211eee3d840e9909083b7014430691c9235103a623684b2819f033c3f481db055603a47e488231032207c7f78ff91fee1d8c7f091b30a6e198449f8945136225bc4be88f713521ee442888531fea199c8d6874b1f4a087430a82790d221c62155c04f00961bdc7d240e99fc2076c0678b2b1ff203a41558fa481d3033c0ed8b2b1ff201443f481050cd6487411790c304623bf419e8279243e3cc44a2893d128225bc4d789a5123622844b188b700a20e1403a840f000600848e480e91ec23fbc0e581bd0a6e42940fc4b2b902e3fbc1b28fa5102e48c47f743658cd20144117833d06d2487c7bb893d128614e44d789991142232c8b542ab809e0d0c59591e083b73f8406782ab10323fe47db810d1e62041402881db09263e92155cfe1019e09ac7fc8fc900a2076c1b28fa523d62512135cfc91f6e044c77e810d1e620214082881710223fbc7fb841104d60aac1fe842103820f441e980cb018a00fc01d8fd31ec2141c18b908717550aae082911303b2108454883d305762a3a135c6691b863704346868b17820b0c16487370e562e945cd8ff31fea08d413586970556424a91cc6930d692cae47c8925128e1222426cff9083e370c17882e90ea21d2c7fa828f10a60e6459a8b0507b221e44428b37109a2caa91bc74b1fe948ce0de80c686ab0d3c1aa919ca45f1a3c31f845ea45705240c540cf819e3f82914c663043a087c13c828506863fd47e4874b2447107c178521d8226041c7db86f79e6208c614a90c2819f041411886f7003a0094010916123a63f4c7b08fb7092a06f413380ce8913014487d423180a208c47fc8ff309123e948fa8f770dee0074012802122c247247e98f611fde06f48d98537210a24f42828527135e3fdc4b187ef0acd47d61a4915b23d347848efd18f12891bde1188ff900a21bdc03a44938cc2124a37bc8ab124a251c1b2449386ca25144b788f723c2087419e834904f2417c7bb448984623fe4330805103b6430c8d68279243e3fd44a2869312de266c42986f683b701440828dc31b823edc08681131e623bf40428365127a26bc45091c3003a00940108fd31ec2459c0de801b092612240a885b103b645cc88951c380a201d21b2c661088908c633492230c760d947db8fe12446474c11891c2a3a7044c77e802500423f4c7b0849522cd470e7d2922923d23fba118c66923ea01440868f31244619a41188fef238601d2118c05100ea014433488ab124a251c8e98231055248728e9c8a912de246c45189b112660cf48ef91d2a4473f849118fa5009e48bc7f791b923d23edc02792331f92107c9158396a467013c91951e9809e370c6e0810d02263cc477e808524623f24915922d003a00940108fd31ec2459c8f4849309122a7400d84ff246b17cc2d85231a46248b2919c075246300142ab80891eed155e02783410a72062c46589990aad48be91192291f4948b60279224a457199419e835b23c23ddc47c8539124a251c2235229809e489e8e49225a34e43ea911cfe11fe619a4028822d045e0cf41b48f77244601d400291c91fde14e40c588cb1332250c90f84471f6e19740868ff505523cc2911c27900a222ac4928947133a487c7db810d1e620aa47fa86930e42488632e86f0a43f46b490ecff52437197422251678076041408691671e61482e0de803b018d46c690591b0a433022c11e5193867a464a90bc68f0e96113c7fa8fef10a61fcc8d98537128a48143dc52158c6a3fda243c4870b61484e0288444a4231ef4311520f80a246ca3b4c769077d0d963a8868e86bf0d7c1b283bea41b183487f520b9fc2014430690d8a413229c03b52078cc247e2902c96f13511bbe42986eea40743a403852018a4e0cac3d151f980a214e48fc8446a3ff24fc87d484d8b9621328fec03b026e06f40438257018947ee0de8174a3f324f44a189af133222844658071000a062a8fbc04f21fb198c87e40798d2e1b7203bc077000201e28facfc923e70d6411751f1861647be2088386a3db009421551eb868625bc47b91e0a3d314d429c89191eed479e29a833d0339470e4558925128e08bc8d991c31ff1474e335863b070a1a3c3a891d2a3b71d948ed51e58cca43fa8f1c33d045d477e31d87e90cd61a3c8e487511f6e1fd48f18ff8a3a3) (q (ReplayFast.packedGroup 6 0x457212bcf611f92370c6e0881104ae3fdc19b831706be2b720c0c7e91fc23fbc29c8ed50a3a00848b08f61037a05d428281808a3b14e413242939fc23b540eb8fef00d23ddc29c80671e6219ac7e48293021a48bc7db880b0e962c841afc5f309690a4e7f08ed503ae3fbc0348f770a723f2400780170526009401091611fa63d840de81750a0a149c7fb880503010a4e7f08ed503ae3fbc0348f770a720124132c7f300e1075e02481d700d2489c7d241d7a3923f240248f7703ae3e9413287e9102e20747fc8ff70cc214f41a2915b0ec61bda132c0671e6219ac7bb8049001e005c00a8dc105260d7c082810d020e3edc77e81bd234605cc0ba80c7018a1474291826504ce0ccc24b83ab05fe168411581dd05aa07ca1afd1c900e2228c45589b1124a24cc457894724363fd41af8175036606f477e80830142028c11f8475089e3f4c23f8ff30a3318ec20ec6970e861b721afc6ef23ad0a4e0338f311f9247240248f6102921464038810d020e3edc77e8533020a05240338f310cd601246e18dc1089e3f4c12b8ff5243624fc4a189b11332223c46288cb06be08ac149841d1fee0c5c2868164883b19ac3b287e30fbe151442e435f80920cf40c380d30019095e335874b052e0bc4176822b083a095c1af45198cd6012445188ab13622494499894722b63fe42278fd30fe614d428c850512cf10ac45bc60d08891fce4558925128e110a3bfc021244914ce7fc853d068a45b228ccf610a323fdc297c6350a1a10aa28cc63d0eca1e8c3ce87e305fe0f74198436781b206320ebc07521de02520c0c56712ce2664904409586824782044c181020a022476a8ff11fc2075c22d807f1fde114c009801d006a00cc7e98f611dfa142404a91dd02c23e9402e86650efe111c7db893f128a26c44b789331352473c213842b1fee11fc3088625103e3fcc3a8868f135619a47fa8ff910a61fcc3dc409581123b547f8818103ae04142298fd308b602520ebcfe1020a370c7e485191eee01fc22d8453002600d47f78fd31ec2142445b8fa500ba19943bf853312d23edc29a8537101606740cc8ff90a5e0d9c334863d0eca1a3c3ee81d70e9621723bfc66500ba0414008801300663bf40848f3103a6040c0cb90fb04f20cf48b989448a33041402d807f0efe116c22980351fde3f4c7b085390a3125a6223893d135e258c40585668a5f3fbc7e98f610a123f247fb83370a5e3e2245bc66b045e0cf41b48ff90cc214dc3fd89688eff0cf41a090a48a33202c45b418181123b547f88fe103021fa428c88231032207c7f78ff91fee198429b876323323ddc8ee8fa500ba46cc49f8945127a26c44b789af134226a44b187b908a63f4c31a85070efe21942b251cf803a00e48bc8fd2a333198402d915b128a25bc4d487bb067a0d24852d1cf1f4914667f085190d0a116c2298fef1fa646648528fa4a3fb00d403f50a58a6600d403f88c9214a3bf2299cfd31fde3f243f48f610a1247f47fc88111fee0cdc18b8adb0a5f14bc2cb8532a3fb199429b834312d1429609e81271f6e429479851998fd208bc19e83691ff2198429b89691ec200d403f822d04f223240938efd1e62015c8a8c08323f925a6284802f0ace25944b489b112de24cc4d4842b0c221eea8a6c7c10c45076e02e81da8a333f247f08f7700b6116c7f785390a323e944b5c665119b0d0484945199fc23ddc22d8fef0a721a141178519153922de0a485090316159c466892512d514663e6855483033fc40448ed5229a3f8422d84531fde3f4c0c0809513ba01fc00980351ec214244ea816113ae13dc29585d10b8e277c43b89d882c314d429b8519033902567f780891daa3f847bb805b0a7248543328447127e26c4499888f118a01fc00e803500663d8477e81490a1200340b08095084d06067f880891daa3f848a684531fa6116c7f781311dfa00ac0c091dd1f4a199402e813d024e3edc798808304f647fc1cb81e5032e066c0a38535001a111c8cc889683033fc40448ed51fc245342298fd302623bf4015845b1fde3ddc02d8539242a19942238945128225bc4d288f7116e199402d813d024e3edc7989151010609ec06f8181044148567f08fef1eee14e47f88fa50cd608bc1ac92058aaa2a728ffc665067a0d6c1108ff911f246648d951518cca0174041827b22a2225c44a888f124a25bc4d8894711ee22d42238221030a037a8fed1b1236547ae8ef8446a3d311148d8c0e3231f45244a0514d9f92116c8a68feea2e7463c110516b8cd21a3a8a6c80b154543f62d385a10a9d4296332805d04f6020c10e914d11e223e40e589b1124a223c4a384470a6a448c0cc8f61028e009c0065093a3d2111a595c13300fd242e49989b100ba47fa464c033026201fa3bec90b11dd0aae09889c6853f26bc46440899fe202248d8426b8682087a067c5a70a9d022604487e91fc2014406786110c1a0a7c7f7826b1032207c7fc8ff7236614dc4a2893d12de26bc4d489630f7215a42b3887310de1df43468aff071e2b7a135cfc9053e3fbc04487e91fc2014406786110c1a04141358ff9236614dc15589451e6225bc08688f713523edc91487bb1f4a0cf48e7426b9f9202247f08b2b04d5421e24a843e853f3f848e4829e92371844306853d22b60d1437bc945240a1eea377c5210a4648547e945578656) (ReplayFast.packedGroup 6 0x11b4256417d864a06fc0be51c792e625664da8958a1af205486b51618c5645ba248c02500e9121e21f8491090d45760e581f891a3234420950878ece16c476ac1550a0525a6044867b230618a47f98ff722e21a5c8608ff489131224044867508c909ae32c826a89133b540448fe10cae01442448535088e251449e896f135e262c45091ff225a18a43158ff71fa6147c843916100e91bbe2a4918a89133f8476a8051239e3fe48fc8f7723fe1bbc7d2896923923b54028819b091225144b7898b22ba47548e3448989123b528aec08922ba44b47fb862b1fa6147c843c03f210d4726044865722eb0cf48ba91e092d347247f046ef9fc21bbc8fc8f7712d23edc1ab806907aa08a43378295096147fe8e789971ff147e68e78ff91fc21bbc76a80510112456c29e894512de262c8ae8ff710421fc45f051f3a4360a148df51cf9fc247248f98ed500a2022432b8075003a009401091611fa63d8429091cea3e73f848e486ef10363b54028808900ea00940108fd31ec2435c8cf51d78cae45da8bad17511f1475677e916123a7041c03949ad80d20da44d646ef9f923b5402891c900ea0074012802122c23f4c7b086ef1daa014404486572332473e8be90878112195c89691830c4a421c7f951c99daa01444558925128e02248e0c657088946ee3148801225946e6010807481f703ec00d51a78a72111a8d1c659238946664048088a2e718ac32987270cf145b639e867ca2cf18a43fe912ca2bb18a43f6912ca287195c8be49699fc225a476a50d78eca192490050a58ce247ca4b4c0510112195c4b484449fe310bc2c04f8984ba0efa4d0c7271fea3fe404486751b861d7c42b87f110a633224ced05d22592636455898d0cf1265e3f8808893232634455496b8e2e3c924b4c0890cae251449e896f135e262c450807500ee474c7f9891d8c4e1ccc33c46ef8a0a14843778fd3004a10ac466d0e900e923164378afe9167435c47748a9914201ba42ec10d00dd213620781f28def26c44c844b588da16c2258c4b10b4212d22a2c1cb033114ce0718525935e22ca1afc9a5132d0d4e122863108fe48e2175c77d059d0a6e10e86f111f224944ce40818102038a148c1d30331095e122847f014906364dd891d073d060620f82f2811302240248ff11fc206040c6806100c6017c7bb8fa51e621994148825708b63fbc29c8447128a25bc47b841f027a0e5c19e822104f20a1491b82f0852319943f488231032207c7f78ff91fee14e48d9876306921bda12bc0631f4a017c7988fb704f601240308f770cca003c00a845b1fde14e4223893f128a26c44b78933118a23dc110833d072a0c2c2298fd303ae3d841958ff722f2141c31a802b084a3bf423a81bd0262031a0ebc1490a1200bc0b241c188a23f4a0c6cff1011206047f08dc31b823b540eb8fa50cca06343f488231032207c7f78ff91fee483c29b8763128a24f44b789af1352258c3dd87b9067a0d2442888531eee3fd40e086671f6e1d2c12b8f61083e0e4418f832505d60a6c14883be85d71c6417882eb0d3e1a5c09b827484af142c2b3418d9fe2063404441c180ca3cc4024810d238a23bc4d788a100e647242928fee831b06340328f311fc2075c7d286651daa060402481c11fde095c7db8353020a107c1cb849306be47fa1a9c353127a26bc4508ed51b863704038802122c23d841b2c13706c90d4e7f78fe12366486c7fc8ff50cd21d2c917425780ca3cc4024810d0a4a450c8e241c19fc219946e18dc1239246e40388105021a3edc20f8399072e124c1a9884d209a0704179874b0ea23fd43498ff2831b075c7bb8fe11f4a19940c08049001e005c12b8fef0a72111c4a2893d128625bc4d7899911ee228446585331f6e1514082841f072e0cf40c681cb216a07ec3f9c5ed0c1515167f086651fde3b548c991f88a673f843328ed500ea087403b845f0042458415d8f6122ce2a3c21780c302e9147619e83550712088413c82e884af3ddc7f081d71f4a012412b91f51ff10d7e13c884c84af01247f08ed503ae3e948e4866504ae0d168d3844684af01247f081811daa075c7d282571eed09963b287dc84af14d433491c900ea113c45188ab11523f4c4d8892512de24cc4a388f7238247843b2833d030a3fdc1cb8a750c6a07a48ea41d79daa06047f080691eee0d147f7853903ae1fa440c881f1ff215547fb920f0cc21d8c4a2893d0d1a25bc4d78b1f1352258c3dc886f0ad1075e0348f77068a3fbc0338f31030219ac7f0804904ca14e46e18dc104ae075c0018f6106be0e541cb822b063e0c941fe8279077e0a847fa91b124350d7e19e8359240e3fe21a2c181104647240338f3100d23ddc3358fe10092095c132c105021a3edc20f839704460d6442642579b86370403888ab124a251c8ad921b1ff23fd41ac8395072e08ac1e883fd05420efc18f83031ec21f8c29a81d7804209920c0cfe100923f240c0806100c63ddc7d2866508b63fbc29c88cc83033f840c080491f923b540eb8fef1f4a0a4c7bb800f002a095c0829225004a00848b08fd31ec246d40de8344852714e44b542579daa3e9402491ba83033b547f081d71fde01240078017002a01a40338f771e620a4c0c08105021a041c7db8efd04ae06f422f8175068b10bc06342579fc214e47e48f610292095c7fc920f068a)))) (q (q (ReplayFast.packedGroup 6 0x1f6603491dc8463019c11847a1880e1f622a3c83b2059022602b805d1e4d01662448fe100b2015c79881270f423f8402c805d1f4a12247b080612132015c79880890cea01fc008803908ba15dc2a3904d05520a547fa89a11f6d4136114819502051e867f0805900ae3cc42448f6100c2049c0e9807f00260662196c32d0f413fe629289309fef072c0734ff38c1e1bc27f7c50523293f4e07c801a9f93196490e821e84ef018c14a822c84e309c41d282769eef16642594c5f90e6317a7b0cf7700b2016c7f04dc3825201fa6e0c1290205265e38e867692d3020c071493d805e4582499c0190189246e03187b8922f00e422e48f980c21ee2477c2f105e6235e201904c9197235c1cf89791245231e03190ed0cde0a8415388ca8aaf05347b04387861605e20b0c29721d90166044816100b2201c7f741c180c6429202cc05902c21fa404491991f92265c7fc81c1233d0c7e49288f88383148c195876502ee41542ab83e30bb2185c30c8f4e82c32a8c0448fe103823fbc2448059006a195c6e18dc1070e05847bb8539088e251449e896f135e262c4b185670ad214142ff88c71f6e24cc03f801702f20cac18f838f1fee18a433b871b05e60bc4825840903f5231e8b6808882c30e1c0448fe103823fbc2448059006a195c030814d02c2111c49e89af12c6159c282908502f20e2c871807e870f231c0448fe103823fbc32b8fc9070e3ddc29c91eb04d50e1e7e48fe103823fbc04488c703b63fe424480590cae01840a688ef135e245c4b18983218a44b48dd91830cfa3f4c3128ff71fe6149c856830b22ea0e1c29a88870ad123be477893d043e479c22348c78382022433a8fe11fde246c22e8fa50cae231c7bb8539088e2c844a2855512de19c44c58968918f07047f08fef09123e940318059006a231c0a69079128a25bc4c580890cae45b248dc4891f4a018c7f081c11fde016401a891b214a01fc7fc8537236624f44d789630ace14149028357210a438e0ef9090923712240318fe103823fbc02c80351f92438c7bb88c70112195c29c8447128a25bc4c584a7218a44b47fa8fd3123619bc4b48ff8a1c712240318fef006a3f840a69079128a25bc4c588c70112195c862912d2376460c2538fd30c4a3fdc7f98ff50a4e1a5c856878721e541e624480630112195c22391b30a6a3fe47b0c369033907060e08fe0926704f424448cb845e0d361a683be83830704044865722fd121e015809b0851070624480890c56070202cc08900b2201c2438aa28dcf129c13e90e2890f01643738fa5090e3d847f088cb12663dda465c0890cae14e4223893d128626bc4cc89631196159c915850b06923fdc40a8ff8926702247f080590ab6122433a806112663edc22e8f2580721ee2499c0890cae45f48b648c79f6e1ee609e807e8ddf11b424e4059890e3fbc3738fa51ec202247f087b90dde3ddc8cf848908a23f4c01787e9118e3edc8c991f51ff2122404484511fa618ac3f4865700b22a5490f88f10cf246244d88ff31266190c8ed83891353220c54b48c7891211447e980890c56195c90f888e8ddf1fa42448fef1ec2022403084511fa618ac01786ef1fee1fb42868ff908560d6c2a48937072a06744cc830b028e231a377cf611fde26a404486ef153926a62448fef08a23f4c01780890c5601843f4853513520cf43d88395072e06747fc830b028e1d948c885810a0a41e24d4c089152a0d6c8c5497d84fa1c9c872488f8e7a19e23dccfef1fc23d8424480890cae223c7fb862908a23f4c017850d0f71223e243882115451ee68c6842a8dcf121c7b080891fc2195c2448063214a3fe43738fef0a6e1fdc8d98945128625bc4cc898b1352232c3dc833d06ae48ac7bb47b98912018c8528ff9011208bc3378ff50e46214c33b86110f711b9e244848700c642947fc8f6101123f843f8848900c642947fc80890cae223c7bb81490a7a456c49f8945128626c44b7899912fa262c465818b067a08a4117866f1fea446c7fa8ff910421b9c2a68b20911f122403190a51ff2022432b8357045208bc3378ff5111e14d42a384471e4a24fc4a289b112de25f44c586e722373fdc31487230ced1b9e24480890cae20842288af1166a3f4c3d9862b0c2a1b9c33b488f84f212240cd819d0396004c03f810501e63cc490d89412292039a2a6c5f51e49121e7f092151fde3f247b080890cae223c7d284871eee14e489f44879fde122404486571ec23f24406888f1f4a3bf47e9803903b63fe46e18dc1223626bc4b189830cf646ec8c186251fee3fcc8ba85350a9a152c2b38505090d45d63b280890cae45d404486570336074c79891f31fea19b48f1c6970c45446e04486572235223e0448fc91ec2195c2448063111e3fe433892171eee14e422389431332232c8f1922aa42f3d847e4888f1ff2122403190989dfb00bc862905d22c1223e044880d091214dc8d9893f127a26c44d7888f115e258c2b385050a1614247fb8fd30c9200e421f8475091200e4244806300fe232408281271dfa3cc40138083001a057405152159f9202247f08657242e3f4c315917d2429487e8a18088a43b438433d509986d2426290bc451091148568cc912ca41345f433c5207a2b219e2900c809225947fe2d38558a3f309e407151d58f76184433b51cf8ce208aa8e4c5fb037f) (ReplayFast.packedGroup 6 0x1114868898325063eac09e92511eda49ec0858ef304ce12540cf527b9f4614e409e80590cae1114868898325063eac25887470e762912928c06100fd42662ad845d00720164917925121323f947d28943202604f420f87b900c23dec29c8a43232715a42ff84bd232607ea521c55b137618043f98a42a30b01844c08f01010603840e581992246051c7b28027112d426601c813d0f7200540309098a303172c423509980b227640859289230249ec77d91851fce189c3988677130e26244909013098615ac23a8505018e10fc0de864921323d7a8c0cf75250e3e94313873123014a263008058a327464c58452879de246147be49d980b218042ad89d9250b26ec3f9500b8a0a10fc32286491ece142c80552818a0a10fa928c055245e156c22e803924a23f347f28fa51286251c19d831f027a01fc0308f7b0a720d9e1a089d706ce0882928c55b08ba00e409e807f00c20054917805924a23f1c7b88fa50a7225044a190d11242404c4c1928102163bdc8c28fcf2507189c3988676a503016430084c9098a159439884750a0a3f3c93fc645087d49469179250a4bb18042b45251a4fa260c92e834124a149f602a897b21a209ac7d28f74a4f73e9429c8943202615a293cc1b303f9151604191030056151449852718216020c23d854524e149de0a4802f0a12478402a896512c641b4448829f12f610ac0c3860d01b6088293ac2671f9d49ce0a48509001a49c64988426a4df157454e45458a4a003407081470a8949b685a860b03f549ae0e5833d219949a629c89d6a4cf11447e852598cb249628acc73f22b1255e0888956a4cb15844eb52599f6a3ee47d2845121a249647d9514ba27e1cfc8a551598cae456233fd13f0e7e25ec33f5263837a05da903c4450e4a481a930c98324bf43447d2525d88a23de44069236a4b3260c92c525b88ea032292cc73b2261494602a9250a4af18044ec52558b92125a929c47508f203241338ffca4a3087c4bd8983246d480677d8ef31df23e9431590d113064802927c69722e149360e580e0a497142c4ea49578e76180426489570cf94626041802b23113fe60718ff9084d49267ba8f731de2015c041847b232b46540715247a1be131a8c6cfcd1dee46347e252459f763ecc8c68ef4a48718a4401867aa20700ac88152418c02131291fd05d084948f64bd821e965725f4479860f165548ee39d8676a46f1cec33e52318bf610140ee47838e1212c2317c62f10861e0a917c6590cca3f92840c27b21013dfe31f863d1ee63dfc0179178a44f015c9138f6ca2b311148ac867c9f033de429b8f80a4533db402a8f75244f417c7b7522586824462132c6691022099290fc66f045e006c1828156a3134624881521da336111a90dc46d0931463601591030cae463290bcef11ef63dd47b9865700ae00ac8c691028a7714e429d8feca42b248449a467f930619f633f860d0cf9481677885391dfd47d681f84c6a3e709ac44888f0a3d7191437749af8ff226ba8f3cf7923c318042b551df8bfa07728eec5ef0c15476e6de8dbf0b61468e02b916d23322684335822d04f2039c45a914920da2504222860d0cc23f7c784919f88f610a28ccc0571de63e848af808301c2465645a914920da250445bc8b70851464e2fd87a6a32304440858ef4a3171cfc3928f291e963ce28c4c00d126145d67fc80e0a2db015c7d2894122920384073808304f63bd28afcef308f63e828a7d05d2261452e8709130a12f44c4315802f212d446e88d8fa4a27f01548d1513b8cb208724abc957131544c63158678a237437c26451199f4a44268ef902ca20711ec86550fb905e1d9441650e5804e142423d8426a1c7015c82f50d3a37e3e9285ec027112142ee39f87392005205e40b881d0ee2188a2d3c59f0b4e12ba854c9a11e7941e683c8fb8a133142c7f5508f867a1f9a840c0e32296087283cc5371f85417e7d2866504f646fa4ddc595137540fe7da873f1fc940462f687a69b870cf40cd4b2b86be1bc24ddc599095d26d633190d29363016c8af49af8cb2453a4d3c3cb207d25f632c897c8dcf196437349a58cba47ca149c05d0525267e032905e93330194854498180662caa4bfc05f1b85155e034855692f3012c8d143538e420d4a4bbc04f238925be02e91f4812b017404a496d829e440a4aac8392179253e8088f8e925f420484741b7834a06da0e6c1a7039907460d381d0908b20c442241b9834a06e20ddc1a5037506d60d281b4839f069c0e748559066215246cc92f11b125364bc8976924b25e44a74897924a225a455c925115522564b78894928b25bc4a2494b933e253245fc99f117d222e4da888a929326d44a545939376164a0a5c9bb0295248e4cc89a6924326944aa48af936222ba235c9af08d500364d7800c8c2b260430a491f92fe18522c9c96d0b2511ae4a4846a873f248c1cf48c392420e7a445c91f073d052e461814a801b222c0064895912a003244bc8970019415602b921aa09b0184464502d80ba47827fac83d22113f8631991189f6f20ec89d4fa580ba43ea7c1c5ef22613d8641c8f8287ab01a41ea4f3180ce42ea0abc1af02ad1dc641e877090af20ec42b485b9076216a0e4c1ab03911a8641f86a0909720e4425484990722122423c839108d07760d681dc909f20e442749a180d242624b5c5f912d5)) (q (ReplayFast.packedGroup 6 0x3f3420f839714860cf4085922b1e020d947b245459f46016414f91930a8a3f947f7813d0fd23f8c6de8dbf1eea20247e3841f252646247af836522ea3bea8c4c65900aa052401791891df648dc865923d126145d608591748a8b41342a2810b1df5464e4038fe48a3b3ea428e8fa6a29b3f944068fc6a1bf11e48655077a42a131a2a2cfa31fde018402a85451fc93fbe9338fe293b33fec4048fca8a3b20347cf429f80b2147422d8453053e3c9c7998f2f1e5a0224332813d12ce3c8c29c84471286404c4ec4f3b805611ec8bc84271fde3cea4ecc56913ae2c84260868d163d259e09e904d24a23b7c00e803508f63c84284890b084d25967d290df09890a7e28e845308b6016414f8fa31f4e3e8402b813d12c63db429c8443127e25044a188af2292248480991e724e63bcc0198981002a005c7d08fa700b227648c98f5692c7018482692511de6004c00e810b0332072c8cc456b805e14242b5896512c641b48688966853f1474229845b00b2015414f8fa5127e25044579149124204f483b924124e63bfc0198981209a005400b8f79250e4532944c1bd02ea03142828267084a18c47fe528780b201547d2893f115e25048a4892124e63bfc4a3831f0cca464c7b1802f0292225c06a821ca29b016492989dd13ae274c3458685096226ec3d3846d0a7a17ec24b9001219a1a5c8a652738216028a920c05908b641dc09e8fa51286404c4a08921229224fc457866500aa114c93991e70216490401a807f002a005c02c9193240a4972920c0591f4a41dc22d866524e64902926c74b135549069268058a3cf04f402c845b0146479c01a807f002a49ec0de80c708ea490293dc059240a290a8f3c45b23ce016293bcf55005e1424213847508f2067c1338f7ca4e704f44a3831f128224848a4893f115e0154030904d24a2004c01a8199033a0cf41108279050a495c08589d91dc9495e0518f050e960bc40f49256a49b3e944a1901323cf479c29c925ca3cf3d5428491e6a1cb3bc48728f54a4771424213507780b23e944a190131282452402a845308b63f547ec810b1df241347b985390ad218047ea4fd988a6116c7ea813d00b23f647b9853914853f66030904d24a23be40098083249a0662514c539245527664a19013127e41b401785090ad612f421349378c7a19a4408868e853f04f428e84531fa2116c7f18059145200cc8268f751302005400b89d91fb23f1c91b841f1fa23f8c0c391931ebd061e0a48509005e0154939842701a624c449b829f20ee061c0eb833d06160e427eccfe31fa201648c98fd91ebd48063a584b0a32706f40628175018e099c2e7909988da125a7f5c9d713ba206429d46b79eea3f1c1a089cf0d6e2774334868d0d161f044ed86230e521cd47f486971fcd3f661a092769453147422d8fe300b23bec08589d88d6f0dc429d8a288a3b016484c86b71aa2354c7938f351e663cbc917845101123cb4315813d1216440c76f904d24763c8c4c1897b21a209ac8ad8f2b1e7a107c40d83970a3a0e62781c407077d1ade84c8059027a464c22e86b700ae3fac9178fa51e0624fc4a3810b20da0c7c7ec8fd71e0200cc82689811ef6005400b91852006099c0cf80c508ea06f47b2802f029210a4448863501aa401c110833d06823f3420f8821072d461623c8631084a10a4282802f23f63d927ecc13d00ae3fac7d290d11306251c18f894106be48bc9419287209a49ec900841f230a3f6413382f305d21c6c3a382790cee3f6c3079220a50f015c7f58fa521a2260c085922f230a3be27f5cfa91f42195c315844521a2260c91d4f038d6e015c09e922f1f4a24fc4a08947115e4524490831f1fd63c0c7eb8f7b01463c04943926b81ce49ac110528784f20a148029289200611e439a84c68147020c015847b01c2028c26281cb0366488e2ff81f49e071adc7f58fa521a2260c4a3831f128245249178057027a4a0c93d9201083e3c0c91180e704f20a14178928b0e3618ac33b5223827a4a3a781d28f01c2039c0418279050a3c0c17887471e0948067e291858c5648ea7f5cfa521a2260c4a3831f1282452449f922f00ae04f4030904d230a4a1c94180e101ce020c13c82851df23c0c78292010e8e488c8c646b7827a3f947d18fd10cb20154900862b1f8e107c7f5810b1df641344c0923b1eea26144c192930dee41b44bd822104f20ba4178823f04ce1c6c35b4feb9f463f9432c8fd124023f1c20f813d251a3dd494792908d6f3f9c23c86b72196210c0178feb232e3d7a949c33d06920e5c40d8feca52318ac02a865922ea3bec91d8985130641b429280e701c209e400182e92196099c23c8fe6a51f072c0fd857f13b945d602a91752312060c4eb528d9fa23e8c02a8fe500c241342a2c5451df5464e22891931fc54a2e7ec8fdb2513099c3a382eca50f41b402a81cb0332066c8918147067a088406d889124fa3be40178ee4a4fb440c0138f5ca4f70154900826b1ee548de23a8479033e099c7f3518980aa46228bac08322ea440a900c62b0cf626144c1906d24fa440c03089812401464e7d38fa521a2260c91b8ffaa133156c22e803921323c9c79a8f2f245e022409e92511e4614e42238947063e09ac795927b083e3cbc29c84471286404c8c98058a4f749a479750998ab6117401c805921323ea47d180570cae) (q (ReplayFast.packedGroup 6 0x61a110c11100c24134133845304423ea2133cef300ae3e8401591990396448c7ab850924e1088608880570cae1cfc22289411242061e30084c8828f034c02b80590cca3e944a0894722920c7c133845b028e044413d80e301ce08840c3808306aa3de41b28efe86ab034c02b80591f4a251c18f8665028e09ec110833d022225048a480e30106061c073892106aa1fa41b381850692275c565813109621c5c3f08f0886cf0444778813124ca1d04264435581a6015c02c8fa5128e0c7c332814704f6088408889412292039c4a1901306aa061492e435581a6015c02c8fa5128e0c7c332814704f604444a09149030e0224913414784ce114c22d80d300b23e944a3831f12860cec49f906d0cca015c04481471f723ecc7b78539092604148c8835506ce00cc4648f591f62005400b81bd246605cc0ba8475065614147e086350849124e069808900b2051c7b7826708b63ee429c84531f663e9449f906d0926130c14f8ef4898700ac23d89650ac6109a249c0d3011201640a38f6f04ce116c7dc85391f4a250c809925c84cf034c871826686cb061414fc13113ad099e06980591f4a43444c18943202619940448fbb028e48a41338105232200cc464801524b23eec02c855b0a72117440392831f7a1254919900b0acd099e04480591f76496404480d300b23eec0a392290ab6117440380390a723e9486889831286404c33292831f7a191430089650aca11d494041479f4a24fc02b8061209a46448b68ef50396020c89181991eb2051c85e4187830e039a069cfa3011201647da80d304ce0a7a179c631010600ac12280a520f610a2133c4531fa2116c7f1827b00b204441338efb026241347ba89d7139614ec2af84b11376169c38b89d504ca14a214fc0590112034c2298fd108b63f8c7da811104ce3bec098904d1eea3fac35b426784f6044402a826681a73ed47f2903f245e034c89f897b130644c44038fee84cf020c015847b01c622d483684290c1a42020ebc1cb031317fc0fb41878396370c11041818cce18ec3a1868e81a73ed433f8fe48113016414f80d31e4e3cbc04481891e66116c2288f351e5a061c23d81811dbd06267978665027a354c6a887e900b2202c795841f07320c2c0c484531e5a259c7918539088e24fc83690a103ae3c8401a836500fe3b7c00b8f3a8313201c79a41878c561fa47d2873b23110606099847508f2067c1338f3681a70164179845b08a606047d18fa71f42015c09e89631eda14e4221893f1282250c83688af2292248419d92731de600cc4c08015002e275c0698f57037a48cc0ba80c508ea141413384250c623eaa069c149005e0624069889083030bcc229845b053e016402a813d030e3f8c7ea86651f4a24fc4a0894720da22bc8a48921063e49cc77f80331302413400a80171ef2494c249818125123d8a0c0d06d00aa052401788910852035431882211ffa0d043a8826703023f2a249cfa5128224844b28881098d061e09e845308b61fa402c81870cca3e9449f8943128e41b419d831f0a8a042c4d88a29092600d403f8015002e48047d28947063e250c19d893f20da199402a87e9098623bc0de9233018a05d423a82670a0a173c21284970c6216bc2d68f7d06ca0d9c7e748ef80aa346c68c8ef106ce23bc77b44c38fd2157c29c92051f0248cc33484750d1e189421244938fd219947d2893f20da251c18f810b1452250449084930e361d4430084c308f23d9c7be853906a9124e3328fa5127e41b44a3831f021628a44a1833b027a01542498a4324ee0d9c1aa8f5b1aea35cc477c41f072e23bc1cc4a4382163e9449f906d21ca0d547724a29827a0154030904d24a2004c00e819d22f20cf478382210c7a0a149268f049363199409e80551b7636e477c904d1ee614e41b38fc5083e0d941cb8f5d067a48aa2a2c055030e01647d2893f20da25044909149115e04f422d8fd9014615149328965099211d493d871b006626044d88015246526c609e845b0fd201642498a428a8b04f402a8061209a494400981990396039c13c828524ad124e29c8f811eaa19a47bf868e830f04f4229845b0fd201647e8880b1f8e124c20f8dbf1b7a04f40858efb246e41341b28f75030e3d7a249c7e91486157c4ea84b11376169c3a589ab0c7a14a21aac66500aa0524017889101a626c2179c29f0fd2016409e854500ae0bcc6d98db51f52195c222893f1282250c457914912420cec2498fa708a23e8431592731de61cec40487f123123e7c7d78475083e0e5c1aa819e8a3b3d5c282802f0855124e7d487e90ab61fdc400851d08ba3ebc7d6841f072e435c249833d1eae28a47b642f380ae016409e87e91f4a24fc4a0906d115e45244908dc91ee23fec2288fd724e63c040198981002a005c8c2900304ce067c0628475037a3d9401784270a0a16042ff81ef09861c6c1794f7180b21fa47b8841f1f9a0e5a8c4c941124224fc8368425098614142ff8580a2eb41b402b8f5d1df20524041927d11213dc68ba8fa5128e0c7c49f906d00ae04f47b8826b1f9611448c68fc50066260431580172312432c212802f0a0a47ec7ad518988ea11e493a819e9ee320247b85175827a01849288013033a3f3619e91189b9301647d28947063e250c19d866500ae04f43f4855b08ba00e492888071b92371c7bd853906ce) (ReplayFast.packedGroup 6 0x1144796845b1e6a0164051808881a7002c04489a11e7a3cbc02c80d31e6614dc54e40d388b6114479a8f2d0147018c4648edf08f6440c49a89212316131a005c08900c60164051845b0cd6114c11682791192002c082810b232247f403f8efb1df23bfc1558ee5003a197482a8509127e2504836835f084e10ac25f8ff2801702240518063119219ac116827908a6116c02c814700ae0394069800b1dfe020c23d802b2329002e031866b045a09e446480d300ae08bc19e823b240a3bc422189411286452419d80e30016062a11dc057010600ac0719249229214e44a0844281a7015c069823b02fb463c22140e5828e015c02c80890146018c464866b045a09e4229845b0fb2268425891ad01ca3bfc80080830cc247a2072c05702fa099c89181cb01ca468c8a4802b128246cc784426780ae099c77b8ee5101618042b5426780ae020c01580e309864524284894123663da20bec0571df245447ef41478112028c2298fd100c6232477d805908f6020c335822d04f212c48d682a11f6a0bcc7f38181028e3dd402980e30a4a25443a084c6828f1fa403188c91df6114c7e88dbf1b7a19d4133866b045a08bc201845b00b21f644d0835d077e051c03e817d065a20a20bec02b08f63d7c284860120c1051e02c8fd111923bec23d89bb2436274a040c057088625042d391490102487a069cfd50a723dca051c08900c60164069805706ca070446480a320123c04330810b010611144a0914901c609e487684b081470d94044806311920704069805700b2195c22290d11306028c082810b232201fc1558f0900721c9477c862b0fe219da051c05901a6015c32b844521a2260c4a0835f1242452449f88af20da0d940448063119215140a38451242e028c26485ff0d6e49140be86770fd21604282842521da09e411d80e3000610aa212c0570cae111449f906d084a3be4782842b0006255a212c0570cae111449f906d0106440c4ab8fda82fb195c03188c90c1e18a431584251fba36ec6dc91751fb6231c01a852302f9028e03188c90e4a22d47a5813d0556028c7ed414780b2015c32b8445128224848a480631192070422e80390f7222d42638475028e1844477808312ae038c3dd827921d923be77f87f71e111eee80787f71ffd184601c80570cae111486889831286248c4a0835f2292070403186770c1e18443128425087e1414477866f21da08bc13c833d01c6020c78492050f7523be02b84451286404c8078fff0a6e159a0a3c0570cae111486889831286248c4a0914900c63ee40a390791f863bd433b80830c22038c3dd8279067a08a245ac73f11de3bd4876808323f1130e041847b1ff10da623a86d886cb016435b808900c6034c1b2845106d23eec0888fd700ae130c2ab88b491870fec2104557805611ec2ab48b791fe230a2abc4c712a6254483690d1116d130e02c86b70112018c069836508a20da43a08fba86d3015c32b844521a2260c1b484c3226220247e244c38e7e130a1b4c657088a43444c183690e7e19f21b4c8c924890d96044806308ba00e41b2810500fd0d9635b80d300ae022403183651ff63eec2ab81311e02020c4ab90050cde08b4117827901c645244a08443236614e480483691ef5255e02b905504fe46c22abc6b706ca3eec069845d011212c47fd92691ef619bc02c89bb0b4e258c85d8557201214dc52286fb12ad155e33789ad0e1e155a4b1cffb24d23dec337869712af3fec2ab90090a6e275a2abcffb22e2155c803852d24963d921b2c0d308ba1adc02b80590112018c32b8445128243448a4898306ca12c43378957026208b413c80e301063bd477b873f101a19f24abc0890072245e031807e86cb015c02c89d906c923be39f87251f7d22e617f83308a7719c411640d38112018c02c853b0ab63fbc13388c91df6042c881847b126a24848fa80631e9626047f48efb0e4a042c069453b80b21adc4778fe51fc640fc044806311923bec0418059232212c40e08fed0fee1954031866f21da08bc13c833d06ae3dd4029853b01c622e4292892313064752477c6b700b23f947f18fb5229a255a11dcf731df2014c4b440e78476188a072c0e7000e039245ac8c91e011ade044867f80c63d2c2584565922e49422a2c3570452066c13c8ff68a3b491c22244c39f7620247d844938b4a16bc257442584fe1bc21b3c527087d0d967dc91591ff50d5632b862b22fd0aae0318f4b13023c1214fc5fb03b9021e34f80870479099e7f2845b1fc5051e40687f71f6207047e140d3a20611ec83b408980b202240698f271e523cbc33281471e66116c2288f351e5a088639f92612261051e06980891e5201640a381171dbe41347918f2f030f14e454e414781a63c9c02c80891e5e199479481471e66116c2288f351e5a1cfc898898520da440c1558ede828f034c793805901123cbc79487410c02446a069c08900b2034c02b81471f3a04440c38fa708b611447d48fa10cae1cfc3158445127e2504868906d115e4524490898304ce13242638677006604c446485ff08ea1fa400a8581246614720c3c0590112051c7ce811101a6015c1108f6d0a72110c49f8941115e4524490818708a60a7c133cfa102223bcc8af80830056131c05282bd01c5061e069805900ae051c0448f9d04423db429c8443128224840888fa90e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x25ec454901b00ce19fc80686390941372681c902f046240846e4832d203537266e4902b207240bc32e80531dba14cc75d8eb700ce3b7c806802321fd3b7e022867e9b9340e4817865d00a63b746e1c02521fd276633f900c9153197c8bd4533a0723d4c4ec8533205236fc0298edd04624084086804b115136fe0298edd003a008c010900d1ed6346e32086f3864e0852299c0531dba08c4810810d20721bcc0018533114201da299c0531dba043413f804b0a651bd618a8d1a8de708c4810903904fe014c76e810d009636ec452890f0e564732309c6f30c261bd26ddc05300de3b726dac4751aeb18e42144d1b8c6e0822523c639233d08c60298edd04623c7c00f8d1b2072291c8174d53803e43fa237c46f0d41183e17f836e8463014c76e8231003a008c307900c8463346c0298edd0462406c8d290390cbe346c8688a29888a40ba118cd1b2072014c76e82311ea628a403a4d1b80a63b74027804b203608c47a94a478cba46a2521c5090c2128fe5508aa510c62a9a514c8a113b3434482a902e936301cc877821c9343208c347495180d219fa0b0c01f020e0582491c65d00a2007c08a90dc82c3012c0b046b78bfe07f2307c2610d6d058686d905480a740bc02981610cae183a0b0c05302c2183e22d903682c3183c02981612042115c22890332056267449189511305267639f867892cf045c23d91030e7e41da4b2c47b1531258e23a8445233610a24a8d25f2035248e0b090210e7e022478f80332262260c8688063088a015c24d8f52805300a41208206923700bc18982088c1f014c315860e91df192c10a48b5a1ce19f22a9c5950aa51ade320821280a7014c35b902f11de014c03d88b5201a00dc0b090211d763adc25c845d0cfe406c87181271ea523be0b0902108a6113481b90330e7e195c48d8f5300ae11144a2898b11dd246e093805291df22d48069035237619f481d880d1e9240a2463cab7130a19e245ac161204207fc02981311e3e09c41208a8e912713dc91a47bb806218e48b783131276226410446b7827e40ca2a2c73f064b498433c4053a06a05848108053003a00e401b8035006640ac8068f6b1e3e1424120861080a74944029902e810300cc03f40538a8a0c9478f8033206a15547cd85391ea6014c0b09021010240dc32b8447128e0c7c35b91c520351ade7cd85391ea6014c04090370cae111c49f906d00c61adc819844d205624f48fe8f6a8d6f3e6c7a981612042044493440819f3614e47a9805302c2408422c90330222110c4a089470962452418f86670d6e406c03184b1045a47f413c80808d6f014c0b0902104f619949354545864a3c7c01985448c2318e4103906508550c9681790351f3618447a9805f064a058481081172066113422c91fd205e40ac81b8f6b00b614e40158657243a458233fc66b0c8208bc116821511ae084a308c161204204247cd9035205e0c962aa926884ef193410a426b8482272212ac2b91391058613b8f5304aa406c0b09039205e415449f906d04d63dac192845908ae113481b9035127a40aa192c255203609dc33f4255827a0c9481a826b1ed6095481b8453205600bc2848459206640bc7d2893f20da10ac21386250c7211ec8068f1f006e15a61308212882b039429c825f9126250a12ac659064a40d413b8f5300aa09ac7b58569201a00dc12a9029101a3bf4815864d0426098478f8083004e49447cd814923e5095613b8f5304d63dac1928569201a00dc32c8675206a015475d8eb71e9240ec40086291dfa3f24815833d0c9a084c10a825f04aa0c741df8415104a0e5a2b4c659206a0154016862d06e2431c20c9029047e46ac4c1897b043a09e420f82e886e3196455b898523550c961358f6b08a2115c22d902b205e40cc81b802f1f4a24fc8368ab72196440c23a8f1f0266067c11f826108324032135d02f027a00d448b901b064a40d4228902b08b640dc13b8f5300ae195c2228947063e47f40308f9b04d640a48cb903b00ae1ff41aa4325806a0c9447c8f9a864b40bc01a891b203604f413b8f5300a605fc29c866506e2107c0728943128e404c18f821f067a15a41c881fb03fa0c94193829f037a0eb4204827505d115a62ff833d072e1fa42b443718ab605fc2aa8539203640a41b8834115d9110601b807e84ef09dc220860f88a240aa220c27712fe116c22b902f206e40cc32b844084ef40d43078f6b04ee40dc118901b08a640ac017850912fe00dc80686390856242c8174277a06a017c13b8f25205509de3078f6b04ee201c77e460f8252017c8fe42778ca2196413b901a8ad7202433d454580be01fa261c723207112861038429047e496a24dc11f00fd11060198f1f0e7602221c3c031085608242828386884b19648a54365809e46e21afc49b0b321282196c66500ba09f486942ab805e48ea133ca471492157451f423b8d9e1d6a0c5c62b133a440a0a3c2a91e8d02268a791028017002c0448f2e81470c2c0bb408981460414005808900c6016403f8013003a00e401980351e5a3b7c790847b022e3ca47a58f390cba051c79a845b1e661424213893121a21104072853721523c8a0a3c65d0e4a18ac881893120da43444c284450cee016c79189a1033a3cf41ab87f91e55039602d91a681a71e1431140a380163cbc0698f230146061c79940a38016) (ReplayFast.packedGroup 6 0x3e6c1188147203640bc0298edd009e061c4d5871b0e921d2c8199021023213220c3c0af00ca208c0c3414780ce051a141c665088d02be0298edd1ea6012c057902b004a0e12057c0af2036014c76e8f5300963ad475c8951054240d4227903706e24034011828100e6014c76e810f089240ca140c62d0046196402588a311422adc4bd8419041225e489d821f05ee0f1c1408283070f063447d824e86e302bc80d8387054240d422790370a42254478f80531dba3d4c4ec8475091a40bc8198fa5021e2504490873b098d0a867a980531dba0dc481b844b2066043c150437192a23c7c1c380af2036014c76e8f5314520a84082810d021e408481981bd091a032c11f8261201a008c1b8841885430a847834a2992a23c7c1c380430c4a18b4314900d20760cbc2938217087e030c0bb49519ea6014c76e8107003e02bc80d804b205e19944a8496d804245ba4a8c06f1142434451446198c9a011410944cb807a084a20dc31304090e1e7b580531dba00847a9804b070b0a8403a42d18c02132a150c8a121a202bc80d8fa5205d02be0298edd1ea6012c1188619204204341688f21206e02bc8148dbf0fb23cb47cd903b05423dac1c2900d0c8226ac3f4882300e240d4453850b2026159c29c902e870b18dc18c8f2285433c8481b80af20520a9c150900c854f010468d42a19e4240dc05790291b7e014c76e8f530c324084086804b21d608c41688f21206e02bc8148f2d207618dc6df86192042081c0148f1f007602bc81482d10c3240841188ebb1d6e2a8415e82c715222a5c15382a1037a106c4b683be815f3c8481b80531dba3d4c30c9021021a012c1c2900d004636ec451906d156e02bc7cd8f2f1e5240ac18583130c723dac0148f2b24c63c7a057c0691e4240dc0298edd0c3240841c2900d00463d4c025810d1b76228c55b86f5207618f48368f2906160c4c7b5814d015e3c7c13880290482272431c8145089640aa057c0af007640ac31c8386870b014c76e861920423c8481b82d11ea60434118866f00963aec75b864113561fa476f902b004a36ec45188a7115e0a64799806912a208bc01e8041067a3c7c7b5808315420e141c18891058e056c0504f339e4240dc168861920422a840c384550e8240ca76fcebb1d6e3b7c2278069030f40d48178555030e3e6a797c0531dba043402580231b76228422790d1206a46bc8174f2d8c7a207c4d54f2b80a63b740128505085502be01d8527003610fc057817a9e53014c76e8023021a012c03788a3156e228486882090c1a28a60298edd009628a2793c5f910b53c9639e867c9e4743ac1044f218c324084168873d15413c2608690fe9e0f014c03b8edc9e0b18b401449d98c9a011421f42d18e363d4c30c902104623c1481b874920660b4481487d91f36014c76e810d009640bc264c0531dba36fc03990ff11462284452860d20da43444908443099214d429c85ff206a208c2c0844f0a0a10ac81542d180a63b7408682310cde012c20889d9002a003c81780771146228445288a7156e434448789210532111416882d3098e183413c823f08ea08ac19e83810616083c806802906263c7c7b581bd019927660298edd046219bc75d8eb7045a09e4168891106e636ec00e802313b13c160298edd021a014c76e804b205e3c0632b90d89dff195c0118ef98c5a3722779c23d077d1a7e34f823c8c3308c414b866f1ea63bcc81b91ad0e9601a41158f9b067a3be445188a1114e41b486882990c3226ac3f4902f00a63b747a9804b088a110c3068539206a113c4118455103a40ac81489bb20760094215884707061dec552461984621d2c30c87191df717e477a4ef39ea63bcc77cc0531dba012c2618f1f1df2403401180749df3014c76e8261007a084c326849120553bce0298edd1ea6012c7794ef5880e216a779c8a121a247048174ef18c5a194c39388c70051130e00f804b23a508c62618ef30461130e0298edd00a240ba118c4c31e3e014c76e8231038b071403b423180a63b742618f1f003e08c481b903900e6045481987231de2260c77a90c1100e40d277bc041065e23ba77ad039046240dc3299131089240aa779c8a11de3434481c8231206e194c5144ee5803e194c08a87251b93263403944c3898640ba299c4750851148e4c5837300ed14761938172898740e411890370ca6014c76e80510986041422290ff1282251400e8023004a0084490898b201a40ac7b585330c9a40cc39284a1098e18a423a84652076148c21f44c380a63b740289039046240dc329851d007e40ac31592090462130c81b451d80a63b7402890390a3a3d4c82a8947128a22ac4c58075096214ce118903700a63b740118025004240348158f6b0c9a123421f84490a4e40d48dd903a8a3b02140298edd00a240e411890370ca614cc0118025004240348158f6b037a48cc8938475091a098481990210e4a046428e453380a63b740289039046240dc32991a88943194c903423180a63b7411890210a6637240828119022640cc78f8085205e0144225902b08aa40d477284a123723dac26692329dcb014c76e8025007a00ec772900d1ed618e48b74ee580a63b740128051119919fe88e88e48943014c76e82312042372408c903302263c7c225902b004a14cc8178051010a041481c8ebb1d6e228c450906d156e)) (q (ReplayFast.packedGroup 6 0x3eec1d382730b5e06bc2ce81b111b6127c12b81131a821a4c3908d2d0cba01443788445128a266a12bc041036206bc46d8279003a095c3598fb28d6b0d5c8a346b38e4206c40d788db00e6228c452906d121e0b3c1228d291a2218c44b684291a6a3f0c7da84551a71095e0d881af11b6001c03b88a3114a22bc48786b31a82095c72946b380a21c8416782451a590b3600e85af0b4a16742d58fb91a3237340898721059e24441b9806f00a2476a14dcfbb074e0ee4139829b1f723f5439082cd109a1acc66f81130d6a1df46d946b585360b34359884d19be044c1d383b904e63eec7ea87211f721ad25ccc90f08220b4a50cc99100e51ad65d0822d1f9e27ea359c633109a0b341d383b904e63eec14d8fd50e421a4c7dc81b1035a3f844748993121e1ad47ed847d0d6633cc5cc8cd68d6721341d383b904e63eec14d8fd50d263ee439086331fc223a44c9890f0d66044c16981131f7216bc2d284ad074e0ee41398c17074e0ee413985a5075e137c84f88671431305e50a84dd10fe305a5ccc12f020521361d383b904e63eec14d8fd50e423ee41d383b904e606c40d68fcb17322e8468e827f045a343c3358fcd02050b361d383b904e63eec14d8fd51f723f6468c863300721c84349801d035606b410388e91326243c35a8fc31f82343c13f82cf059a04144264fc1836206b47e04fd98b3a16bc7dd8039093e0e9c1dc827305363f5439086931f7206c40d68fd90c663f844748993121e0d4c35a8fc31fb63f046ad4fdb84fe04241674fd980723f446dc4fd59f7216bc2ce8d411b9a3f546818fd78072127c7e88e529fab350400e811313f63f8447488eb11620dcc6a081131faa04bc1c28d6e9fab3504742847d014a001c037429b874e0ee413985af035e16740d888db093e0a6c7d9ce531a8211fc772c24515610a6e2ce85af036206bc46d849f1f7600dc1d383b904e61a4c3908ee51a52334c318829b1a3a08b4328866b1f6634e2772c2451dca3f4623f8b9c9f9f19ac7e6c4df0eb53b96122872119da044c7e58dd9045a19ac7218e4b00a2189c7728ba113f613bc7234fcb84fa2e623bec27d0cbe013c167877d04393f1e4c88084853709f432f804f05353ee67e38fb91a793f1e12082451b953f167e2827f04f637c27e2c5af0b4a16742d58d5504fa42227e1cfc308fa11e46944fc39a6211fc7234fc18256040a7dfc65721fd3ef646384189f7706bc0d8801a9f73090c68c4fb5836206bc329801b1f67007401b8cd30cf23ec64c583731f5f01d40288d2c92ab17441ee895484bf14dc12f91b29f5b0ca41084fab813e06e235dc6bb0d8e188a7d4c3e30bb23dc483787851f353e9e26b8fa382021e0a7d0c83f1f3f1a742d84f9d831e064c00d458d865e16327cdc6c50d72188a7c0c78b0f32188a7bfc5df0bc2320a7bec61f0c2e1e8a129c5bb1ee90936129839b04993dee2f991ff096d3de626880e89eeb0f2c04b81b880f31d1403c4f738ba61e3c7b8c3e310953cb62ec8f2c9ed70f0c15c8f6a8b1b192c10b44778b1a11dc28842b58f8a17d442d42b1856a0eb41584f6f81ee1c2416f82b29edb1f147db496b8f8a25aa7b5c233049d3d9e3838f669ed317bc7b3c40b213d3d962e5906e9ec71dec18d415789fe055a7afc3d720dd3d7603382289eb70af411986ad013e093a7acc5f51f193d5e32382129eab0f2c4a8877b11b226dc7974f538c3e461a79ec76b0a053cee1ab806921213ce679a828a9e6f17e47c64f3591c62422799c233057a093a797c6b10b822112796c3e320dd3cae3c8884a923f225448f4f298d921af43114f238b960f842f7840720de216c84f86c11db93c7e1f08f1e815302cc054801a9e43168424e4915922a237a78fc5cb1d693c1e337822a9dbf1c1c20582af00ce0aca76ec66d1e9d257646c895c9d7709b432382149d73019c00d4eb58d9a41ba6dfc66d0fb936ee1d6826e9a37162c24145178a2e16c2514c2f7031925461e385bd013e23d60af81ba919b09b411c86d890bb010410748238c8208423bfc09b01b20aec0e8901f117e23821a2c04f0cca0d123a5c6390051132601b8212870b012c42e43719236239c03b41c7807605ec0d581c70b610a86332821c846300a408990ea838b1a7c1df40af8046044c8758f04810b071403a4053a05e08c40578147203619940298edd010a4034011804f235106862f7885a810b02148174187804a23348bc408580a63b740428f6b004208c40578147245a406a04ac1d30341021604290370462025405781472036010468d8187029a19940298edd009e02bc0e98291212214d419e9092810b014c76e8231015e051c80d804f010a0a847b580411dee0c9c81d82150c521934815802500ea455c451906d08561de454942a1846202bc0a3901b00a63b74027877e810b08c405781472036014c76e804f2052061c1508095015e014c76e8ef7029a40ec401862922ae009400f902b1e3e021446d4341820a43fa04ac0af00ca40bc0c38231028e406c04a80531dba013c19382a18efe3daa04ac2a100a6025400782150c9a1182150c231095202ba0c3c231015e051c80d8f9b244a40a204ac231015e051c80d902f0cca01947cd800f00a63b740278641042a0c2c0c39029012a0d0447a829907061fa44d587490e9640cc810811921e1061e32080af00ca) (q (ReplayFast.packedGroup 6 0x6ac2d283af0e9e0584020826d1b6e18e404288a320da2adc8db84290856081c1048e1d08ea027c282830b0dba18843d1909f102238844298b4882c30284700829b1c1a0e146728e19003a34842ce85ab1af214ac2848085114641b415581ab168a02645018e05025e05846ac438588b20284700829b1c1a00d46bc85090b5616742958d211c12433c23d8bc8853702840148d2107720e9c14d8035008233941368385070238621c2c63b0b5e16743a186970dba115424c429b8142380400e80290c7634840d58d7905361d0c34b845508b6381470490cf19ca011c028811508f61b74039820b11462ea45a1906d02be109a14dcd211c320a6c01b8ce50703115470489231c090a6e050845b008d02860148d2107720e9c022826d0141091e0d781ad0331028601c8ce50c7610cc2258e091c0a248c20e8e1880533eec0148e151a420284700803919ca01146db801d0d663f82050c0291a4238547dd85af0b3a108c318847f093e02841238db7006e339400e8429127622ac0d58a67012e0846038820580a23812050c59d0b5e108c24f80291a4238541d383b904e63f42014c0291f76081467f80371b9602847278d3d003a3ee401a8d8f0e961844475850912723a4452389111d01081601483a7077209cc7dd80a11c9e007469e82051b9601041088e9f02260a6c87f8e6a8537195c73542119c9e08146e586411b1e021445188a1114e41b486882990a5e3ac47358fa51bda19ac1088fad045e0c2c71a8243867a10441c042058d661d2a050cd3d008a3ee4050406f809a01ba050c03919fe044c0228dcb0086363c00e8439086e01dc45188a1156e434410382051e0a106c31b830b1d3e38d4758844f1cd6207c748920f0f461d9475b40299f760e9c1dc827304860a6c216846b0b3a00e42d7849f070a09147e885ab0b3a00e401a852b048a00743be8d7f109a18cc1228e430052239447488b1027e12a46ad80830212015c0508a1302ba003227ac08302120292235cfbb05360e9c1dc8273070a10b423585af0b3a1a54211847f093e13d234ac77d19da18cc2258cfb19de1ccc32b88c71fc113d67dd829b074e0ee41398ee5070911ae67b8245074e0ee413985af0b4a167424e8cf308fa182c3008c12885b0e9c1dc82731f760a6c1c2801d12da10b4679846b0efa33b4319844f19f633bc32b899d1e9a3f82235c47d022e1ce439b442d85360e9c1dc82731f76090c4b68ccf0ab60e14122801d0b5e068c0d5859d035a12e44c684230c6211fc24f8b4d16e618242548c1319ae178c2dd8603010604244b880a5115a22c449a8cef085a263c00684f50b261a54235498d874e0ee41398fbb04860a6c4b68385048a00743be8ced03fe010c7f08cef131e12a466b8083021226324c7c0570952335a4c6ccd9074e0ed447288e9001a22c4050815d02b62acc555851f067125b61c285af0b3a00e424f896d122306ac0d6891092db00e4122884c922304fc486c60903e90e1600e85af0b3a334c01c8037093e34a47dc8d19070a34e422c884d9f862ac21c2c6310e66106455b89851a5a195c33c429b85360e1469647378c6241dc21443858536090c7dd87371a1e0074086884d1a72014403988a320da2adc4868d190c660e12486c01d035e06c446d80411a523444318842912da3f0c22a8d348e6f007416690ff0cca051c68e43859f72081c68c42cd823212a4698429b84863eec00e811305360b341c28737109a12a46b4484d80a21ccc31386571b911cde0288113003a1cdc4268e4b008a371c8758fe0909b044c12b47378e66189c32b898d09850e1600e8e670e6e228c25483851abd1cde31385af035e16942ce85ab036241b455b8fe123b6236c721872188fe10a2166c2cd05363eec0368461008a00746de8e671e0a1ace475837301090b362d7859d093a0a6c08982451f760e9c1dc8273059a1acc39c86f18ec23052359c05100da06bc0d88e7d0e663bfc02c82f391b61182166c051022611f47e18e7d008a1ccc77f80588537044c7dd801d053618cc01488eb06e60bcc1668633005223ac1b988e91162044c122801d00de001c052847d1cbd0bce14d8633005223ac1b982431f76007411884c300a212a46af42cd80a201ba14dc24504860e9c1dc82730b5e167414d873717421d2424e805908fa2e7214dc24504860e9c1dc82730b5e06bc2ce81b111b6190424f829b059a3eb44278b9d17463f0c355874917410b361228fd11c490a6e12283a7075e0ddc21084111735095e23f82f284870a6c7dd801d04ae0b343be82430c66081c47289950d66340c01c8e528d6709e434987210de2197467780391c850b361d383b904e609e416685af0b3a108c24f86b3109a1a4c390890d19a60d4c4c78995244233ba486c59d0b5e108c24f8105035606b401b8fb91a32045c23f8059182a136c0fa484d9a0600dc6e646b38c620074121820711ca23a44ca89930d663f446a046b38d261c8437883530d650b3600e82cd0e4221346698039006e34a47dc8d190c620b3c1038ab7121921363908245059e243437b8ab706a63f843bec77d008a00e466f477d99da00dc6dc42cd8b5e16746a08d03048a3f5a12bc29b04f23eec00e82571f720b34319820711ca23a44ca890f0efa1cdc167477d84f2044c6a086930e421bc4359c65d1a59095e1dc829b04f2) (ReplayFast.packedGroup 6 0x399c4bc80510226007c03980e1114a09e448782ca92f306ac0d6840f0c1207da070c01f00a201cc450852521a2228c2548d6908863e9404180e11bd222444d681831b51213633380290d2e1d141d383b904da191c2ce884d099a1b64069884a909b199c32387450d1d10b61dc83af0e3212a415642cd8142021401486970e8a0e9c1dc826d0c8e06c40d788db075e16742d58ced19f6199c677845519ee006c311804119b214ac34785090fd20b34670805d085a20642108ce908222ef2216ccf719de097c68542cd8fd233dc677822f028e1f0466b8d0b00ae097a042c0a1109a0214166801f022610b47df801f036206bc46d8e6f1c863f1c8b9442d909a02842168085059a044c4c684a91abe020c02584c3114225ec292897901c6377413c8f46931b21340508085059a044c4c642cd836206bc46d80a11a5228641668d40943306c40d788db1a5202843299173130634b48689212859b00941664085814221340428727143234646a08023059b34b41668fbe92cf34a440bc645102d0b36166896694330284426801f02262dca042c42d014221340428a19003e044c5a6865700a225b40398dc506e6262c89884491b71286668c862d1a5a195c0289208885b0284426898f085a34c439f8a18885b02844268ba30e7a10b25d1c0a1109a263c4c68b4c96e73efc5a6c5af0b4a16742d591db015e3bc4027804b1cde37740a38d5e948f390c4b68db8885b007c4c781af0362236c216899b9f7e390a216c01f085a397c32b8051133510b600f842d220528660d781b11a5a25f432b805111b634a4012899b943244c24c7c119022634c24c6c01f1f7d25f668c8d2d12db014477f4967821a044c687484d81422134681808519ee334c67788c719ae23a40d581ad025e2432474c5af0b4a12b2472c05d12f9231e041810912ad22b629a8198909b00a434b8cd3109a33b4015862b01420e9c2ce873d12ce33cc3a28cef0cae44c44c2906d156e10a4782847519be191c36c8edd1a161fc4254835500ae335a426ccd3014200a41dc81af074e06c446d826d19be18b47828ef1156e340c4c28697109a1c6c33c865719dd213632281af03621b74102c4330035021605081af036208140428cd319da236c66f8f05156e261440381b1035e236c66f862d225a33ba042c0a1100e02146948f250fcb007c7e34085814200a41dc81af074e06c446d826d010a34640118fb1036206bc46d8d190c5a44b469640858c8a1f940d881af11b619140428373131619f4253873f1b9a016440bc48b00f1021600f80848fcb044c00f82411e0a02bc77888e9156e001c02888b1130a029433e84750e361b7434b8e6e840b028440382048f771eec337866d1bed1eee75f86711be115ae0288446883b06bc0d5804102e9081631581af0356107433d8efd130a262c8368ab706e608146698cd900561d2c215917919be14146838041065e05ea20ec657083a228c1028cee883b06bc0d8906d156e24f439e867d13160dcc1028cd319b21d2c66f80410035081601280851f5d028e34b90f2814300a469080a11c22028c1028dfb0ad6339400f808511460dcc8368ab71316203420e8e010c5645e486286951c3a19443298e210c861d948f18e18883b06bc0d8841d003515ae05182051bf63eec01c8037006a38046db87bb1af1081605180a11c2206bc0d6856b032e0cf41ab835b1ba638847dd86330fee3f2434a804f130a339483682048e6f049c081456b9f76028c0508d210ad6381234ac6550fee19ea2b5c01d1b42156c70881ab0b4a16ac32b853901ca016c2a8893f128e41b4455820519ca29ac03884630866084604c8b08840b00e401a8e01127a35e2051cfbb1c1a34842d7859d014600e44888e011c1212644b240a3814238447dd8633042200747068d2119ca081434a856b014637ea34ac48700e518ce315862d1c0201146db40a391462adc836801d0d2a388440d86330e6e380405180411af214bc70e876506521e8a051c01d035636dc05180468e6f007402280431b6e35e4104830b06321f9470e4633956e41b400e8505085638040228db70c66082234ac373131619543f8867a8c4b082c136456b86e6262c4518ab7083a3804315856b0cae381220ec045008636dc8638d7884233eec00e8e0d1a4200a41dc83a7035a189432286470c8638041368db71c3a1a54672804704221414215893b1156226437a8dfb090e01cc027804d0839121e0d581ad020a04544868e08842333946db81ab042223ac051c0a3041108460d58373127210a410884870d6702645a046959c3a36dc70083a70b3a0ed42d580351af214c419c850d06322eaa319c5210a3e35e418c8e1c814306bc0d880a1003511ae40e868e886f1e3c4254385a1b6483a155c8a3114241b486891b7241e38744088e20853718ec1da85ab0536386434b881703010a6e394855682c3187437040a1814200a431d85af07720e9c2ce81610e861a5c14d8ce5006e09b436e845909310a6e0b08667005218ec34b8623053638340508e01003a3484702808500a2228c450906d21a246dc8d98e1d0eca38820b0c29b1c1a0284700801d1a420e1467281611c1211ec21b8d79085a0aaa21bc01d008236dc523842d927622ac042441d9b423cec6e941618142380414d8e0d070a339470c801d005218ec69083b9074e)))) (q (q (ReplayFast.packedGroup 6 0xdba0bec07d012633840348cdd0a72334c0418085009205f4071421184e633fc1228ab4827f09047ab8cde812701f4672866519a6020c0428049210102160428093027e04240868cd2827f024c042810500fa003c09f8cd31a1e263c03380651a5a347468a82111a4a09ac1498d3484d706ac0d6890c842306ac0d6815d040a243469a42058a720d120aec1af035600842b5851d1a2104fe0498085020a01f402481ab035a045c0898cf319ae019c0328cef19c233740fa860919ee14e40ae8947063e04fa0aec28319c104fe45480a18952340a049c08500fa018402f80a1027e24440498d2d0212357a09fc13f1a1e045c6b1413f8212044469840a19a2a04246a74093810a01f402f80930a7201f403085a50b56154454e40939a6a04246b34085820a01f41dc83a7035616941d785ab035a34840428d59020e042c6728e0900c2018c4888da1055a381470685510a7207d40498b3b012e02645ba8b8b04e6122c83e409381b22b2a042c05f00ca339408a8e091b42381408281ab0b4a16ac0d681f5090e38342a8853914d61384108407d80fa021422683a707720214102803704da057403e80a104d600d400e81ab122204fc0498d111afe090478289fb168223ac04c89391ae9024e2d5859d006a14ac01b8a8f0126090469a8509153509ae01a803700da06ac2ce85ab0efa34646b98911027e37142958509173e2d1404b8a02840b021403f807d027e02120aec20502ba34e4050808500fa12a46b48109027e09aa102c27b040909ae0ae8d39010a02841dc81af074e06c400d803704da09ac6e3420587720ebc159820484f7021403e812b035606b485c420580fa02142d785a51f8212da0aec07d08b2021203ec07d11d216bc2d280e1828e12ba049c15d1a51001e23d800680fb02141dc83af036206b403e8093055e1cda049c07d040a0e9c1dc80e104da024c05081b1035a254c0818d2d11e21c2408b8a1504f61cfc733495380fa049c04248f18b5e16942ce85ab1a5a09048ed42219b6644fc6e3407d810a088404980a111e2045c1dc83a701c209b404285af035e06ac2ce81b1093201f400d48f187720e9c070826d0126021405080290b5e06bc2d2859d0362347468784b3003600e424c8d290a32109469c4205874e0ee4070826d0126021405080290b5e167410282210932045c0d58fbb00fb01f44f18a0105e7027c4fd4221835e06c4110427b80520e9c1dc80e104da021428c8453219d08160d781b11a3a081411090ce840b06bc0d882051a52088601c801a840b19941968d410a32088469c415d848236e2070c0e10109024e72f8de11a6202840d881ad00ba199404981050212358c081827921a5024e04980850b5e169409384ae81c300dc7dd40939bc202140d881ad0126040c13c84410cca01746988085014206bc0d88059043a006c4788039156e1d2c72340939bc234c404280a1077206bc1d383af03620ab46b1827b003600dc136805904822832042c0e1010a33cc72f82050142263c2d785a5095a12bc8f281471bc1021601480a1010a038417985af077206bc1d385a50362024c23a815d131e081425684af0a3209b446d814712a611ec7218b43a3ca37624a9cd2d23ca3472102c1af036215ac46d897882bb024c23a80a1010a038417980290b5e0ee40d783a70b4a06c4669847b19da236c136815c812700a4050808501c20bcc2d781af0b3a06c40498cd319de045c1028cdf11b6126467688e90a3208fc3a080078056131c2ab8953000e22bc052420581c216bc2d284ad074e0ee40ff826d014200a404280e1182a0bca049c0a101c2263c04282f3012634b402881af0362081468c88db12f234a4165c073114641b49068428840b014401480a107720e9c0ff802304da01cc45188a520da24846ba8d29059635045a18518812703840498ba3074e0ee40ff826d035e06c45ce8205219d2e8e05080e1010a0bcc01485af07720e9c2d2859d0b562e8c13691db1246305a5d1c0e10b5e06bc2ce81b117790b2e39684c681272e8c45180a1048208fc00f80e1005202141798c130126248c1658c179b9a305628c90cf168706bc0d88204859708fc2d781af0b4a16740d888db0932057628c84ac812741b4120823f0b5e06bc0d5859d036236f446d84991c8610a431a8e730596360c5a1809302b9304e07085af035e16740d880511b7a2ef646d849915312e8e05080e1131e01da213cdcd1c720a9c6c9415da0da22440ae842685e734e467d8e67131e06bc0d88ba305e6371a5d1c051003e48341184b738c760ed42d586970302188c40f88190ee12d363c2884a9433007c45988a8825f1ad46d440e1825e0384456498d9a3a37c46ee88c71aa925e600f80251a5104be0d581ad025e42e24b4c4cf03e922b62d785a5096d213632e90fe859b207c347422d856608b2070c02901c20b3431d84cd00f115ae011801f1a310b3601480e1102e02140508d3919f6392c00f8113059a371c31c856b04610b3667d82cd0ad7014473342cd8c8e01e423a88171c9601cc451906d0852183487f8e66859701042c640e1810a0284166884d1a7208fc1658113003e15ac733805101c201cc13c88a1095214944b48d688ad73a347558e67070b01441c242cb9cce044c00f82cb1d56198402881af035a01cc45090d122b615ac4568da88597) (ReplayFast.packedGroup 6 0x371c3788e4a8cbf27ec15e8a04850b197c454821d050a356232dcde91be245cc6ec4567931a374a29ec3b9075e019c159822a88b300f422c42cd8d2238643ec8da10cd618ec1da85ab1c420b3432d88531c0a38743b8853d0ec618dc3f585668d2319ac5b9456793461a4431142cd8cd618ec166874f0e8623a224fc04502e5121e3228dc50b5e06bc2d2859d0b5606c4021801b23b601a432b8d9b0a7203944a19013090e10fc2458464890f141429385671002373a22cc64704d2084a20ec13100f90d6e247910a86831d4431d86dc84d70e9c2ce86df0dba190c425417384c63d5a014c4871d0205cc67f8e6b08b23a7c32b84571d22254c72780291b9618e40d781ad04d624c483690d1130a039434a912d1b5a3adc40680611c6a0d6c0cb426b890e3a040b98cff08ae3a444a98e4f0052372c31c8031035e06ac215916f0a0a363c01a817482e7254c72780291b9600c42438e811cd605cc082826b08aa3efc74f426b92a6393c13588a320da228486884871d0205cc2778e6b00da3a4423191b7241e3ac449b8eb684d705cc0828e6b00a2254c72780291b9600c40384173835606b40b98e9103ea121c3048e8082e739ac02889531c9e00a46e5803100ea01b44a9855b08c639ac72780291b9618e401883a70b3a228c450906d21a246dc215920f1d62141475b863d0eca204420e40299cd605cc01b8cff090e3a04028826b1d22115474f865722ee121c740826b1d22115474f802902e600dc67f8051003a01c2014c173006e33fc007803d005234f40828107125635b2135c1730082363c4a98e4f0b3a16ac2ad85090a5605cc007803d005216742d78953093e34f42438e8103562d145e480990286280a0b9c26b1dee05cc74f84871d0211547488e6b08b233fc028826b1b1e254c7278509068216ac2ce852b0c820e9c10a83291c6a097c75b8765083b41bc3ce425f8ff6097a1a0c7e91022097c029426b890e3a040b98e9f08b233fc735805112a6393c01284551d2219041d381ab076a06c475891b7126224ec86888ab241e3adc334826b00e2041410a833510321a3c3aa84e3018e0212135c4871d0211544a985ab0b3a14a420e417392a6121c740859d0b5609ac67f845702e614a420e84871d0209ac67f84571d22254c7278e6b0cae18ac0d781b11b1e00bc8b7893121a203946d68061003505ce2438e8104d633fc735865708ae3a444a98e4f1e9238d440681731dfa363a0b9c1af03560cbc0b9426b9cd601b433a895308c6195c7278025068209aa4a9c4871d02254c69e81390919254e2438e81089a33fc00f8e6b00a2112c74f8657235124ae0d881ad020639ac14a86571bda0174495426b890e09ac740492b836206b40818279052a11148df8dec922300c4476cd7511da24ea246c03f091a442a486c3b9074e06ac0d880c7019600f4137490b90de2eba479c90b1ae9121e2d785a50972121c25746f18c7200c48758206890f121c69e86f11c2a048c25c872b00ce37b473584b90de238542438d3d02461cac0328dad035606b491291631c691cae2d785a5036206b439581028de31bc42438d3d09720ee41d382b704de04843bec5af035616740d880cb018a00fc24b46f1890e34f40d781b1007a006c25c85af0b4a12bc2438d3d007a06ac0d886f11c2a048c13080c48de3017c67f86f11bda39ac08c91bc8de312e42d785a50de2019c25746f1890e34f42a2c03d1f75121e25c80910de235b42438ded00ce00a40338f4b11d1121e2438cff009e007c08a854500e51cde0278072890f1bc46b684b90b5e02442d2805f090e00a4395c29d09591bc606884b90925155e7a08215064e14b22a2c8a121a23e94735451d8bd20742243c1b1035a017c6e080288887189c33c4345868a28c4524886d14950d161a28a39110a29521a2c87310d628d2102ce6f1b5e37c41028e94867715fc30542eb88260a4e47f892a850706bc0d591a0842306ac0d681f2827f19b41ba40a192fa34e2049cce5074e0ee4049827319fe334c1228a8e8127339409f80930e56340a049c0a100fa024c66b828300ca33740338ce119de4894674413f80fa334c672800f027e0842141c66716e50846050807d0126335c0328cdd00ce33846778ce5010a01242d285ab04f6340c3a1821119ee154429c80f1148908460508455042109ee13e82eb1151084667980a100fa33bc66980850092113c2ab8cec814301f40498cd719de019c670866500ca33746698ce5010a33ec108827d1a060284679873f12de02246858ced0cda09ec34b91711a0e18a42a2427b99f602846798ce50e7e334c2d783b9074e16741398cff093a091423e86f0814301f40498cd700ce3384672808519a6084413e80a08423335c6728cfb00ce33840248cef0cca0874479890f042233fc007813f059e1c9c39f8d03095233ca049c09319dd08461228733059d04fe11f813e82fb06ac0d681f4812703442d785a5095e024c67b84d901a216bc0d585a5035a07d430484ae812703442d785a5095e01f40498ce100d2337429c855b0b4a16ac2a88cd319ca0ee41d3817d04f209fc681821100fa334c67287450cde1a5c38c806919ba14e402483b50b563c1c19e8443127e250c55b833b2456336413d8cfb1e0a337c3238ef721e61f443b8427b8d2e19bc1d783b50c762dcc0c090f30f82)) (q (ReplayFast.packedGroup 6 0x2672120c0290d2e003c01f803d0506090423a80b5050241b48658e43040a36e408c873f12d90a0e01e800f00da16bc2d2859d0b5608fc0598281156e10648ed8fbf021a04646a884a909110a0613588a3127e01cc08681192382357c2548e5e84d706c40d68051009e012c6ee8d5f0552040a120c03d007600fc0d581ad0196041412088a300e60144027804d1c86360c6de8ddd1b4618ac1b886b51c5109060148ab7048235fc5238db90e3618b410486dd0632190c72b4241956e41b4014862b085614147df8d831b7a0dc4297893d041238a47398e630616208432180770f461b741b987650e36262c73b8655226101ae01481ab03623814028865700d6029403988a306e641b455b898b04820a0406686330cf21c6c135428188ea12548658e00848300a411f8269083236da052c1ab03620292035c051005206ac0d8810500d6007401280c7092a3802035c105005206ac0d8806b018e031423a8495047e09a470090cb1b6e24ec0aec899083101ae0828657035600f46db815d007e3804319865712c5000e0068029000604140358e051c320144140801d04810a062d785a506b612b2120c657005206ac01e86331b6e1284704848f02bb032c11f821e80d7041401481ab023201ac028865702ba3a14247835b0196007401e823f1b9a087e33f841882bb195c01481ab0e4e0574102910b0196007401f803d047e36e43168fbc82bb195c028917d22e501ae01481ab1cde397c247835b091a032c00e803d1c8608fc6de91731e9a1062001c00d00d605740018fbf1cde194c393821f0a4645ca10fc029035e06c4721803f003603940248ef8834708fc0664059840a06ac0d881a3018e0334092826900b1081624784951c8d000e01481af0362007400180250046081407289571d72068a072c5af035616942ce85ab0362476c0728e42840b06ac0d88e5301ca37320d1c1ab0362356c0728d5082bb003401481ab0362197c052c01d02b901ae0068029035606c40358659014a381407190ff02bb00940118e011b6e039624a80af84d20332052c06b0cb200340528e6f015e038e00e90fe815f0294668804f012200a40d181ab036223a4247835b019a04941348d6f1b9a008c1408072814b1964027827d0e4e2cac454406b801a00a46e98ddd1be21c9c4b684591b65003603e808500920034033806500d602bc0528dd31a3a37746ce8df1003e195c49180731bc222841b990d11316039432d84491bc9029603e800d00ce01ac05780650092021432c80e312f2007c0108d211a5a34540528d411a22239487886291a4a435c6a240e38cb201f4024808500e622844bd913b01c609f487f8e0481c701f40248659010a01cc450897b043e0cf486883af00ce01942d28e6f1b5e08144b7844721e23afc29a8e391036427c3f040af80fa01240428e111a7237a450c8ea280d70034254807d001a019c042806b1cce34e46f480a1803e4792035c00d00fa0194024800f010a01ac47b8373128a01cc4bc801f004234b468a8d110506195c0728d3480d7003405080290d2e01f40328067009202141d3859d00d6195c87f844512f2007c4a086451a4234c405289210e7e19b47a78369098d01ae00680290d2e01f40328067009202142d785a50b3a16ac7028d2d1bba368c72f80af22ca1cfc8ed8e770c8e19b40358622814300a434b807d001a01940338049010a1d1407180a100da00a4311864508c1038e38d866d01c6399c6968ddd1b4639dc00f88b322c9038e052801f01c637a46d4896f1d55038e328896d00e622841b990d1131619f433c91310fd218a40718d9d136a36c2071c65122b603946e88df71d36396c76190f10a3e38fc1948f7c814b345468e896f1a91028638d807d001a01940338049001e021403580a1003e34e468a8d1d0cae43c40ae8d248143021403e8049001a019c032871b00d602848f28de880d7399c6968ddd1b46007c03988a106e625ec4c591650cfa39dc3fe87651ce5003603e8049010a00340358e671c0a357c6968083003e130c45188a1115e25ec292913f1bba038c13c827f014a39ba0c1c3a70b3a037e7a785a5075e216a052c0290c8e01f434b90f30cde003c04283b50b5608541098493045608fc3a280a51ea611d43e886d91f021dc2035c07d00920214780806a8143195c04290fe80d701f402480851c2234e46b4801f00e622844bd806b1b5201a46f4866512ed01ae0148e111ad234e403e88c71d461a5c0428049003e01cc45090d1001a191c03685af074e16942ce817f22b601ac755866f1e9e02843a284ae81431a5c2d785a50db21334257400d80fa012404283b9075e06b487a856b00e6228c4508ab721a21d540508279055a0acc034800d1c22371c69c8d691b5208c41208083112218345b58183088d0036042807d009215ac03988a10a4a434487a8657088e1f646a88d191b36020c06f818300191f66042807d009201cc45090d10cae111c29288a30fb235646908da1010622440c180de8fb325b432b8029015e1cfc6e189671a611d567338e0511e210646de4695a49e3a9a050c0a111591a466a890551b99197e7028e111c32194c87f40a18ad602140508e051f7e3842050c493005243d440b8745010a028426c89fc814343d403e8049010a06ac32f869101422e845a3809f09a62f3a348c2bd0e7a) (q (ReplayFast.packedGroup 6 0x40a0aec05100da12246dc8119059504be02c8083005204bc2d785a5027202ca097c1ab0362031c36b80c481cb199c3a186971f76037c00680a481bf1a5c0c140838052000c02c8083018301f431d86670d2e188c3a183b50b56060406087710f0e1e1410a90f50db5030631d86670d2e188c3a183a70b3a1ef40528f4f099a1b62041c051010a01cc4538299114243444bd88a300fa01d402c8029000618ec2d783b90b4a0ebc2ce85ab01820acc06f866b00d243fc306865d1a8242246d7823101061a444488215029208ac1858243084d037e2b38fc505410306042807d00ce479487f865d1be102962d785a5014a1c62059c121095d01e601481ab0362031c0628475047e09a46db863911d901d603a8e0900b238140018079089e380401280b30cd203047dd40b38166000c03c844f1c02009403a85af0b4a037c25680290c760e9c2ce86970e86188c7a787650db21b6c70e8475047e09a431a88ed1b6d037e03a85af0b4a12b4702805100f201d47048003089e380401280c101be388433080b321fe06b4082810f1ab20aa488940df9c4219840d781ad1ba625bc6d082470a6a111c0cb8947067a0c7c81640c19c4203040878d5900ce01946e9896f1b4103068ec8e208167000c03c844f1c0201d470480291c0a01440428d2107023864333829a80f301d470480291c0a0144001863b00da0e9c2ce8e0d08be01e40428d21003e248c03983851c32229471086970e86199c4908f4f0c021b6423a84c4814b03fc2574079805201647028051035606c40528495019a442c11f8269020a36dc03988a3156e48341034075805201647028051000618ec0d581b10e9e112c700845500ea123c1ad80cd020a08fc134815c80eb38340128e0500a202140398385055645ac710406b88ea068a02cc0591c0a003c03e803b00b235e401e8db7007e380400e80290006014403a8dfb00d6374c03c866701be09e412040799ba6386410b89a51ab101ae85282cc80b3003c00183b9075e0304335805900d608b203ac12f22aa23aa035c059001e01f42d781ab0b4a06b409090b9095901660148003018219ac2d285af001e01f406f82a90c7612bc2478079016609ac11f8b73007a00ec01f801d00ea228c55b80591afe36e420d8e2480b300a400180c10cd616942d7800f00fa037c154863b095e11542478079016609ac11f86e5007a00ec01f801d00b20434072806a80b301643788dbc80b300a403990ff11461834330906d156e081c6dc80591ae50306060800f00fa00f401f801d0052000c1dc81ab075e37646d98ddd00a20864333822101be378415680f7023201cc37888a3047e41b46da80ca8433003c6ee801d1be2085c32e8f091aa9030600780030052086402780c10442085c7e28075114225ec454821d0cca39ba03ac01d00e908863a7800f00fa1a5c333842d0e2e037a060c00f00fa00fc060806d08bd0306027800f00fa0074014800308aa088433380df04f203041208e771cbe198c08c89b08483199486940c18052000c11087430cce18ec34b800f00fa03041d3859d1e9d088610c801d001e085c1108d5f065a35ba110c04f021a01cc450897b21a222a47d28e6e842f0ee41d782af00fa06c40d688e9024a040a06fc63b074e167434b87430e32037c060c6d901821b6a097c6391235038e4e6815f1385003609c835a80070ee41d781b1035a000c708812f1bd2399c006800f01c6041408c810d1cfa35a425482af0205038e33280e2801b000c0978de9009e00347088029048211646e3412f8006003470882171c96009401481ab0362399c028812f1b8e09a401e80cd044211d4165412f80a2085c7258025005206ac31c82410076362c09781050232043473e8d69091e12a40658ea3047e197433f8206825f18e40288025005206b4039837111462284718906d156e4344215852f22de08242828ea71d1a0c2c32188210f461d94755915b025d090610b8e4b0c72009401481ab0362088403986f1114608fc836853301990886082811906b639f210bc029035e06ac0d88645007e125421f80cd221608fc13481051b8e008c10b8de90036399c024806700d201cc6b48da91146228455b90d1040e41548ad86371d463aac3dd8694842f008c082806d009e01cc45188a1156e25ec103860d0c6e25dc7538d690a3e0494232415d8de236da072cd511486359a035cd79021a353202cc52f1b9a37446e786970eca190c8794003801a01b401480030d2e01ac0ae8001003a0094011802101ca195c02c84b902321cfc1108495148e35fc3238269042e16341938e571c4a45f49214221835606c406682691b7235cc322843f0a42119202cc06d005206ac0d8820500b2033413484891b7235cc322843f0892149c6e284871b9e088487091ba82bb01b401481ab036209041408319020a031c1ad80c506d208fc134893b02ba122218cc28104823efc18c436988ea432c1024319805206ac0d88e5f091e0d6c09280cd1abe08fc134804b1b7a01cc47384188503090408c8281114601cc02480510507012c13581211abd0a0608c80290b5e06ac2d2859d0b5606c48368ab70502266c8658475019a08fc13484191f7e476a140c119097201b401485af035616942ce85ab0362191424a843f019a119428f823f04d210648ed8dcf00a2195c31480731322) (ReplayFast.packedGroup 6 0xfc21f44c780320672262c76b0c45130e02f8076891b08d41ec8003209e09b2245c42f092d1226137831d863a0efa243c87910fa32ea23bc5fd081a217a235c1710391111e389862288871f4431143698d620da2216c5e703a1109e1ef80c304e5107643c8cc2883700f42b44419830a179c0e743818b8a3dd21b8c62306e208941b643718f821f2c31143698136093a1b3c24f09062494480435b8df60cfe3808622865f135c3af431f87b20b64106823504dd0c6637e87030c450c561fa877e842f17b410b42d18cb2110a166c58708ed0a4632b899c845b11b411642058bbe0812016c65300590076314801c80df008403742578212095a0d4c0650521052e0d4814a85970f2c14042ab8bda08720d1c3dd034505ee1e7817a82bb17e40ae412f8b9204ba154c02f0a5d0a861e68f2e8537016c8ad42318bf608c2018c64900610a161eb8f64850717647b842818b863eaa135c5c311a23eaa123c5ef1de9090e2e484e70c1509061e182c5082502962e180a48463102408081dc845b47ac24c422b8e0e151a110cd371a6a16c210fc195246108762e484cf0c1508667c381ce842f136c25985990c15081e06881d0840b157482841c78bfa103442d41a38f2221220c1c7050a8d05ee2e281b882bb1c443e18856825f11b4267849c81cb12fc08d40df89b6182a066c6d71ec103063858622816717fc0fd40af89a21bba052c0990371024e205870710b101e63e1921080ef10348ef407587ce0ae41198413073e01ae19f828680ab04848b4403180860d9a016c627132d008e0308918803b19543f6867a801b0174250400b89161b62001c003003a124a001c003001633bc001800b004633ec0148ce50126195c006803f19da04e40354023805200741dc83af00aa0acc01180030016024c247802d19ee06bc0d884590896146466f8ced047e00c4308850919b200ec00d4055803a22b402a80231e8d0156001800b003a335c670805519de417c67240238016000c0498029001e003200ec0030016024c014801d001e008c092835a8047000c005801d19de00b467b806519ba14e42d285ab0aa21674679860b0c022f7200ec0030016024c0d68023222609e400e8ce100ee33ba00ec01d0046060c474401d804600b4001800b19ee024c01481ab091e0d6c24680cb003a00ec01e8ced047e33645218cde8047000c00581210125002e005807b0839002e0598fbb016600b401485a50b56018c02f80610aa2271c0428023221602bc24a800b036206ac062823f221611d401480af00ea01e431c8910805b00b422b80a50167003c019807c815f06ac0d88269018902962d785a51f76020e02f84ae80f3390c6ec90e31ab501de02e824080eb36dc700803100f1016602e89a4805b0164001809319de33ec01686570006024c672844919da01ac0018139012501ae3158029091e06ac1ad80cb007a08fc66f806b156e2614447402d99f633bc32b8029035e06ac0d884610c8a00fc24a801b087e03340248521047e09a466c8cdf005a087a02cc0290b5e169422a80590e8612b202cc00308b6339422a80290c7601d402c86670926268433380290006116c2278ced012606ac0d88077010609a401e8121018901de31d846a80eb000c22d844f19da115404980290c7616bc2d2845900ee01d404184ad0eca028a041cce919be00c431c83bd0b5e06bc1d385a5076a16ac1998d070dea23ac49c842b0a5e14140e38cd880eb00a431d807500ef19ac4d0407588b6000c68580290126116422a8cf319ca01d46748ce5074e0ebc21087410fea1044646407588b633a466f845519e60e9c1da881d0666341c3a08315175901ae0188639040d01666778d03065a3382011c10506b60212001c0290006016403580af089601dc03a8e43004601f4042804900e622844bd808300ce377445484a91cdd020e2d280770b3a16bc2d5802900060164035844b1c86008c6968075015e021403e804900e6228c55b874b23b6229c14c88a112f61d3c31d80c11cde0a146ee866b042a14f4347830b067a0e2c3f483831c51008e01481ab0362123c1ad8125019a04146af82690096008c6de406b8b5e169425680770052000c04184591b7a01d402c863b0d2e1d0c0358e43092a039436c406b9cbe046401180490505008e0118073114641b40d581b10de201ac6ba408380ea01dc03e80851cbe020c0248029000618ec696801f00e622844bd849300ce37744548e6f0d2e1d0c33386d901be0292041d0cf08ea01f4024808500ee01d4001844f1a5a398c00f8073114a24843a082d080ef01d402c8003035e06ac041801f004202cc04289790ad6344422782a71a6a349403b88a7053204bc0bd830b065e351440291ee825f000c0598083003e00846888979089e34d4042856b054e349403b88a7202600a402c80af1a6214142938d45100a4782059c0290006016404180af004600942d785a5025e36e424a80b3221504be22c8028815f008c01281ab0362112c4bc8db9091e02ba041c05100b2000c01481ab0362020c097815d0896123c1ad8125019a041411f826900e6228486886910de2356c82a8e5282bb23a4097c08300ea00a4001863b0b4a1a5c3a1812f0db21b6c23a848f092a08fc13480bb02ba1e9c0c181a3023237844798204834701443788b42830706c40d682a900ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39245bc2c3116d1e1e2f28786908b1a8c3b988449a231d8425487589a1f230448a40cd87c20332685c4a9053d341e1ff8d03872a108267fc38d084110de2e884368637057c18d4cc58d96211a476c079052f1754476415b88da0a5c662414b82b6052a5b9c3d7109523b6368878d108d034e2ea8f6110961afc36880d2916f0fd447640af8baa1b2c05748178baa1b2c2368b7286271e3c423430f86260c3c45b8248873b0f1c1ce42819e661bd414042a3880e205a045c2a301150e7646788d5031a23fc1ce830d0491088e11182ac99f7190410a4cf782be3d8a4c7c709131d24561e485bf02be06da20cc3f1083108be11a8409045d09de0228276869706142f3834b122a073a506c2dd14190c6e489831a99e7004c00b807e91b317141e788d902f533be139826f19db00f44774ce9807a00ec1984ce5a3a20b2a670c7c90ce51c36322846284970f0c12544478e1a111a66fc3c3049d337634c84b6997f421465f4cd9866a010419944cb837a132a66bc5e907f2073a28ec3f90a39334e26b868308c1334668488431a01333e2fe9082998b133425948af8be622ba310c6210c3a1f8a661c471112533061ed846b02e2132a65fc33117ba084a65ec6470db51e1e3db885486e30bfc3c9878706e1322641f91ca8e1f1c3c38a862292f3173c2178528915b185c2c3422f820208c4117806905591d561e88a0c8a7b20f429e469f807600f419b422f85660ab4337822e890f0f74795441d890e1d54644408b81161a7a087c41d1159042e0408033002a0312083c10b12f2041c0878f0c982717646098f2c991717547b086bf1461254e2368705096522b666288ad1911107620e886712a5321e8fe80810391321627b8c178ade14b260ac4ff0b61132e5ee84cb0661304e2a3869714612f76198864b06692ef62fc8baf8e0a2e8e23684d10959107620e8c8a965711b426884b30df62caa5d0c9250a7123b606c88ed0a712496471839e8c5b0ccc323862c8b231b9479c4387849e0e1c4808591124a120a5cfc5990b2a12b25cec42107fe07d25c5c2ed08412dd637a824e96e71bbc24b8a19807e449a451c8a31431251e889800f224d17763c9878706b50a2e1fa90451206074414585dd128d2dae4d28f368a7f1ec4279855f030a14fa4bec6f5049101ae46e88e11116241c03548d991b225f25a2c40108412d0e20086909153135c4544b418c8618f43ab4b3b905a1e72595c4d109661c0431186bb0c92125a55bc6ff10b114ae2d4859b0a55292e46783f7208a14e2451ca4b1166228a525c8b3198529263d88a4789e608662f38218934b1c2c4d24939810200cc49c4a458f220a0c0fe4a199432321a521c4d70961286650c8c849463071c76e8546943321a46454a0d87fa1082500cdbb08410cae41c83d9091209bc2ce8329109d0c8641c83d90bb20a0c796832b06423e240e44919a4a2246403f49fb887e276401f826c93c70ff416a8420936f1e4414181f4935b17e484f885b0e16110a4d2c7111f01268e1ec87990da621224d0c6cd0eb106d604c81b4933b0f3c052499b879e41224cbc68d105d263e268875c931b13f43df87870c651836794860d0c45130e17f836a80c30184261497d936e21124bcced11dc204547a149778b2a166425b410b9da23b240858ed892df42fc889827292db17cc2564967911e188a4b1c05f00fe004408149578bf20574060909e92a7218464349478dca427a4a2c66d1ea61f7a4a1c7a910a9250603290be927f018c1174939802a031a49bc7c7038d24ae08281fa9243451c92848e785b208d4473431f8d920c7a473c40911cd246e382832e88d7174c235491980be0a7a488c0691ef523de06185d70ddd22be2d38550913f0bfc42f88d7107a22ba243c487113d23ce1d9833891e33dac47f88e091db1ba479c48e9846a0f7436682d9109e0ca413748e78e12422a468c3dd02c5231e36681a2916721b44388cba915f0bfc46b8403107e0dc2456c86d198122a63468464914f1f1c89b884a914b1e44141429384820a4c7b5465b8d9a3cb223bc40d0bfa3c1c32d84769147220c65f489f9982220c65e450f8f523eda0b3c4790a1d058e3658f60800b059c0028162913b17ec38481011ef1226616c823508161c1c04985870ce24162448c5951e41223e41f8239077d217e1ec820d0f260cca0e6c1a7208a240c0e6818c903317cc7bc45398bd214e240bc7c71e4d1636061858c8fb3227447047c18236227c48047bb81fa3f4a3bfc3f503a11d563aa8c8481f703fc07d4301835e0c04825475590ea321a3a5c7170a8d10b606c83f508591bf67b586f591fe2352378c4e30d9e1d5a36bc4e304751ad6889800f222109d61ec86c9041a09d234ac4070d2317e4382909e8d1f1e7419a416d9206233a0b4c16902da006a143c40705fe1a3430891350f8e0a1c37c90f306d919fe2e7848a8cc30f6c88a465f8a1a425a32ec69704dd196e4d6909b00ce01da31cc5770aa918ce18187708c5b0ccc19a80410425184618187871e7d15363e2854c8c1b11c435043478602006a143c793104d073614383470399180682281d08b1b175c0e444438fae110a2c3c2af0ad20aca2b5c59d0b5e1df424e456980ce08ba2b3c68d0ebd14f618183be8a7303640e84533830a0732297c61b0c2e1f8a244c3d90911149682384128a47) (ReplayFast.packedGroup 6 0x14dc7a2825e82831bcc1938e570c8e050442e4e5b97ee2fd45f5c86510c62fa42768bee977f2fac5df47df97aa2f444308bd2800310ac00091c086b320f441d867106b21f7a72bc037064e33cc0bc47f189ae1fc25dfcbc7177e394e4328bc49c9f15fc59947f1907220ec51f46f380821bca3f5c7f10fd63aa2725c68317ad1d3e266874e82830eec1d481409c8f1a14311474f907e20e43a786d89c87190471fc83d107e188a71cc5ad0b36126422c8496828304d40a08272841f0eec1d4820f042a191c1394e358b5a166c24f8dcb093938c61a18bb69b3f46d46c2404d809a12426bbd05d0551197e7198e271c7a35f4398865e801720fc41c91830cfa1c6c2908d77094e3a1c0058eae9aef20fc41c8e170016382a290c73f0e4a386a250c83d107619c43ee429b853611246f1429b8f3e37d431480511bee01142508291023237cc4c1898b0cda43441b98df9053601cc6cf80211aee0c9c29091169ad720f441c8d6a997b20fc41c871b0e7e1ccc67a800b1a0109a641f883900a6352c1348cbc9c5339d43f68e789c4b398433c873f1c0d1e7e41e8839065220843cf45279c4a013c70391671c3e475c326883d10720ca43d2852706ca35ea712c04f130643448e08e069c4319e44c887369c1322841b990d11316199433e85350fd21f826b5c3290f3d05361968ea4812b1d1c704405980b235ac032814d0129387641e883b0fba1f7c29a833d2212199270cc7531c11385600f80211a25384602791429c1b18a48dd800d1c5e11247164e09907e20e41318cbc9c0b20243f88e408fef1fdc4068e409c03378c02e8e609bf71fe43fb8e2e9bef20fc41e864d0c4537c648e92431d6537b632b86591bbd35c639e91309aaf37b46b08d5711ca35c26f6d0d112f644fc6f990551bbd37a631586291cb1379627089d89bc30e3c5064ddd8c5644b233dc6590cf5111623c8631088a00042144dd987ba172c7954dd38802216a6e8c46d2145373e0128631085533b61948cec84f71cb413d4dcd867a25ec8164dcb84c21862332c66521f10d4e23f802b20d60d4a6e4c2db084128061e98a009b8f21ec54f4dc587ae21224cdc99b23a2073a6b1c6cb062527ce23685fd035a20e46b18547038e1b4435f8711098923b618981c70d7e23b24f6c3d702c527ae2dd89eb13e627b44f88dc50d9622044f74dc593e616ec6e289e907ae3d844f54dc58b7627b444289f093db16ec2da89ed13e627ac69a89e91abe21cc4fa4dc3881621626e0c68508b936f63688797109d35061e481b680cf019c861453f8bce14fa4d0c2e3134106d62e181b4850f0e2c14348b390e622ca611c3e11a8114ce1f8853292130ee400186a3074e09ca03ac90900e926d602e89b484d70f2c13543f387e6308a613c3ed07d20f9c61341b9879606e26ddc5e10bc62dba198c031066136e62d184ae9b6f192421f477f8bc2178c4fc411181b21dfa084c107021a04240888ecc9b6b17cc2a84db38232045c7634daf802a003c0624523892a148a3c9c5b70b6a2f22327c793041a193a306c623047218326d6c3ab07420cca067c0cf096d36a602789ae9b471764427469f8d3e44326d0c5a30b5a12b24f9c5b90b7627ca235c3db08d527ae2dd85b713d5011e32280469b3b16ec4d34c6b8b6e16d46354d9b8c8e1b826c9c6a3000531ee2dc85b518f5363e57c855d15f5362e58d855d16452d8e2dd85b70b6a2d8a6c1cecb1dae045c76d434787b60d1c0b48334816b02d400d44c98c8e13220b0c61702c12d962dc85bb0b6e2d9228dc011001e040a28bc51b0a2d148e322852291e705bc0e7432391e615842b18b14863b0c8c18e4d7f90760bfc78148f39642157458c403b8c8218f411b827104de00ec47944c380ca019c2614b9b88ba1914370425584aa2e6a5d2c347077d2e6e5d28d7f17350956162825491ef1b3c26888f69aff0aec4ff4d79816e07ea6bacaf90ac62c024fec3350eca1a3e5ee868e84ab09544fe4d7393ba0df44e742c5857e0b1455444c7802a131a6b6cd6d0bf20f846a0815d00f2188c42d8b4d0f0a0eac6b7c5970ee135b63608f509ad324546b3d1d10831358e2e885f91ea2211c837901507421c4484f43138ba20c4a6afc15d0bf2357c35f8f509abf034c47683a110b50a0604f86ad0501304e0d68c1303b9356e32186dc9ab3174480a884a937b134c90d49059356199c88f46e98ef20c6a1a4c6e90bd2069c17b83f310660af46948233137a2374482885506920a226aac2f71a5135462ec8f4e9a9f1004793479f8c961e7a6a6c46d099a125a609c153077d071600c830503890d861f18c1282a70d840a94d498bea427a6a2c019002e040a262c4c50b6135063698d3d8f1a212247ac3a11095054e0a9876d06110e7617b834b87e20d2a187c3c90b7e23d20ddc1a5073a0c3c0dd458d87be16323c3c3f30f0d14e61fb85389a730f5c67fc3fb19fd34de17b831a9a6b0f5c21b4d31820207ea1a4c349039d34b60ca823091271efc27e854e8ba7174c4494d2984660f1c44544278d9e109a692c5f3096d2d361f08b4c8a4b0de42924d2187c20efa68ec6470db10c6e1e4831b122928c6518906e9a170de42094cf78a92342a518c6c1146128a61f78a2892270f2448a891319ed1dbe3b784ff061134663668cef109134562ca8f76876b0ed47fa40e58586)) (q (ReplayFast.packedGroup 6 0x1c74186470dc21b64131871b1c16043473f8657212e1414284850d1cf63a243ce879f0fd21044716410d907e20f404ac6830c45012674984590441001e00387f1009219d422e4049800e1fc471c896508ba012442640078fe238e40038965009221347504049907e20f441c84590c8e34ec31186830db1001e3f88e39000e01240008657021a11ec0448bc90e7e1c942868e1f1d7a0254759410d80021fc471c8007009204343f486570cea05641d48839076e04cc154850d0fda24c45ed8bc9212e434423087770e361cfc25f8bab04d2280c7d2833506b201ec68f89811ba904360c58ddd1aee04ca024c83d07520ec441c883b0c961e743cf87e9103a01240c5810d1c6e34fc20d84111c2d043641f83a9076220e441d84590dc2349c13184111a45012641f83a9076220e441d8ea11c661b8413184111c25001e00081590fe238e42cd85a90a6201242d185ad095a168c2d6856f021a1e7c25781470afa0ec441d83b7000e2f845fb87a90f6e0db45db410d8fd21e7c325883f0b5a20f42d183b110760edc00387a9021a2f943d78bb306da43cc256410d8f5220fc41e83b110760edc3d687b117760db405bd0f31b41001e325883f107202dc22c86d90dc21c6c11f8263021a352c7118117000d043641e883b04ca12843ee8e131bd619b40a640b790763a8413280528093141432b873b212d00063f88e390b3620e441d85a9123a3bdc0248529016e000423d810c825304a42574001816e247477b85a90b36012429487f11c7220e441d800108f204365e98bd50afa2ea202dc6570e6244c2000cef700b60434282819f0de60c9c323885d1a7e3a841308e17052226144c1906d21a200020cfcef70266016c282819f08b2349c69d88030cae42741aa419f9c6e3a8440186571ccd04ce75984591a8d043631586351d51016e2828ef700820a9c086845b00b604cc22c86351d6504ce320805b08b2106c6808e1700a200948f681192405043641c847917a6210c1a140b7923a3bdc2d4859b009214a428280410fe238e41db8e890c6a02dc73f8641054e33ec19d86611d0604cc23f8d330836382c5d88cf500a200948f6893b115601cc082810d0d3e3592099c839119102de48e8ef70fe23a240248e390e863a0c05b8e0b174e34cc099819e974f20e423f88c990862f4a05bc5050e863a0c32b8ef71d1218d402087330cf2261483691ed0e42232467a4049923a1fc471c8049016e2e9c69984611dee3a24020883f107a20e432082a706763a0c23f8bc0867705cc19d4bc197a62f2431187750d0a2f425d3cef70fe23a2441f83bb107a0ec441c84591d06067c70584610c82210c311866b0cce378c1578e8704fa2e9a0cfc7f10836190423040b7809224743f88e39016e382c5e08d3302670984099819e978301243f88e39123a1d0c7418ef71d1218d441c847f0e422f4c5e4906d0eea2f044c2845b1bba39fa05bc041056e2f2c193885d016e083a5e5c7f11c721d0c7418ef71d1220e47168bb11cf6141c4028bdb17922f6422e86ab0d1a2f5a5d8c7431dee01045d8845b1cfd2ec67168e831d1218d432b8df1130a41b439088c99a6604c403f8015241502de0bb8179016e33ca390c02b0e411d0e77b8e890082191c0b986f306751046210834788222efc2bf8bc2867738b470583a90b460ec42cd8839107610843ff8411177e0cec5e14049923a1fc471c883f10720d1c23c847b0092190442686d90e863682426c641107e20f469f841b1c2e188c33586671bde11161968eae814f199c311405b8c8220fc41c8cd51a7e00940b986d91a461d0c08c884d1a85012623c847b088a3bdc02087f108c22324024908502ea33cc0988d1700b60d52024c47b1dee0104053807f009206f41aacd271a8e34ec4018354814f3bdc02080a69193010410a81790c8e005c4648d3e888b1fc437983270c8e217469f84611cae02dc0bb4347923a01043f88e3917920d1c153832708c221740bb81791cae02dc00b87b9041d0d1e5e087f11c7220ec5ea883917a611143ba8bd10afe21945e640a7877616b403d8347014e049c0474445923a1fc471c88391dee20fc1a18ea90cae111475984590c8e1b646a3871b0111111631586570e6219e44c2898320da434422243439c7a20fc41e83b1076e1904311866b0cd20db46fa8ec506862ec25e0c7f11c7220e45e9883b17aa20fc41e845d0c82188c3428ba990c22f4248ec7f11c72361c5ee891d17822f245d48d8908be141c7a48d96975320e45e9883b0f3e365c3ba877b17a22ea42bf838f177d24763f88d8717ba38e42cd85a90a0a14c4295864b179624746c64bdd88f211ec6c884591a252f2e40e883b17a22f542b78bcb04ca1eb46cc491d907e20e432b891d1a26022438d87310db2364248ec62b08b2106c6c88d7b08f248fc48e4bc18fe238e46c38bdd1b8236246be883d07520ec441c8cdb0f3a1fa440e8d8d0e76062c6898459083635ec210876108222f0266dc7f11b0e20fc41e83a9076e0cd410a8037007a188c66d84611a26248c3338d9497bb0ea42cd8839076e16a4323864b17ba36446cb853108f22f245e9877b175137066be87f10ab63704320845c9b83156c41f883d0b4616a4735854f1b3214dc3fd8be11b82188a735c55b107e20f4311866908b9399e84e83549cc70ca429587a49cbf) (q (ReplayFast.packedGroup 6 0x3473680371c0e00ac69780631bbe10946b0808980be126a031c03d0972368401e84b901c100ae398862b06a6095c0318e71028e3582006c0011c8a00f425c8e3908b2003402b819f1a5e381c38d823f005611ec881893520da22c44c284f51ac2018c0a391731ce1018e6f68088809316b42d1859b0b52012201ec03d044204ac000883f107a391473486310c8204d415380631b0a39d415489310c4604ee32886670cd239c473c86930ec6223209ac00107620edc71584551cca390c334866b0d0a39e46ef836d0ff638c201ec0011c8a00f4110813502561cbc000859b0b5204ec6788e711c56115c732880d0cfa2614836893d1b0a3bdc73a85290a0e2f5c1d483b1107220ec3a684ed031504ee031812b0c4e00046788e75028241b44c284571cca200433b86551bda070473c4135807a19d4110812b000201b409a813b00c639d423188391076210c3fe8bf917ea393c40d8577177e39e45f1838d0f6e2ee209dc00100da19d42318e2b1ce20ea41d88839107604ec3a68e07084220241a3413b907220ec5f98bf110ca21845f5857f17cd04d6397812a809b20044068e3c807b088401e804c80c720f441c864b1dee083a026c04d0ca604ac38e8627000239147038cf100c604d4836898505a219dc6ef87e906b235ac71441358e4234bc1308ced226639d419382a91b09018e01286530e3a189c1d483b7226226148368721219634bc23a813b04c2032c2659132809b04ac31380011c8a381c22b8e65009a38ac406802d130a41b48828721127a34bc6c282611dee44cc73a830b0a0e18ba026c12b00023d240a08e7520da20044c2802c807b088409586e50c4e000472283531a5e45cc4c289831312262c836829906e6018c6788dcf0a0a00f42828ced1cea0aa46c2832724c500f601e8e2b009a369409a8e750552367a09ac83d1072192c3ce88ef0fd247c2031c0011c8a04ac313813500c6115c7328269127a3bdc6c242699c8a39d415491fd1b09018e02f80631aad05060008e450b3616a47a48e75055236140a084570a5104ae0008e451cda116469782691cd2386470382d31ce21c9c1488cf1099208fc01b9173130e243c7ed8d6100be04ac03f42d3852233c4264823f08b234bc01582691cd23864703874500ae11d4865893520da22c44c284f51ac2051c6f68d7085231164697802b04d239a470c8e070c8e20f4089829122e639c43a28057014611d46ef90cb21d21cda148c4590fca34ba134c6470e9d0916089804f136108860008e60841f1e7c731419f907e20e46cd4081823e02020b9c7e90fd61fd46b58e3281c316b42d180e080af20fc41c8d1c808316b46dc400d907e20e432382630dc100063f88e39000239240068d811dee04cc72686571bd2010469584591ca21cc433c898321a2015c02a8d5c80af015c8e04041800200346c08ef71cb201043f88e491c7220e40cf8e0302e6394423e88c8833f02440998001001a360477b80410fe2392415b8117041e0c9c0cf823f048a3d5c728419f9c4e39647248e4d0cae1cfc921810d9732261a006c7f10002392471c883f1072003472884590c8e1b8436c8d2b047e098c701810d1c9a11846d081170e3620f441c8221029a067c5044221822e20f441d8a0b033f028c6ed90e3024e35720a6c86710c222d4169400d800204cc72686270cae1fc472487310cf2260c4bd883d10761174230800d0c2e192c0a68e5d033e376c70e902d0aee423a0cfce591c9a189c398867913120a640ac81c1127e197c19e8803062e0e0a0a6c0010266393431386570fe239243988679130638e42d685a3107220ec0a68da101c2376a006c1330fe2000472686270cae39243988679130638e441f883d107220ec0068e5d1b4205348798dda829b43444bd902d0cca1ed43db888d17f21a9c5ea400d800204cc72686270fe2392441f883d0c4619c43368ddb001a3952099c7f100b7190441f883d0c4600be3338da0800f02547238bee80031fc471c883f107a20e441d8001005e001c318805b0c8204cc23c8bd317aa10a431189310ca21a1433386690d062f445e7871f0d4a3b043d5888c8267016c32080070c62000401781590fe238e4099814d0a0a14ac215893b1156470c22d8cf4829b20f441c879d0f4a1fa440e8811103e0c2c73d8e8b1c5a142472f413382b220fc41e859b107216a42988e890a1a2f045ed86ab1c96188a02dc007000200bc0ac87f11c72166c41c85a90266192c298814d0cae016c744850d17b62f24355909680b7437c82e805a829b39fc75484790a1a2f22099c0070c62000401787f11c7220fc41e8839107605340998e7f08f22f4c5ea8429179e1a9431189310e3e19444bd8ea5111a43cc3368deb1d5a1ecc8164133829a001c3f88e39026611e43988bce8267195c0038631000200bc3f88e39107e20f441c883b033e106c0998d330e3a11fc3908e8717a62f54498906d0d4a188c4c2888d0cda37743d58e8a833f195c00380010fe220f41d483b1107220ec7058733212e1174282850d1d121e743cf857f031710845df414d800e1a8c000802f0fe21c6c0a6813308361d820a6c71b000e18c4000802f0fe220f473f84790852118449a80371326084c11f923906b63a92099c6310cae19e44c2906d21be1c84699400780021fc471c883f107a0ea41d888391076) (ReplayFast.packedGroup 6 0x1edc029401d800219340038df70cda12e44ec8e35001a00ac32882770616186441e80251e9201bc1ad801c8083168c000864d000e11442d4854f0972276471a800d0cea00ac30c883d1072142c0208f49167501be7038dff1baa076c711402f9b0a35ec6c8802f1b31010673a8eb31c3e3b14017c6cf0e7e01b2012c0251d66387c367801c804b18a440080250e7e007433b86cf130639b46f7805321a201748d940259c0e3754711805d003f1d8c8d991070f01007639f8bd6801b001c01584b9000237dc32686190b46166c2d4845308a23a847348e8f08b2127c69d8e13022e00347a486f31d5214b46c689d90a161b3c00e801f0cda0104756854f0a6e049c51e401f9bd6384c1dd83b1055e3a94396827d1861007625c883f107a02da006c0070002114c0158ea1093e384c2288e8f1cd212e46fb864d107e20f4719800d016e37aa006c1db065a3ab43368ea4800f00ac000864d000e0074379801f004a00046fb86511cda39a46c28459093e199c33580211a5e381c738800d1bbd009600f80010c9a007437982770652001c01584b91bee194430c823f107e20f47368e751b0a116424f8629004234bc0708e070e7e00947128ddf130e262c879890f06e639c41678fdb00de09e46b08da506ae3d7200fc00719e100760038cf1003a001c0008619047e37dc326883f107a038400f866b21e619c47348e071c5639c42908e790ff20434253401f803a038400380010c3208fc6fb801f1cd2381c6ef8667009e09ec738401f803a001c01580011bee194473684591a5e381c7158ddf003e1cfc122804f135e09f473c866d1ce10076003802b0002127c736400780560004003849f1a0200ac0008dcb093e34fc08a801f1bee194487f4007897220fc000883d0c9a02dc0008df70c9a001c00e8ce7197a1cb467e86671a090076003802b01c2007439f872d005e3abc6f98459014202c2017c0011bee199c7508deb08b2028469d401d81c200ac0008df70ca2385c22c8d531a45001e01580011bee007401780071c2e384c22c86671a46248c70d4007800237dc00e802f01c200ac32880070cce19b47508459011243fa003c02b012a038401580011bee193441f883d065a3abc75284590cd202c4760801f136a001a017c4b9005e33f200ec01d00e6339c671832d1a0901ce33a80011bee19cc015883b00a2029c05d80e100e6007c0588459088a385a070c02b0232045470b84591a4502ee4508dcd1c1102c6691832d1a85029e01580959bde37cc22c89231a3d007633a802b000237dc336801d00a202546f78dd51bf2116408c808900e60e141b98de713160a6c33e87f91bad025600080511bee19b40158095014e388c4d785271bfd029e028811923ae1cda04ac67500021934010808908b2014c6c889af0de638da044c0010c9a007c70a86f3014d00760008df70cda09dc6718d0d00ba26bc67583291a12498400e402b897200046fb86510b5a168c01580b1011233f4398862719e212b4337832519c5022600086190d460eec1d4809504e612e400080450b5a168c04484ae8163000425c802f1bed025625c80011bee00bc00084b91c6a27646e5802b0b5a168c05d809501c204a42324095800212e471a89d90b46166c04a85790c15025605d800104ee372c25c8e3513b200ac070809501621e5441740b1800212e471a89d90056372c05d80e1012a37dc39a803d0cda02c465d8a4d097a329a070c6a31072114428f8cd519fa11f43988cd1195102ee00082771b9612e471a89d908d6186417282e3017615e40fe40bb8002186417284b9008a119448b84b900021a8c6fb80bb0cda1d5a05dc0011bee193441e835b0ce502c670281731d59029e69d8d1f1a9636a4693406d8a6e2f7a015c02b000212e46fb806d0cce00f2036c06d08c90256000864d008a166c2d4855680c71bcc296402b89720004031802b1c6a27642bc8735107220ec041cbf317e221945f3402b800237dc01e866f0ca200ac39886270cf2260c86880830232381c7d28dd4810700ac398800100c6186435183bb075209cc25c804102422812015c00100c637dc01e866d0cde113c015883b1cd2384c6f58ead0e722fcc5ef87b72231018e000844f0d4612e4031857913b238d43b0406380021a8c25c80630afa276471a901880c700040158ff10002113c35184b90c3209dc4ec805b1b961d8202dc3bb075209cc23582e505c607f201ec4b91b4100ae0008619005616b42cd86a30972127405880bb1bee01142d185a9007a368433685591f3a019438a8102807b00040158573089e18642d6859b0d4612e424e80c3016202ec71a8df7008a168c2d4803d00b619b42ac8f9d03e9016e2d183b10ce615240ee81f4807b00046fb864d107e0eec41e85a3076216a487986710566156403488db032208a2015c56f13b1009632c81190e7e3882006c27d04890006006806d007a12e4230800d00023914012803d0c8200ac736863108f210a449a899300b608fc04180631ce1020e38f923880b70004722803d005639b423c800d004a18c4214893112f6190441f883d1046188c334866b027639e46ef8e7523ee0ca4715400d807a12e402d800c80c720fc41e80a68057190401e84b91c7220fc41e809500ad00360008cf1006e00343dc803d097216b42d18082801b00f40008e451cd2)))) (q (q (ReplayFast.packedGroup 6 0x9a62fa87c510ad097e01a81c884af34a4494422389ee15b429441b1880608d417f88d7060206c44848ce90036130c11140b58dbe191424c40ab815602d2122ca9715460dfc549423f953649bc54f423b9b1e2bf2110c54500f9083e009914483b7076c63a88851959076e435887318e1070626c8466833f0344300418b8bde215a0b9c407213d05361fd814c82071004081416f87fa0b5482c416589de159a0a6c3890c1d0526346882c8283069c41983f9174104a61dd81288277060c0f94135859a164a028c3d100a104ce096812100f904ae068851c82530004137411787960a02086c00107760ea416a826e82070f5c21040e18fb20742011c2d5004502861e880a081770fc405cc185148d01662058058816f103415a40b1a08a1062053c16f0c0502861c78420803f0e2400f40958d963cb2044c5bf0ef2414a041c3e10d9a2122039c3e11d6901c61d0869080df2454036c95d0a25018e05c846a80bb174402dc6cd1ebd016638382b280af100415a405387c60722028c38911850136109833680830f4402040498baa121a022c2f706f61ec41a5404185fe0e2419a402f85fe0e241fd836a805b1a343b0402b87d609aa013c5cb23b9009616a906280470ff486a40218bea16c200fc3d1168900762ea884a801b0f446f0400b91a6256c288400986a20d32003c6170c3a1b72002c5cb16e500062d485a3107a20fc00086190c9a37dc003800d003a39ec010801f1c5a001428289d91c6a382c0998e7f001243cc3388e611d0e1b5c745854f0e4e01b2004cde31cc238040ed86e71d1619b47434005803a001c00f8e2d001a39ec0008df7000a39fc334866b0011001600e8007003e38b40068e7b000237dc0028e870cde19b4004ce611c02097c7454005800e007400f8e2d004200046fb865104ee0c2c32686e5000a382c0058989053247ba002c007003a008c77b8d870042000413b830b0c3208fc0228dcb093e34cc74180270c4e1c74016898513161bdc8508373247200140b28099001205240388da711f233d2011c01d000e007c71680011bee19447449243000e00740008df704ee0c2c0068e7b00423a2431483a9003e0edc19a86750ca226144c1910521a21e043b18e8b0ce239846f18e01082a3f243328da7067a14d40118464803f00840068007003a39ec0008277061637dc32686190b3616a419486f31d1214b46c389d90a1638d470581331cfe18a400f8e870e4e08ec41c883b17b20e3c6598cb110ce31da00fc66f0cda3984700801f1d1500860068007003a39ec0008df704ee009471683291d1220043f78020804b1fec40680219d1619a473f401d80020074015802104ee0ca42258024805700ac0008277003a1934022802f094900f63e4854e805f20e441d879517d22fdc4328bf48057000413b801d1bca1e5401588391076396a015c00104ee007477b83290042133c2768057089611346fb880b107635f471b8e3319d638ac3fb866d0ce238ec6eb871d01760d92012c80b100e38ca010c01d1dee00346c480011bee19442268cf91cca008402891a8803b0004006801d0c9a1bcc2cd85a90a5a0114252401d80020074022864d0949007600680011bee09dc1858505089a112c00e8ceb1c6638bc71e8e2b100218a4028801f1c8219b43388e3b1bae3844706401d8002112c282800d003a00ac0178803004900be4178aa2805700046fb86710cda0ea413b83b7066a00343288ea91d1e39a47528deb100a10545518dab0f961f2402c4025809a3a6200ec001089609dc0068839107642bc00e85a30b52153c7548e8f1cd23ab44028537164100760158e5a801b0004224802f000e39fc00680071c5a0094744862910060072012c00d0002193441e83a9076220e441d851f0f3a27642bf8e350315007600380011bee1944730845119ea01448bf400d800e000413b8329004a3a2400e8df7001a19c474587ed0c521d8c41f883d0c9a43cc743866b0ca20c2c30c883b0e46214c33b8985220a1e0428289d90de22fca00ec0011bee00343358007003900360038001089200342278e7e801b0034003800108923a2c13b83291d12378c31487ed0cf6260c92f8e60805f113c000400d8002001c6fb8669001a00762248e7e801b000413b8329001a37dc336801d004b1124000401d8002127c6e5800704ee186441c883b1d0e38d4741871d13b215e402d8082801b00046fb866d0cd2001c2248e0b1cc23a246f18e7f1d0e18a447240078002001c22880011bee003425c866d1b410036020801d001a19d400082770b4616a485780250056153c5f0402b9bf61fdc74e402580920074000802b0c9a20f401e842f004a00bc1ad8056809300740008277001a19d402090af0056186411f883910763a4c0248e9d093e37ec707873f022e2fdc0a68bf48083007400380010c9a166c2d48f4900c500f6372803c805f39b429b8052803b12e4000864d107e20f405b801c804b39c476085371d2d007625c8da1097200044ec8e35000e1144006802b1bee09dc30c85a3107616a4336854f003a39947498e0f1bce3a74367873f00ba2f7c4d78bf30f5a1edc7178bef07162ed200ec5a30002193400384510b5237dc336854f0972276471a800d0cea00ac30c83b110760edc00e8041005e3bdc379804d06da20ac037873f17de2f845db8bf70d9e) (ReplayFast.packedGroup 6 0x1f1e1f084368b470f8436685a301051f0e236876716550ace38286911f6e057415983a10f7a01e47cd8d3c8f83308c03c47b580f2370a3d9c78506b51ec605e801a84070804101891e888f1ef422347af910231fa3d5c76b1da90a6e369829a8f4b0d840fd472f8e5e221c4398cb68f3f31f44428cb48f3b2ecc5f087af17c910a625e84288f37139c448478f897e046a3c0c40b0d211de6525899c87370b5438484db0eba15a43af40a5917622f414588c1073602923bbc43121311cfe41e90b289db13b439f47698132046a3b1c709037d1af6367898e833324cc0cc456985ba1a8c001863b07a6130c11a848502de1af433585690c4620f4004474f8afe265a353c3d30d4d1d36304804a86d30aec11983688e871724270873f8afe477239cc683044e19ca39bc57f05a5046e06c811b117622f482289491a360442399c87f15f51cc643d887f18f91cbe641886f18f91bde16a86f684f714f413d472d96462194592472785c60282392c70902dd1c8e2ec805a8e4319a43af471f8d46148238ec4db0dcd1c4e61186fd8bf21bf2128c1ff04a11bf642d87bd12ad1bde1c787548de3020c36689a30f160d6c14a86830ead1ba60ae82a68dcf3edc38287bd02ba3ca414a86870ead1b5e0a4868d0ec243ec3af866d1e511a9e1718cfe8a2715ec289463f8c7e0302352c5f509ee174441c884720de1e5c1d083a7093a3e7c84f469f8bf211f2349c70b093919fe34487608cfb174480a88468cf70cec6b780c08cf3121c0d183dd0f22165c2ca86c50d720abc03c83ab0ee2215c37f8f9a87470c4c2b883a30d8a1ae433bc7c90f7e188a338c8f50d2119be27e863286f70bdc1bd86e88ccf1be415944cd88da13344b646658bee3e740ee4151899a19fa098c0950d1a135c018845c81a70f8c13480d31f521a5c18b40c98bf2176441c81ab1abe0a0c796815d054e00c43c2878d0a52030419d85b110ae140c40880190026054402980c902620702330c89308ba10c41ad465f8fb6405232cc5d91909195e37f82ac8cab176427b879b02e2305a021c5d90085194e37f826888fb174423e46518bfa0d42021c5f908f900c61f185d904ee014c0218031087e1914283464d9042212a320c4e90c1518d61418f2d0c861ae41a38fb68c631924423462f875e0e9c167462b8b96182a314c77900dd189e239845d08ca00e47ce460f87c60b3a306c16307c607ca300c7c5227917ae3d883f1030a08622ebc407059d061e1e890f680970b2404b85c30d5a0b2c4d38f1d11aa22fc4a5811d0902012c0c38f188b8f0f743c888a6821f043c2e3887f110a21cc66645c7821e171c649886b192d096e12d831c8b8f219443b8c948b5b28d443b8a368b4708d416c8cee8acf133c80845578d7e188a2a7c37d06f62b5a2a2cae106f22c0229bc09b04660aec3e083688a5b1b343ae435188020f5c2ea8350837f17b426781be8a571a5c66e45298c861a6431145278ed2212a291cae7155a0ae4561444b8782112a290c09f0dfa0b2a06fc5c701bd144e2e3836a8a2321cc52b422f85aa08ba1b1c3d701a50d763af86970ec10c161b1835d077d055e1828156874717443c783130d8a1ae4425882507461a047fa862289f313e46e8450d8b2e3e9c4dd899f0aa1142e85a836a8a130b6482b450787c6368a282c63d0c76211a06fc57901bd0676009800f033913d60d780a91211132e4398e5286e30e2c1b843738b9e0dca05fc5d7017d0d561f883548113057c044410981a204221cec5c707390e0e2e38382899300d492844c387a6278a111c5c704450ea62ea8dbc82530ea409441bb879606ea035c3ef00d507361f781cc80eb24b403a41c5835e0712201c3db09950dc62018370852b0d6c306415b852a056a190c1ab06410da61e68368894f0e2c44f431d80020c72252c3e11461128620389ac893b17d41a3885a8937281c4408a04892322044358bf289172fbc4378bf688ff17d423ec3d708020d4223dc4f70ade36d21a8c3511f19119e3d48d4e88ab20e469044539026215a226c55d148d112e1f58525083111261bc826a885302642144445857e10a218ac5e3062910ae1e480a488530d0c06c87d8884b206c4098336883713cc03744158572104a1aac18506a910462ea8cc487db0ae413543b787d209aa1cec5eb0ada182a029c5d900a50e164658950870715e4169437389c6122a1a5c7b706950db6276856686d717b406f436585ee244a1acc5ef1ecd0d5e1bc839c85671ae4159909f0b2a168483783a50d410ace1d083ad20de1664350428f88860a3a156c7d5064d041e08381091b663b4c0898ee2818f0acc05182ac802b005400780c686ab157c524432587da0fa41928c6886a71f0c3898dc286a30a6442d434d8f5208621a3c7d50f9e188a1a1c5e302210cf604b8b7504a50cee3e2878501820c9a196c55d09e6180c8e38512865317bc6e943278bea215a192d07f18490c5e2ec8f2d05060a9c6ad42d389aa1fca036c06d036d0b461ee884a859f17bc2e5885b0532427a037c5bf02be01ba060c71101810abe425859500f2216a154c5a72279013e315804f0922264433d42a787c22d34611906f05371b0431142998cda3e4483742918f8e091a05fc433017e1262140c5e311e6180a13ec5f908e21c2c259427b8fc635fc3ee4277807e148c21f8649109d)) (q (ReplayFast.packedGroup 6 0xa9a20fc45d083e1192295c68b0d0a44f42d588c4883f00e46db415382a60fcc9114153815a0f4c0d685f707fe107c0a9852a854f0a6c42441539126054c34282a70536165c42488112279054e611882d105e1f343e486770f22223c46281531b6914ae05682e311b508be696822e887300fc11b86450a5500fe01f84390a89244610f81f4919b074c0fa4545919a09c21f9c0ad11ea34d4066828300623cb42a287850d8215dc286846307e61552487c5b90b6e2c42484c5f30aee1a3426b875f0ec2224c3808f2884533d747838229239e244247cc5e3014e0d0a47ac0ad00ae23ba479cad310ca2b42477caa710ca2a92295c52b0db123967d0871891b7015c2c1476f96de21bc5b646f384da1bcc139864704d9107e20f80ac8b5316a43b783be91932a1c43d8a8a918b13f43b78966918702f428d8106916b21bc55345ad8b5a221443f8a5291633db428848a198e621dc638489f970a21dc5c341c98cce0d1c31186ff064d02b60e480ad0d9a3cb435b41c9839217fc08780ad0dc7060c05946a5985a21dc615459b988a21dc62341c9815a0724034c0730b3a231c41c884f00d107260e4859b0cf7132c582459b815a17fc2cd865b03f202b4427859b90fe2fb40e4cf6d015b02b40e485711466220451a4571910a221c52641c9815a07242b88a3310de154c51c4571910e21cc5288553856a0eac13487c50cf507260e48a3310f628da0e4c88710fe293a056c0ad019a0724292c8b5110a221c43f8cc6875f1b8c443887310fe332a0e4c0ad019a17fc0e485070dc5072605680cd110e21cc43f8ccb0f4202dc4b582b518ce2e3c61a83af07ca0afc1a1859b208a317449383c11a1502b62ff80ad0392149434788b50ba212940fd4525839202b427b85710f8e180437141c9815a2214443887310fe07246648cc707c21744352884b0d8240541efc7110559072643f8873110e02b43e38ccb016e0f7c0e488b087bf02dc29288b0815b22ac2a78c6b015a231434788b520fe268c45383df1186227c5c185531141231605688ab0bfe231452286e2918b17fc28348c3910231c46158b5f170a0b0c21448bb9886323463b8b5d06f6318a3f5c7eb212122d645a888110f6324a45acc8d10ee323a371c6e310ca21bc64746e3992221ec64b40ad815a02ca2a9c5e3014d02b6455854f0d6e02b42a9868f8d1e21ac4378c8c8d1f32444408c948aa71e842a381c7081a0d8413a83931aea1b8c2a9902519ee409a056c8c50aee02dc648887b192e176415380ad1085072643f8873110e22140e48cc719920f7e1ef82831e5a0ab43608f80839321fc4398887116a26341ec887f110e41fc45282b504d230d45c7868f0182111404881c8916b229466548b1a0fe1f1415a8269075622c433dcc230cf61ba2458cb69186a32a45c782bf085122ae45580b28a4b1e8483f815d056a09a457783e50e160c5c61a8c5d171e0afc1a183c10a4922ae43f8873110e22142ff81fd1156331c1b08cc8915702dc59848a78a8e071c3e780c0914330a41a18b82913f32342b18c76911b117401c846490bb17d47b34673909a03ea2cdc5f3131a1f14193885b075a0eac1ec815d0182097c10681c90b36410a182c29b03450a561a38326832f1b3418940698be6168c03983e11846020c2cb878506b60a543e486810ce625dc2ac80691e62351418281968cc315dc330484f91ce17cc0398c230106165c3c2829506b61f2434086730ab201a40ca82288cc313442f9868d0cc21332426c1af182920ae23684ad045a030236ac4bd09822c32071c0e313a918fe4b6845f0c7e1192361cd7313a1166e41d919d08160bc2283c0b703f50f7e2ec83df134a1c44283829b053219ba13ac59b04ea2b9a347c4c1097a1a3a2cdc2750b351a3e43f8ca88b372bc41bf8ad48aa7154c6228c930ef631e22a9d12f188e1dd4620454f898212f463745458bb21f2415343f390564942184c5970aa509d62a7854484bf1b54361862283ab1a3c4fe84fd0ab107261d6820d04ea0bc4136419387ee0fca047c1931f3a4404047417995ea0de457240ad83a602b405e81d5031e06542fb83df0356097c4498309111e143442681c902f2165c2cd803d21912136856803508c51436342868b0c45097e2fb84d70a1a097c45448438f921552056c193031e440405641798bee0f7c25b897708e6072405e8f9c815b063c1ef8f9d02f202b40e48599011d20ae05e8823806a014a3b8c4fd0ee10046008817900a5204e2608c4a8f6302b43d845098d9a1422406cb350ac62c72403c5b5100d193e79482950d0e193a405c86b1665201e2db8c9c844b27bc44089f0801300241128f2902191536383854c900b2a344328a8a9007200c5298881149d200e43d8877149920064008b9311022e3a400c87b10ee2e323fec7fb14aa21dc52b47fb90ca21ac52947f98ff22e5443b8b968ff321944358b928fef1fdc52b887b14a11fde432886f149d160e2c18b3110f62cda2c1c86510de2cba288c58310fe14422c1ca3910ca28da19fc33f1341046e070858302351fce1418fa9103e1c0c3af47f18e021d7a3f6c7ed16411fbe22180928fdb21ac59247eb802e003c0bc414f963e21bc59240198032053c77947e5943242623eecf1510a63c5a3ecc2e90ebd05a63c58f8106b6334c258915300be12b4029847302d1) (q (ReplayFast.packedGroup 6 0x961fe82d5046a0f4c012810d04de02f40e182a7115a0852011c03720fe17cc05685ff02fa0b541e983fd084208d4004848500461c540ab83fd071e16a41ea85591036154201bc069015a023c01b805d00122d0c3fe4037801200dc0de818103ab278443589dc837b02b404782e300a217fc1e98727131a0e3c1d583ad173a217c21389fb06b62634114864f0d02338201bc5ff006e07d4004808f015a1c8c0c0818793be04a643289e0806f17fc0c080ad011e00240c387fd0d9a0b8c1e983ff084207840be8395032a244401b81291a21061e05683d3011e0b8c67f83ff08420ddc0f081810012213c0c3886513bd061e52b8a2d148228941b289f4830302b45a1808f811e060201cc039087d0606004849a82af055c440886f14a9055e528886b1499051e41f8cc2811f02b40048057011d04fe24985f3096226ec2d388e4820f294425d8a3a811f276c43789e0801302b400a82d5011e1af4056801505aa02141e983fd0986023c11a8069020e04fc1ca8009015a0054392808e827f0ff416a8235063e00fc18c8569065d041e39f853d0729030e2c680c30de5008641c8f2d0bb20082047c01520fe1592033d07f0b0500560348015019a02b4033808196860152033c069002a03341a7405f971a21bc5ca403787a60ffc2108d0709ae1d7c3ae80670c761a0c01b81571e5101563f581bc802b02b400a8f5900d200ea01bc7d30fb609da01acb9111022e52010c527053500560108085002a12ac03480ad07a617fc0a3803700be020403f84410a3600d432e827104da0ffc0f083b3119a11ec02a808f06ea1f4c3ed8f290e31023e1e9805503c217cc2ff8d070672122c38086cd1e52176c3b340558f421a4c6838643067100de0108085002a12ac25485f300d202b41e985ff011e04fc2b280370e0210845ce899f07560eb41d883ff1186174c3918107030228041398cfb00aa075209fc4ab095217cc09f870102521d84366810682530fec0a381810d1204a41ad81870fa6055e1838374820f11942b78106827f0fec0a383d3120a448441683b3077608e40c3813f0e3100de0568069002a12a4010808f072a159437880ad00d2005425484ab0042021404785650e0217cc2ff899f08f6041c0c0868902520d6c27e85b11b6a176c2ad81e102ae12f401b4157901a1fe2083c4610ec21b24794843f107a13f428d85b103c2176a047c3d308021e84348869308421ec41ca4021815a0f4c03480210302493431e884905c60d3a010c015015a0b8c25584a900d2023c02f872b00fe146c01c83ff03c211742b7848b0be617fc3d0885b0d26150401085db134614aa047c0ad0ce6005405682e3095201a41e9869308c219143248849069d00fe09483d30912108201dcaa310d62a9a01bcb1110ee2c3a00ac25900d202b41e985ff09222e744888395002a060401d89ab0d261d2408340158922005449c803f09ae115c2ff8259015a0f4c5ce8069072a023c01b820d24a21a4c4a28554811f01a42ff8259015a0f4c2488b9d072a00fc00a84d70be609b413883b3075a07d40ee84c90672190c349848a802b00fc2ff8491011e00540ab84d7011e17fc12c80ad07a612445ce808500d20e54105841704b5082e03485ff04b202b41e98491173a0e5424585f307a6100442d870b093a07d44d181dd08721524231408f807e17fc12c80ad07a612445ce85f300d207d420b821f03ba341c047820b04da09c411c87450916216c24e85490e1900fe2ff8259015a0f4c2488b9d0be601a401f81f5046e105c10f81dd1a0e15240e3848b020f1bc4477403f8bfe096405683d309222e740428069020e00540fa841702ae341c01f87010ec23ca412e853c807f17fc05683d3173a041c0fa841713761514230856f007d197611c865c8d2710043494491815a12445a1872311dd20b623084650ade27ea406c90f11f223ca405c80d0fd7219440544918aca01a405685f30802216c1e987110e16124212cc259015a19ce171856580d2122a12cc5f304b202b4171806907a617fc41d840110b61c2c1a385650ce61ec64d1834e8ce7304c0fa45658e1617cc056840110b61c44171806907a612466a8834e84b302b4171806904b21594245c4910915159611c83ad093a268c05682e300d20d3a12cc259047202b4171806907a6159438c8673015a0b8c2c14673a0de21242e88f7c8acb01a405682e30aca17fc0fa82591e5a0d3a2b2c0ad00d21e842f982e303c20d3c23e852b954622041f9cbad168e2ed41bd8bd6869f0d3c440887717e10d3e5f7887b17e90a9e2f984ab0ce5021600180850d46243213bc34f12cd008641d8020831f16dc2da8c9a807f09dc01f408f853e063c3328473011d08de2b288ae830f074c0c3403f93b200fc93f8236830f146c1e9899f128201940c3896f22263aea0decb3710ee2cd20c8c1e10fd6014a0abc21f03ea1ec40de819102ad01a605685ff07a60fcc0348b9d05c6015c0a9406980d202b447a80571042020c0a9c8b5154101a6056815307a620b41f985ff03ea23d403480ad07a60a9c0a98cff07e60e3c1bb8d3500ae0ffc29588250ee6223c4378a6d15de2c5c69b8ade911f29cc3dfcaf515ca34dc58e42a78f7e0a9a416c5ff07e62e72342c41f105d16ae41e825f0251151622e84650072246201ec5970b2a00f2153c7c9102a) (ReplayFast.packedGroup 6 0x4b448d40658be615dc44987c50c0218e487e82a909fe25b431f80650e161434446801b01da01fa0c0c0190972065405b8180832b15dc34688a904b6076422e888d12fe00e43228d1081870fe412a406980d217fc0fd8259003212e40ca80c3011d0966034818884ab17cc82289b903a2073c068817f0962169c37289430ab108be4dd825480d301a457b41d98bee15dc34684af0c4e22ba034c0190972030c03484bd03b1087e1ee8f81109507665628b0513a220cc1fb80f503be087c4dd8a6515ce06940398aaf04660b2c1e588cf031a21ac17b8b01090e2b5a034c0c300d2030c00c81810a9e12e42ff84bb14661a3c0fb81958aee0a0c7b98031083e117c4088127055100f60d18487007a44a45cf41818a9e01a42fb84b90976324451980f5027e12c4257866d21fa15dc4358c8c8187030c0c0813180322bdc25d8afe8187060c00c840d0bea12e42a781c7018628cc07a829f114e26ec25785490a0a11cc4468664818702dc25d80368033030c0ec8873110a21fc4438019186e30e47b68c348033076443980c315a6076444380c3003217fc0988195159904c60ec8887110a030c00c85ff02de30ca061c01903b221cc43f80c3166e030c443887f110a2ccc7b68b2e8187221c4428873045e2a3443980bd110e2cc41d1880707d2030c2ad868d09ae04c4342841f06ee020c0e940c387462c742f188f90c0627844b88973208a23040e880d109be030c572891504b229ca117c25d1eda0ad41d08269161a05742a9822f0e160c5c55c88490e3e29b212ec5ff02de2cb20ecc01903b1096e27b85f309ae1a3489e889308ba10d433b835b207909667d48701096109562f980fd0b4e0a642ac422f8f1a0cea0ecc1d909962c0c582887710f62c047b68afe83b317fc0ec808f160a21bc57f81891f5207ec380868109be082e258812d0ebd07660c482831e5a190c0128aff11020cec58041c986b612c20cac6531f5207da0c0c5ff02df1c1433383271a920ab41d08d5103ed03f626c84b08047268c1a340198bfe00640ca810f02de00640ca822f003206540c085110046087c068800901f906560c18194830300642ff8181021e05bc00c867b030306040cac0b70a49060607a81798e0a137c25840fd95ee2c0c4e88537155d006600c80fd02f221cc569417981fa0064439818102f207240c9c1950325072601189e082f3221c43980f503be087c0e48b3109be030c0bc81d387d229cc58983ed157d07264278b308303006407e80bc828f0ae455c40fd830602dc00c80ad910a02164438b2c80332b1441c85f7035a02b4042818107c63cb40e486b903a610140ca821f01f203f400c9219028e1cfc0188cd31f35074e01189d08393060479682830c860f8c2ec80ad010a095441c85f7035a1a3c36e848708e21a5c34d8d250b62074c0ec85a903271f3431c41818d6e021605680f503be087c0c0808f0326137c1d180c315ee2c145578a6515ce2be456b883307ee08cc042419380d2082c0e4811715fd023e0478b048303077c086c18114c902b605683e101ea087c0c9825b109e01a412c810d1609096e056868f09be26ec0394193815a03d410f8193016e060c45384a51346174445d816b91022f0a0a3c5d909ee05ac0a385590cbe19620e1c1c318910966631886f18c909561b086b6846f2aa41658a5e845f30b44328c2e842b093c106d0670c05082e5ae886f16c10726606886f181d070e4378c42837b0f743cc88488327077c056402d89de00b20c0c0b7160222043d081c70a8e2bfc57387d50f9e1be47cd867d15f20dec56b83dd1f0221220b7c87310fe02dc59b410d81ea20cc1f7886f09962bfc0ef843709be213c5328af9155e08cc0428ad70187068c4c684870d8a0d6c68a40858796069417b8384804b3edc3e781c8804700940428023011f21ac58040238012008c0128085155e023c2ff80c300662c1207fc5b7117a22fc4a489750906162c30140c38bfe043c3528183062a227a047c08500461b8c0ed4085801209540128023011e030c4198865032617fc58192790109030e7b68b04811f0024557408595ee2b9c5628a650b6e026c11988a51e5a2b5c3518084804b009404780bd910a21cc59a408f8dc6008a012c02300123db4439887f004a17fc5898abf0136309c56981fd114a3cb40bc86a3052500967b68b36804722ac01180250d1e17fc019403798de220463840258a4a008e00488ab004617fc283803700d216dc012883310de064c6068c2918c6026c11981fd1e5a0a0c35187911886021617b83c7070d009641c800905de02142f98c91185e303c08b831516c22e24796828307c6176400387910f0a0c5c294869b0d2e349401285b080d331bc4378c74806f17fc28383ae80671e940fe402583b216a2011c02318520b245fd402385860aec606402186fa2b0a00cc5d907c606b42f9802122a61eec029884d08e20062010c03310450026056803705aa0f4c1fe8421046a17fc00480c3045e07d2004c021015a00dc2ff88e703ea1c8c004885d030d0086056803705aa0f4c00480210f4233fc0ab4021806e002483f8157015a00dc2ff8023020207d407f85f302fa0b541e983fd084208d41c785a9004a00840b78587214a185c30e85590db2425422a4021815a002401b83d307fa17fc0fa907f02fa08d438a80210fed))))) (q (q (q (ReplayFast.packedGroup 6 0x15c0048b43020500e600c801500ae2d0c1a7402d8bea100442d87d500ae00b423f847d0bb200e45a18225022e276a01cc7a10012285c5088a1313ca22041bd8a1500d2283a016cb431005005600a8aa68047006401680230072015c01e807f961a2204587403d8bea100442d87d50f42015c1eb82e7039e2d1201cc023002a2c4a011c019005a020401e805708fe176401c802300fe22040f28b3e80ff079459e4023807200f400c802d0102015c0cf8881022e01fc011814880ff015c03f8148833f07945434039803200f4016847f0bb2015c0408039008f29b44408a6e8073006401e8081005a00e425c80468073178c23f85d90bea11f402b803900460724301897311820b2c081cabb11022ae2011c5f50802216c3ea87cf08fe16741708023053608e401f40398bc611fc2ec85f508fa015c03f80390392180c4b988c1122a0b2c555407f88021e8402b83d705c2340a01ec015003200f40f28a8c807b006401681030102005403f88a5007a29cc45285e3039634d40cf82a50c05067e4c6855b1662089c08b87c9060a2afa01ec4b90aee00f203fc103010200b400a8019033e0fd42f18d35163a2b9448a88cf09b215dc822820700fd040e2458081805a0064173808100ae17d47c687a102061bfc0e7c0690729020600c81e5002a2a3400c802d07ae00541fa81cf010209cc55f40818e46020453941cf8bc6073a040c5e305ce0f5c02e80830d9a08bc57289a30f16137c040422f963a24540e7c8cf208a07440e784df01a205fc117408186b61d72016c0190102015c016858284e30b2c04f8b74805b0064173808104e200b2139c2cb033d09c600c82e71211067e0f58a7282f70f3c4cd817b02b2024419a884504e500b6277802c8327064c60d88811839064e43d887718310206040834e83032a2443b8a8a829307945bb408181020062046cc1f10ee308200ac86f002a2c340cf8015003205240c08271011a064c17781e115010bbe00c8015033e05240c08271011a0bbc11983f71066274c5748ad914ce0bdc1e382a885df0024558419380122ac40d389d315d22b641778538811b060400a808d03262a02046c149030200640cf85ff039607d4796808d1f510aa60d288cb1ee9067e00a886f161a00541fb883300320b9c0a481e5030234d469c8271033e2ac45408b0715d22b6411981a7078e0bdc0c688cf122a0aa2177c31d11b9067e173819589be0bba0c0c01510d62c3a0a4c8651622005600a8b0a811b1c0404641318aee05240ca8180802b0054098819e85df020c61187b30a5909c63c8898d03460e3c1148f9b0ea21f24413419f802a065400a886510a20064402819f05ce137c484802c833f00244ef8315157906062bb84d7115224844b188ae802b006400a81e1002a21ac00c853503021c8c0f5819f13ba2a2425e831504e223e20cfcf2d0d461c8c41c865505de11a44ee84bd033e0c5455d419f96ee2e0411982bb01360f1c1b3418190ca21ac0c0819f03d61fea18ec3f7106635520c0c1eb04d9005643588650032060425e801514de2ccc55d8233057609546ce86a301a23d7c26b89ba833f2e4c18a8c1c83030fdc43585e110ca006453789dd16660b9c0f28a8909be060418e8abb033e0b2a18ecb1901061b343ae87010df63e045708915033f030c467418187ae01742e88abb10960b2c0c0819f119d0c5e18b8b64832b135c0ca41498f9a052218bcd3516c50aa60f58a6682930e340a4402d8aee1a34016835d173509c655d8563156504e613881390ec108a61eb87910346231c050838f075618b2113c791071e20a2046c6810be633841148d39044e1d4c04642a58be625cc4608971208a2a3458e8a730bc60fd41658915039e2afc572817f131a121c18285970f921562098c4d70261011e23f89bb055203b4078812d0bea3e3402b87a108020c5c045847f0b3a0f5c081812702420e5441c81bd063a2e941528046862f0b844d1839502050c1e25d84bd13b5072601c856300cb29bc5968117157500e65348b17022e2aca00cc01900720194443888510e621fc6548cab1eda32ba032c039003207240328f6d10e62c4a12dc5df04b5006623a801885df06ac2e942a98d263cda153c83d09f10416292841c802b041400a429387c2142213bc8c70b4509b60048a9c84bb0b543aa40cf8be6033a03ac3c300e9096e2da832c84b33ea418b425587960cf20d8c3d90361076e2dd860283b317444f941c9803200e44438b0c83031e243cb81c880cb00642ff818100ca076a0c0c019020e00e20b7c3e907d62de2083c885110e329a032c18302dd006600c84bd0972041c2bb80650d1a04c4454825b111a1174458843f0c8a04f401640658072006425c810700ca21cc25d8b30820f00e443f88851666006401c84bb020e060444288730bfe05bc59a4181910a2cb2083c03910e6006425d84bd027e12e42bb8195016e041c07a807e827f22144398b2d03062cd2098c5770d1a117412d888d087e191420f88a9108e1d844bf89ba80ff12c409f866d055101ee1f3832480d3199c1ee821f1f02165c42486c51f360d1c31940398bfe0604495807f0aee04c412d88a9003212e4346845d00721914446806900ca1444016807b0f7106060c0807f80d217fc08785f300d2006425c85250e0a12c481e88a11f6e12f41a385ad0d12) (ReplayFast.packedGroup 6 0x7b4278869504ea016c0c88a7f14ee29e415c807083230c2c1c98275034e095c1ab83f103222c0455d83ed159d06461ab83f1061601141bd8385073a064456483ed15f10e1657d8ab507da2b2a1abcae707d6148c573826b1559095e5328a5d14be298c15c8dfd0095016e185869504ea07b415b805b00e329fc53b8a59076e29e202dc0710cce172c83786c50e8e062c3d48347152e2a541ab8a9c807f08d41fe82e307a6016c36680830b3a00fc677411b813e25f4165404b87d20de417b8257065900a62e1809f037609aa003ca9f0052012c00340d39ad22a1a052c5390761012e55082d3129e2a9c4348aa2800f00a40528aa1070a001c57b8ac5155e0af408b86ad14ca0f8c0258361059e29fc1f281ed13a212fc04d811a80972bdc562811714ca08cc58281e314fe22dc0f689d0800f0e140258ab1158e0f0c11983e90746376456c887116260a44574837905ee0cb44938929208a23040038a67034a24540c68b070b1215ec7ba802709ba274a003c29115d2078c7968a81000e034c20c8b0887470e8c025c04b05a7172c39b404b8096220c55d404b870a0b4c025888307790b4e2e5883903560f8c05885ef0bae0a0c79686430dba1a5c34c818b0b6218842a085cb05a50e1683f83848747220c58740a5954202941c2caa710e22a5a194cac5070a2b3a010cac500422b3a058c0b1160221a458240b190e2220c59a40a58052172c37489a91545012e5628883159d00a654f8395074602940148b0d1562218c43a8b13161e07bc148805714ce2ba458481f113a60e040f488cf01622a02014c395014a1b7c1d18aa10d56218c0f881ef01960bcc01489e1157e29cc25f88d91e261dcc3a640298d5621d40f881ef05e607a42e0840f20fe00a4194804b125e1e3c4e1404b822e012a194c1ef03d2272c1dd8a788097272453b8aa9097e1da2014cf8f065219b42f7883b03de0bcc06586ab005221d43a0873d1e263c6c38586070c12128c262868b0c7a277455d804b14dd0bce179809b0d650ef608b8a6e85e70bcc4e140a5814a2a621d8c1e91501029655083a303e2218c43a81ef014a07a453a422383d22712052c6ab0b82088c05283b113c2026453940a58802271c1dd80a514b50eee52f8acf133a0a4402b88cf158602c456542238d560f4c16a907f13c22cd453984bf133a1bdc67f8099119e23545728af511b241144a5877b08321dcc2408b1d164a108c11143b195a62784161878e874728fc5978b1103e2277c0f78a71080241fc56880a501cb07a454540a581b20b0c04c80a501c90e565528a9710fa2a821c3d07f1599046e06c811a870b0dfc56043758f8a062a1b3c1e315010bbe177886310e22c0a177caff10ce2cba008cf2d0d8a196c2ec866707c606ac41d8407051e0bbc00843658d0e188a1aecc6d110e327a19ecc4d110a30fa19dcc4f10fe30fa0d8c1c703621f8a147c667043e185c14741bd8fa2110c7cd81bc851f1bfc14743358bba1d5a114c229136d03261f18f2d050610dc32187850bf203240608452865f0b7c3848164865b0f0c1f48414840b233c4af820486570ffc38941c58e62320209cc6b1079a09c2054c5470dfe1be40e382e50d9a020c054867d0eca04e43d141b18a8e1be411581c7081a06b441d87650eda020c1df823d243206c2043c4bd11f1004614786ff038a35647cd873f010e004411e432785ce014218fc3dd0f22068c1c582ff0c5908a617382288603320c4358c7e84170f8c2ec87050ce2137c8378fb70eca3e6c334820a85df199c3f786c520dd0abe6bc846a8273192c31e813884f71c1c89a8898811709ec045823d0363131c03b40eb87b21e440d18c230d820aba054c0830cce071c2a3866d1f01016616b883b08160c0411a83d900b23b7c07584f5015218945d2419f9072235c0d8859d11d104366288d3518b5041e1738d38819f129c1de819e806f041c01b4015802a033c20482ef05360c7c19280b706c20432192c325110e21bc5824325966221cc57f410d81fa02b4086431f85de005418e8057116a0bbc550431da0fe122a182cc0d110a3062177c0cf1f4e0052152ca8711022a2214dc583056a0d3a067c01520fe033a139caef11022bc20e7c6450c9237120c8ca5d155a2aac1bd8ab2819f2a9c4378aa104e617fc0fd8273001200542ff82dd0076073c00688ef07460f5c0fa8a0d05063ea440a88210e06210c0c891472222033a139caa710de09cc550422f91ba2304117427381020052117c2cb14b5089655e8a5d155634d4112422795760b2c5374225922a2aca02fc9f910e627da01ac05f00690236046886510d63072103c87313d1073e85b8cfe839318ec370419f871606c20a4cb8d110a2e0a07ec5ff0d1e22cc44288871991017e428886b00bd03de180832b0d461b4c001848d0a7a02a407780c6810303dc38480fc80ff0e2412e403d94b22a2c53d8f55150500e65668881159d00b6569886f1599005600a8a9080470e3c36b4019959e21ac5694015803200542d985b70b72008c02b847f195622045a18ca8804700542da85b70032008c0168d35160d00b600a85b7005a21ac589402d8b6e2c3a011c90f002b006400a805700462d0c03f4023803200542fa8f8d0f42015c011802d007211fc23e85d9007a2d0c02382bb0466045c12a86a31b8a2cb44d283f2807b)) (q (ReplayFast.packedGroup 6 0x1c015801100422bdc589805b00422ac44e98af7158e0044589802914ce025c06582b910da2c3c6ec851315b22c1c0bb815f05d23ba2014c02900b7219c588402993a63cb4351836710662ac415c83c30466069c06c85390282237482288e311fa249c03a886d04960cb45748b0f061a0c7c56c4021802200845628ad310ce2b442e5886d0e6e2b3a010c01100422abc58289d104660aec0148b03079a1ac41b4827111f6299482281e30a7229fa014c9d1155e136c2f682bb01360fdc41982330b96182c2ad8029019629942e182cb079609c408d82a911a61a8c4ad906f108e0f743b98ad70622037c53285c315f205dc28a84791dd900a655784db0bda0aec04d823303663cb4141892f0d461b1435c853911ba23f412780df078e00c40b48ad68043004401080290322027a014c5cd0e6e0272010c01100422afc55e85cb00b5008601083e9002208cc15c806b166e29c441984db0a4209ac014886d0d460ddc5718b330e9e1a3419a406b8b96004439b85cb057208cc1f4806b106621b4537852100521a8c8388ae080d729cc59a81d30a420dfc351907115c900860f185cd0022008455f805b90da1cdc55d40218b9a004401087370b9a030c1b5809b00b62ccc59a8f2d0a721a8c478405b80b61a8c796813c80b7026c7b588fb208a10b42b98a9c8043173400889df13c23cb414186b90bda136c305886d13ba096440e87010fb100460108af715622b1c4e9801100b6060c540405b90620ae41e18233034e036402d8927065a21e4587829115d201ac216807080b70734145840715d1004657b8ab102762c4415c8361002218d45408ae9153a016c225904515b2249c6ec832d06fa2c3a010c02101c22b1455489cb0d620b1404d8879159e0a4456183e702ce08dc52f88d504d6236447f837706f21dcc1268ac103fe36b4348416783c629e4562829115860f9c7db850b1eda144c3d4855b153a02e456440e1804220c40708aaf13a20f3411982bb06d223ec0c1869114fe101c06c81cd15cd038609d83e9004217340f180e110f22aec1488aad14ee142c7db8f6d0a26156c3d48a9d01722aca070c3c5057221e4276823310622a244ee80d906d223ec34881cd080e2bc2010c02102762c0c2f78361002218d453f8ae7153a059c580835501be2be2010c0e115a22aa44e582c50276272c1b080110c6a29e45618a9d07d6106422590451582249c6ec8021048103860c180e103e6059e2e684ec81c3038455e8a771576272415f81f3002218d45568a9d08960d545558955156503860f984db02ce17342f7860b0ae603820b3c2b907860fa454589c515120044796809b14fa1a8c1be82eb1ed503862f780df153a016c8228927065a23744ac88fd0bce17342f7860b0ab60ae41f4816f13be2ccc58d809b01b21ffc2de84f31ed6059c070416f8bde004433382831e5a00c413a864302d1016e20c842d139e00444ef402b953e001c015805b02de2bdc4338b1282df001c54f816f00550646358852110ce29ca0b7c05b0322016c0b78a970d62148443381ed14e50646562886715a505be557809f90ce2afa04ec87910ce2cd202dc1e700b62a62038cf6d1611016e0f684f100b60a440388aa9046e29e452f8ac30d62233c04f904511b210643b98acb06ea15d415a87c50ca61be41d588250ee20d92038ca97052207b454786b10a422964531807108323db453540719062069c02586b1057208cc1e283e911ba238c47e89b3111601d466f824b05420bf406e80db013a18dc44a88eb0411016e02d8ac510f22b3a02dc84100b62abc5808a65079608cc358809f04e2236415b877515f20e7438286911f6e1d743af84070c42072202dc05b10f22aea02dc6b10a4221e4537402b953e079c54f802b05a62a92015ca9f000e00ac5888af715622b1c587816f15020f0c15c805b10da2c4a02dc5cb161e2bdc333869515d20df42098927208a106458487051f6e3e0c1568f4e8057016c01581bb0b9607b41138191152e0f7483786a300e21484198422795ae2b944368ae08057016c01541bb96062ccc09ec86d166d00ae0f6802b14fe030e544886d151900ae18584f1027a00ac19483f5018606ec5578b0114ca2c1416585e9119e41144dc851d0fea09fc42a41bb86fe0ae455d40c381862abc5328b05013e08cc2e188330375030e1bf8abb166a29bc1198833005100ae01580c303232b14569886d159d030e1fa8191155e2c045328b05059617a446790451372147413f88550f5a030c57d41918572095c0e9402b8056069c1fa8191155e299458283c704660b2c138811b106617a446790410d461abc3548201073e41144dc89030eba0bec17c851d0dca037406d828910aa225c331861483230fd41e081d3082624a4460886d044d04f618582b7048a04f4015cac5155200ac52f413d87ea04f40c88aaf06632afc12bc86d157506461358a96827b2994038ca7310da29ba02dc1ed00b601c45818abd15a22a2c5998a7107d60ae4135837d0d2a2bca038c1ed0d2a04f453f8a8914ee29e453e82b906fa01c209ec6950cce172c0f684f1027a064410f86ff0e42062a0c8cad715562b045308275032104f634a866709e2172c09e839715260f74167884b20de0eac1a08461093e0cc202dc1ed00b62c0c55e8ad115162ccc538837f03230fac1f6405b8616) (q (ReplayFast.packedGroup 6 0xf743c8832503460a0c2068c8b01d61a8c5368b0d0a422ae2019c40f0bfe21cc0ba81d300662b920e9c679114a231c02481a315a62afc539871f162505d64398183166d036e2f4883307ea08cc1e382cb119e41144dc818d19ae147417a82fb05f205fc1b787a910aa1bb4375827f01b50536383809310ba1d7c3ac852f0c4213ac370412588da173c858905b243501064d182d7046a1b34149808300e61e2c2cc83190d421d643ae8f810cd60494158401787120bfc0208cd9210a05d4017814d002e14ea0d8c10907ba151c03486ff0361073636585d5108e1e1414b84eb06b61a343ab40798baa1b2c423878502c60e8414b866700f22adc31140dd8d96199c0b1867d07421bfc42c86690ead036e11983c704e2046c28e86af0402037406d891e839308cc1e58270837b17cc42680aa837722441af917110b506ce7d4868109be1fc20c8c17f02f703d414f416f88da1754269849682d30f2c7ad416789ca0d7a036c5bf05fe22e419981590ee601b209dc4d30275051e21e8498828317cc0a040e58bea175441c846d09a6051c42680f101561bbc11686bf01ca0a520a3c5f50283134c3d3413d9e6a44aa09dc3a90bf21754074827d0e220a640609015076a0a9a09cc631213104c635f86d1088504ae29f89610a65031e1d98303018d009626f8705004a2d04362884880d3195c03441098cce0a3c89b87d703790226187895d0111039638589a501820d1c33740c39ace0b2a054c4f30abe18a2052c7b715e102764318869166500f601e814715fd00f616082bd155d008e1ee82ce8023199c05487c1038d001e0038a9f002200f41cd80231e3e2b1c0f48a81168607c44e98b130a721f7c3538ae911ba26cc46085e907ea2c4417183d303de144c5338b070b8a245456c8727071e24241d583ad153a06140bd4023814a1a9c0f881e905c63c7c5a181ef154e008c52c89c5151629f44ce88cf026226e4061402385c602943538b43154e136c04e8f1f154a0394011899d0ef2233c56190450a3a335c20c80d102fe2a742ba836b042e0c2437d8676804703940f881e9014a2d0c553851309b6275409886a7139e0fe41718a9d219a35a43db8a47139a156c01140e585c607bc0f880a50d4e2d0c5538a5f138614e447189bf0262298c061ca9d0f0e1b941b640a583e207bc78f80a502823c7c2f48aa50186218456789dd133a03868e881108187218453740a596862a9a01ec011153e001c07080c301ca00f455881f113a602940f78a6716220e04467904505ba07a409d812b150100f607280c3014a07bc0f882dd007a29744e4816f157a04f44ce403d814a0b740f7800d0186039452d82cb119e41140f48513027604ac01e40e5814a0f5c2e58a0d0c9a0daa061c0a5001a07bc1ac8b1301ca144c06140e583de0d64539800d05ba0f5c69a80051a7228343b983770f7d03860088a9f000e02941ac80e10fbe2ac405281ef14ce07c44e9809706b22c4c58780cb05ba0f5c2e5800503d228343b98109150103860088a9f000e02940f781f101960d640708abb157e03944308abc81cb07bc4e48359157e0bcc16e83d70b9600140f48a0d0ee6042453b40e180222a7c00380a503de07c417980cb01ca038409c814183d22a2c4308a88827307c405281ef01960bcc07082dd02720b2c09ec8cf208a1474068813b8bda136c38484b30ebe1d7423881c8827329bc4308a7081c307bc16e83d70b9600140f48a0d0ee60ddc09c8a89138a296416588d31136136c384836b0ebe156c33a845b01c104e609c82cb119e411428e80d109b61e0a09cc3d7141a00143b985cb03de0b744e18a6f02130ddc26d870906d61d7c2ad845b0cea042428e88df1136038640787a910a61f740708f0e81cb004454f8007014a07bc0f882f301960d6459a8a7301ca2cdc35888d90eea0e0c58e40e586b2278416e8279081e1c6c42085cb09b61c241b5875f08b622244e089950c263c3c78a80e182323b3a052c1f101c22ac456389d304660292070c1f101ca07bc070813b027a05bc0c8822304660aec20781e9125e04e4545413d827607a453b816714f104ee179813b027a2aa45688a5f0d6223643b9851315923d54560838f0e9d04f62f4813d14ba27243bc8abc827b05a44ef89c30d62037a09dc8411bb22a442f4813d044a292c4e440e581ca2ac4563823303e2274c052c2bb03de299c5a18b1302762374052413b8796025c46088fd0702093c58886a3050903960f8813b03de0504072816f83d229da072c141081e03940c88167850a1a8c2078233125e0f2c13882bb044503960b3892f02de0f2c11982bb04e21ac4072419183d229e206fc3cb0466037c4e34141951e17a40a0416f95a2218456741698222237446088fd05960da4538416793be21844ee4141952204f64e3822f022104ee0f880e183de04ec5a18abf15a627845398b3707961ac4070413b929e0a1455f8ad313c229cc35183cb01c308cc06fc2bb04e1030e55f8b3715ca29cc7aa8b1c813f42ac54a409d8d0e1b243b04011952e2a7c0038011013e3c7c04e409f813e1c74553409f95463c7c43c8aa48057110c1234021830a266a008ca9f000e004454b8021005602764338aa480430b4c010407190ce2cca035c86d13b9016e3c58f9a80430084015c359154d00a617b834a804321b45514011953e) (ReplayFast.packedGroup 6 0x21ac5818b0512aa042457c835515cd046e08880110bfe046c0fb412994fe1064573411b8bb2121c056c0ad02d62bfa088c22f0235023657b8117155d00de0a4888711022e1201aca9d006e005401a808d02220b9c27589ed168601544c6821f06b61a1c36387608223005408885f3002a10041a8829a822308942c1408d806e00b40c9802d002a2d0c046812913da277a046c015168627b42f1811111c2241c00480150cc2036400a83f5011a08b437284cc845b0aec89541938326160c00a8193044b01242454193802a17d41a8805700120fd42f1880303263d6408880d904660aec2c840e588de188a01ac0370022039401a421f8eba1d7c34086ba81cb039443280571519039600a8049151500d601b8011006a00544f6801116861fe201ac801002a175423f8034806f00b401b821f044a2bec072823714d608b41ee8791118e212438f8ab4846f2294116c87f1645039601b80e5043e089457d822d10fe328a116c67910e63292112c21f044a2214590422595f6087e00a80e5953a039401b41c590fe2fd2072c66101c9070635d875681cb23442ff810f0bea2eba06ec4d1213100de016803701ba2c7c00a8049045a2bfa06ec88701ba1cbc0e288a500922d6c1ae81171ada302a06ec0150092221c1124037805a004401b879f110e1eba01bc037002a17fc08280e501f900de2ff81f901ba0024182814901fa17fc08285d91e5a070401b8570838317fc0828f2d0bb2002418280fd146600de18a80370d7e0f7c10f40dd8bfe04144aa80fd110e22045c280dd01ca005206ecc790b6a28d42608d7511f102e63db80b8810b0614034c467148d00e60c2850f148d00b656080110bfe00e40348a79010a2b341148ad110ca00b2042c87b10de2b4456984871a6a015c2e38595159202145658ac31ba613cc1f88185069901a601c8ac5110e21cc43f8acd03a62b42031c06303f500e6008803880c306147cc4039807229e4567887710d62b445698955021201a45648ac306aa2b2a016cb4315a500460088061005a0794562402d80c22b0406e8061005a018406e823700722b3443d8ad106560702125d06904a508de06e8061002208dc61485ff03fa0d848464237985e21bc61440dd830603740f2824a81bb01841258ac1049a005456389cb15a616dc25e85e103c22194568895510d60214567860301ba25cc4608236849b27b4479424b80c2004456240798ac201e2120c4bd102501860308a92847b2b844358ae482eb2b944378ade81bf21bc5ac408b95c62194572406181be004404581e500c22c040c1888115fd01860f2818315fe01840ba822480c307940c18aff00c2089643d8b0283ff21ec4ef408b8116037c2ff818303fe08065518881154107fe0ba8aa102af371c552408b81be055c0c181c107a217f42a381c70e1608041c4808b03fe0052100c0df02ae060c20683d1171507fe1a8834e83830f44206838f171506ee2ad8978836b274c0da89c28373138c33f408b8cda10340d6808a836b045c4e4415781be00442ff81fd06c2060c08dcb0310f62bfa05bc3af0baa02da07ac55d0ac22d9a06fc0df01ea078452d40f58022037c5328b050996229404740df8022037c08d81e5011e121c19280f509be26ea08dc1e50996079458240df8022055c08d81b513a62784435886f13ba276c46381a313921a8c06f41b5823606d4553886b1546121c46381a30d4606e41118aae83730ffc05087470ea62e7a0dac955002a16ec36a848b064a1e440d183ff071e1a8c05082b7040206e42f0886f161a2c7c55c81bb036906e600a85bb16262c9455f85df00ca06d61318603066e25cc0ac88c10369046e00a8a9d0bbe061c02a8583002a16ec0e0883307ee21942658b1107fe0f4406e838f097a02640508abd03720adc1e582330552230408d82f512e607fc0ed83330f2a362a0e0cb13160a2cdc1ff80dd01422afc15b86b10401055e553886b10de07041ee85d5019a3d840b1848718321a8c0ab8223857608020e0caa710ca277c553858300aa21941fb88330b76088c1e5823304a6025c15d82a911aa0bd447f824903fe2c0c1e8838f03820cca111c8650996037455e41c189a217748e4406d871201b20ddc55d036321bc58b40dd87fe1c9a032c55d16390046008806515810046442801080f315746294033910e317a008c065006606c403c888710fe2b8c5708ad915be24dc0ef8a6107d2004455582b9013e09aa03cc1b100ca00cc0e0888715be151c0e3866d0baa103427580790cce104406e86cb03761d9409b87a30a0a1d820e0c1b100ca00cc443887f18ba13ac2fe80f512a506c6032817b90e62b92032c06510e62b4c0c18887159902de24383ae810b2b242ae8aca80cb22140198225048206c403281750109019612081b103be018405b8065161d02de120840f00c20f7411140618362077c1ee840d107606b43c880b7126e10dc4248547038e322c28c86970dba05ec3238645098e067411e9085174a109403081c0836319e40d84241830608be443822d90fe2cba112d139081e221c439832503a60892113c36103f904fe442887f18c100ce019813e844b2cb40d88b34827f221c09f42239916058c07e42178b7616d45b34209897a2c3a100c23304a907b643f8c5c8067221c0194175881a03aa019c87f081e00cc56f8acd165e)))) (q (q (ReplayFast.packedGroup 6 0x64c00b81df00c2060443f8ae30e0a44d40b28af3056e112a0c9d07f03250656623887b1885064e0f58325031e060416f81b30179063e0f5804c830307ac54b4179803e2b7c5778a6d1ad22c5a06dd0a7034e21bc56f80db157105c620c8ad482df2b2c5358b1f162a02e455a416b802e004453d412385ca0652079c12301e505a60888b2881cf039c0bc4035806a001a0a6c6c7037103f607e88a280b3173c02c40ef87d603ba0a4c793000d051e1eb8a0c826f03c40a040178616005a099c3e11a3104a62fc882a81ef03dc62c41238aba158464d40f78aba3152079cca10ac63262073c70509a202bc09180e68157134c05540ef87f20fd461740eb89a2205a012c69107420092073c6cb0eb9033e17b8925083103061d382a7018210ec368816e8173254437a816880ff039c3504059835e13ec08d4041914a07e200fc30b003d00e62ff8a9d0ac2099a00fc017003e000401c80b900b2010402640398dee00e483f8054807309741fe82d707b208d441c80f68003007c1858017000201fc05c82d9033e033c08040018616005c00f8001007202ca05cc325015a044420580ea807317fc37b83fd04ba07d4190805511320d3a00fc30b002e00e43c0801e80cf1ccc5914061951621fc53f401f8072007c00a80010616005c030800d009a229418f80670122064c4398b13157e2bd40618a7281232c944398afa80cf2a344398a7e80c300e400f801500020c2c00b8055042e02f44aa87ed00c2019c0a48b0080c31fb42ff85810646085c3f0819b025202940308af080cf0b74028404980ca2c92010ca830aba2a1200fc039003e01241858017001a00042ff80670099007e01c80010616005c2ff802111a2015408080ef0e0e21747c6801f0122024c1e88a0d0b3e19a48a081ba804300e4000830b002e17fc4688055030221747b380930bc6167c2ca87a902020f4416e8b45003e03cc0488669228210bc298815902e202e443b8b2115e229bc1f8802081732bcc5918d670171040608081c51601040644288771605007e16e801e81e703cc43b8b19164202ec57840f383ee2c8a05ccabd017229c2048c0f305ba02443838955029a1d7c0fa848f08d503ce3838f8d0b420dca077c80b10ba0c8a033c40b0e0e07ec30882df09d6087a01cc30b002e00e403340c787f20fc457a40398072000418580170bfe031c83f8324818f0f741c783fd1b9226da05bc0ef026500061858017026e000437b80b7045609dc02640b78616005c09b80010dee102419280eb022100060008955026e0c2c00b80b70456003402640b792aa019a031c24b03b5000609b830b002e102400080f303ca018c00a80b704560b7c02683dd114a1e4418f884b0346165436281dd018e051a05bc1e50e960c92031c30b002e000409b889d03ca333c05b4001826e0c2c00b8001114a078403140018bfe07f483f85ff001a00042c1404d89960132031c4cb022208ac026cb3710fe2c12000c79107ba17ec1188101081206b40fe838f20fe068c243816b00021664181804d096e18ec387400187160bfc25381fd07a21084644837102d60ccc0008062809b20bc413854903a60674842804c82d7336465f4147833a421410983388287221459a41378616005c01c822b0075029688780a51669049625c8fa281730f2c2dd81b680c70bfc1e8828d005d00e6185831d002d00d618386d513a5005e01a802d0022018c01c801702a617fc11488ee814f15740d88064810b2bbc4378af48073018c5a185ff002200b40318035002e00e415184010142232405381eb02860b8409b8085028e2cbc5388abd022e3cdc0928b10810b14d405c8085028f21ec550408587ea2c6c0428af2814f17fc00b803911920a8c20080a1071e07d4053879508d605c419b826105d9029e29a80a7017315740b540a787ea029c43d8aef010a2c5a053cb1b13be051c1124039839226da00bc535002e0154245884112aa0c8c10b83f5014e0c9c0948b1915e202e401c412990d62c741aa8af4814f085c29a848b00aa255419185ff0b0227b410480a705fe0e2402882e303ea100c1418f2d00a61dcc3a8875302b2408c818825b10122c62053c5350646177c094818f014d0826117886b04122772117cb13097a27820c7c535064616142db818f0bd62ba210bca8910d62a3200bcb43002d07de5998b1b06aa2bca00bc1f707a20d3c152895503d60fd400b8535064617fc2c082a5033608bc4408af1042e0614140873b0e6a1ca43a08f931f2a3e5c7c5863b249908be5968aef06aa2c5a0fbcb4303ed08962da88f883ef17fc0fa8043069d074e30d86170fcd072620080a105c207ac15b804903461a8c52d8a8f03922a620b5cd8b10f62c5a00bcb6b002d051e59784c113bd04a620c8343139d02ae2e7846d01e203b405581470035046e41d85f9096902461c482ff064e33040fa4063806a00b4008811b00c60fa4442887f10e600e40e98aa4807314d45448b33166a04244aa8af1064600e458c4063823600d401680110bfe29fc1fa81491602064c58184cb160a0a1c0b5812911ba018c15781f680c723f43ca883114fe0fd40d385ff155e08cc1e6888b05ea07dc1e683db00c611ac0b88af701220ce435882508327234446388a5063e2bdc5578a6519ca04a20b5caf90a6a17fc11d8a7f050e00e4573414990ee) (ReplayFast.packedGroup 6 0x2a7441983c7046602041ad89cf0f961ce46438cd2814f00d402fc00b03a9013e00580350efe011c2ff809513da1b2c208834500be0c4c3b9878d0f0a03bc02780a7031e245454e88cf208a0744068835b1031029e005820713e9013e0058a2f10e62902023c0350016061a01ac04f006a011c00585ff044e028600585ff019207e2027c0350bfe019c0b44035815a011c2ff8035065602a201ad07f015a151c3728047126e078402b840100ce002c23b80a71a6a19440658035015e02cc37e868b039e1e346e286a301420c2c0bb87e90bbe296c0278aa9159202662ae8062809f0b0c1118ab31562057c2ae809901fe3bac08e8eef009e3b9a057c9cb036a276a053c0ad0a8e1b94023893703c2019c2ff80af0166371c5798ad114e2029c55e40b394da2ae456680a715dd02be00581ff13b502b604280430bfe02a60ab8067154102461a180d907ea04f2040c1a7019d011e03380470bfe04140408361001607f2040c5ff008e002c0fd4047a0fe024404086510bfa11f40f08067001602a41368103002a011c5658b09163e02e458a40a98122020432885fd08fa0784033800b0a6a011c01a83230bbe01140ed888112e6343c58c40a787de0bdc1e481a504a6025c11982bb119e2354514890311fe163c41a8837045a0a2412480d101aa035c10d8077040605fc0a540918102010c042c00b244502061a780679686019a03fc9151821019e0c1800b0165015626881c0807b135c373402586a601fc3da400b801602042458025007a019c23f85d5002900f6048800b804a0204005803d00aa27b4042409181020d3a042c0150fd90156040803d00a9020605380910102007c0ba4081814e0204048802501520f5c69a801503d6079405e808508420f94056876f1b7616ec0578d41119e41140e880d10281021601280a907ae02f467f8081002a1754425877303d634d4053809106ee02b404282f706362c5c4378b1c817b020400a812d028102be0af8a9a815b2d1c4378b488153029c0488582814f00940408015012227b447740818122002c040814e814305bc58440818122009400585ff0142079469a810704522a1458a8b2515ba2bb40d380c710660bdc0f58a6b122a0f24467818d02462ad4119808115950286048800b0e590246012805700cf002c54e403d9686009600585ff007a009407e810f012221cc4428cb900ce02444398025007a002c44280151971024601e80250bfe03f4087800b06020244033c5d5107202bc23681370379009601e80ad00ce221401e800b014200945904067801602840738066814300f408040918016019a01ec03d064a02840488d5f00290286005803d0142221c58f40a180162bea047c08f110e0652048c03d0221019e00a8afa807b00f40338015039a0132033c00b012200f61598f6d00ce002e00580a70916029c01e80a905b60ff405080d310de2b94069803d0152079416d83fd014e002c0b280db10de29cc2c183d71a7210841bb8085017a2a32069c03d01520ff416d80a100162b7c0b2800b007a02a40f282db014e034c06dcd350b05034e53680d31a72160a069cb17150e35a404240a980160c94053d07f0079023e0f68c42808b2cb40548b16807b002c022848b008a005c005803d02e9019606f8b54807b011445a803d00ca34d41eb80450016059404783fb071a34e40f282e114da005c5668b31014e2c5c543841b01b61dcc00e408f807a019469a816500160114536803d010a2c5c0f280d280cb002c2c18045802e002c0228069008a01944408aa280cb002c01e804500ca05940238b2d01521a7c58b4065808a002c1a740458546005c0058065008a01a656f888115c10116032803d001605941a781e5008e0a9413980451ad21a7c58c4065802e019456a8065007a023c69a802d07de005c0b58adb030a1574034408f80ca005c005808d95be21ec571406580ca00f40058165011a34d40478a630b76177c5778aeb0aba245420d88c10ee625cc5b986030baa12ec574408f94b6023c53a408d801601ee550887b154901960f2803d80160c9400580ad02ca019401e888714ca2b146b68d5f011900f6032800b02ca065c53680ad064a0a8c0a187c70312004403d88ed159a2bbc01e8ab908922c320a1c14302f22a1a0a1c011038e10343d48b170322050a0cbc00b15fd030e6258c3b0186300a0c7c55d0835050e102891480cb002c088400d8a6a0c8c006886b14e6106c58e400d94de106c58c400b801a002c5a1803a801b002c032800d002d01960408064817b35a40148b1c80cb0594005806503ca041c5a18d3514b602f4016816b15aa2b9456d83ef030a1edc22640bd94ea2a54047cd69153501964778b430015018605e808e8017007c54b806110e6050c54b8873031e01840b2800b1ac6065c18984370d460e841d28b1314e62afc2908f6f15a5002e54b8873031e01840b28a73024607342dd80650bbe2c4c58e8ae5157e254427988c1001625cc30184790a420cbc5694193919e234c460859312b625cc16686028017057c0058950831f0184026413f827e166a030c06102ca075a030c18f110a018415981831511063e0c18a7e80c3060c030416583d6063c192818f02ca0324056418f83d6063c54b8873154d063e105816582ca07ac0884165831e07ac0b2810083030344259416583d6)) (q (ReplayFast.packedGroup 6 0x400a800d00220282005c00900f500060048001002a003401f80368013007c010887300ce00345724001802a003400585ff0396002400083af01fa005c0208032802f00340048001002a070c2ff80fd075e229400b4001801600040048015001a023c01281cb014100961008009803e0024006817b0043003400a8ad6802f002c8ae4009803e0024159801700120054006800b00422a74136854d04d200b43728049180e21fc5fe4021802e008425e8025002a003419d402580121c147db815d0d1a1ef402a4021801a008400b8025005200f40044029801a00a443f8445180e026c6274029802a003461f831517f9009629a801700120034012827b005a00d4014887f18aa03dc1124029802a003463d803118810096004800d005200b404987071ece0d4c3de85a10d76009434384e30ead00a600b8015001a00a447c855d006a315443f8c40806b01740044029802e0d0c47180d90012069c00a800d0b1216e46238c07009201d437291351879005e00f8009002a00340058a1b10fe0acc5114009801a002c01a8667002e002432d807301061b340668a9d0b2a16cc2e88f67005a00e401d8f810dfe215c33487590eae0adc25c802911f100ee006804f00f2021a01cc00d006a005c03985951ece00b41fa85d10b66002c0048a9d0d9a020c333803b007204247c080430dfe061442b82810cd212e43ab4017a0fe005c006802d008e0d0c46e88c1006a0054026831504a6013c04a8b4f110a2d5a027c015001a0cf2026c015001a2ff44428c0480930aec0484047802e00ea021c015001628ac4428a2680770054006800b143622145104035801600540068001027d00560058001002900a607a842901e5005600a800d02ea013400a8029001a05d2014d07f008e015c01d8d35006a00a400a800d00222dfc5bd8b7116fa13040248043167100fe2a38717002100a600a800d0016178c01d803f008e00a4066826d009e157412085b511f2180c016897105aa411469c8170809f013c01d80471a6a1fa400a800d021a21bc62b404f8052013601d8d6d008d00a6006804d20fe0034014804d921600540068ade805300ec021803f001a00b41a188dd11820054014800d00ca094c601886f181100a601f800d005a0d0c46e88c10076011c69a801500ae0a8c0148c0104a62d4a014c02909822d546af80c2805300b41a1904512e2178c0268d5f005101365a58bff0aba076a023c015001a01a201fc03b002a00340058a1f10de28940238021001a002c4378a251102288401f8d6d141d011e005800d0076005450f886f0086289201fc00b001a21bc51288811442279c08b8d5f143900ee00a800d0119008683f802c802b007c01f8b43007627b400680471a6a00d453d801515b205ac56d802115ba12f413b81e10aba2aac0318a60808f2d0c006823c807f007c5a1803b13da003401a801515ca2b6456e886b07f212f42db8ae11a6a2b6c2ae88f9050200b40c282dd1a722b5201dc01f168600340454035801a002c4e640298576036418a8d9d16a10036006803502a500360148047001a00d4005803b012a3cb435c806104b21c0c2ff84d71a6212c201dc04f0053011c0068035028e27b401f8377002a008401d8d35071a05240268053157e2ab45588ab5156600a425e855d14ee180c0f0897314ba230403f4053809a011c0068147007627b469a82dd00a6135c3f94053806a0054010800b0bfe07d40928a5b047e018a026c00d008e051c01d838d13da00541bb8035001627844e7805f13ae00a44e240218bbe1784592400d801600841368035001a21cc02680830d9a01cc3b98f2d0ba229cc0c78b1c801b002c010826d001a013404186cd00e61dcc79685d114ca063c57c40318aba23e2010c035006221cc0108ad28093177c04c4031804200345624021801a00d40108aaf10e62afa010c053004200c401a82bb04660204439804d1ee602547968807002a2c4c3518a9d009212f404d85df041a337a040c23300620aec1e380530042003401a804d1ee602547968c6b002a2bdc3518f7f1b1e12f404d8214809b003401a804c80bb1a34271842f0afa1172029c00d009f002c35b4021806a0034030401981d61f0a006c00b008e003400c805d0e46020c136877314be063c5644019801a011c0278031001602041418f2d0ee61b1400c8d350f0a00545638ac9153a12f412d815903c2014c35a835b1485006600680350031003602383d7006a0c2c005802105c60174391808304da04cc3b983ad047210840068c230f0a207c19f4021808e013c018803b1a6a020479686a3002a052454e8a99097a0084559855d11f2078453b4021897a177c1e382bb04660c5404d824f1202253430181e100410206023803b1a6a00d40278031062e296c00a807f119e234c460895b12e62a6404081a5157e2acc55a88330bc2057c0424081897a17fc553823f0bc2018a03fc42b04a601fa01dc0350075013e4f68047806a23ba018c035008e00c4040805f009d02162ae84f3026a180a02fc0350016017c69a801513a627844ea89d7106617842ae84f303c2275418589eb1386038c0d281931a810206023800b0bfe02544f681fc806300d4018804f8016274443989e0806300d4027804700160f5c0538d35010a1c8c7d485d90062187c30b89cb138a00544f089c907ea) (q (ReplayFast.packedGroup 6 0xc01489bd0062051402480ed01e21194219857f0036003c553811b0a0204a2018c00b024e159a014c00b000e00bc24a84e900521182017c02f0016001c227907d0242159a017c00b0bda00ea014c00b0b9226f408f8566804f002c26785c90da21dda012d07d0015008620680228027078c00540118556002a007c87110d22c02004c041155d001600580070b921cdc1c18005001e07a40f881ef00222a9c4a78f8f153a2d0c37280010012004c43a8a89159e00a455d401395162b440148abc8023001c009886910c2000402b8a9d13be2a2c5388ad1157a004458d401396422a2453789dd159e2c6455d80118bca16fc030400f800e020c01a8024800b001c155855b03d207c426781ef08da41fc3b18aa7010a00040078869013a2c845448a6f15762c6400283d7030a0f2c279877315e201bc570807500d9003e4288001013a001c2b38007050a1b4441c800f035e004c02a8d44801f001441c8007055617b40f785c908da008483e8947001e00443b385170a05008600382850da20f5c002883905561724010851f086606fc07d82991ea6028c3d18503005e004403d8db08043001c00585c903de07a40f880211072001406680790bda11b4155907d0a3e009c8434021801607c40f481ef000e172423684cf00e626640d4802102aa00cc03c805d016a20fc36d4021800e0b54010804b0b55008600385ed099e009c00881550041009e26785ed035e00860d487a6803b364c2b5400980122774033801f10c6277a004c86910ea2a9c4a789de80030024000802105dd0026000802115fe21b400f8b2c8003001c23680010bda00842e48aa7011618bc00481a103160e84388906f00860072004c00700022a9c010808b006220ec3178011099e009c2ad800900ce1ea42a080650102021c03b4031899e1724123813102721282010c001000e0aac00086050ab600840478a8707f200c458f85e5000207bc536800703e2276c0418ab9070601a458b8045165a0d5427985bf15be1eb4577821900c2014417f838902fe2b340ad9124804300040f4800103de29b4553894f165e1714010403180622c5c046800103de29b42df81f113b6023c543808315723dd446790450a3a034402f408f83d20002046c00103de29b42df8aa703d200860008f8f0dca07c44ed81ef14da2a1c0418ab900420e1a018c0010ada00c2045cb2f15fe214403388791659021e2f7883b0b9206b423685b10a8e071c2a0866d0ed61f8c0f385c903c6133c25080f9025215e42188f3d1a9a004c12f80c4810702144288082810b001c0668a3e8107019c00380cd15462a8443a8aa481032bbc5438b1f01762c5a033caa700161d0c00340638bda13a409781210f4d01860708f74804b17241b584cf0d9e0094227909880b715cc155404b8e2a06fa020ca65012e274200fc0631526001c00582970082014c550804b152e018400f80668097001c00580cd00a6010402483631a6a07a44a781ef05da2a6c53a8aa714b624541fc85e9119e41142f684cf08da1c540c081d08083002c020837700c62a4c0258d35000a34e40f78a9b0ee62a5469b8a5a8097018c0298aa1152e02041c84041800e018c066805315422a3c02584e903e2079c0208a97058e020454e8a75013e2a540cd81851f09012e0038297019a018c02989c715422a3c164805b152e020c53a81e314b60694025893700cd020e02d8a9700c6001c0668a8f00a62a844e382c9052e069c02580818522019e4388aa680972a4c04f8a951bfa012c4388a91003e2a9a02dc007019a2a3c0318a9300a62a841eb8d3903d2253c2108a9514ea2a9c1fe83491521015607d801100aa06fa00ac01500ce2f0a01cc05b007101fe270800a80fb0044005402d805a002a03dc0a50f3901e61078daf033101d630c925508b241d201ac007001607a40398035025e1d1c0df4073800e01c62b3800a80bf15cc02f403585c60b74173803480d700c400540698afe0872033c07117ed010e3b3804280530aec0144009929e002200cc095003101962a587aa807300e400540238046002a031cdd90015018601e82f080bf1354942405d835e004202ac5010e1d005e00b80551b0501664ff806b1415015608c81131e21002623682ab0012076402a40258d9e009200ccf1f09ce1b2c2b584110b9617b400c40558c5e17bc41d8517050607ca029c047000e014c36580550ead015e4f6860c80ab1a0434380530822058c3c283a501c9014e0298411000d014e3c2878d06b5013e8c0800a809b172c005404983e2002a008c5c908da0042023c4d1000d010e3688556807b00f400340418bda15d4315403f950e29fc4418a88807b002c09685668077001c2e486408073172c168403783ce002a01ac1ef128d00ce26785c90fca04ba014c3f501b204f4216400f835e00a405b800f01f500962738760801f000c35181ab035a003c03e802512d22432018c2ab000d00b6267800680530b6c0be829d0b5e169426a84ac804b01f411083b9074e000c351826f0ef9008606c83f51eea05b4116400180022c9a003c001000d007e00f840b0341007e2238f68802f3b5c80e81151e15005600a886110da2f1200acbf910f22f1a008c5ed0b61003606c812a8017000454f40098bf2134c02c800901560304074400980b202ac09d400180120054192907f0016) (ReplayFast.packedGroup 5 0x5a0024002804100120054007800100260a0c003804d08da002c00d8002800300540268029001a0104003801100010056004801c8023071c0d680110032005403b876b0a85000e013883900fa01fc2d38503002e000a000c0010095007600080688007000c6a2401b80661d9a00cc01f00c1005e02a8070802b006c08d400b80fe02fa000c00100ca001a000c021004600ac3f4801d005e011c000805700290006001801d0026005c000810b08a20092000c003008e002c010801705d21d7c3808000802f008c01587e90042011400a400b8d06116c000c003004600ac00087e9004200740098047002a0164022800b05d20e6400b8019019500ae0158053154500ae00e8021005e001c01d80150047060c00e40218056007600e800700361b3c47b80dd0042000c03781f28043113c008401d80060084023801d0e02008c174803102c21a0c3ad4031803a1c0401840238e02011c341806c803b000c0238023006a001c00e80310df6053471f862300fa13f4002403180662e8a011c0030066011c936801f000e00845de80148043000c00c8006801f000c108400d83e6000e003800f001a1b2c001400f809201d401c8002801b000c006812100e1003601e901700c6059c227805e80030004004c05b000d00060288001001221a45534009800a0024028800d06fa220c577400d80121fa413a80670046102c4aa802100a2000c01f8afb15f22b14573800d0d8500260048005080e0144033805d000607ca004c051001200840344009800a00c40b98efb0fae101c02887e900ce010c02e8037153a01ac1bf800700020024532800f0112013c57c90150d3a0542035c00500a22b7c4418ad680cf01a4028c03900a2019c3f480050029019e3f480070d96104401c8765008e36fc132875680a31fa40288005000e23441224051800a1fa47db80148097007c058800080830104035403b803e012a01cc70500a2001a005c0390015007e00f805300f201cc033401f8076007a03cc03b000901d65538073954a219c54b401f803e01a2037c035202d01b601a875e80d300141ca4025804a001a014c0330051002e839800a80cb1d8c00540638f36002a02ac0550015016e02d800a80c3021c00540198032002a02fc21d00150176307800a80af18ac0054051837e002a025c2430015011678f800a80873c8c00540418af2002a01dc575001500ce2f6800a806317bc005402f8be2002a015c1e9001500a6305800a80371724005400380060002007c00b000e1c6c1ca800f0da21afc0158aa68007002c0018063000d000e005802f000e13a42e4803d0d46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37831 : (runProg 6 (evenMask 217) (s37831,get4 s37831 0) p37831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h36 h64 h76 h80 h84 h99 h103
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4057 u12 12) u20 20) u76 76) u84 84)
  have u81 := (R (R (R (R Z4058 u12 12) u20 20) u76 76) u84 84)
  have u33 := (R (R (R (R Z4059 u12 12) u20 20) u76 76) u84 84)
  have u97 := (R (R (R (R Z4060 u12 12) u20 20) u76 76) u84 84)
  have u100 := (R (R (R (R (R Z4942 u12 12) u20 20) u36 36) u76 76) u84 84)
  have good : Claims4 f s37831 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3066,Z7550,(R u1 Z3 1)⟩,⟨Z900,(R (R Z4790 u20 20) u84 84),Z900,Z900⟩,⟨(R u93 Z1583 93),Z5437,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u64 Z2452 64),Z6454,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z194,(R u64 Z3281 64),Z194,Z194⟩,⟨Z1160,(R (R Z4928 u12 12) u76 76),Z1160,Z1160⟩,⟨Z1947,Z5741,Z1947,Z1947⟩,⟨Z2659,Z6610,Z2659,Z2659⟩⟩,⟨⟨(R u103 Z346 103),Z3533,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R (R Z5009 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6012,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2819 103),Z6953,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z524,Z3774,Z524,Z524⟩,⟨(R (R Z1434 u12 12) u20 20),Z5244,(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R Z2291 u76 76),Z6196,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2970,Z7318,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3094,Z7680,(R u1 Z37 1)⟩,⟨(R Z962 u17 17),Z4835,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1654 u128 128),Z5508,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2515 113),Z6486,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z268,Z3351,Z268,Z268⟩,⟨Z1187,(R (R (R (R Z4948 u12 12) u20 20) u76 76) u84 84),Z1187,Z1187⟩,⟨Z1976,Z5804,Z1976,Z1976⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z381 80),Z3594,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1337,(R (R Z5044 u12 12) u76 76),Z1337,Z1337⟩,⟨Z2177,Z6054,Z2177,Z2177⟩,⟨Z2844,Z7039,Z2844,Z2844⟩⟩,⟨⟨Z564,Z3843,Z564,Z564⟩,⟨(R u93 Z1484 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6246,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2995,Z7491,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3158,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z4888,Z1107,Z1107⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),Z5601,(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2552 113),Z6528,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z292,Z3397,Z292,Z292⟩,⟨Z1210,(R (R Z4966 u12 12) u76 76),Z1210,Z1210⟩,⟨Z2050,Z5866,Z2050,Z2050⟩,⟨Z2769,Z6696,Z2769,Z2769⟩⟩,⟨⟨Z398,Z3645,Z398,Z398⟩,⟨Z1368,(R (R Z5073 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2218,Z6086,Z2218,Z2218⟩,⟨(R u64 Z2860 64),(R Z7109 u99 99),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z711 80),Z3887,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z6370,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3029,Z7509,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3265 64),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1133,(R (R Z4908 u12 12) u76 76),Z1133,Z1133⟩,⟨(R u100 (R Z1867 u99 99) 100),Z5650,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R u49 Z2589 49),(R Z6572 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3464,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1241,(R (R Z4988 u12 12) u76 76),Z1241,Z1241⟩,⟨(R u100 Z2067 100),Z5978,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2785,Z6889,Z2785,Z2785⟩⟩,⟨⟨(R Z481 u12 12),Z3719,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1402,Z5147,Z1402,Z1402⟩,⟨Z2248,(R Z6136 u99 99),Z2248,Z2248⟩,⟨(R Z2892 u128 128),Z7207,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4750 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1535 93),(R (R Z5405 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2385 45),Z6418,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3048,(R Z7531 u99 99),Z3048,Z3048⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 Z3070 64),Z7555,(R u1 Z9 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z4797 u20 20) u84 84),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1593 93),Z5442,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2479 80),Z6462,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z227 65),(R u64 Z3288 64),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1170,(R (R Z4934 u12 12) u76 76),Z1170,Z1170⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R u100 Z2666 100),Z6620,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z356,Z3542,Z356,Z356⟩,⟨(R Z1304 u81 81),(R (R Z5023 u12 12) u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2151,Z6020,Z2151,Z2151⟩,⟨(R u103 Z2823 103),Z6957,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z534 u12 12),Z3797,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1440,Z5267,Z1440,Z1440⟩,⟨(R u45 Z2300 45),Z6208,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2978,Z7335,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3101 u128 128),Z7725,(R u1 Z41 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z4843,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1735 u33 33) u36 36),Z5538,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u49 Z2524 49),(R Z6498 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z276,Z3357,Z276,Z276⟩,⟨Z1193,(R (R Z4952 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u103 Z2013 103),Z5812,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2744,Z6664,Z2744,Z2744⟩⟩,⟨⟨Z385,Z3615,Z385,Z385⟩,⟨Z1348,(R (R Z5049 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2183,Z6062,Z2183,Z2183⟩,⟨(R u64 Z2848 64),Z7083,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z3856,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1488 93),(R (R Z5343 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6270,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,(R Z3206 u128 128),Z88,Z88⟩,⟨Z1116,Z4895,Z1116,Z1116⟩,⟨(R u100 Z1855 100),Z5607,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2556 113),Z6540,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z296,Z3422,Z296,Z296⟩,⟨Z1217,(R (R Z4972 u12 12) u76 76),Z1217,Z1217⟩,⟨(R (R Z2055 u36 36) u39 39),Z5870,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨Z2773,Z6719,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z408 1),Z3661,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R (R Z5087 u20 20) u84 84),Z1380,Z1380⟩,⟨Z2225,Z6094,Z2225,Z2225⟩,⟨Z2872,(R Z7137 u99 99),Z2872,Z2872⟩⟩,⟨⟨Z722,(R (R Z4736 u12 12) u76 76),Z722,Z722⟩,⟨(R u29 Z1506 29),(R (R Z5383 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),Z6380,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3033,Z7514,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u64 Z3269 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z4914 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1871,Z5704,Z1871,Z1871⟩,⟨(R u113 Z2603 113),(R Z6580 u99 99),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z326 u39 39),Z3491,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R Z1248 u84 84),(R (R Z4993 u12 12) u76 76),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2071,Z5986,Z2071,Z2071⟩,⟨Z2796,Z6905,Z2796,Z2796⟩⟩,⟨⟨Z491,Z3730,Z491,Z491⟩,⟨Z1406,Z5188,Z1406,Z1406⟩,⟨(R (R Z2267 u12 12) u36 36),Z6146,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u113 Z2928 113),Z7213,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z813 80),Z4757,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1555 29),(R (R Z5409 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z6426,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3052,(R Z7535 u99 99),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3080,(R Z7569 u99 99),(R u65 Z20 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z4801,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u64 Z1624 64),Z5474,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2492 49),Z6470,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z247,Z3320,Z247,Z247⟩,⟨Z1178,(R (R (R (R Z4938 u12 12) u20 20) u76 76) u84 84),Z1178,Z1178⟩,⟨Z1967,Z5749,Z1967,Z1967⟩,⟨Z2681,Z6634,Z2681,Z2681⟩⟩,⟨⟨Z363,Z3550,Z363,Z363⟩,⟨Z1315,(R (R Z5027 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2158,Z6034,Z2158,Z2158⟩,⟨(R u103 Z2830 103),Z6984,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z554,Z3811,Z554,Z554⟩,⟨(R (R Z1460 u76 76) u84 84),Z5309,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2310 45),Z6216,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2985,(R Z7368 u99 99),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u45 (R u29 Z3115 29) 45),Z7797,(R u1 Z45 1)⟩,⟨(R Z988 u81 81),Z4854,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u100 Z1750 100),Z5568,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3375,Z283,Z283⟩,⟨Z1197,(R (R Z4957 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u103 (R Z2026 u99 99) 103),Z5848,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2754,Z6678,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z390 80),Z3632,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1354,(R (R Z5053 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z2852,Z7087,Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3868,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),Z6286,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3009,Z7501,Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3211,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1120,Z4900,Z1120,Z1120⟩,⟨(R u100 Z1859 100),Z5634,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2575,Z6552,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3452,Z300,Z300⟩,⟨(R Z1226 u20 20),(R (R Z4977 u12 12) u76 76),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2059 103),Z5939,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2777,Z6736,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5118,Z1391,Z1391⟩,⟨(R Z2237 u99 99),Z6114,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z2879,(R Z7143 u99 99),Z2879,Z2879⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4740 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z5387 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z6394,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3038,(R Z7522 u99 99),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R u64 Z3273 64),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1144,(R (R Z4919 u12 12) u76 76),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5722,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2616 113),(R Z6588 u99 99),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3500,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1252 u84 84),(R (R Z4999 u12 12) u76 76),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2076,(R Z5996 u99 99),Z2076,Z2076⟩,⟨(R Z2810 u39 39),Z6918,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z504,Z3758,Z504,Z504⟩,⟨Z1410,Z5209,Z1410,Z1410⟩,⟨Z2271,Z6156,Z2271,Z2271⟩,⟨Z2942,Z7309,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z823 80),Z4765,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1565 29),(R (R Z5413 u20 20) u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6434,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3057 64),Z7540,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3087,(R Z7603 u99 99),(R u65 Z28 65)⟩,⟨Z936,Z4812,Z936,Z936⟩,⟨(R u80 Z1640 80),Z5503,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2507 113),Z6478,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z262,Z3328,Z262,Z262⟩,⟨Z1182,(R (R (R (R Z4943 u12 12) u20 20) u76 76) u84 84),Z1182,Z1182⟩,⟨Z1972,Z5796,Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6644,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,Z3585,Z372,Z372⟩,⟨Z1327,(R (R Z5039 u12 12) u76 76),Z1327,Z1327⟩,⟨Z2171,Z6046,Z2171,Z2171⟩,⟨Z2835,Z7017,Z2835,Z2835⟩⟩,⟨⟨(R Z560 u76 76),Z3823,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5313 u20 20) u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,Z7381,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u93 Z3141 93) 109),Z7844,(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4858,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1754 100),Z5586,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2532 49),Z6518,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z288,Z3386,Z288,Z288⟩,⟨Z1203,(R (R Z4962 u12 12) u76 76),Z1203,Z1203⟩,⟨Z2030,Z5861,Z2030,Z2030⟩,⟨Z2762,Z6683,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z394 80),Z3639,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1358,Z5060,Z1358,Z1358⟩,⟨Z2198,Z6078,Z2198,Z2198⟩,⟨Z2856,Z7091,Z2856,Z2856⟩⟩,⟨⟨(R Z695 u16 16),Z3880,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5361 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),Z6362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3020,Z7505,Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3259 u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1125,(R (R Z4904 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u100 Z1863 100),Z5641,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2579 49),Z6560,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z308,Z3458,Z308,Z308⟩,⟨Z1231,(R (R Z4982 u12 12) u76 76),Z1231,Z1231⟩,⟨(R u103 (R u100 Z2063 100) 103),Z5962,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨Z2781,Z6821,Z2781,Z2781⟩⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨Z1395,Z5126,Z1395,Z1395⟩,⟨(R Z2241 u99 99),Z6122,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2888 u128 128),Z7203,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4746 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R (R Z5400 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z6410,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3044,Z7526,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),(R u64 Z3277 64),(R (R (R Z167 u12 12) u20 20) u36 36),(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1148,(R (R Z4923 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1936,Z5735,Z1936,Z1936⟩,⟨(R (R Z2651 u20 20) u36 36),(R Z6596 u99 99),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z341 103),Z3506,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1260 29),(R (R Z5005 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2115 109),Z6004,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2815,Z6949,Z2815,Z2815⟩⟩,⟨⟨(R Z509 u76 76),Z3763,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1414,Z5226,Z1414,Z1414⟩,⟨(R u100 Z2279 100),Z6186,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2962,Z7313,Z2962,Z2962⟩⟩,⟨⟨(R u80 Z827 80),Z4783,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u29 Z1569 29),(R (R Z5417 u20 20) u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3061,Z7544,Z3061,Z3061⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3067,Z7552,(R u1 Z4 1)⟩,⟨Z901,(R (R Z4792 u20 20) u84 84),Z901,Z901⟩,⟨(R u93 Z1590 93),Z5439,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2457 u16 16),Z6456,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3282 64),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1165,(R (R Z4930 u12 12) u76 76),Z1165,Z1165⟩,⟨Z1948,Z5742,Z1948,Z1948⟩,⟨(R u100 Z2660 100),Z6612,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z347,Z3536,Z347,Z347⟩,⟨(R u93 Z1287 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2133 u97 97),Z6014,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2820,Z6954,Z2820,Z2820⟩⟩,⟨⟨Z525,Z3793,Z525,Z525⟩,⟨(R (R Z1437 u12 12) u20 20),Z5264,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2297 45),(R Z6198 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2972,(R Z7323 u99 99),Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3098,Z7705,(R u1 Z38 1)⟩,⟨Z979,Z4836,Z979,Z979⟩,⟨Z1712,Z5521,Z1712,Z1712⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6488,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z269,Z3352,Z269,Z269⟩,⟨Z1190,(R (R (R (R Z4949 u12 12) u20 20) u76 76) u84 84),Z1190,Z1190⟩,⟨(R u103 Z2006 103),Z5805,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2734,Z6658,Z2734,Z2734⟩⟩,⟨⟨Z382,Z3595,Z382,Z382⟩,⟨Z1344,(R (R Z5045 u12 12) u76 76),Z1344,Z1344⟩,⟨Z2178,Z6056,Z2178,Z2178⟩,⟨(R u64 Z2845 64),Z7054,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z618,Z3852,Z618,Z618⟩,⟨(R u93 Z1485 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),(R Z6258 u99 99),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2996,(R Z7492 u99 99),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3169 64),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z4889,Z1108,Z1108⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),Z5604,(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2553 113),(R Z6534 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z293,Z3401,Z293,Z293⟩,⟨Z1211,(R (R Z4967 u12 12) u76 76),Z1211,Z1211⟩,⟨(R (R Z2051 u36 36) u39 39),Z5867,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2770,Z6702,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z399 80),Z3647,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1369,(R (R Z5079 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2219,Z6088,Z2219,Z2219⟩,⟨Z2867,Z7110,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4733 u12 12) u76 76),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R (R Z5370 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6372,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3030,Z7510,Z3030,Z3030⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3266 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1134,(R (R Z4909 u12 12) u76 76),Z1134,Z1134⟩,⟨(R u100 (R Z1868 u99 99) 100),Z5659,(R u100 (R Z1868 u99 99) 100),(R u100 (R Z1868 u99 99) 100)⟩,⟨(R u49 Z2590 49),(R Z6574 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3465,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1242,(R (R Z4989 u12 12) u76 76),Z1242,Z1242⟩,⟨(R u100 Z2068 100),Z5980,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2786,Z6893,Z2786,Z2786⟩⟩,⟨⟨(R Z482 u12 12),Z3725,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1403,Z5158,Z1403,Z1403⟩,⟨Z2254,Z6138,Z2254,Z2254⟩,⟨(R u49 Z2895 49),Z7208,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4752 u20 20) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1536 93),(R (R Z5406 u20 20) u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2386 45),Z6420,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3049,(R Z7532 u99 99),Z3049,Z3049⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3071 64),Z7558,(R u1 Z12 1)⟩,⟨Z926,(R (R Z4798 u20 20) u84 84),Z926,Z926⟩,⟨(R u93 Z1594 93),Z5458,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u128 128),Z6464,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3317,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1172,(R (R Z4935 u12 12) u76 76),Z1172,Z1172⟩,⟨Z1962,Z5746,Z1962,Z1962⟩,⟨(R u100 Z2668 100),Z6624,(R u100 Z2668 100),(R u100 Z2668 100)⟩⟩,⟨⟨Z357,Z3545,Z357,Z357⟩,⟨Z1307,(R (R Z5024 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2152,Z6022,Z2152,Z2152⟩,⟨(R u103 Z2827 103),Z6971,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z536 u12 12),Z3799,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1443,Z5279,Z1443,Z1443⟩,⟨(R u45 Z2303 45),Z6210,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2979,Z7336,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3102,Z7761,(R u1 Z42 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z4846,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R (R Z1736 u33 33) u36 36),Z5539,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2525 49),(R Z6500 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z277,Z3359,Z277,Z277⟩,⟨Z1194,(R (R Z4953 u12 12) u76 76),Z1194,Z1194⟩,⟨(R u103 Z2019 103),Z5814,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2748,Z6666,Z2748,Z2748⟩⟩,⟨⟨Z386,Z3617,Z386,Z386⟩,⟨Z1349,(R (R Z5050 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2184,Z6064,Z2184,Z2184⟩,⟨(R u64 Z2849 64),Z7084,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3860,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1489 93),(R (R Z5345 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6272,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3000,Z7496,Z3000,Z3000⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3207 u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1117,Z4897,Z1117,Z1117⟩,⟨(R u100 Z1856 100),Z5621,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2557 113),Z6546,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z297,Z3427,Z297,Z297⟩,⟨(R Z1222 u20 20),(R (R Z4973 u12 12) u76 76),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z2056 u36 36),Z5871,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2774,Z6720,Z2774,Z2774⟩⟩,⟨⟨Z429,Z3672,Z429,Z429⟩,⟨Z1383,Z5089,Z1383,Z1383⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨Z2873,(R Z7139 u99 99),Z2873,Z2873⟩⟩,⟨⟨Z724,(R (R Z4737 u12 12) u76 76),Z724,Z724⟩,⟨(R u29 Z1508 29),(R (R Z5384 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z6382,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3034,Z7515,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),(R u64 Z3270 64),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1141,(R (R Z4915 u12 12) u76 76),Z1141,Z1141⟩,⟨(R (R Z1894 u33 33) u39 39),Z5718,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u113 Z2605 113),(R Z6582 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z329,Z3495,Z329,Z329⟩,⟨(R Z1249 u84 84),(R (R Z4995 u12 12) u76 76),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2072,Z5988,Z2072,Z2072⟩,⟨Z2802,Z6907,Z2802,Z2802⟩⟩,⟨⟨Z492,Z3732,Z492,Z492⟩,⟨Z1407,(R (R Z5193 u20 20) u84 84),Z1407,Z1407⟩,⟨(R (R Z2268 u12 12) u36 36),Z6148,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u113 Z2933 113),Z7285,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z817 80),Z4759,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u29 Z1556 29),(R (R Z5410 u20 20) u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6428,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3053 64),(R Z7536 u99 99),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3081,Z7570,(R u65 Z21 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z4806,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1627 u16 16),Z5476,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z6472,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3324,Z255,Z255⟩,⟨Z1179,(R (R (R (R Z4939 u12 12) u20 20) u76 76) u84 84),Z1179,Z1179⟩,⟨Z1968,Z5750,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6636,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z3566,Z365,Z365⟩,⟨Z1321,(R (R Z5028 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2159,Z6036,Z2159,Z2159⟩,⟨Z2831,Z7011,Z2831,Z2831⟩⟩,⟨⟨Z556,Z3813,Z556,Z556⟩,⟨(R Z1462 u76 76),Z5310,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2312 45),Z6218,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2987,Z7377,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u45 (R u29 Z3121 29) 45),Z7810,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4855,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u100 Z1751 100),Z5581,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3382,Z285,Z285⟩,⟨Z1198,(R (R Z4959 u12 12) u76 76),Z1198,Z1198⟩,⟨(R u103 Z2027 103),Z5849,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2756,Z6680,Z2756,Z2756⟩⟩,⟨⟨Z391,Z3633,Z391,Z391⟩,⟨Z1355,(R (R Z5054 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2188,Z6072,Z2188,Z2188⟩,⟨Z2853,Z7088,Z2853,Z2853⟩⟩,⟨⟨Z671,Z3874,Z671,Z671⟩,⟨(R u93 Z1493 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3012,Z7502,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3216 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1121,Z4901,Z1121,Z1121⟩,⟨(R u100 Z1860 100),Z5635,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2576 49),Z6554,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z302,Z3454,Z302,Z302⟩,⟨(R Z1227 u20 20),(R (R Z4978 u12 12) u76 76),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2060 103),Z5954,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2778,Z6740,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3690,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z5121,Z1392,Z1392⟩,⟨Z2238,Z6116,Z2238,Z2238⟩,⟨Z2882,Z7165,Z2882,Z2882⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4742 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z6402,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3041,Z7523,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R u64 Z3274 64),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1145,(R (R Z4920 u12 12) u76 76),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5723,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2626 u99 99),(R Z6590 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨Z334,Z3501,Z334,Z334⟩,⟨(R Z1253 u84 84),(R (R Z5000 u12 12) u76 76),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u45 Z2084 45),Z5998,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2811 u39 39),Z6946,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z506 u76 76),Z3759,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1411,Z5213,Z1411,Z1411⟩,⟨(R u100 Z2273 100),Z6178,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2946,Z7310,Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4766,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u29 Z1566 29),(R (R Z5414 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6436,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3058 64),Z7541,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3088,Z7625,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z954,Z4827,Z954,Z954⟩,⟨(R u80 Z1644 80),Z5504,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2508 113),Z6480,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z263,Z3333,Z263,Z263⟩,⟨Z1183,(R (R (R (R Z4945 u12 12) u20 20) u76 76) u84 84),Z1183,Z1183⟩,⟨Z1973,Z5799,Z1973,Z1973⟩,⟨(R u113 Z2714 113),Z6646,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3586,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1330,(R (R Z5040 u12 12) u76 76),Z1330,Z1330⟩,⟨Z2174,Z6048,Z2174,Z2174⟩,⟨Z2840,Z7022,Z2840,Z2840⟩⟩,⟨⟨(R Z561 u76 76),Z3824,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1470 29),(R (R Z5316 u20 20) u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6238,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,Z7390,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 (R u93 Z3147 93) 109),Z7846,(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),Z4875,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5594,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6520,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z289,Z3392,Z289,Z289⟩,⟨Z1204,(R (R Z4963 u12 12) u76 76),Z1204,Z1204⟩,⟨Z2044,Z5863,Z2044,Z2044⟩,⟨Z2763,Z6684,Z2763,Z2763⟩⟩,⟨⟨Z395,Z3641,Z395,Z395⟩,⟨Z1359,Z5067,Z1359,Z1359⟩,⟨Z2199,Z6080,Z2199,Z2199⟩,⟨(R u64 Z2857 64),Z7092,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z696,Z3881,Z696,Z696⟩,⟨(R u93 Z1497 93),(R (R Z5362 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6364,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3023,Z7506,Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3260 u128 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,(R (R (R (R Z4905 u12 12) u20 20) u76 76) u84 84),Z1127,Z1127⟩,⟨(R u100 Z1864 100),Z5647,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2586 49),Z6562,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z314,Z3460,Z314,Z314⟩,⟨Z1235,(R (R Z4984 u12 12) u76 76),Z1235,Z1235⟩,⟨(R u103 Z2064 103),Z5964,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2782,Z6831,Z2782,Z2782⟩⟩,⟨⟨Z465,Z3710,Z465,Z465⟩,⟨Z1396,Z5142,Z1396,Z1396⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨Z2889,Z7204,Z2889,Z2889⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4747 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R (R Z5401 u20 20) u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2381,Z6412,Z2381,Z2381⟩,⟨Z3045,Z7527,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R u64 Z3278 64),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1154,(R (R Z4924 u12 12) u76 76),Z1154,Z1154⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨(R (R Z2652 u20 20) u36 36),Z6604,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z342 103),Z3527,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1261 29),(R (R Z5006 u12 12) u76 76),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2116 109),Z6006,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2816 103),(R Z6950 u99 99),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z510,Z3765,Z510,Z510⟩,⟨Z1417,Z5240,Z1417,Z1417⟩,⟨Z2280,Z6188,Z2280,Z2280⟩,⟨Z2965,Z7314,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4784 u20 20) u84 84),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6450,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3062,Z7546,Z3062,Z3062⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3068,Z7553,(R u1 Z5 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z4795 u20 20) u84 84),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u93 Z1591 93),Z5440,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2468 80),(R Z6458 u99 99),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3283 64),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z4931 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R u100 Z2662 100),Z6614,(R u100 Z2662 100),(R u100 Z2662 100)⟩⟩,⟨⟨Z353,Z3538,Z353,Z353⟩,⟨(R u93 Z1292 93),(R (R Z5011 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6016,Z2136,Z2136⟩,⟨(R u103 Z2821 103),Z6955,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z531,Z3794,Z531,Z531⟩,⟨(R (R Z1438 u12 12) u20 20),Z5265,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2298 45),(R Z6200 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2973,Z7332,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3099 u128 128),Z7709,(R u1 Z39 1)⟩,⟨Z980,Z4837,Z980,Z980⟩,⟨(R (R Z1733 u33 33) u36 36),Z5528,(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨Z2522,Z6494,Z2522,Z2522⟩⟩,⟨⟨Z270,Z3353,Z270,Z270⟩,⟨Z1191,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u84 84),Z1191,Z1191⟩,⟨(R u103 Z2007 103),Z5806,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2736,Z6660,Z2736,Z2736⟩⟩,⟨⟨Z383,Z3613,Z383,Z383⟩,⟨Z1345,(R (R Z5046 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2180,Z6058,Z2180,Z2180⟩,⟨Z2846,(R Z7059 u99 99),Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3854,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z6260 u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,Z7493,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3183,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,Z4890,Z1111,Z1111⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),Z5605,(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,⟨(R u113 Z2554 113),(R Z6536 u99 99),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z294,Z3413,Z294,Z294⟩,⟨Z1215,(R (R Z4968 u12 12) u76 76),Z1215,Z1215⟩,⟨(R (R Z2052 u36 36) u39 39),Z5868,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z2771,Z6704,Z2771,Z2771⟩⟩,⟨⟨Z402,Z3649,Z402,Z402⟩,⟨Z1370,(R (R Z5081 u20 20) u84 84),Z1370,Z1370⟩,⟨Z2221,Z6090,Z2221,Z2221⟩,⟨Z2869,(R Z7119 u99 99),Z2869,Z2869⟩⟩,⟨⟨(R u80 Z713 80),(R (R Z4734 u12 12) u76 76),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u29 Z1504 29),(R (R Z5371 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z6374,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3031,Z7512,Z3031,Z3031⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3267 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1135,(R (R Z4910 u12 12) u76 76),Z1135,Z1135⟩,⟨(R u100 (R Z1869 u99 99) 100),Z5662,(R u100 (R Z1869 u99 99) 100),(R u100 (R Z1869 u99 99) 100)⟩,⟨(R u49 Z2591 49),(R Z6576 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3488,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1243,(R (R Z4990 u12 12) u76 76),Z1243,Z1243⟩,⟨(R u100 Z2069 100),Z5982,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2787,Z6903,Z2787,Z2787⟩⟩,⟨⟨(R Z483 u12 12),Z3726,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,Z5163,Z1404,Z1404⟩,⟨(R Z2263 u36 36),Z6140,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u113 Z2921 113),Z7209,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z811 80),Z4753,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1553,(R (R Z5407 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u45 Z2394 45),Z6422,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3050,(R Z7533 u99 99),Z3050,Z3050⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3072,Z7559,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z927,Z4799,Z927,Z927⟩,⟨(R u93 Z1595 93),Z5460,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6466,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,(R (R Z4936 u12 12) u76 76),Z1175,Z1175⟩,⟨Z1963,Z5747,Z1963,Z1963⟩,⟨(R u100 Z2671 100),Z6630,(R u100 Z2671 100),(R u100 Z2671 100)⟩⟩,⟨⟨Z359,Z3546,Z359,Z359⟩,⟨Z1309,(R (R Z5025 u12 12) u76 76),Z1309,Z1309⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨Z2828,Z6974,Z2828,Z2828⟩⟩,⟨⟨(R Z537 u12 12),Z3800,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1446,Z5307,Z1446,Z1446⟩,⟨(R u45 Z2306 45),Z6212,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R Z7362 u99 99),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3103 u128 128),(R Z7772 u99 99),(R u1 Z43 1)⟩,⟨(R (R Z985 u81 81) u84 84),Z4848,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z5540,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2526 49),Z6504,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z281,Z3372,Z281,Z281⟩,⟨Z1195,(R (R Z4954 u12 12) u76 76),Z1195,Z1195⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5815,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z387 80),Z3618,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1352,(R (R Z5051 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2185,(R Z6066 u99 99),Z2185,Z2185⟩,⟨Z2850,Z7085,Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3861,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1490 93),(R (R Z5348 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6274,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3005,Z7498,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3208 u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1118,Z4898,Z1118,Z1118⟩,⟨(R u100 Z1857 100),Z5622,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2558 113),Z6548,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z298,Z3430,Z298,Z298⟩,⟨(R Z1223 u20 20),(R (R Z4975 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 (R u100 Z2057 100) 103),Z5872,(R u103 (R u100 Z2057 100) 103),(R u103 (R u100 Z2057 100) 103)⟩,⟨Z2775,Z6723,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3675,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5093,Z1388,Z1388⟩,⟨Z2234,Z6102,Z2234,Z2234⟩,⟨Z2876,(R Z7140 u99 99),Z2876,Z2876⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4738 u12 12) u76 76),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1509 29),(R (R Z5385 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z6386,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3035,Z7516,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z141,(R u64 Z3271 64),Z141,Z141⟩,⟨Z1142,(R (R Z4917 u12 12) u76 76),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5719,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2612 113),(R Z6584 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3496,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1250 u84 84),(R (R Z4996 u12 12) u76 76),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u100 Z2073 100),Z5990,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2805,Z6909,Z2805,Z2805⟩⟩,⟨⟨Z502,Z3733,Z502,Z502⟩,⟨Z1408,(R (R Z5204 u20 20) u84 84),Z1408,Z1408⟩,⟨Z2269,Z6150,Z2269,Z2269⟩,⟨(R u113 Z2934 113),Z7307,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z818 80),Z4761,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u29 Z1557 29),(R (R Z5411 u20 20) u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6430,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3054,(R Z7537 u99 99),Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3082,(R Z7597 u99 99),(R u65 Z24 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z4809,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1637,Z5477,Z1637,Z1637⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6474,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z256,Z3325,Z256,Z256⟩,⟨Z1180,(R (R (R (R Z4940 u12 12) u20 20) u76 76) u84 84),Z1180,Z1180⟩,⟨Z1969,Z5751,Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6638,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z366,Z3575,Z366,Z366⟩,⟨Z1322,(R (R Z5036 u12 12) u76 76),Z1322,Z1322⟩,⟨Z2162,Z6038,Z2162,Z2162⟩,⟨(R u103 Z2832 103),Z7012,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z557,Z3818,Z557,Z557⟩,⟨(R (R Z1463 u76 76) u84 84),Z5311,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,Z7378,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u45 (R u29 Z3124 29) 45),Z7825,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4856,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1752 100),Z5582,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2530 49),Z6514,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3384,Z286,Z286⟩,⟨Z1199,(R (R Z4960 u12 12) u76 76),Z1199,Z1199⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5857,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2757,Z6681,Z2757,Z2757⟩⟩,⟨⟨Z392,Z3635,Z392,Z392⟩,⟨Z1356,(R (R Z5055 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u64 Z2854 64),Z7089,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z693 u16 16),Z3875,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6352,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3015,(R Z7503 u99 99),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3237,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1122,Z4902,Z1122,Z1122⟩,⟨(R u100 Z1861 100),Z5636,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2577 49),Z6556,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z303,Z3455,Z303,Z303⟩,⟨Z1229,(R (R Z4979 u12 12) u76 76),Z1229,Z1229⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5956,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2779,Z6798,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),Z3691,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z5123,Z1393,Z1393⟩,⟨(R Z2239 u99 99),Z6118,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2885,Z7174,Z2885,Z2885⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4744 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1529 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z6404,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,Z7524,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u64 Z3275 64),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1146,(R (R (R (R Z4921 u12 12) u20 20) u76 76) u84 84),Z1146,Z1146⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨Z2628,(R Z6592 u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u103 Z335 103),Z3503,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1254,(R (R Z5001 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u45 Z2090 45),Z6000,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2812 u39 39),Z6947,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z507 u76 76),Z3761,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1412,Z5216,Z1412,Z1412⟩,⟨Z2274,Z6180,Z2274,Z2274⟩,⟨Z2958,(R Z7311 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4767,(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1567 29),(R (R Z5415 u20 20) u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3059 64),Z7542,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3092,Z7635,Z35⟩,⟨(R (R Z959 u17 17) u20 20),Z4829,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u80 Z1646 80),Z5506,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),Z6482,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z266,Z3335,Z266,Z266⟩,⟨Z1184,(R (R (R (R Z4946 u12 12) u20 20) u76 76) u84 84),Z1184,Z1184⟩,⟨Z1974,Z5801,Z1974,Z1974⟩,⟨(R u113 Z2719 113),Z6648,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3589,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1335,(R (R Z5041 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2175,Z6050,Z2175,Z2175⟩,⟨Z2841,Z7028,Z2841,Z2841⟩⟩,⟨⟨(R Z562 u76 76),Z3825,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),(R (R Z5318 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2317 109),Z6242,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2993,Z7489,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 (R u93 Z3150 93) 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1091 u81 81),Z4883,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1756,Z5596,Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6524,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z290,Z3393,Z290,Z290⟩,⟨Z1205,(R (R Z4964 u12 12) u76 76),Z1205,Z1205⟩,⟨Z2045,Z5864,Z2045,Z2045⟩,⟨Z2764,Z6692,Z2764,Z2764⟩⟩,⟨⟨(R u80 Z396 80),Z3642,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1360,Z5069,Z1360,Z1360⟩,⟨Z2209,Z6082,Z2209,Z2209⟩,⟨(R u64 Z2858 64),Z7093,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u80 Z708 80),Z3882,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),(R (R Z5366 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R Z6366 u99 99),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3026,Z7507,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3261 u128 128),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1131,(R (R Z4906 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u100 (R Z1865 u99 99) 100),Z5648,(R u100 (R Z1865 u99 99) 100),(R u100 (R Z1865 u99 99) 100)⟩,⟨(R u49 Z2587 49),Z6564,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z317,Z3462,Z317,Z317⟩,⟨Z1236,(R (R Z4985 u12 12) u76 76),Z1236,Z1236⟩,⟨(R u103 Z2065 103),Z5966,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2783,Z6876,Z2783,Z2783⟩⟩,⟨⟨Z466,Z3715,Z466,Z466⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨Z2243,Z6132,Z2243,Z2243⟩,⟨(R Z2890 u128 128),Z7205,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,(R (R Z4748 u12 12) u76 76),Z776,Z776⟩,⟨(R u93 Z1533 93),(R (R Z5403 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R Z6414 u99 99),Z2382,Z2382⟩,⟨Z3046,Z7528,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R u64 Z3279 64),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1155,(R (R Z4925 u12 12) u76 76),Z1155,Z1155⟩,⟨Z1940,Z5739,Z1940,Z1940⟩,⟨(R (R Z2653 u20 20) u36 36),Z6606,(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z344 103),Z3528,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1266 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z6008,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2817,Z6951,Z2817,Z2817⟩⟩,⟨⟨(R Z511 u76 76),Z3767,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1420,Z5241,Z1420,Z1420⟩,⟨(R u100 Z2282 100),Z6192,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z2966,Z7315,Z2966,Z2966⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),(R (R Z4785 u20 20) u84 84),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),Z6451,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u64 Z3063 64),Z7547,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3069 64),Z7554,(R u1 Z8 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z4796 u20 20) u84 84),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1592 93),Z5441,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),(R Z6460 u99 99),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3284 64),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1169,(R (R Z4933 u12 12) u76 76),Z1169,Z1169⟩,⟨Z1956,Z5744,Z1956,Z1956⟩,⟨Z2665,Z6616,Z2665,Z2665⟩⟩,⟨⟨Z354,Z3540,Z354,Z354⟩,⟨(R u93 Z1293 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2150,Z6018,Z2150,Z2150⟩,⟨Z2822,Z6956,Z2822,Z2822⟩⟩,⟨⟨(R Z533 u12 12),Z3795,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R Z1439 u12 12) u20 20),Z5266,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2976,(R Z7334 u99 99),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3100 u128 128),Z7715,(R u1 Z40 1)⟩,⟨Z982,Z4838,Z982,Z982⟩,⟨(R (R Z1734 u33 33) u36 36),Z5531,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z275,Z3355,Z275,Z275⟩,⟨Z1192,(R (R (R (R Z4951 u12 12) u20 20) u76 76) u84 84),Z1192,Z1192⟩,⟨(R u103 Z2012 103),Z5811,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2742,Z6662,Z2742,Z2742⟩⟩,⟨⟨(R u80 Z384 80),Z3614,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1347,(R (R Z5047 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2182,Z6060,Z2182,Z2182⟩,⟨Z2847,Z7082,Z2847,Z2847⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3855,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5338 u20 20) u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),Z6264,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2998,Z7494,Z2998,Z2998⟩⟩⟩,⟨⟨⟨Z87,(R Z3205 u128 128),Z87,Z87⟩,⟨Z1114,Z4891,Z1114,Z1114⟩,⟨(R (R Z1789 u33 33) u36 36),Z5606,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2555 113),Z6538,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z295,Z3417,Z295,Z295⟩,⟨Z1216,(R (R Z4970 u12 12) u76 76),Z1216,Z1216⟩,⟨(R (R Z2053 u36 36) u39 39),Z5869,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2772,Z6713,Z2772,Z2772⟩⟩,⟨⟨Z406,Z3651,Z406,Z406⟩,⟨Z1374,(R (R Z5084 u20 20) u84 84),Z1374,Z1374⟩,⟨Z2222,Z6092,Z2222,Z2222⟩,⟨Z2870,(R Z7128 u99 99),Z2870,Z2870⟩⟩,⟨⟨Z715,(R (R (R (R Z4735 u12 12) u20 20) u76 76) u84 84),Z715,Z715⟩,⟨(R u29 Z1505 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3032,(R Z7513 u99 99),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3268 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,(R (R Z4912 u12 12) u76 76),Z1137,Z1137⟩,⟨(R u100 Z1870 100),Z5703,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2602 113),(R Z6578 u99 99),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3489,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1247,(R (R Z4991 u12 12) u76 76),Z1247,Z1247⟩,⟨Z2070,Z5984,Z2070,Z2070⟩,⟨Z2789,Z6904,Z2789,Z2789⟩⟩,⟨⟨(R Z485 u12 12),Z3729,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1405,Z5175,Z1405,Z1405⟩,⟨(R (R Z2266 u12 12) u36 36),Z6142,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u113 Z2927 113),Z7210,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z812 80),Z4755,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u29 Z1554 29),(R (R Z5408 u20 20) u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),Z6424,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3051,(R Z7534 u99 99),Z3051,Z3051⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3076,Z7562,(R u65 Z19 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z4800,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z6468,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z244,Z3319,Z244,Z244⟩,⟨Z1177,(R (R (R (R Z4937 u12 12) u20 20) u76 76) u84 84),Z1177,Z1177⟩,⟨Z1966,Z5748,Z1966,Z1966⟩,⟨(R Z2676 u84 84),Z6632,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z360,Z3547,Z360,Z360⟩,⟨Z1310,(R (R Z5026 u12 12) u76 76),Z1310,Z1310⟩,⟨Z2157,Z6030,Z2157,Z2157⟩,⟨(R u103 Z2829 103),Z6978,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z551,Z3810,Z551,Z551⟩,⟨Z1452,Z5308,Z1452,Z1452⟩,⟨(R u45 Z2307 45),Z6214,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2984,(R Z7366 u99 99),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3104 u128 128),(R Z7789 u99 99),(R u1 Z44 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z4852,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u100 Z1749 100),Z5541,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z282,Z3373,Z282,Z282⟩,⟨Z1196,(R (R Z4955 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5816,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2753,Z6676,Z2753,Z2753⟩⟩,⟨⟨(R u80 Z388 80),Z3620,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1353,(R (R Z5052 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2186,(R Z6068 u99 99),Z2186,Z2186⟩,⟨(R u64 Z2851 64),(R Z7086 u99 99),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3866,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6278,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3006,Z7499,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3209,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1119,Z4899,Z1119,Z1119⟩,⟨(R u100 Z1858 100),Z5623,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2574,Z6550,Z2574,Z2574⟩⟩,⟨⟨Z299,Z3451,Z299,Z299⟩,⟨(R Z1224 u20 20),(R (R Z4976 u12 12) u76 76),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2058 103),Z5875,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2776,Z6727,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z3677,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5116,Z1390,Z1390⟩,⟨(R Z2236 u99 99),Z6106,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2878,(R Z7141 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4739 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z5386 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z6390,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3037,Z7517,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R u64 Z3272 64),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1143,(R (R Z4918 u12 12) u76 76),Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z5721,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2614 113),(R Z6586 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z3498,Z332,Z332⟩,⟨Z1251,(R (R Z4998 u12 12) u76 76),Z1251,Z1251⟩,⟨(R u100 Z2075 100),(R Z5994 u99 99),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2809,Z6911,Z2809,Z2809⟩⟩,⟨⟨Z503,Z3756,Z503,Z503⟩,⟨Z1409,(R (R Z5207 u20 20) u84 84),Z1409,Z1409⟩,⟨(R u100 Z2270 100),Z6154,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u113 Z2939 113),Z7308,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z819 80),Z4764,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1564 29),(R (R Z5412 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),Z6432,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3055,Z7539,Z3055,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3086,(R Z7601 u99 99),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),Z4810,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u80 Z1638 80),Z5499,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2506 113),Z6476,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z261,Z3327,Z261,Z261⟩,⟨Z1181,(R (R (R (R Z4941 u12 12) u20 20) u76 76) u84 84),Z1181,Z1181⟩,⟨Z1971,Z5752,Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z369,Z3581,Z369,Z369⟩,⟨Z1323,(R (R Z5038 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2165,Z6040,Z2165,Z2165⟩,⟨(R u103 Z2833 103),Z7014,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z559 u76 76),Z3821,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5312,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,Z7379,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 (R u29 Z3125 29) 45),Z7835,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4857,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1753 100),Z5584,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2531 49),Z6516,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z287,Z3385,Z287,Z287⟩,⟨Z1201,(R (R Z4961 u12 12) u76 76),Z1201,Z1201⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5859,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2760,Z6682,Z2760,Z2760⟩⟩,⟨⟨(R u80 Z393 80),Z3637,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1357,(R (R Z5056 u12 12) u76 76),Z1357,Z1357⟩,⟨Z2197,Z6076,Z2197,Z2197⟩,⟨(R u64 Z2855 64),Z7090,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z694 u16 16),Z3879,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5360 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),Z6354,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3018,Z7504,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3258 u128 128),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1124,Z4903,Z1124,Z1124⟩,⟨(R u100 Z1862 100),Z5637,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2578 49),Z6558,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z306,Z3456,Z306,Z306⟩,⟨Z1230,(R (R Z4980 u12 12) u76 76),Z1230,Z1230⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5958,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨Z2780,Z6818,Z2780,Z2780⟩⟩,⟨⟨Z455,Z3694,Z455,Z455⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨(R Z2240 u99 99),Z6120,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2887 u128 128),Z7202,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4745 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),(R (R Z5399 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z6408,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3043,Z7525,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R u64 Z3276 64),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1147,(R (R Z4922 u12 12) u76 76),Z1147,Z1147⟩,⟨Z1925,Z5734,Z1925,Z1925⟩,⟨(R Z2649 u36 36),(R Z6594 u99 99),(R Z2649 u36 36),(R Z2649 u36 36)⟩⟩,⟨⟨(R u103 Z336 103),Z3505,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),(R (R Z5003 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2110 109),Z6002,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2813 u39 39),Z6948,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R Z508 u76 76),Z3762,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1413,Z5219,Z1413,Z1413⟩,⟨(R u100 Z2276 100),Z6184,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2959,Z7312,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4773,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1568 29),(R (R Z5416 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2421 109),Z6442,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3060,Z7543,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3093,(R Z7652 u99 99),(R u1 Z36 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z4834,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u80 Z1649 80),Z5507,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6484,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3337,Z267,Z267⟩,⟨Z1186,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u84 84),Z1186,Z1186⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6654,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z380,Z3591,Z380,Z380⟩,⟨Z1336,(R (R Z5043 u12 12) u76 76),Z1336,Z1336⟩,⟨Z2176,Z6052,Z2176,Z2176⟩,⟨Z2843,Z7029,Z2843,Z2843⟩⟩,⟨⟨(R Z563 u76 76),Z3830,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1483 29),(R (R Z5320 u20 20) u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2318 109),Z6244,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2994,Z7490,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 (R u93 Z3151 93) 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,Z4886,Z1095,Z1095⟩,⟨(R Z1763 u97 97),Z5599,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2551 113),Z6526,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z291,Z3395,Z291,Z291⟩,⟨Z1209,(R (R Z4965 u12 12) u76 76),Z1209,Z1209⟩,⟨Z2046,Z5865,Z2046,Z2046⟩,⟨Z2768,Z6694,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z397 80),Z3644,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1362,Z5070,Z1362,Z1362⟩,⟨Z2212,Z6084,Z2212,Z2212⟩,⟨Z2859,(R Z7098 u99 99),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z709 80),Z3885,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R (R Z5368 u20 20) u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2336 45),(R Z6368 u99 99),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3028,Z7508,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3263,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1132,(R (R Z4907 u12 12) u76 76),Z1132,Z1132⟩,⟨(R u100 (R Z1866 u99 99) 100),Z5649,(R u100 (R Z1866 u99 99) 100),(R u100 (R Z1866 u99 99) 100)⟩,⟨(R u49 Z2588 49),(R Z6570 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z321,Z3463,Z321,Z321⟩,⟨Z1237,(R (R Z4987 u12 12) u76 76),Z1237,Z1237⟩,⟨(R u103 Z2066 103),Z5974,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2784,Z6887,Z2784,Z2784⟩⟩,⟨⟨Z478,Z3716,Z478,Z478⟩,⟨Z1401,Z5145,Z1401,Z1401⟩,⟨Z2245,(R Z6134 u99 99),Z2245,Z2245⟩,⟨(R Z2891 u128 128),(R Z7206 u99 99),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 Z805 80),(R (R Z4749 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1534 93),(R (R Z5404 u20 20) u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6416 u99 99),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3047,Z7529,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R u64 Z3280 64),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1158,(R (R Z4926 u12 12) u76 76),Z1158,Z1158⟩,⟨Z1943,Z5740,Z1943,Z1943⟩,⟨(R (R Z2654 u20 20) u36 36),Z6608,(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩⟩,⟨⟨(R u103 Z345 103),Z3531,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1281 93),(R (R Z5008 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6010,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2818,Z6952,Z2818,Z2818⟩⟩,⟨⟨Z512,Z3773,Z512,Z512⟩,⟨Z1426,Z5243,Z1426,Z1426⟩,⟨(R u100 Z2285 100),Z6194,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z2967,Z7317,Z2967,Z2967⟩⟩,⟨⟨Z883,(R (R Z4788 u20 20) u84 84),Z883,Z883⟩,⟨(R u93 Z1582 93),Z5436,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6452,Z2435,Z2435⟩,⟨(R u64 Z3065 64),Z7548,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37831 ok37831)
