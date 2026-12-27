import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31160 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 48932092846089) (lf 117659287601196) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564861) (lf 7231862345302922264590) (lf 1564861) (lf 1564861)) (lf 1810637)) (node (node (lf 84122371432583) (lf 3539327) (lf 84122371432583) (lf 84122371432583)) (node (lf 125906229502117) (lf 1753174) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035945575462789254) (lf 135251742343216) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1908841)) (node (node (lf 9961376916589078724614) (lf 6346382606463792283672) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 90671650296583557193433100) (lf 747682760361295894) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 9003056033251550101540) (lf 114912724082829) (lf 114912724082829)) (lf 16443547829)) (node (node (lf 86321931657363) (lf 7822230220953321111580) (lf 86321931657363) (lf 86321931657363)) (node (lf 33538930286629) (lf 972886381565771846) (lf 33538930286629) (lf 33538930286629)) (lf 48934106488855) (lf 3244301))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 972878684850667656) (lf 112161863598126) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 90170020102166) (lf 4094074909) (lf 4094074909)) (lf 1594336947366314084)) (node (node (lf 7379382255801213173892) (lf 7379400270195359711248) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 1098963530357309448) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 134154378182736) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059)) (node (node (lf 1187857) (lf 6715398552731947221016) (lf 1187857) (lf 1187857)) (node (lf 61026184060971) (lf 13959913552) (lf 61026184060971) (lf 61026184060971)) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702591025317) (lf 76974940848136) (lf 134702591025317) (lf 134702591025317)) (lf 8191327264458147414166) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3342691) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103914386137229) (lf 109963242962996) (lf 103914386137229) (lf 103914386137229)) (node (lf 21475295280) (lf 9076536757075279380502) (lf 21475295280) (lf 21475295280)) (lf 7852564517)) (node (node (lf 42334217707533) (lf 7379472327789397770256) (lf 42334217707533) (lf 42334217707533)) (node (lf 15637717129) (lf 1071941932861472780) (lf 15637717129) (lf 15637717129)) (node (lf 128106595147913) (lf 8707610890496253411364) (lf 128106595147913) (lf 128106595147913)) (lf 1957999)) (node (node (lf 114908697059465) (lf 112160387203096) (lf 114908697059465) (lf 114908697059465)) (node (lf 131404458746023) (lf 1098968479434702884) (lf 131404458746023) (lf 131404458746023)) (lf 16309199059) (lf 1908953)) (node (node (lf 87421443301523) (lf 112160789856286) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258007) (lf 90169349013516) (lf 65424633258007) (lf 65424633258007)) (lf 119311441764505) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (node (lf 999903581552459918) (lf 7896161326730020814902) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1026932878649892996) (lf 96768163708966) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7986864231)) (node (node (lf 95118293049477) (lf 7527091316375616405520) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611234443) (lf 1098963530759962638) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9076626836764408348708) (lf 1663051) (lf 1663051)) (lf 64329148440629)) (node (node (lf 12013707411) (lf 6641602571436743295004) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 1044931880975925296) (lf 11879686289) (lf 11879686289)) (lf 134704738771141) (lf 3260675)) (node (node (lf 6715326495144419672198) (lf 7822230229749414133804) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825655861) (lf 6051198666989325418510) (lf 3825655861) (lf 3825655861)) (lf 1810587) (lf 3424567)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 101715094462613) (lf 117659287601196) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 9002749776382260445198) (lf 1564851) (lf 1564851)) (lf 14967029918)) (node (node (lf 110511187370119) (lf 6641512492847125954576) (lf 110511187370119) (lf 110511187370119)) (node (lf 1324087980348203014) (lf 698139315229851656) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933166964805) (lf 108864805060676) (lf 48933166964805) (lf 48933166964805)) (lf 197919140266056)) (node (node (lf 96216999387275) (lf 85772107743256) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125901) (lf 936833944711200790) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 7674674293757002055728) (lf 130306155323589) (lf 130306155323589)) (lf 16443416757)) (node (node (lf 117108525670547) (lf 7822239228152575868956) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325524299813) (lf 1107994370387132486) (lf 64325524299813) (lf 64325524299813)) (lf 12618104419557713788950) (lf 3244303))) (node (node (node (lf 4630683653) (lf 3277145) (lf 4630683653) (lf 4630683653)) (node (lf 253979) (lf 117659421818926) (lf 253979) (lf 253979)) (node (lf 1548469) (lf 114359276273686) (lf 1548469) (lf 1548469)) (lf 1925351)) (node (node (lf 5033517067) (lf 6346391609265000529936) (lf 5033517067) (lf 5033517067)) (node (lf 15637733541) (lf 698140415009931276) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852041) (lf 134154915053656) (lf 48933703852041) (lf 48933703852041)) (lf 59930564993069)) (node (node (lf 26939175854089) (lf 7379508360984463310872) (lf 26939175854089) (lf 26939175854089)) (node (lf 25841409253391) (lf 15973179502) (lf 25841409253391) (lf 25841409253391)) (lf 5436416017) (lf 16577896633)) (node (node (lf 7822230220957683957892) (lf 94568603549726) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 107761266884616) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798001593970114710) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3260777) (lf 2617319431) (lf 2617319431)) (node (lf 990895282651873428) (lf 117659824472116) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 46734412128261) (lf 9002803823975835500566) (lf 46734412128261) (lf 46734412128261)) (lf 15638241477)) (node (node (lf 81000834017446539126980612) (lf 94567664025616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637880969) (lf 698140415144149006) (lf 15637880969) (lf 15637880969)) (node (lf 128107668906181) (lf 7305703376888051138596) (lf 128107668906181) (lf 128107668906181)) (lf 16040935654)) (node (node (lf 114910844559501) (lf 116558433779736) (lf 114910844559501) (lf 114910844559501)) (node (lf 8781442908838841073806) (lf 891803996086911014) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1744981) (lf 1108019664322756792)) (node (node (lf 100615985504407) (lf 1294366) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 6125057699778824273932) (lf 101717107859607) (lf 101717107859607)) (lf 14564368585) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3162487) (lf 13355901063) (lf 13355901063)) (node (lf 55528894341157) (lf 112163608428616) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387750471) (lf 118758396592166) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7986798631)) (node (node (lf 6346382602072256233604) (lf 100065222246416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15771984011) (lf 738675560972320788) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 9002893903664964468772) (lf 13758980235) (lf 13758980235)) (lf 13724904574675183108148)) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 891813891691561016) (lf 7717953587) (lf 7717953587)) (lf 121510330671253) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 100067101294636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1405154423445291032) (lf 91268994875406) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1728715) (lf 3326265)))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 119309428007063) (lf 98967723868206) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466523) (lf 114359142055956) (lf 1466523) (lf 1466523)) (lf 23623073872)) (node (node (lf 110510650499205) (lf 83572547584016) (lf 110510650499205) (lf 110510650499205)) (node (lf 12282355879) (lf 747682759421771784) (lf 12282355879) (lf 12282355879)) (node (lf 57729796874311) (lf 114362497499206) (lf 57729796874311) (lf 57729796874311)) (lf 15638241481)) (node (node (lf 96217938911371) (lf 86871619387416) (lf 96217938911371) (lf 96217938911371)) (node (lf 130304812884133) (lf 1098963531296833558) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 7674737355146901635140) (lf 130306960629957) (lf 130306960629957)) (lf 7986896951)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568025198314593337364) (lf 1044953871208480856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804250415303) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1269907) (lf 117659421818926) (lf 1269907) (lf 1269907)) (node (lf 12819292335) (lf 6493992586751244533782) (lf 12819292335) (lf 12819292335)) (lf 1876069)) (node (node (lf 11476787339) (lf 7379409277394614468624) (lf 11476787339) (lf 11476787339)) (node (lf 12416508041) (lf 792718755963994124) (lf 12416508041) (lf 12416508041)) (node (lf 119310502125765) (lf 135255768875116) (lf 119310502125765) (lf 119310502125765)) (lf 1639370194458083372)) (node (node (lf 44531361882121) (lf 7527091320773662916632) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510375) (lf 792723704772952100) (lf 97318524510375) (lf 97318524510375)) (lf 114912656949392) (lf 16577798361)) (node (node (lf 30238650343447) (lf 95668115193886) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 135249057988616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 5973401625) (lf 3227941))) (node (node (node (lf 4764852231) (lf 3244397) (lf 4764852231) (lf 4764852231)) (node (lf 1288046537603203086) (lf 109963377180726) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 11953940565911115702276) (lf 101166076067876) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16443547845)) (node (node (lf 95118293049483) (lf 7822203192758487072784) (lf 95118293049483) (lf 95118293049483)) (node (lf 1044936279761125512) (lf 792718756098211854) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 119311039013001) (lf 9002803831672416895012) (lf 119311039013001) (lf 119311039013001)) (lf 16040902830)) (node (node (lf 7674638247921714299016) (lf 117657945423896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1450033) (lf 1071947981182058534) (lf 1450033) (lf 1450033)) (lf 102762974726248130400632900) (lf 25636552814)) (node (node (lf 118209782161559) (lf 6715398563727063498796) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 7305649320498383061004) (lf 135801968320663) (lf 135801968320663)) (lf 977398781112287384) (lf 3457327))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (node (lf 1315106070263537668) (lf 116561655005256) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1468229559387742214) (lf 135251071254566) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 15638257863)) (node (node (lf 7527046286980775231620) (lf 7896107262643771342864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 882790749048438804) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 8707755005684329529380) (lf 42336231399437) (lf 42336231399437)) (lf 16443662549)) (node (node (lf 46731190509587) (lf 7527055294175667142684) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 891820488761327684) (lf 16308936883) (lf 16308936883)) (lf 9003002018649834406036) (lf 3178761)) (node (node (lf 31337759301653) (lf 7527172396562072010796) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 114358739402766) (lf 12416639129) (lf 12416639129)) (lf 761941) (lf 3506491)))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (node (lf 828746454143238280) (lf 7896026214343152943150) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499765) (lf 6789140490831622602772) (lf 499765) (lf 499765)) (lf 942181)) (node (node (lf 10268844169) (lf 5829873768000938803216) (lf 10268844169) (lf 10268844169)) (node (lf 15503646887) (lf 936833943771676680) (lf 15503646887) (lf 15503646887)) (node (lf 57729259986953) (lf 130855172161606) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939)) (node (node (lf 783705509597364358) (lf 7527046284777389129752) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8707655931444491223180) (lf 11812429872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 8117504253868195217548) (lf 16577880279)) (node (node (lf 99516339626117) (lf 116558702215196) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 1099005862830047336) (lf 134702322573461) (lf 134702322573461)) (lf 135804653068487) (lf 3490073))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 10478164980977407000588) (lf 100067638165556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175925887434800) (lf 7969732112650693017622) (lf 175925887434800) (lf 175925887434800)) (lf 7047258149)) (node (node (lf 24740957888523) (lf 86871082516496) (lf 24740957888523) (lf 24740957888523)) (node (lf 11879620745) (lf 936833944040112140) (lf 11879620745) (lf 11879620745)) (node (lf 128107132035271) (lf 7231871364596804927524) (lf 128107132035271) (lf 128107132035271)) (lf 15906676941)) (node (node (lf 79724190736521) (lf 109961363914776) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524477583) (lf 972867689868099620) (lf 97318524477583) (lf 97318524477583)) (lf 1728595) (lf 2007257)) (node (node (lf 47830836371475) (lf 98966650126366) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508531) (lf 78074720927756) (lf 65424767508531) (lf 65424767508531)) (lf 5973286937) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 122606218043535) (lf 112162400469046) (lf 122606218043535) (lf 122606218043535)) (node (lf 125908377247941) (lf 118758262374436) (lf 125908377247941) (lf 125908377247941)) (lf 7449944167)) (node (node (lf 112709673787525) (lf 7527082309176361648144) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154485291) (lf 936833944174329870) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 7969822192339821985828) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577896691)) (node (node (lf 1204243) (lf 86871887822876) (lf 1204243) (lf 1204243)) (node (lf 1369121227842879504) (lf 882802294390292528) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 119311307530437) (lf 3187075)) (node (node (lf 100615985488007) (lf 6715425585324827770924) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 8707601870102859120652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1558296054108602394) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 7896161338824648720460) (lf 15369347237) (lf 15369347237)) (node (lf 127008023044231) (lf 114361021104176) (lf 127008023044231) (lf 127008023044231)) (lf 16040911015)) (node (node (lf 25840603766799) (lf 116557896908816) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416805) (lf 1044920335634071572) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8707836070477622345764) (lf 59928551661581) (lf 59928551661581)) (lf 134706483601589)) (node (node (lf 29139004465157) (lf 6715425576528734748700) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 1071964473856475204) (lf 1482805) (lf 1482805)) (lf 1761367) (lf 3293449)) (node (node (lf 48932092846103) (lf 112161729380396) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515701) (lf 130851414065166) (lf 1515701) (lf 1515701)) (lf 6241755165) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 10330573011789929414664) (lf 1409068) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548467) (lf 7305649321597894688782) (lf 1548467) (lf 1548467)) (lf 14832738461)) (node (node (lf 9731907719) (lf 5756068777307456864272) (lf 9731907719) (lf 9731907719)) (node (lf 125906229436549) (lf 117661971955796) (lf 125906229436549) (lf 125906229436549)) (node (lf 126458200121478) (lf 114361557975096) (lf 126458200121478) (lf 126458200121478)) (lf 197919140266084)) (node (node (lf 9961448974183116652550) (lf 6715317487938654404632) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 90673421238059478307651620) (lf 792718756635082774) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871749) (lf 9076843009546522525732) (lf 130305886871749) (lf 130305886871749)) (lf 16443416757)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 1044943975603830854) (lf 31339638464533) (lf 31339638464533)) (lf 65426915254295) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3359063) (lf 2483134469) (lf 2483134469)) (node (lf 972878684850651272) (lf 7896125293534955274286) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 91269531746326) (lf 4094009373) (lf 4094009373)) (lf 1892581)) (node (node (lf 1138699) (lf 85771570872336) (lf 1138699) (lf 1138699)) (node (lf 11879637157) (lf 1107970729612066824) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 135253889826896) (lf 48933166948361) (lf 48933166948361)) (lf 16040943819)) (node (node (lf 9346855575561) (lf 95667712540696) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189316623) (lf 14496784472) (lf 26941189316623) (lf 26941189316623)) (lf 1712209) (lf 1112522164304265398)) (node (node (lf 7822122132367603810436) (lf 117658213859356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025301) (lf 9076428662987640897544) (lf 134702591025301) (lf 134702591025301)) (lf 9076798002144061571222) (lf 3359007))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 121506572181645) (lf 112162266251316) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 7674638250666331865110) (lf 1613893) (lf 1613893)) (lf 6778560549)) (node (node (lf 42334217805837) (lf 7527046280379342618640) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 1098963530625744908) (lf 12416589961) (lf 12416589961)) (node (lf 119311039013061) (lf 9002758795676143108132) (lf 119311039013061) (lf 119311039013061)) (lf 7449960495)) (node (node (lf 114910844559503) (lf 7822338305145354944536) (lf 114910844559503) (lf 114910844559503)) (node (lf 131403384938639) (lf 1107975678689460260) (lf 131403384938639) (lf 131403384938639)) (lf 14295916691) (lf 1908921)) (node (node (lf 100615582834835) (lf 7822338308443889827870) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 96766418878476) (lf 65424633159703) (lf 65424633159703)) (lf 14564384969) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 8191210140077751713934) (lf 116560447045686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404100) (lf 107763280150566) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449927751)) (node (node (lf 112710479093893) (lf 100065222246416) (lf 112710479093893) (lf 112710479093893)) (node (lf 15772000427) (lf 1107970730014720014) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 7305793448880598712356) (lf 7181279307) (lf 7181279307)) (lf 64328208916533)) (node (node (lf 14161191059) (lf 6715389547731715719196) (lf 14161191059) (lf 14161191059)) (node (lf 97318457409680) (lf 1071953478740197424) (lf 97318457409680) (lf 97318457409680)) (lf 119311307415701) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 98967589650476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339772813337) (lf 82472901722126) (lf 31339772813337) (lf 31339772813337)) (lf 1827027) (lf 3178809)))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 1138821) (lf 1138821)) (node (lf 119307280507029) (lf 6715425586424339398702) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 9076536752677232869390) (lf 1564843) (lf 1564843)) (lf 193520221225040)) (node (node (lf 13490004103) (lf 6715299469142098378768) (lf 13490004103) (lf 13490004103)) (node (lf 1324114369164197927) (lf 698140414741495816) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729259987013) (lf 114362363281476) (lf 57729259987013) (lf 57729259987013)) (lf 197919140249672)) (node (node (lf 87420906365063) (lf 85772107743256) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318390243469) (lf 972862741730230294) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 7674737344151785357360) (lf 114912724033677) (lf 114912724033677)) (lf 134705544077493)) (node (node (lf 117110136283283) (lf 7527172387765978988572) (lf 117110136283283) (lf 117110136283283)) (node (lf 64324987297813) (lf 972891879123910736) (lf 64324987297813) (lf 64324987297813)) (lf 12618104419557713690646) (lf 3326223))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (node (lf 221203) (lf 1425454) (lf 221203) (lf 221203)) (node (lf 12684992669) (lf 118757322850326) (lf 12684992669) (lf 12684992669)) (lf 1990887)) (node (node (lf 9597722763) (lf 6420178585559972954128) (lf 9597722763) (lf 9597722763)) (node (lf 12416589991) (lf 10403020812) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 135254426697816) (lf 57729796874249) (lf 57729796874249)) (lf 59930162339885)) (node (node (lf 44531361898505) (lf 98966247473176) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 16509747227) (lf 61026049777679) (lf 61026049777679)) (lf 1513254010118275088) (lf 2023657)) (node (node (lf 7822230220957885309060) (lf 7822194193255813709854) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 108860778528776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 990895282651873420) (lf 1474612) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953868503918762827780) (lf 9076590800270807924758) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 16443613413)) (node (node (lf 86321394720907) (lf 7379481334988652527632) (lf 86321394720907) (lf 86321394720907)) (node (lf 828759099600830600) (lf 10403037198) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119310502109321) (lf 7969786163542802956324) (lf 119310502109321) (lf 119310502109321)) (lf 131407344877742)) (node (node (lf 114910844559497) (lf 117657945423896) (lf 114910844559497) (lf 114910844559497)) (node (lf 8781505959783715651726) (lf 936839992360697894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 64327403610181) (lf 2007277)) (node (node (lf 118208171548823) (lf 116558836432926) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 6493992581253686394892) (lf 135802102669479) (lf 135802102669479)) (lf 119311307448473) (lf 3391789))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 1315079681447600132) (lf 117661166649416) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1468220762355195910) (lf 127554489745446) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 6912794663)) (node (node (lf 7526974222789667537028) (lf 7527172381168909221904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1053937981860438154) (lf 747682760227078164) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772246155) (lf 9076680879959936892964) (lf 15772246155) (lf 15772246155)) (lf 13724904574675183108148)) (node (node (lf 1220629) (lf 7822194192156302082076) (lf 1220629) (lf 1220629)) (node (lf 7717969971) (lf 936849887965347896) (lf 7717969971) (lf 7717969971)) (lf 134704470204565) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 7822239236948668891180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 96766553096206) (lf 12416639157) (lf 12416639157)) (lf 1728667) (lf 3359035)))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1204363) (lf 1204363)) (node (lf 119307280490633) (lf 7379517380278345973806) (lf 119307280490633) (lf 119307280490633)) (node (lf 1400987) (lf 135249863294996) (lf 1400987) (lf 1400987)) (lf 23623041104)) (node (node (lf 10268778629) (lf 7822104113566684741648) (lf 10268778629) (lf 10268778629)) (node (lf 11745419399) (lf 828747552714588168) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 118760544075846) (lf 44535120453641) (lf 44535120453641)) (lf 1908965)) (node (node (lf 96217938911367) (lf 7822131139562495524888) (lf 96217938911367) (lf 96217938911367)) (node (lf 130303739076749) (lf 1107970730551590934) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8560226106682844512324) (lf 130305886822541) (lf 130305886822541)) (lf 7986798679)) (node (node (lf 99516071190661) (lf 112160655638556) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025196665124454420) (lf 1071975468972752984) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 119311441649815) (lf 3162391))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 1269899) (lf 7527091336166825705524) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 6789140491931134230550) (lf 12819292319) (lf 12819292319)) (lf 7315726437)) (node (node (lf 13624270987) (lf 7526983229984559317008) (lf 13624270987) (lf 13624270987)) (node (lf 15637880999) (lf 828747552983023628) (lf 15637880999) (lf 15637880999)) (node (lf 128106595147973) (lf 135255903092846) (lf 128106595147973) (lf 128106595147973)) (lf 15906726093)) (node (node (lf 44533509398541) (lf 7822239225953552613400) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524510351) (lf 828752501791981604) (lf 97318524510351) (lf 97318524510351)) (lf 14027423888) (lf 16577798329)) (node (node (lf 47830836387863) (lf 6715425577628246376478) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7674728314962298044424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 48934106505241) (lf 3260709))) (node (node (node (lf 2617434119) (lf 3309933) (lf 2617434119) (lf 2617434119)) (node (lf 157232243359766) (lf 109963377180726) (lf 157232243359766) (lf 157232243359766)) (node (lf 117111747322053) (lf 107763145932836) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813)) (node (node (lf 112710479093899) (lf 7895990169053459496976) (lf 112710479093899) (lf 112710479093899)) (node (lf 1044936280432230536) (lf 828747553117241358) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 128107132035209) (lf 9076590807967389319204) (lf 128107132035209) (lf 128107132035209)) (lf 1990771)) (node (node (lf 936845489248256140) (lf 6346391615862070296604) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 3288719405) (lf 1098969578946330662) (lf 3288719405) (lf 3288719405)) (lf 102762089264516544363790356) (lf 3129462)) (node (node (lf 100615985488019) (lf 7527055302971760164908) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 7674584201973245181964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761939) (lf 3178801))) (node (node (node (lf 40133315338247) (lf 3219847) (lf 40133315338247) (lf 40133315338247)) (node (lf 10773348927599370608644) (lf 116561923440716) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 127008023060679) (lf 101166881374256) (lf 127008023060679) (lf 127008023060679)) (lf 15638257831)) (node (node (lf 7527046286980976582788) (lf 109960827043856) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 24741897609229) (lf 891797948303196180) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 9002902910864219226148) (lf 59928820162629) (lf 59928820162629)) (lf 16443662517)) (node (node (lf 29139004497941) (lf 95667980976156) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388627) (lf 936856485035114564) (lf 12282388627) (lf 12282388627)) (lf 9002984002601856041108) (lf 3211529)) (node (node (lf 48929945346069) (lf 109962706092076) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515703) (lf 118756785979406) (lf 1515703) (lf 1515703)) (lf 761933) (lf 3522875)))) (node (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 972861642219094152) (lf 100067235512366) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499757) (lf 7305649324896429572116) (lf 499757) (lf 499757)) (lf 876647)) (node (node (lf 110511187435657) (lf 6346382602065745772560) (lf 110511187435657) (lf 110511187435657)) (node (lf 15503515783) (lf 972862740790706184) (lf 15503515783) (lf 15503515783)) (node (lf 48933703852101) (lf 135253218738246) (lf 48933703852101) (lf 48933703852101)) (lf 7449960523)) (node (node (lf 783713206245908618) (lf 94568200896536) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8707709976289488486540) (lf 12349300792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 8707800064226900869260) (lf 16577880247)) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916265447589) (lf 1108013062084804712) (lf 103916265447589) (lf 103916265447589)) (lf 122609976533143) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 10478164998020038606868) (lf 7527172400960118521908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 175925887434800) (lf 8560027923010472411158) (lf 175925887434800) (lf 175925887434800)) (lf 7315693637)) (node (node (lf 42333143932939) (lf 6420241635954756255760) (lf 42333143932939) (lf 42333143932939)) (node (lf 15637815461) (lf 972862741059141644) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614601) (lf 7305658340891777351716) (lf 114912455614601) (lf 114912455614601)) (lf 15906676909)) (node (node (lf 97316511015053) (lf 7822320290746845429784) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403519221927) (lf 1044925283906158628) (lf 131403519221927) (lf 131403519221927)) (lf 5839167571) (lf 2007225)) (node (node (lf 47832447049751) (lf 100066161770526) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 6051171644292049518604) (lf 31339772698647) (lf 31339772698647)) (lf 12691760790363645214744) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 855771350710796430) (lf 116560447045686) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 117111747289221) (lf 127554355527716) (lf 117111747289221) (lf 117111747289221)) (lf 7986815079)) (node (node (lf 95118293082253) (lf 98965710602256) (lf 95118293082253) (lf 95118293082253)) (node (lf 7181017131) (lf 972862741193359374) (lf 7181017131) (lf 7181017131)) (node (lf 8560262138234951729288) (lf 8560118002699601379364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16443662515)) (node (node (lf 1543675923) (lf 7822131141761518780444) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 891809493645049904) (lf 11879702701) (lf 11879702701)) (lf 134704470319301) (lf 3195139)) (node (node (lf 118208171532423) (lf 7379508371979579588652) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 8781388846397831544844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827037) (lf 3391797))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12148056197) (lf 116561923440716) (lf 12148056197) (lf 12148056197)) (node (lf 126458200129735) (lf 127555160834096) (lf 126458200129735) (lf 126458200129735)) (lf 16577781959)) (node (node (lf 25840603750411) (lf 117657408552976) (lf 25840603750411) (lf 25840603750411)) (node (lf 59926672416781) (lf 1071941933398343700) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 9076770951952484466724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2007269)) (node (node (lf 46732801187861) (lf 7379508363183486566428) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638579237) (lf 1098986071620747332) (lf 31339638579237) (lf 31339638579237)) (lf 48934106587207) (lf 3326217)) (node (node (lf 31337759285257) (lf 7822338316140471222316) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 135249460641806) (lf 12416622745) (lf 12416622745)) (lf 14832804045) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3178821) (lf 90119) (lf 90119)) (node (lf 10330573028832560988180) (lf 7896161321232462676012) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 7969732108252646506510) (lf 1548459) (lf 1548459)) (lf 1810589)) (node (node (lf 110510650499207) (lf 6346364587667236257808) (lf 110510650499207) (lf 110510650499207)) (node (lf 1026919682631049348) (lf 698134917183275016) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1646665) (lf 118759604551736) (lf 1646665) (lf 1646665)) (lf 1621353597059760200)) (node (node (lf 9961448981879765196806) (lf 7379400274593406222360) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 90673421238059478307651596) (lf 882790749182656534) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 9003074047650059616292) (lf 130305886871693) (lf 130305886871693)) (lf 16443547861)) (node (node (lf 117108257235091) (lf 7527091322972686172188) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 1071965573368102982) (lf 64325255864357) (lf 64325255864357)) (lf 65426780905495) (lf 3162383))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 1269787) (lf 112161863598126) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 96767089967126) (lf 12685058221) (lf 12685058221)) (lf 1925349)) (node (node (lf 1006739467) (lf 7822122127965194256400) (lf 1006739467) (lf 1006739467)) (node (lf 12416508069) (lf 698136016963354636) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 127557845188696) (lf 57729259970569) (lf 57729259970569)) (lf 1071986469458493610)) (node (node (lf 26939175854093) (lf 7822203197156533583896) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026184060967) (lf 15570526312) (lf 61026184060967) (lf 61026184060967)) (lf 5436448841) (lf 2023669)) (node (node (lf 7822230220957885309074) (lf 6420241643651337650206) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 103915996881045) (lf 78074452492296) (lf 103915996881045) (lf 103915996881045)) (lf 9076770979996205891734) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 846763051944411276) (lf 112162266251316) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 7969786155846221561878) (lf 46734412161093) (lf 46734412161093)) (lf 15906709733)) (node (node (lf 80999653353768227677749252) (lf 94567664025616) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15637881009) (lf 1107970729880502284) (lf 15637881009) (lf 15637881009)) (node (lf 128107132035269) (lf 9076545771971115532324) (lf 128107132035269) (lf 128107132035269)) (lf 7449927727)) (node (node (lf 97316510998665) (lf 7896125281440327368728) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010555477762724118670) (lf 792724804284579878) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16309215443) (lf 1777849)) (node (node (lf 118207768879251) (lf 112160789856286) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437233557518980268054) (lf 114358605185036) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 119311441666201) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 108862791794726) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449927719)) (node (node (lf 112711552835717) (lf 7822239221555506102288) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452171) (lf 698140415546802196) (lf 11745452171) (lf 11745452171)) (node (lf 5167996939) (lf 7969876235535350530084) (lf 5167996939) (lf 5167996939)) (lf 1675403390463279156)) (node (node (lf 12013723795) (lf 7379472334386467536924) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 1107982275759226928) (lf 1466419) (lf 1466419)) (lf 134704738771093) (lf 3293443)) (node (node (lf 7896026205551489900690) (lf 7379517379178834346028) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825655833) (lf 6051207674188580175886) (lf 3825655833) (lf 3825655833)) (lf 1827019) (lf 3211577)))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1204357) (lf 1204357)) (node (lf 101715094462601) (lf 98967723868206) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 7674638246268285353998) (lf 1564827) (lf 1564827)) (lf 193520221225040)) (node (node (lf 84122371432581) (lf 7379382255796850196496) (lf 84122371432581) (lf 84122371432581)) (node (lf 1324114368627269638) (lf 10402988040) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 40136939708425) (lf 127556503011396) (lf 40136939708425) (lf 40136939708425)) (lf 15638257865)) (node (node (lf 96216999387271) (lf 6346391613663047041048) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304007577765) (lf 1044920335768289302) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 7969930285327948841008) (lf 121510062301325) (lf 121510062301325)) (lf 2023543)) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (node (lf 93089501971846011145191444) (lf 1044949473161969744) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 119311441748167) (lf 3522833))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (node (lf 1286299) (lf 7896161322331974303790) (lf 1286299) (lf 1286299)) (node (lf 1548461) (lf 135249997512726) (lf 1548461) (lf 1548461)) (lf 1990891)) (node (node (lf 11476770955) (lf 6641539514444890226704) (lf 11476770955) (lf 11476770955)) (node (lf 11879637129) (lf 738675560435449868) (lf 11879637129) (lf 11879637129)) (node (lf 57730333745161) (lf 130857453863016) (lf 57730333745161) (lf 57730333745161)) (lf 13429720636300764741676)) (node (node (lf 44533509398543) (lf 98966247473176) (lf 44533509398543) (lf 44533509398543)) (node (lf 11142049619144025096206) (lf 16510050422) (lf 11142049619144025096206) (lf 11142049619144025096206)) (lf 114912724066449) (lf 2023641)) (node (node (lf 1237015) (lf 94568603549726) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 114358336749576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401685) (lf 3178789))) (node (node (node (lf 1543626759) (lf 3342697) (lf 1543626759) (lf 1543626759)) (node (lf 8117414155484147122316) (lf 116560312827956) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940561512800755716) (lf 91270471270436) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906676933)) (node (node (lf 95117487743115) (lf 7527055287578597376016) (lf 95117487743115) (lf 95117487743115)) (node (lf 1044936280432230564) (lf 738675560569667598) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595131529) (lf 8560081973902582349860) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 792713258540826760) (lf 1245208) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8781505959783715618958) (lf 972868789379727398) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933972254741) (lf 1941693)) (node (node (lf 100615582834823) (lf 117658348077086) (lf 100615582834823) (lf 100615582834823)) (node (lf 100617327796375) (lf 6789140486433576091660) (lf 100617327796375) (lf 100617327796375)) (lf 14564368537) (lf 3457325))) (node (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1315106070263595045) (lf 1638472) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1468229558448218118) (lf 129753513033766) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040927463)) (node (node (lf 7527046280383705464964) (lf 109960827043856) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1417261) (lf 792718756500865044) (lf 1417261) (lf 1417261)) (node (lf 128656552321162) (lf 7969885242734605287460) (lf 128656552321162) (lf 128656552321162)) (lf 1675403389523623988)) (node (node (lf 15944596496403) (lf 7895981168451274506268) (lf 15944596496403) (lf 15944596496403)) (node (lf 12282405043) (lf 972878684984377400) (lf 12282405043) (lf 12282405043)) (lf 9003002018649834406084) (lf 3514795)) (node (node (lf 1253401) (lf 7896026213243641315372) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 107761669537806) (lf 101717107974297) (lf 101717107974297)) (lf 1663131) (lf 3391803)))) (node (node (node (node (lf 80273610948740) (lf 3260743) (lf 80273610948740) (lf 80273610948740)) (node (lf 119309428007061) (lf 100067235512366) (lf 119309428007061) (lf 119309428007061)) (node (lf 855787295240175770) (lf 6125057704176870785044) (lf 855787295240175770) (lf 855787295240175770)) (lf 843877)) (node (node (lf 110511187370117) (lf 7895891089861657165840) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503581351) (lf 882790748243132424) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745223) (lf 127556637229126) (lf 57730333745223) (lf 57730333745223)) (lf 1908937)) (node (node (lf 6420178585566483398790) (lf 86871619387416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 11007123492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 8560226107782356140102) (lf 130306960629901) (lf 130306960629901)) (lf 7986667575)) (node (node (lf 117108257235077) (lf 7822338307344378200092) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 1098997066737025112) (lf 101716973740197) (lf 101716973740197)) (lf 135804116164807) (lf 3277079))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 7231862349700968775702) (lf 12819226783) (lf 12819226783)) (lf 7852597349)) (node (node (lf 7453250302387237781643) (lf 86871082516496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637733513) (lf 882790748511567884) (lf 15637733513) (lf 15637733513)) (node (lf 110514274869385) (lf 135256305746036) (lf 110514274869385) (lf 110514274869385)) (lf 15906726061)) (node (node (lf 44533509398537) (lf 7896026202248525037592) (lf 44533509398537) (lf 44533509398537)) (node (lf 131403519221931) (lf 882795697320525860) (lf 131403519221931) (lf 131403519221931)) (lf 14027391120) (lf 16577667257)) (node (node (lf 47832447000599) (lf 7527082316872943042590) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7674737322161552801800) (lf 1499191) (lf 1499191)) (lf 5973385289) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3211631) (lf 4764917767) (lf 4764917767)) (node (lf 157232243359758) (lf 112162400469046) (lf 157232243359758) (lf 157232243359758)) (node (lf 112713432342661) (lf 108862657576996) (lf 112713432342661) (lf 112713432342661)) (lf 15369543845)) (node (node (lf 86321394720901) (lf 95667175669776) (lf 86321394720901) (lf 86321394720901)) (node (lf 1044936280432214152) (lf 882790748645785614) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8560262142083443769540) (lf 7231952429390097743908) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986913395)) (node (node (lf 936845489248256136) (lf 6715326497336932417564) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3288719377) (lf 1107976778201088038) (lf 3288719377) (lf 3288719377)) (lf 102762974726248130400632852) (lf 3129454)) (node (node (lf 118208171532435) (lf 7895990184446622285868) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 7969732107153134878732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 761883) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 117661435084876) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 107763951239216) (lf 118210990497927) (lf 118210990497927)) (lf 16577847527)) (node (node (lf 1171471) (lf 7822338300747308433424) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 936833944576983060) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 9076689887159191650340) (lf 44535388872717) (lf 44535388872717)) (lf 16443662549)) (node (node (lf 46731190542357) (lf 7895990175650529263644) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308953267) (lf 972885282054144068) (lf 16308953267) (lf 16308953267)) (lf 9003002017000365523092) (lf 3227913)) (node (node (lf 31337759301641) (lf 7822320301741961707564) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416639129) (lf 127552879132686) (lf 12416639129) (lf 12416639129)) (lf 761885) (lf 3350935)))) (node (node (node (node (lf 2483101701) (lf 3244369) (lf 2483101701) (lf 2483101701)) (node (lf 972878684850667668) (lf 109962840309806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499741) (lf 8560027921910960783380) (lf 499741) (lf 499741)) (lf 942183)) (node (node (lf 13490069641) (lf 6641530507245635469328) (lf 13490069641) (lf 13490069641)) (node (lf 100617059360903) (lf 1044920334828765192) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 118761215164496) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235)) (node (node (lf 783713206245908614) (lf 7822194189957278826520) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8707709976289488437388) (lf 13154607172) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 8707854109071898132620) (lf 16577781975)) (node (node (lf 117110136348821) (lf 1277980) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 1099009161364930670) (lf 103916265447573) (lf 103916265447573)) (lf 135804116066455) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 10478164998020038606860) (lf 109963242962996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 21475328056) (lf 8707601875600417259542) (lf 21475328056) (lf 21475328056)) (lf 7315693605)) (node (node (lf 24740957921293) (lf 6641602564839673528336) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416491657) (lf 1044920335097200652) (lf 12416491657) (lf 12416491657)) (node (lf 128107668906183) (lf 7969741127546529169444) (lf 128107668906183) (lf 128107668906183)) (lf 15906480301)) (node (node (lf 114908697059469) (lf 7896107267041817853976) (lf 114908697059469) (lf 114908697059469)) (node (lf 131403519221903) (lf 1062939682415673380) (lf 131403519221903) (lf 131403519221903)) (lf 7718215763) (lf 16443580633)) (node (node (lf 84022336846697872777953286) (lf 109961766567966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 6051198665889813790732) (lf 65424767508519) (lf 65424767508519)) (lf 119311441764553) (lf 3227943))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 999886538786652302) (lf 117659958689846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1026937276964864197) (lf 134151425392676) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 7047274567)) (node (node (lf 112710479126669) (lf 7822230214356251344912) (lf 112710479126669) (lf 112710479126669)) (node (lf 10994736874783114616842) (lf 1044920335231418382) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262142083443769480) (lf 8707691955289546227748) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1108019665060905138)) (node (node (lf 82814444134824463330082835) (lf 86871887822876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318524526737) (lf 936845489918836784) (lf 97318524526737) (lf 97318524526737)) (lf 117112149942421) (lf 3219847)) (node (node (lf 118209782210711) (lf 7527082324569524437036) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 9002749775282748817420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3424565))) (node (node (node (lf 9740205143287027277830) (lf 3441023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369412773) (lf 117661435084876) (lf 15369412773) (lf 15369412773)) (node (lf 117661167575174) (lf 130853695766576) (lf 117661167575174) (lf 117661167575174)) (lf 15503777959)) (node (node (lf 25840603750407) (lf 1179664) (lf 25840603750407) (lf 25840603750407)) (node (lf 59927477723173) (lf 10403102742) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114947084) (lf 8707908128071660404772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2007253)) (node (node (lf 46732801122309) (lf 7527082315773431414812) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339638579221) (lf 1107993270875504708) (lf 31339638579221) (lf 31339638579221)) (lf 65426915254355) (lf 3178765)) (node (node (lf 48929945329673) (lf 112161729380396) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 6125057700878335901710) (lf 1515673) (lf 1515673)) (lf 1810645) (lf 3473729))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3195205) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 84122774184073) (lf 116559775957036) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548443) (lf 8560027918612425900046) (lf 1548443) (lf 1548443)) (lf 14967038111)) (node (node (lf 10268778631) (lf 6420151563962208682000) (lf 10268778631) (lf 10268778631)) (node (lf 1368103) (lf 698136016694919176) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 135252279214136) (lf 44535120453701) (lf 44535120453701)) (lf 1621353597059760200)) (node (node (lf 87420906365067) (lf 7526974227183351070744) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 891797948437413910) (lf 130303739125925) (lf 130303739125925)) (node (lf 121510062301381) (lf 9076861023945032040484) (lf 121510062301381) (lf 121510062301381)) (lf 16443547829)) (node (node (lf 99516339626131) (lf 100066027552796) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 1098987171132375110) (lf 64325255864341) (lf 64325255864341)) (lf 12617969311018801217558) (lf 3211535))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 237595) (lf 116559910174766) (lf 237595) (lf 237595)) (node (lf 12685058205) (lf 108861718052886) (lf 12685058205) (lf 12685058205)) (lf 1990885)) (node (node (lf 5033287691) (lf 85771570872336) (lf 5033287691) (lf 5033287691)) (node (lf 11208532105) (lf 698139315498287116) (lf 11208532105) (lf 11208532105)) (node (lf 57730333810761) (lf 130856380121176) (lf 57730333810761) (lf 57730333810761)) (lf 1941613)) (node (node (lf 44531361898509) (lf 7895990173451506008088) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026184060943) (lf 15838961772) (lf 61026184060943) (lf 61026184060943)) (lf 5436448785) (lf 16577896665)) (node (node (lf 7822230218758660702340) (lf 7527046288075924013086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 96766150443016) (lf 134702322458773) (lf 134702322458773)) (lf 9076798002144061472918) (lf 3440927))) (node (node (node (lf 1543577607) (lf 3228009) (lf 1543577607) (lf 1543577607)) (node (lf 990878240020267148) (lf 116560312827956) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 8560081966206000955414) (lf 55531042086981) (lf 55531042086981)) (lf 16443580645)) (node (node (lf 81000833945388945089052676) (lf 7822194185559232315408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15637815433) (lf 698139315632504846) (lf 15637815433) (lf 15637815433)) (node (lf 114912455598217) (lf 7231916400593078714404) (lf 114912455598217) (lf 114912455598217)) (lf 1648378493627318318)) (node (node (lf 114908697043081) (lf 112160387203096) (lf 114908697043081) (lf 114908697043081)) (node (lf 8781505959783715651750) (lf 882796796832153638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14430134419) (lf 15638143161)) (node (node (lf 87421443301511) (lf 116558836432926) (lf 87421443301511) (lf 87421443301511)) (node (lf 11437512781245968695318) (lf 135249326424076) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 14564384921) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3342709) (lf 11208417415) (lf 11208417415)) (node (lf 29140078338053) (lf 112163608428616) (lf 29140078338053) (lf 29140078338053)) (node (lf 1630279) (lf 114360350015526) (lf 1630279) (lf 1630279)) (lf 7986798663)) (node (node (lf 112711552966797) (lf 7896026197850478526480) (lf 112711552966797) (lf 112711552966797)) (node (lf 15772016811) (lf 10403086356) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 8560172045895129923620) (lf 15772262603) (lf 15772262603)) (lf 1675403390463148084)) (node (node (lf 14161207443) (lf 7527046286976412385308) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 882806692436803640) (lf 3691421747) (lf 3691421747)) (lf 134705007206597) (lf 3326211)) (node (node (lf 7896026202252887867526) (lf 7527091331768779194412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 90169483231246) (lf 3825639449) (lf 3825639449)) (lf 1826971) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 119307280507017) (lf 7822230230848925761582) (lf 119307280507017) (lf 119307280507017)) (node (lf 1466539) (lf 90169885884436) (lf 1466539) (lf 1466539)) (lf 23623073880)) (node (node (lf 9731907717) (lf 7526956208386795044880) (lf 9731907717) (lf 9731907717)) (node (lf 1324114369164140550) (lf 738675560167014408) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 48933703852103) (lf 135253084520516) (lf 48933703852103) (lf 48933703852103)) (lf 1908967)) (node (node (lf 96217938927759) (lf 6715326495137909162008) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 1071941933532561430) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 9002947953457562779696) (lf 130306155323533) (lf 130306155323533)) (lf 7986896983)) (node (node (lf 99516339658901) (lf 7822320292945868685340) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337380) (lf 1071971070926241872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122610110881991) (lf 3490067))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 1302683) (lf 116559910174766) (lf 1302683) (lf 1302683)) (node (lf 1548445) (lf 6125057705276382412822) (lf 1548445) (lf 1548445)) (lf 133056612319460)) (node (node (lf 13624254603) (lf 6715326490739862650896) (lf 13624254603) (lf 13624254603)) (node (lf 15637815463) (lf 747682759690207244) (lf 15637815463) (lf 15637815463)) (node (lf 114912455614661) (lf 135255500439656) (lf 114912455614661) (lf 114912455614661)) (lf 1639370194860736556)) (node (node (lf 26939175837705) (lf 7379517368183718068248) (lf 26939175837705) (lf 26939175837705)) (node (lf 11142328842871013457934) (lf 747687708499165220) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 14027423944) (lf 2023609)) (node (node (lf 17044108140563) (lf 95668115193886) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 127552476479496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 5973401673) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3195245) (lf 2617368583) (lf 2617368583)) (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (node (lf 11953940565910847266820) (lf 96768029491236) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 15906676901)) (node (node (lf 112709673787531) (lf 95667175669776) (lf 112709673787531) (lf 112709673787531)) (node (lf 1044931881714614408) (lf 747682759824424974) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107668971721) (lf 8707655926492527198244) (lf 128107668971721) (lf 128107668971721)) (lf 16040935598)) (node (node (lf 936828446616682632) (lf 116558433779736) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8781505959233624260750) (lf 1044926383417786406) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 64327135043605) (lf 134156258083004)) (node (node (lf 118207768879239) (lf 6641611587432091074604) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015642742935) (lf 7231862344203410636812) (lf 105015642742935) (lf 105015642742935)) (lf 14564270233) (lf 3359023))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 1315106069726666756) (lf 7896161336625625464904) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12027736550504451858438) (lf 130853024677926) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577798375)) (node (node (lf 7527046286980976582794) (lf 7822320286348798918672) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131685) (lf 828747553519894548) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 8560181053094384680996) (lf 1679437) (lf 1679437)) (lf 2007283)) (node (node (lf 29139004465171) (lf 94568469331996) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 1071957876786708536) (lf 12148170899) (lf 12148170899)) (lf 8117540287063797563540) (lf 3547567)) (node (node (lf 13745439023113) (lf 100067101294636) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639157) (lf 108861181181966) (lf 12416639157) (lf 12416639157)) (lf 999920077649821850) (lf 3473723)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (node (lf 119309428007049) (lf 7822239238048180518958) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 6493992585651732906004) (lf 1548349) (lf 1548349)) (lf 876645)) (node (node (lf 13490004101) (lf 83572547584016) (lf 13490004101) (lf 13490004101)) (node (lf 12282290311) (lf 891797947497889800) (lf 12282290311) (lf 12282290311)) (node (lf 48933166964745) (lf 129755660517446) (lf 48933166964745) (lf 48933166964745)) (lf 1925227)) (node (node (lf 711647915559436422) (lf 6715389545532692463640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709976289488486564) (lf 11141341222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8707854109071898132676) (lf 13798700558169410289718)) (node (node (lf 117110136316053) (lf 112160655638556) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 1071984265065775208) (lf 99517816152213) (lf 99517816152213)) (lf 118211661586583) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 10478020865789331144716) (lf 7822239241346715402292) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 105015575691422) (lf 7305649325995941199894) (lf 105015575691422) (lf 105015575691422)) (lf 7047258181)) (node (node (lf 1155085) (lf 7822131135164449013776) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 891797947766325260) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013063) (lf 6789149506826970382372) (lf 119311039013063) (lf 119311039013063)) (lf 130307900154029)) (node (node (lf 10035389090457605734408) (lf 100065759117336) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105015240155303) (lf 891802896575283236) (lf 105015240155303) (lf 105015240155303)) (lf 114912656949392) (lf 2007273)) (node (node (lf 30238650327059) (lf 98966650126366) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 8560226073697495678984) (lf 31339772796967) (lf 31339772796967)) (lf 5973385241) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3260783) (lf 4765048839) (lf 4765048839)) (node (lf 105014031999119) (lf 7822338321638029361206) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 114360215797796) (lf 117111478853765) (lf 117111478853765)) (lf 1892455)) (node (node (lf 95117487743109) (lf 6715425569931664982032) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 891797947900542990) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 7305739405685070168100) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13651122103080490516530)) (node (node (lf 936845489248239752) (lf 7526983236581629083676) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3288702993) (lf 828759098861748272) (lf 3288702993) (lf 3288702993)) (lf 102762974726246480931749908) (lf 3162371)) (node (node (lf 118209782145171) (lf 95669054717996) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 8560027917512914272268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 680011) (lf 3244337))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11611185285) (lf 1671244) (lf 11611185285) (lf 11611185285)) (node (lf 127007083520135) (lf 108863462883376) (lf 127007083520135) (lf 127007083520135)) (lf 16040911047)) (node (node (lf 17043571204107) (lf 112159850332176) (lf 17043571204107) (lf 17043571204107)) (node (lf 26941055082509) (lf 972862741596012564) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 8560262117887677497380) (lf 59928820162573) (lf 59928820162573)) (lf 16443662517)) (node (node (lf 46732801155093) (lf 95667980976156) (lf 46732801155093) (lf 46732801155093)) (node (lf 1089971177462849682) (lf 1044942876092203076) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 9003002018649834291348) (lf 3260681)) (node (node (lf 48929945346057) (lf 109962706092076) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 129751902421006) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 3375425)))) (node (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 7969822186296669536392) (lf 7896107279136445759534) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 9076536755975767752724) (lf 4094074925) (lf 4094074925)) (lf 942187)) (node (node (lf 13490135177) (lf 6715317483540607893520) (lf 13490135177) (lf 13490135177)) (node (lf 127005875364007) (lf 1071941932593037320) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 127557308317776) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091)) (node (node (lf 783713206178758790) (lf 94568200896536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1433647) (lf 13288824902) (lf 1433647) (lf 1433647)) (lf 8707854107422429315212) (lf 16577781943)) (node (node (lf 117110136283269) (lf 7896161312436369653788) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973625493) (lf 1108016360619688046) (lf 101716973625493) (lf 101716973625493)) (lf 9076798002144061571270) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 85837127663780156267462668) (lf 7822320306140008218676) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 21475328048) (lf 9002749780780306956310) (lf 21475328048) (lf 21475328048)) (lf 7852564549)) (node (node (lf 42333143965709) (lf 6715389541134645952528) (lf 42333143965709) (lf 42333143965709)) (node (lf 15637880997) (lf 1062934733606715404) (lf 15637880997) (lf 15637880997)) (node (lf 119310502125705) (lf 8560036937906308562980) (lf 119310502125705) (lf 119310502125705)) (lf 1067481769849749676)) (node (node (lf 97316511015049) (lf 109961363914776) (lf 97316511015049) (lf 97316511015049)) (node (lf 96218744414351) (lf 1071946881670430756) (lf 96218744414351) (lf 96218744414351)) (lf 14430150867) (lf 16443449529)) (node (node (lf 84023517546404981246148614) (lf 109961766567966) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 7969669056758351577100) (lf 65424767508503) (lf 65424767508503)) (lf 14564384981) (lf 3260711))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 999903581552459926) (lf 1490998) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 954875284611965060) (lf 135250937036836) (lf 954875284611965060) (lf 954875284611965060)) (lf 7047274535)) (node (node (lf 112711552868493) (lf 98965710602256) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745468587) (lf 1071941932995690510) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443753096) (lf 9002839860469435924516) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2007157)) (node (node (lf 10134659219) (lf 6420241642551826022428) (lf 10134659219) (lf 10134659219)) (node (lf 11879702673) (lf 972874286937866288) (lf 11879702673) (lf 11879702673)) (lf 121510599237829) (lf 3227907)) (node (node (lf 118209782145159) (lf 98967589650476) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 9076536751577721241612) (lf 1515577) (lf 1515577)) (lf 1810635) (lf 3408183))) (node (node (node (lf 9740205143287027277828) (lf 3506559) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 99517413499013) (lf 1736788) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457260597382) (lf 134152230699056) (lf 126457260597382) (lf 126457260597382)) (lf 9076870068535266164902)) (node (node (lf 81604190059559036492267526) (lf 116557896908816) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 59926403915789) (lf 738675561106538518) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 8781695104366632828964) (lf 114912724082885) (lf 114912724082885)) (lf 2007221)) (node (node (lf 83418980840614172431630340) (lf 98966515908636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987412517) (lf 936857584546742342) (lf 64324987412517) (lf 64324987412517)) (lf 65426915254343) (lf 3195149)) (node (node (lf 48932092846101) (lf 116559775957036) (lf 48932092846101) (lf 48932092846101)) (node (lf 1414163271698956314) (lf 6789140487533087719438) (lf 1414163271698956314) (lf 1414163271698956314)) (lf 14832803997) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p31160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x370e2658dc18066118a6dfc41d087936263d68d6790e2203a63ec5e10bda146263dc005019131de02d80a098eb0d143664c6f8c6e12742264c6b8f021ec2632c3830c72009c1384c638c6e12843434c6187d21ee443887e281e7057c0d140ef81de002c0794bf597ea183a611c5fb08a61462129c2290362094a5fcc7050dea18ba5fbc61117eb10fc5f7c83710721ffa12fc22f04bd2fb62fe86fd0e9d06ae2c4876b0f4d06960d2800d03552fa601e845e97c7004c0088607022d1d763b9875b800e1d743ad46a38d4613b257ec0af0a0203b208ec069023924be30887b78eaa1e5e43b8830861b21bc3cb411d8b3a35e2039c6590d1101c60238049009601140908073025e01c45f78c2718ee319419c811d0cae0c323acc63904dd0c361578c9500020a8c3db8c54823b010c1578c9500020a8415183d118aa326c31c865b0eb101c60978121008e0124022804300e22bf45f18c23184a0ce433e811d090635d4303843304bd01c6097813102420124022804300e20c3463c8bf118ce2fa46c4430d80e204bc039812100920114021892f17d22fb46378677061a11fc2578c6297db010c33e82af1aea36241e88bf517f22fec32d847f0d9a12bc34e8bed1ace2fda5f4cc6117d20cf46374c6186760ce45fc492f97d6318463e83431b1101c6097813100e604840248045000201c463c8bf118ce0ce41578c9f0546196462b87b78c721d6634388450eba1ebc13782ed06c501c60908049008a010c63a80710f6e1d641578d8917e91ede6d18c6a8eb30ce41578bf480e331d43ac807100e604840248045008631ec3db8be9061a047463184af08fa07740e5892e8f6f0484021867d0f6e36266ba867d023a07742414c7b98ea04bc03981210092011463d830d1b1212bc29a4c7b867219f402187b788fe12bc5f687b705462f9a63ac12f0092010c630867d08fe12bc63d8c749b7b164424045678ab6159c2f74d9b8002366a6ddc375082936e638187489b6b12e46c5c671090136161b683d4993300f40d34c979b4e1f92414c87110851d8e3b188290b7531b60af81e68fcf21643f34759825e011c024804500860ed4636875917c6308c61283391ae931b61da812f026201cc024804b008a010c0008c9117de31dc63283390542188c31486570cf219cc1518c99192a315431c87b70d0e3614422875d0f5e09bc17682ff1b6a325a3acc12f026201cc0908049008a010c6dd8c67162e2fa46308759023a046412c800b01660c3463184af08fe11f4311859708c2141c2f7430d808604841868c6f0cee36e424147599b760124021813118ce01145f48da318d604bc630807302420cf4637830d1b1212bc23f8daf0cf631b43ac8c70861b010c6d18c6b024236e424186230c5219ec6388d8b09de13e43db8c6d189a0c3435f4db98086368c635859d1b7231c26ddc3b5025e04c402280431aea36ec63c833917e136ee02183b51aea19f40978049008a36ec6c484af08fd36ee1da80431aea01cc0228c7b06760ce415782a317f22fd43db8be698f719f409780730242010c6d1848318f616746408db99b1613bc2994db7807e00526dac5090d7d365e6cb85ba9b6715242dd4db1896636826d7c5090a6136b66d486869b572b7c2f74da99b4e211241ec655007e11823acc6610c661a6434388430eb220f43888620901720bc4054da790e61eba6d2c593096e11f26d1c4b91b4319c423f4d9f8b2612dc2404d7380760e9c0d347b78cb218dc0008d730d0e0304426826f0ed31da43db4d9d802a02d611980b4866f0cdc19884149b3718dc3438d999ac2113a6b3c4f91acd365e4248d9590b220a26c9c67d068d36066af8ad08f5709dc00a476f8f5618443b7883a8f4736043d14d918d820d2a6c7c64f0d7d363634e86c89b17196c6b34d8997da31d419c8c629b0f19f423f4d85991235d46314d8382be07826c0c879106135fe0cd8189002935f60c28195002909262ff82489af717ec2b74d798cf6120a6bbc67d090535d633e82a0901320243c0c86b0f0135ce32c8d669ae3173c68c479190b21e42428c86b10a135be43988069adb000431d86ad089a21444358808904721e441148278f3a20ca3e5c8750f95209641c88268ed71dac4124d5d845a35726b5c80b105e1ed26b4c69509bd1e8630187a09abb18146ae4d67800218dc6b2c44d1ac71a1c6b0c80710e621126afc22f0466045a6aec42f0495356e33a86c89ab30b7c1a34d578c5618b43644d5587ba103c1a74d5381c6092a6a8c2df0635353e479835713ed353621686bd0e9d352e3fc879d90ea1e723e2c7590f8a0b726a4c275084a0c526a3c16704bd35163fc87db90ea1f6a6a1c36d1a830b7c21284149a7f109c0c78d1e9a7b092c1238427034d34ee1f882209a73065c1114d378ca2118a69ac7ad0da321c43dc46cf8d9e18a4368411b8236003c08e4d33910210ec400c76f100134c63ac883d0c411f4642e87d08f9f21e43e74d2f82be0052130c22f04c134b629f85709a5709ec1684d298fee349e43c87a29a4b21fc3d4c8390f5121de43c88769a47188442188711079348643b88790fed1e8611680e70856092a3b6c41d044e0d4c21f80bd0ffe08f43b687a0849308b40c882489a3f08b41244d1d844e17d420e823a9a3708a41294d19813e088a68bc3e508811a9635284130bdd) (ReplayFast.packedGroup 6 0x21c60248e1c90df1264715486d845a34f2435c65f1da9217e32f8ece90b3198c75b484180ae3a1241fc4951d4520e60228eaa906f0124729482f80a639f2416c0571ce120ae02b8e8c8477089c11d42558452095240ec6031aa508f6113823c847f089c11f4237844e08da11cc2270471094611482509007128476d478d90061e320aec83902b91fd641c88368f3320e43cc47678fea1d9a3f4c7f50fd11e2e3fa878a8ef71fd43bd4765905e1d9240bc82f102d1e0e41787828fbb21bc3ee47c790ea1f1a3b0c8750ec1206e43a881a8bb321e42ec47f190b221b23f7c86b10390b7643982dc8eff21cc3bf475790e21d5a36bc85f0dad188642086208fdb20fc31045d9905617623e3c82d0bb10ffe3f883fe8f1f1fbc1ff47618fda0ffa16ec7c705b905763c7815c800f1d84003475f8ebe001a3abc757000d1d963b280068ecf1d9c0034e81845a3a02735c0511cd5395e02b8e569cd3125c7344dfd8c7a37f26f1c0571bc536960348da49b3f01a46cf4169846205a2122c22d0489091e1168246849b08b4126425d845e0972131c22f04c5096e117825a8b3b19ec2ce4d7580d635d26a6c6011a993bae28584609dd3103c20583d49dcf070400a4ed189423b42772c6371c8f197c766828e863b057c72343198632101418e4ee382d60872770c4b508fd3b162508ec49dbf1d6c4224edd814a040a76dc0291d893b6602f8ed78cee11fa724c65b1d9a38ba414ce4908d91ee632e87b91052383a736c64d1cd9350e2188d42901f0de40d347b98f72203c147846f076a15e40f3478990d61e240804dcd80e60c946e64ed5864a373a769c01302313b460148c631ac23b12767cde71d9b372c3434ecb80160462764c6370cba37fa42ec60310b907a633d81e89d8f20cc40fc875103d3b1631b8e329d8701243438ea11d5d3b060348d769d7f01ac6bb4e0b82c617ba2b4c5691c153af62c08a6a9d77197c73d4eb98cba11b275bce6b0656394275ac65d1c7d3ace09180789d6300f400a4eaf803607f403d4ead8b0211ba755c65f1ca53aa605785ee9d4f18dc32c86849d4b04bc03c4ea38c6a383a700c77b1c021a12750ce010ef53a7e0ad81f3037d16666eb80748b2b16642ca4e9d8ce2121423f44bd80d212f22cec0690b3a120270cc0531c313a6e2fd85709d3319c474bc05f08fd213e439884e8f0b21c43c24e9585f618ec27c8e769d271f4c1ac47c38d8e1f0c3fa885a9cab192472a4e9185f613e40644e558ac639523f5c8790fd60ffa742c5811d093a3e322807e88d71dec3fa881908d53a163358e851d1b0eec72b4e8b842600bc0504e898ce2130423f45778e420f622b9c5730bba15da73cc0571cf13a1e39085a49d0b39142374e838206388c4094e818bfe091a73fc5e90bca167a3e9c7d30f711e4e43887929cfb185473dc3bb051d39b601c8e6c9cf3386c7228de69cc7012c731807a9cef1a643564e7587460692710c15b037d12f633884bd1c4139ce18f81189ce30f0c7168e571c8b391440b4e6f8c8a00e42598e6d8a2611822cac5950bdd36f633784bd1b7939ae331846c9cd3012c70d486990e221a2733c0ab027604626f3c6691bcd01fe34e86be80fb01f4000807e9ccb007c2274e638ef61fd440c8de29cc31a743664c6d841231b272fc66d0d9939763ce87a49ba30b9c20a48079ba2201a72dc01f0a95396633884bd08fd395601e8e549caf19ac1474e558992118a6ecc1f50776376403e4e5386460a32728c8171c8a0a32727c03501e5386e333857f08dd213642687c298c30eec1c38c611c35393600486510ac2118a725c563034539266b788109c8f0e8c0d34e45905e1f02721c30f0a2603b2720c6330d0d38fe3bd87f5103211b271ecd6710853706192828c8a9718fc2a5844e8e9b1d3420a45a7896a37022d2c5a50bc6169a71dc06b1b0d38e62e08e378a7e168a71ac6d90ca218ba719c54d089d38c632885611b8538be1e18e1a909b1fd4426868297a7007400c8bd29c5b199c2c2846e9c57383c025884b0ef301ec1edc82f0ef10f661ec840907b538a601681391bed389e1de828f1b961a22712c7bd1c4721ac3c44e218b26120270fc00d0012078270ec28d1bae01ea70dc65f00a60a3a70cc15b03e20eec14781bf0f7e1e5642c87949c2f019423f43b384f6067c1d7c3b308060eba70ac1cb0c0e168a709c1910bfe15c20f4c59108f507960f4801103c938460af81a090bb004c0698d3c8f9b21743e64e0f8cba1a1a706c6550509382e2ae85ee9c1302ac0744e07886610d41504e0588620f4a701c15f03c538063fa884c9bff37cc3434dfd80460bfc1374dfb833a0eb26fcc0ab023137de05580ec9a8f08bc6a385ee9beb06246fa47f387fe200c3f9487d878e21f43f0c86f0fc137d62ff8d1e9be7210c6b3846c849708b41254df1857a1d226f7c0ab01d537b6119822d01d537ae2a086dc90c721cc4314de98156045a6e4c04b1b91379e1de828e9bcb0c7c3664de38cd611b2375c05708dd09ce32082730dd637863d9886590b221926efc36d0829377620384130629376e33c862e9bb30a3c6ebc6d10ee12e8e0998135174537562ac8dc29ba701e43d7c7af1ba321cc3b94847908e1f5e43587d69b9f1a146e6c28d1b971b4442147d390e21f4a6e4c46d1b8f01e46e2c80f10e21dc2410c86f1041)) (q (ReplayFast.packedGroup 6 0x566626804f02b2339431b885f023a33ea0acc65f009e314c31b8ee51da2217c1da81e702be047460f41018586126c045809f090a315c0b387e7179a05643c481011976387465c478997a22f245e78de30c6e359c3c3c8431c1d0406052804f1882040467180250f0d0566242809f0fce022c04e8097099622540ac81ff0f122f445e48bbd02be16747224789824e02945ea8cbb182a014432e846d1c06204c127878897ab040462a4bcd99ae32dc0808bcc912b33b465e810117a91f9e6778cbf02022f5a0acc15917a22f240288e790cba378c42c8bdf1ace2f6c33a8843107e39045ee8bd90f7f1a7471a4159824e2254607804f188204040ac815f03ce0ed4723828f0c6a1efc67987e70ad6203c1f44c0f997601442bf865d08da33146b388430e4a20fc6614159814a013c62081011836008460783b5077a079c67a81590eca212c34386350e4a33ca607c0211882013c0528127051e1eec3ad815903c6093c77b4101809e02940938de31c8a204c1da8e2303ca093c08041678586126c045809f013a025c62b84bf096a059a49ccd6f108a318a3c3cecf100a1b443ab828f02b216761da81e682cf059c3c3815f0b3a380a3c3cc0f18a207fc62c41679df6059c0f1859d83ce0054219811d04c23ba42f280b482cf05640af816718a6167460a8bbd183a013c05280251e09167662980290b3a32f45ea8cf7009e3a122cecc530a9a224c2b785fb1e02223a24dc93909361e1c2ce8d9c92733a3415a859d09361e1c74689391ce13bb631a86869d9f00947764e7180ba21e461b80511ce1367649c8be494d718fc2274939927229ac0da81b314a236744de4ebd836a11ba39ac5810e6a3012746ceff0f0e3b3c77f87870b3a0b0c7844e85814a3c12715c63710d51d7e3af810298bb00cc32484608f0f3a341648c511dfe3a3462e87869883197c3358cee91cf222c0d988e698430c8c7154105825a04123c3cc571dfe3a1224dcbe718823bfc3c3849b0b3a3af410b821303da0ad462a80511842303c6288c4d02b60eec6f188150f2a06fc2c2873118bd3af60168c551e16014462b82ad18b6313c32e812d08da204c6b387ef108614ac777868509de3af46294f0b842e3c2662a8c2118a234f46264ebd8c621182738c8731875310677f878718813676219825a9a7b0eec7224c1999aa306466d8ed119b12eee1b781688f0f315c7848eff0f0e084c7428c568f0f126c01687871d1a19242e684628f0f3bfc2ce8c57043a0b2469e449b8b3a315c738849b0426085c7848eff0f0e2eec6008be517c22ffc6018d9d180e1cf460483af070e153c2e68a3e9b3b015475e47879782315c2ce8e710936084c7848efb1dfe314c61080a5004a13d40268a6b11da02340408d9d137a06e462a87570ece201440c87869e0b3c147764f099dfe31542438c528ebf388c3af4f078bf615bc2f485189d7b0094776865d1051387632e8051004a20a4776449b9dfe315c738849b188316746108c551d7a3162619cc3b186630d46208c2f0c6e013c42f449b9c3a017c6c5849b19ca127467b4d9d84ba178c6ce468b90861a2634586150d113b6e0ad8021014a1d6a738cc571df63b6c7384f038ad634da77fc05f08f93b6e0438e8d0066192423185cd1db5367612d825d0812102c2f281691b393b6e7468c571b163a12746cc571db6017c7464efd89d202d276acb370bdd35562188d54979713d42264787889a1854236459d9daa0ad4163859d011e016c0068efd03ce0ed477f8d8b005e00b462b87871c8a2f2c5fe478798062f4409387869dfb3bfc2ce802d1dfa315a77fc05b1daa362c2ce802f0066003462b8e1d041e078c0f3843304c2178c2ed85d10e7a15d276aceff00b6167400681e703c610cc62b8033005a3b547814f058eae2012781cc5704c2176c2f2851914ce314c780c4f517813bfe62b859d006600b476a8efd811a23b477dcbe7024e2f0276ac05b1da92f2e476812d024e2f2c1568bc89ac335847774ef99b963bba76ac47d1daa33bc24e8ce29def013c0808e230f7a0a3c72b865f19dd126e253849b19cd16762ce8ef70592314277bcc570b3a3bdc77c4d999dde18dc0148d989df3016c23e8efb0142048477c8efd05622ffc66d8cd700a2197423688131ace1fbc421852b0d0a3bbc277863108c2335277ec47d1d9d3bee1068c509df30b0c6284ef780b63b6e76d8c569d57013c7554ef18cbe0a32777c6370d09389633b8480820b013c191828d1c4a04122cec05b18ae11f42ce8c5d1de139166f18e451cad31761ef8c5718aa3bbc2438c531c6239541d78c5d181e0e1c5254ef19de2315a77ac2f11de70df43b04ef18b3a016c23e8e851ddf0b1c15a8ece9ddb13d4637459d8b3a016c76dc47d1d193b56248848719cd3b3e5f38c55189a313c75bc0511c4d39467288de29d471934230459d8b3a2f9c62d8c551aa70144439c65d1aa5167602d859d10f22f9c62d8c4d18be013c43947879992300c65d8c1b17a20c8c0278021014a040c3c38e230f7a0a241da81e702b21d6a746cc5b09223152742cc59091e315273ec0cb002939c604c88ec9c57040c712828c9a7b34f4676849119ed389e6f1866b0646394270ece1d19da121c6724e1d8936123c6714d5388da359c42186889a7b129c2478cee90f319f4240487581f61d6a439c65f1c4d) (ReplayFast.packedGroup 6 0xdda680c0350ad6005423280d30351117e01c845e99ff04a46e44cfd803607ec4374cfb8b36120a67cc639186533de32a803f08c933d6605807c99e701e4605c3db181533c63b087f9087933be32e8499003a33b631c8cda99d700646e44ce9803e01ea673c6390cb236b46194ce5803201147594ce382be0e7c0d34ce18b2612c443c4cdf807e118a66ec0190cb204c466dce0100f116362c7858d0bdd05fe0bf827099b30ce47334cd7840201f266ac4af1991334e32c8dfe99a3190c7194ccf8c86113413784ef05da37da666c649098a3322665c03d1e05332601c8eea998f19046194cc58c9230fa661c6651b81330617b80c8997f01ac6d84cbd8cca20da64bc385192d32ee0348da0997313bc65bc643089931363388c4c98a7199400c812318a5325e32082709797190c5e54c778cc600640988dc898b70db41eb4791992e0fa20bfc79102fd300e2a68c0298b319941464c558cca01240958c538656314603c8dd70519313625c8e169883050c08c4c3f8966118261ec0451cd6371403b4c3b89221a1261cc7ef0a5530de1078c76986b121c75b4bdb80b204e40558bda9867008c17b826e986300a4617c38304e130860298e7a983f164c77f4c158056122c60a8270983b2f9c4224c1b86da10c41eb484786b2211c344451b81be146a60cc1971a59305e0e28168982b369c4228e0e981f19f47704c0b90961a22604c02b0c8638cc1c18c07901a1da41384c058e0615ca601c64304de35ac22741af835e1d5a458c8f1111a06cc458476397a216043b188149803197c5ffcc6517fb18e46d64be79b4e09c25f2c4ef0a611e463c887b297c3063c5efc4270c06347a407c02b0c721a144228d6f1b4e113413784ef05da38a23f3c02b089e09c42a4880e8fbf197c3f343c78ec21f7c1e3452180923aba28dc51b0bbe14822cec6d117b6395c009859c97bb19ac02b83251ca12f6e33580570da239cc1464bd9868619e41504bd79ac23b3a5eac65d1be506f60ad81f103792f4602a8eac820304045f340ad86121a840564bcf80a239ac1938e82979b057c64c4bc986da0ea25dec3751bd5239e173862e90e715ac232449b864e233a080c10109360ad462d449b91ce014424d848510e51a2e6b3868a815b02b417548e798aa040402e8d76901318ec052802505f60324404844c912b13cc637485f9aae1c8a409c79d1a391e26202824a8e4f1934232410580a63aea080c49b0d2a126c62b81010e4e041239ac16107b904162428c07197e333475b8cef096a339c25f8cf7059a027c04e873518760414334872f1a050416096804f1ca6041461087bb000635bc2a58d010f121ca4681478987860fcc47347358116027c3c48c07197e33341668105049e0fcc0f2472782020b3424d8727090a217c4098bfd1806014c32f882d0d12302c4218d670e6a11ba409c04d102621cc65d481382b23324416872f1025217e24284b510be2ff460086371c921cbc605485f989a056466386371c921cbc669472782021c9c24d4813809e33d47138cd28fcf3be47554727859a12143f3881317fa300c39386889027204c6a98cba9027197c0ac8cc91bc6359c42186871c8218d4667874b19a11f9e045809f012e121425f84b50fce2f945fe8c051802197c31b8ed117c2057c63683b507d6391c0d385491b351f9e626815919961f9c663415982b23aaa3f3c65f009e18dc6318ed11c8e210c1da86d11d5630c46368c168203040462d47898cae120a080c1010586126c242878917fa2ffc029865f1d760eec3e088171c8e121431a86371812300471884b5180a3ab460147898202126c62682c30f121f9c1618cd50c6e197c04584850d0e39244218ce11ace378c6bc8cd68fcf197c026809f090a3aec1dd87c10da2205c4218de30fce204c25f8ee519c51f9e0d681f918c61f9c1ec8ceb0b0624d2409cee519c91f9e34386350c6e1c9467447898586121425a84cb0f12335c66c882d1bc633846b38843107e1c9466f47898cbe0eec3c4410182022f9a393c84302cf359c6f141598da21a2a080c49b090a040461d8c2f0cbe056461b8de31ace210c0b38eef1869059e24284cb187220fc7208c3f0e9630f20acc2c30116121425a8d7918650406161849b0116027c2428c57020205643f384d5102633bc65f8cdb19ce01446f188591c8a204467f83b5077a35bc0f38d0302be307401481670a9e1c9c6804813902632ec65c80511d91204e620881319ae33546f18d6710863bba409c04f1026379c62a8de31ace210c34386350c6e33a43938cea90271f0436888171086378c7778ce28fcf0564080849b18b60b0c045809f013a025c24287e719ae32dc32e8de31c8a359c1da884303ce004c7218e4119b91f9e26584850fce32ec65e80510cba11b46b38843107e3904661874b19811f9e265808b013e027404b848518821f9c6768de31c8a359c1da884303ce004c7218e4119f11f9e045809f090a1e241da87e703cd1e260278e47051e1e2431a87c1102e378c3a58cf28fcf027404b84850026390c3c483bd18aa378c6b388431c8220fc68387251a091e260278e47051e18cc3e08cf1102e378a0acc2c30936022c04f8485097e12d40ac8cb719b6335402786370f12057c0f383b51c8d1e2666d865f183105660ac8c5a82cf112c22784ef09e618c467e830f00fd))) (q (q (ReplayFast.packedGroup 6 0x35b45608e9116f135b6023804b1ada0d6417d8ab5154e2adc31d88750cfa113455d8d9f1f352cf6023804b046608c46db822f03da2cf46b681e303c23e041e48af303f62da27c0c0471ada0a947c0859303f6080457b4d6d8d322aa46b68b049f031a645598b671adb0bec27c8d6c967b2bec0fd82a516dd214e02584851b7a2cf44298b849b7b12144298ab6967b0bec1ac87d5109e3a545b888538cfa385a362c0170bda179c2f085eb157e2ab459f812f0d8a0d643ea87d9109e0f6c74a8b35007a2ba44e7807100ea12140258852939f08c411781ed03f607bc5998aff0d4b0f240f0445188a21a9458a48539c2e3b52362c6570cfa19cc59b8b3b009618cc24c8cda8d4b1a942288b29157e37f43d887d713a608cc117811f15951a96429840708260c6c7c4845116522afc2f085e70bda17ac3528017155a2a1431e826f0f5a1b443628aaf0da7012466146c58d322ab431e801704de1ec442886ad1b4e21143da83db0f5a1e4c2038411167a2af433982b315661b147cd89cf1a621b4c317864715860eac1c289e2939f19843318ac5156e36f46268abb154a080477b46c595662ab42038411007a192455383a90c5e0e0c36989cf0d8a34c259ec6590d0a12142528499095a2ad455b8abb007a338443c8d75154e2aa42bc83b5008e07bc7104853955617842f68f890066147c2038413063611445948699157e08cc11788530c7a37f43d888510fae3a543568f9b13a63e5456a49d3864e04941ac4853806608cc1178b3509f2274c193808f022a2b323e9c11f1b551f0e0ba891888a32ca42f085ed046608c46db851f1f12101c209831b007600c411982311b6e005c13d87c305f6114454a8af1025e214c5a383250cca01241ac87d30519214e11982311b6e0a941548b6716ee07ec32c88531c823a840384853881a10442428499095612b45b88b7316ea35d443c867d1b3e16441eb445185f608b427c863b1d2a274c4b389dd10a60c94405844d08a205ec5758a890552129457c47c38d3200c411982311b6e2ad4542863b0f862abc1548abd0cb23e023e1c3250cca01243e1828c957f2cf47c38abe967b0bdc17d8b3c9f4b3e94193832316a13e962f685e70bc217ac56783251b553e8e119822f023d3e865a3832315a931d6209840d18e93e7e119822f023e357c18f812118a13e766eb80789f373e6c27b84f315693e6e55c84f916e53e6630d86829f2f05046af4f95828204527c9c04b0cba3e4631b8cda9f1f36b43ac4f8d8bc2101c39b874e9f17369c42286829f1308c411980149f0f0be45564f85846608c432c8f8100293e0e0908d5e9f0308cc1188db7156a005c018803b150a2a9c252868510960f6c7bf81fb054a2aca7bfc233045e01f477b8121022e2a927bec0c304793dee0cb83f7043d1f86326864b0ad90f161e2843d0fc21fea7bcc5ff016617ba7bbc5f51e3530160cf8c049eeb357401a8f429ee707540ed80149eab089c2fa87c69a470e9c7aa470785ca0d2a37bc6f70e0e18ba355c6ab0d52348a7b8c4330c0e077412f4d138bea344a7b7c4330392096a7b6c607039609727b5c6070396097a7b4c43303b2096a7b3c5f51a26209c3074f658bea344c7b1c8270c21135623984d49ec3038c1264f5f8bd217942d14f5d84aa3d2e3d1860e9a2b17047a54d13884602f411e4bb79a262edc2468d149eb702dc07a81529a47348c3424f5986be05527a1c6051e850d361fe835f06993d5e0c783ae9e9f106c1a98f4e9eab194c1424f538c0a34fa1a6c29305950d261a6840b06913d460c88e809e77109c79d4f4f85b20c127a6c29107b13d2e0c8856e9e930a4477483469e8f073c1104f4581ba35727a1c42f1a3d3d0606e82469e7f151c0b44f3d81f223b279dc18f0489360e1e480671b05364607a8d909e73194c327874e9e6f10bc1244825853a38122c4c8250b113cd60d68ee29e67035c06680149e6319342314f2f8e1a06b41ec4f2d81be055a795c1970ae13ca62a181689e4f09d41d54f258a7e168206dc0db1ab93c8e0cb83ac9e43018c00a4f1f81be0c6a42fc67510bd3c763a98d2504a93c6e0b9823a9e33067468f4f178e2a1d4a78ac10f06952096412887e9e2719ec74b4f118ada3c3e01e8ea29e1b06b438683d69e170a441a24f09940629dc061899c9e0b01a423e4f038092125c335807b1b8a11ba780c64318653bee1038e029df3325c1c287909def011409480749dd707ec61887af00f934be0308d2e9dcb04d403e4ebb8cd60a32759cc33025e374a756c3db00f93a360b083769d0b0a1407381a49d07018c5ec45658aca35ca73dc639003a1dcc3b88da70da21d641388ef1083e0b641974e79803a04bc6e98cf88fa32f641a181dd023d1e3e100807180f601c403e432f8cbe0124778828f06ce0cbc3e8878e9ce318e43424e5182423722724c0651dad391600d8eaf100e3b12535c54f14d538d632a84c31991389e1ed8e239096387632f86869bff197c6314de7806a39f40d44dc1814a0a246cec0ff1b3706dc3ad43298c72007432f80450ee61dc46d386d10eb209c441c8ef1051e0d9c20f83290fd61f2418248758036128c71941bd8ee21e4c36887730776056c1448875037935e625586889aef0e0c1354cdf8caa337a6a9c641071601d4683c7af04e11f9e32187e69a0b05540774d038db6) (ReplayFast.packedGroup 6 0x21143444005800a2c72352c0c509b619dc6c64005963203142098231080e08b41198db7062a00145568639003a1a24422884b1b4e0f6c1388f7f06f207b40fb81fd15522a9c33dc03d1c21001632686a50cf60012352c12f046608c46db8c0b0d491f46284807e8d4b0064118822f00e201e40f6820103ee01245998aff0d4a2cba33dc63919f236a47d74005825e006417b8cf91cf2339c3d887b5000a012c024878107b6032427786bf0cf61a745c2478f958a2d0c73c8ce7009201145cf8b5510122b8a020cb190082031233dc7d10cee19ec5cf43cb809611ba020c0410ee60f6c6b7884b173a318a020ced1003e1e3c31b80411ade21147538c631f5e383c32b865f16221f4455b8b8517122d2467283cb1d062b5a3e8c5ab0bce17ac119848316362d542d18b9f158a1f446728ae2963704746c68ac11f6a2c3a588cd8d16dd010600f86370886200c227854b0a922c6c7df812f00e201e40f68041009208b45a98e7515d501067df807103ee07b41188233054a2c440208014962308b41178b109f7f08b45538ac3074606940f6820900f6011c5544b119b0606941d18b109f7708c4116803b03453b463c78a8515263b4432f8a91054a2a3c67c87b510162e72768c0250c6e08c411686871da221145448d6f1b4e113c2a58f010a922a8454783a3007606a23c7c637046208b43c786871da221144258d6f1b4e0f6c7dd8a8515120094780844f0a962a3c2a48aa100763ef61d381a88f1f195c32c8fbd0ee636343c74fbd9ade2e727ddc01f040201c47bf478f953e2b0400f878e973b196432b8b9d1b1a2a7a5cece5b0e9636345ce4fb98d3a376a7dbc64d1f4d3ed60fb80709f6708c4117859303c53ec631b863916b200fc5984faf8cb61a1a7d6c27f06293eae32684c31f4f14242304f9b80963e36100807a9f0f0d1c08f4f8384ee1afa74ac6fd0ae12cf63d7807493fb3e1c6fe40c5818a2c623ecc13309ea230a062c0c5164d1f0e25b8ed688a3011c0f78074822f101c116841112ce27ec0bd87c313ba0fdc1d440c59f12101c209831b0bda17842f58117018a114417d87d913fa00cc017851f0ade3e0c0488f8d167a2dd474a8b731f3604cc4614e9589a612ec5bb8e9516e11f0e3e189669f1b0bec27c89fb11863e9c0928133158e3e5c57a4f838bd61784019802f0ade17b428f845105f63e3427c89fb1f4e2bdc7c18ed715e53e9e2a68b229f1b00cc58e4e958c7a197424a8e949f0b029409280c89f0717b42f084430912147c4f84e959b5a37f24fec0c515191f66203841306363e2408b80c5151a11440198b1d0bc217b4019851f005e0bec27c89fd1d2a2bd409987d89d2b13e42f085ed0a3e134476b89f115e6122c57c873d1d2927f655f84d11dae27c44fe8ec5963e122c5924abf811e230c0998b2093fb00cc018802f0e7a08b44b384070bc210442f583b10aea27740bd89fa88a3005c5428033006200bc55a8abf155a2a9c4fe8abd0e6e2a9c5568ab5080e178420885eb15860ec42ba845093fb18ec3ac87b51b4e202c42288951d8a2ae455d84d11dae2adc3eac48b1c1d1b162428688818b2aac08b8f89002e101c209831b025e3e347c187d5009603140b68add1f460c7c1a18b4f0cd60a347cf87bb091a369c5bb8dfd007e2cea0b6c04b0c66126432e8cda818b012c09782fb002e02944fe86c516ee00fc01e8b3b15f237f43d687b10f6a1d5c3c083db018a05b403a46c5825e123436249fd8c66126432e8e0119c91f5600b8f85025e0bec5c18fa70ee61eec3ea8359063e27f401e8af31f462b5c7558ef7169207bc0fd867905422c1c7d4c3c916d127f62f685e10a3e27f45b84fa78c6617b411885e70bc217ac1198d6f1b4e37f476a8db716e213e4252844c9f0b0bec2f685e1046608bc33b847f090a12bc28f8f851f52047c1a189fd16ee3e9c5a34fa985f62b544fec4f913f93e1609786c516ee302c6724f839f1a04bc17d806f1f12005c2038413063617b42f0851d1f0a13dc7cd8b8d007e315c67c87ad0f621ed43eb83db06b20c7c7d1815115b201147c18ef69f0b17b42f0851d025e0bec037840708260c6c7c24fa78092197c7cf4f95890a12ac7248b829f0f1ed41ed80709f0b055c4614f83802e08b4461889b09ee3e6c05d803d0eae05b457a4f819f022dfc2548b809f03124c24b8b8a9d2b1784203874e9adb1134429c80700f12026119822f0686047a362c4f9101111462a7838b13c1045e209840d08a20d2c18f8f89080e0c6c119822f0d8a045c00b88531ada2a140198031156a2afc556863b06b209bc6decda70fa935b617d83590faa213c6d38e951bfa2cf659e803f00662a3a59eca9500622cd2429c5ed0bc22b0454f82fb0066147c5bc84f90fb3023c46146c588261034228834706960c7c7c480170fb22afc362863d04de1ec43eb8359082610347c1834a8fb3104c2068451068e0d2c7c48233045e1f6408bc121022d1f6601d8233046236dc18f8017045e214c59e8d6d1b7a0bec1ac87d50fb2213c1ed8e9500ea2bc40f681ef03f62c145b38e918792387a6decab5091a36f26b6c233046236dc03c87730eea35bc3eb835905f62ad4553863b10ea29ac55d8ac31f0a1cf455e4b3d863e2b045bc82fb05522e5c252884690a708cc1188db7000a214c59e807d0ee61dd46b7877f0fae)) (q (ReplayFast.packedGroup 6 0xaa41a382bf05522a44192874b15262a542f085eb15423e2401d827b151215d42a78387141d09ce1f783ac81772a7c3228a8f150e13bc35f8697017619145478a8709de1afc34b864305ee009420384111e021eb41598a930e960a2c55083ab1a620e143318273152e111425c89da85171d2c55086d50e562a8a05dca8f0c860bdc54f8413044a08b42068a91068e0c943328f0112be1eb416580bb0da234c41ef87c505160dac20e8cf0950f190c619864305ee00943d887b50f02202c7c2844d150e313454b874109122a6a631cc63092e12345ba4c6396e2128c5c04bd3803a006455647d1890a123476b8b828ccf00ec6914041800a010459245918096371c73443cb8af20f2a0d7c6671b9101063368d8d0189001606284130462101c1198005008206bc2c88db7062a1e3a2c8c4851dae164425684a509323e0a2c8ca9709162a520d7c0c500821a740028485163208c420885eb04662a2c3268db7035e2a145478a9905ee008c67c8491094e1ec454b8a9b0f0219dc7248e25150e16447c284ef0c5e117437a86dc835f101c2098233046200145458db7062a01042428b19045e12b425584991f822e2c55c8bd318ae2dfc17b8cf91c9238943d687b502a22b642c983db115202940228b09035e3bda020c005046208cc02087d11b6e2a2e54584a509562dca545ca99093a2a523e8c041000a2c64119822f0fa22a1454f8a8f15320bdc67c81330f621f5c4e98359150e0c7c0ab81148fa308c411984ad094a12ac24c8fc116e62e2c55c8bd3171e315c5bf82f719f21ec43da87d707b60d641928b4b19c20054584803d08a22bd2020c005090a2c6406280410fa212b4252849915162aec5568ab5156e007432685091e1e11743188aa70ac2318c5528ac3008a354c0f681ef1f8d2a2e35286811b0d1a962f685e70bc217ac76a86a517091f460208b19150a2a7c54786a58cb218e47c58cf8808300142428231046636dc0208a85153e2a5432c848b09422a5c54d8631150e08cc118801500762a240528db7152a009431b8da5151601340ad8edf0d05010611982311b6e121458c84a509322ad45b88015008218c6209840d046608bc08f8d931c2d010601d8af1025e00645bc8413045a10341a58ad5014a0114193897704f628440b781730eb61dcc03a40059632001454686310fa2006409786a500823f4c67340418d4a2a3400280411646104c2068233045e12dc73a847f0cfa0d1c08f814c9f6b2b7c57d8b0f1072056c0f78b51037e0ed41504fa997263a9c5ba4f93808a011c56d8d9f1591339e0978019046608c46db822f170a2dc47538637108a212c6b783db089e01c403c854903da01240238fbb16922c1c57981e103f63ea2352c005008218c46738a8d16321f440978019018a1a943e18d8d0cae19e45a480491f3e01e456b87710da220e2352c0050c62339c11982311b6e1a045c086a51dad3e0e5ba87c316e1339e5468b19000a18c43e8812f003208cc1188db7009601e41ed884b19ce2dd470786350e722dea673ca8d1632001431887d1025e00647c94b9f87b6212c77747d195762c640628b9f1f891e3e32687d08c63010458c8a8d000a1a04062878f003204bc3188ce71f063f3c59c4f83896e361e6c382ce8c6319740258cef00f22ce41ed884b0d0a3bbc3188635166a2d047bfc4c30a12158422e478f96322aec5568639003a1e3c7da8b9f8242357c631478f96321f0c5608e750cb204843428ea11efd010658c8a8d000a03147e08b9f15763f0c7e28aad0c7200747bf83db10961a1432b865b00821e3a5cfcb19151a3f247e885ed0bc208cc1188fc91b6e1464062864f002a2e7c34e8f82973f17b42f0823304623f246db851916322a347e080050d022e7c7e58b7509be13d45344fcb96322a347e08fcb1f913f667d98b04973f08cc1188db717162e7c5b94fc996322a347e080051fae339c58a8fc91f9d3f5e00c8fd299cf1a042f685e70bc217ac76a8e7919ce01240228047170a2d2456b8b0717b23f561e482d49fa300647e086810bda08c42f082331b6e146426c8fd116e23f4e32e8dc89fa300647e88f9316fd3f4600c8231045a08cc76784f517ae20344c5865d0ef6005413d8071007628ec0b98af29f9f39e46738049008a2e4c5a6880915b53f3605c87569f973f2411882331b6e005401d8b9f16f22bc40398019108a212c6b783db00e211440f68fb31f952e7e00c8b9f108a212c6b783db1f9a3b3c038845103da3ecc5844b9f9d4e3bbc32b865b00822e7a7e6c231046636dc00a803b15ea3b3c5784fcb846208cc57f8b091b6e3b3c5824fc980320bdc67c8e790f621ed402280470fae0f6c1ac8071063e07b47d98fa315913dfe7bf807903da011c7e34fc59f8608c4119864f1b6e005455a801700762a9c7e28f7f08a207b47e3cfb315513f163b983db1ade212c5358ea71dde2b0c560865b0cbe1a745628aaf0db2376a7e1c23104662adc7da865d009636dc55a801f1f213f0609a812f15713efe0978aaa9f6b2ab455b8cef809633ba768c07900962c7a73acd5f096e2c642098407081a10441a58c6311963e9433e82a110f2367c2c883d7054a0c541a988c098c704a40978aa4973b015c4354b1b814a04945e74b118cea3632020c5910905001658c8231046601040028a85152a36dc5478cf91b4e) (ReplayFast.packedGroup 6 0x3b1458e411789122e4205dc0050176153c08b8ab90bda178428c8b19082608c4203823305620a9c18a88c3002a315c5b58407045a1044017808f15ea0ea455f838312c202fc45e41178bda178400280bb0a9e146458c84130462101c116841104662aac09982b505620a9c18a8015005e023c04b8093075222843ec849d022e2bc444d888502e622f23eccb7716760bdc3ec4a939ad61132548cbfd19f12a3e248849d16e1230e55c82f718ad045e08b8ab4817702ec4618d5e951312d472448c391860012475c5ed0bce17842f58ab705ee3b52461c08f1f1102ee20980bb1642001458c80c5081a0d1447588c31f4a28ec5428a8719f21ed4405854f1d9e3e82543cadd06462d3a542cb2f06462b3251dc69d1cbd262e5978eab1675230e5908b1911d604cc2068413068a230c00248eb881a104c1a28b21000a2c645578aa5025a0c8c461c2310466233c0478014914323ac45080c31181153e118823300660052225c413081a153a08bc2f7166902ee1198231000a01060188014800b2c64209840d046608bc05d811715323f040208b8f000a0d1c5a5811f064a05c60a888ce800b02ec08b8a9916462dfc025844b16323f0455c800502e208c411988c318ae0bdc1598b6b14760054025898b007a12345b94a3b96d62bd454f89f5967a35da4c5c2f700f23acc3b986431b4e2dcc6bb8aa091872c6405d800516460aa40b847d38cd6372208bc7d3022e112e118823317a636dc1b541178fa62c8c08b8ab709262c6405d8fc1018a372432b86631b1a2b0208bc7d3022e13bc58c800501762c8c0b880c509ea230c5b8849308962c8c08b84f511861f4c5b88493080e104c18a80bb164608c41168233133a29b400a84d7007609fc5788a4b0b9e05cc4a649658d3a19b436448c3822e13bc2098231080e08b41198db7062a3c223e9c117046208cc54284f5152a36dc5478015007a1f4c54441179632001405d8b2302e217b411885e10466045c4618a8f1b6e146454b8233046236dc54a848714ce1d0426b48c3880e104c1328315022e2a1458c82f701761f4c5448231046627e47588c7c8fa7101c2098265062a2a1458c82f702662c8c00280bb02e21034119822f02d61f4c4628a931f0e05423e9c2651632031400280bb164605c4322869d15221eae3a182ca822f2c6400280bb164605c408b87411f01045e58c80bb1f822c8c08b8ab7009608c411987ab155a36dc1b58ab500f21dcc6b78a3a8f57012c00e875b80f230e43ba41179632001405d8b2302e203142f68413080e178400c875b04ca2a1c18a81170a322dc4225ce8f18ee2de208bc0bb08962c643ad84070826099418a8fc1164608b43e9896711863e244f88151007a115c4fd81170f562bca3e9c23104660054203841304ca0c5458c801901763f04591822d007a115422d88c112ca27d40a887ab15e605d40bd807d0f5e09aa3d5c019046608bc0258c771d6601e430a87731b4e09ac08f8f9f02f62bac57d829117b11d6e58c80bb000a2c8c0b880c50bda179c2f085eb0eb63b5402580191f82191463b8079167e1dc434e8d6719e11d6e2258019163202ec7e080c5000a2c8c0b885ed046217841198db70a321eac1548b49009201e43b987710efe1b447c28cc30eb51eae02585ed0176178411982311b6e1464225801916323f040028b2302e2031403c8c770ee61dfc7c2875b855208c4119875b0f563a3a3adc5ed0826179c20685e10bd608cc11783470fa5112e22587711ace1b443b98b1905ee02ec7e080c5000a2c8c0b886450eb6262c63b8a9d167e1a74678ca911bc62cba548c4110bd62a446ed4a9d98ee35bc17680190bda08c42f082331b6e14647478b79147733c4226498b85ee0bb42f682310bc208cc59b8db70a323a3c5c28cc305522d223adcb1901760014591875b02e1112e58c82f701760014591817108961d6e025804916920aa459b444b9632006405d8fc100f105c62f68231045a17841198abd153a2e345c180191f82124c0258d2314760bdc59d8db70a3213645bb898b0172005401d8af902e21dcc03c41719ade1d6c0b8844a94772af454e8b8d17063f04691804b092600642f68231045a17841198d93167636dc28c84d916ee262c4f88015007609fc57c8a3b02e605ec03b88070895364e691804b09260064119822f18ee01e47598b970ee618543bf8f8515ba3e7c08f8343169d348e0258493003208c411984f516ee36dc59d8eb319e318546e44b23800a2c8c5924a87893e2a1a673c6ef0db931ae6358b75093e2e2a635c4a309522dca591c6951b412bde5b3820116e92bbe57b820115dd2a4e544840708220acc54983a90706278a551c0791bae330a550c03d15e92a7e57a81fb16d52a6e5a5849f168d1666024859919852a46377872b0db92a1e7808d6b179502ee00280bb1649283e118822d00760e7c10a81a092bf2abc5a88b4916362b3a05dc407082602ec18a823104661eaa2a7c3471f450dae00c801f156902ee0628b1906d602ec7df8041018a0dac05d86951632104c206895f068e0d2c1548bd30e821cac2a7495f9f462c640a687c591aa1a5e1a988c88b23198c6e4454f989a318c6a78121165a2c7c2c88b2286d719142f085eb0a121314787845d0e823a5205dcb190082031405d8a84851731ac06440bb952a2a7c209840d0176)))) (q (q (q (ReplayFast.packedGroup 6 0xa6e002806d00c620b45938aa10d4a283c03080430082197c54b801915622adc554829b15822e746ec863515661ca45614a978cbe0014021804100f21dc43688ef1152e0c946e48b5a952f197c0208dc91709283e002804300822d8455e8b4f172e006455146a5800a00243528a0f1f2e2e0a507c499163520b6550800500122c9c507882d0d4a3e5458d8b82905b01b4593869d000a01840318aa1008601044168a97156e2d24583801900f21dc43688ef11c5e0c7c33a8b88952f01040028043154201b40318061164e1a744168fd7155520b65c18abd169e2c3400c866b105a01e45cd87711d6219d2507cb270d3a0014036806100c62a8459e8a0f152e2e0c5a78b0d105a19d45cd4a97954201b459e800500c2010c004804117321f041ed881700f201f41b58019003607b455b8aa9154e2a5c32e8bd115752e66550806d167a283c593869d000a0184031867517322d245838e2f17112e66002806d00c2018c021800900822e62507c00500c2018c021831f021a283c5c18b4919d63bc2507c005008601045078abd169e00643358c50941f0014021804100de08b46758ef1168a2abc5808e7900322cbc45388f300f20b4c26e87710eea283c3eb8aeb06b2056c7e64ceb800a010c02087c107b601e400c8aaa967b2cf45c6849916fd2e66593829b00322e647cb8b4f161a20b45cd4b99893233ca14dcabd15522abc5628499105901b6550800500860104593829b00da2e0c5ad8ad7156e029458d8ce50ee21b443c28eab1692040c18f8327170a2cee33c8e60963712ac5bf8485094a36cc5b8406d800a010c020806d09321974675865d09322a9471f8f86955b18dc226406d800a010c0048041164e2d8455e8add00323e5c03c87710da201b45868067169e1efe335883680db2c9c5b08add157a00140048f9716362e5c34e8041154201bc0d6806d0cf2379459380091f2e010c00c80790ee21e1476e429b954200140218041164e2f4c35280790ee6369c14d8b8316b623ac3ac8b36853701045e98b2715421a947e9800500de0b3c14d80670082010c5e98b2715421a9403c87711ace1dcc6d38b6116762af456e8b0d1e023acc58d8e2d16ee19045cb8b9b0f7e2e62352cddd000a002455686a509323e5e7ca849317191a965c18ab7095612945bf8b710f1e1a927cac499092e12345c88fab16ed3e465668e6b167d38ae5568b5b16c22d8c32c8dc895430014037806b15420b3a65ec4af1f6d314e5b084a516b12b863328cc3051a0cac5684aa1881a0014032841300d60d140348043008201bc59382d315c21b2c7498aa116c62d645a28ad116c22ac42528c5295432a8465e8adf15ba2b3c7158ad4997b3e1c3b883db0da2212c7878839197a2e5a787cb4f16a23a9c5a34e93895e36ca550cb27090a36cc1b58f0f1d2612945508b47160a283c41c8af10f820f6c2284e939e1e0dac55e8b0d169e2a1c5bb80a509463a4a787cadd094a2b52570c06f000a01ac169840d00ca104c1a280690086002402081511e1e2b847c88add09562b627c8c48500de2c9c7c884ab151612b45848ab916963cc45c58019014a0c8c2b180ff15ea1dc42284f91957a2c345a78a87171a006405284a91d2703fc5c88771141e114457c4ae180ca01a4035804315c22af45868add169e2a1c7494ae180d601945708a9c9ceb2b645848ab916963e1c00c80a5064639d2570cb270d3a193c33b862f00ca01a403580431f222b3c5648aa50cbe006403c877107b61b444258e2f0d0a2b8c31a86d915c13e460358f870ee21b447558b169f0f33945554f0f881a0014032841300d60d145938b4515a22d845588b5d003212ac62a8b630d971a7433b86ca9b67142441e4aff96960c8c56c495f92be2d1240ac64d167212b42f682310bce17842f58233007a371c00a8ed500ce197457f81f70b022f4440a8d951b663cc4232850909b93c2633c833b1cc124f60e8821c926b07e42c08935127a0eec2478b4a96cb143c6f64b138bce104c206834f0bd616845858ac916022c1c5878b130afe0cac51445858bce06b42f585a9081a104c1a28ad116b62d145b18b650656161451446758cea1b32758c31f1d613b7e2b58fbc9d8b07f4437417f8c820e2c0bf4eb18da20a32749c01919ca029473ac0ff0ee139a619181f507763bdc6eb82889cbf1ebc6324e4b9a6a09ba712c0390a1637b26e9c48d08d9371e118823300d600526dec643005636966e9826e9b270cf408d4d2383ea01f2678c04900f12f5e24e8bd681ff1e14368828901fe06dc3ab4cdd8956197c6764bfd864623325ecc0651f452cf62498f9496472a2c7c88b72957f2d745c78cc316952ad6694843c955b2d8424c8b5a954312942568b74953f1fe421c47fd895618e466e47cd8f9a1ff254ecfa5119d16ce2d981b316152a660ba8a26952f08c41168e4a952b33e46de835891873a8472040c5892631da05dc3251d26330a04bc4971081023e0fb85811e0501060028b19155604940978acb00b22a32002c0050082025c7c44041800a08c41198041018a001405d87d9163a2c6400280bb011e2aac2778025162a0bdc78087b10f023e144614a938056190c5498f0091873e5c565408f800a3e2405d808f0a61045e4618117091612845c048c396e22ddc24a8b74822f045c5c147d98c9a00cc2638fa68a9f) (ReplayFast.packedGroup 6 0x273c035815900de2c9c116882d0ee61dc46b78da70da21e4c583844f14d6200c50788091556315c3ac82ed1a092aae59387c316722e5454bc7590c960bb403f4a0f80d6371c01b8637131600d40378413045a1034507834b1aea0b541f883c9152e2cc45ae8b5f04e212dc0bd8904952f19f4237806b08863a9c7d48b8f1f6a12dc2bc8878941f03d440a482d9b8e00d401b8637139e19f4035807900fa01140fe846f1012205675383d088df01147c98ad887a317b42f385e10bd636ac1d08b8e82b3000c036815908de002401c8035006e205441683d11012211c31b8689139f00241178845109635bc6d383db089e01e403e804703da262c5728e911f662bba4c5ca0f139d211e1178b3515e218e45bc86590d0a21144258da707b6319403e845116ce07b47488b0487a3002401c882d006e00d459383d1166a2bc456a8639008a01e43b983db1b4e212c13886850716196c32c8b7b16fa211c5bc43d1801220b401b80350a4601bc593822d07a231bc277815501de0bb454b877307b6369c42587591d4e3bbc574865b14d6262a54bc079008a2b2a1e8c22f101a35bc3bd884500f201f47778045008e07b432d8ac915c60f4470f4a0f82ee09c24c5cb3f16862d04423c69d0db2192c6ed482d845e048409a812b1bd22b4240ac46f0012205409081350256360240ac06d08de00d400481590006205403c807d0092011c0f68aeb16023ecc0fe8b4c902b01b42378037006a00e40ac800307b6212c40a882d00923372416c3db10961dcc6b78b27168e3c3c575869d0cee29ac7778b530cb6192c5aa86d90c5d205659a8b2f0d4b18dc70e446f82b2000c0368b27046208cc6e3846f09de144c3528815105a01e43b987711ade1b445588c6f168e20e400a8065152d20b611882330086005240ac0031b8e01bc13282ce8d4b2c9c1168233024204d40748a0f1ad62ac2237c0031b8e01b40378b27045a08cc14dc0f106260b3a0acc00300da01bc593822d0466005c00f801d00361a946e3813503c6144c07882ed06262cbc0ac8847152e0c7c5ec41e3966a2bc43278313050a0e7c169400380da01bc59380030536078c00b801f003a006c416846f0a462054414c51316392056116823301e20c4c59a8ae90c9a39b4232856309b911be0378b27045a08cc5508aab01e20c4c62b8b3515d219342328fab0ad62ce440a8b411316372c41f41e3964e08b411981e308de2af409080eb16ca03a458382ed062620344148c56957b11bc0f18fd315792c1e2778aad15412af6593822d04662dfc2878b65027a03c456b82ed0626011459b80790f5e1d62237c1e3026a11bc3b98ed088df04d459385ed045a179c2f085eb046635bc6d3846f163a31bc27780f105da0c4c3ac8fd31da911be09a852300de2c9c2f6822d0bce17842f582330c9a144c736846501e213742b082ed06261d6476a8b410096197431a80791d4230ea0f1cb270d3a002401c8035006e11bc55e84ef01b2078c6b78aad16e22a8459a8ac3826a33ba237c037006a002417680d703c6369c3ac8b1483c72b0c118822f0ee6204403c807b025207b458f865d08de15e46af81e3158e07bc5644ac3846608bc0258049008a2d2456b834302292af601b8035007208b411780ef02422af43b9807900fa012c024804703da2dc45798b3716922c1c31b8eeb1d222da255ecb271b4e2af45788b350c7209c435f838b0c962dea55ecd6f0c6e3f4c5798b371dd629ac4018b69170e1cfc5c0429b964e08b41198b5b00960a6c35280790ee60f6c6b78da71096283c55880f11f62383a558c4ef0a1e144c5ae8c6f16b1283e59382ed06261d6459846a5845a08cc352429b80962c9c116823302420a6c00b801f01d6144c5ac429b82422c9c1168233053603ac5b280e909de144c5ae82ed06262d646378b31101a20a63b487588537048432e822d006e2cc4507803916b23ec432e84ef10521132001c06d00de2c9c001812105362d6c5b1804b156208b411980eb16ca144c26c8a6c95633ec46694a0f81de0bb4558429b82422c9c2f685e70bc217ac09481350536283c6d58b8f16ca00246af4ab18eb236242364a0f8cba2c9c1168a0f154237b40778017007200dc1768b350c723e3a507c65d009637cc753429b964e08b45c28b7f0a1e2d9471280ef002e00dc5b882ed166e3a9c6d48758800701b4118822d045e0a6c50780031fa62e1432c8ab11d4e18dc422884b1ade0f6c227807900fa1524021804703da2c1c0f083c916d207ec7278af295632c9c118823316e200e400a882d008633b2555caa1045a08cc54b80eb01e204f4551c31318ad2a86287851316e5000e59382310466005c001801f003a2a844168bcf1e422a5a416c5ed045a179c2f085eb04663b544168b70954308b41198b79105a2cfa54bc22d04662b544168acc941f01b4593822d046638ac352c017141d0e8609e8d5e853701b4593822d04660a6c024865f07422d6c5b1885915a21a946e48a0f803e00745ac8b31105b144c394c31301e11a960248009002e3e7a1d0c29b1652197c0248dcc853701b40378b2716922d440258cef165e193c189803705a60a141d08b530c6a334a036cb27000a01040048043154201b40318061105a1a94507829b155e2d245808b510032197463b807916961dc41ed8d6710962f447878fab1699)) (q (ReplayFast.packedGroup 6 0x19473a429b89de00140208b19002e2c9c001806f08261034331829b0ce2371c032834502a2232c7308fa4853700140218041044a0a6a331cc7d09de00140218041044a000c259829b956e00643ad4225802e000c59382250032006c225866300820dac5e98aa71572395415f8abb1566080403e87750fde0a6c67b84ef0a550a6e0018663044a006400d8aa706d6395455d804b00822f4c15f8ab3040201f43b88d671c362b1433787771b2a1b445938005163215242dd8581155201840338d8d0535198e112801d162a2c9c00b8225003e08b41198313105203c2225c01d003e08b4119806d06d62cd42878728844b012c00b8003164e08b411982250ef2112c036850f16ca04f4078812105da0c4c03c87711ace3e446de8ad51cd62de2225c779044a012c58c801700061f4415488090f2601e43b88d671f22012c03c87731ade2c9c11682331b92112c33182ed01e213bc2898cb716f1202611882331e411f46209840d045e0d1c23787d11ca2046a3e8c46f1b921e4e09a8aaa8ef3000c4b28b268db32c746de8b14844b2c9c0018965044919a60528d9c844b012c02080790ee2359c3688b190006089414d8dc90c2a198c5608eb305523e42112c041000a018c112446f8cc619ac5a8429b88ce257c7d28eba844b1f4c6e4866316a1078e593822d046603ac07484ef05da0c4c598864302b311346b5826e80db13147db4017963200240028037006a00e400b800300da05640f1822505360acc237804b0cd21b640fd877900f615343b88d671f211de65bc8ad5025230f236cc009000a00d400b8afb139e1642334cb6f15a618c63318cfe8a9b0e840fd87790f6911be5b88af3166e2b5c5b4864302523baa225c7730ee2369c6b3846d0c2a198c1378b3e8537000c03681e3044a002400b8d5f02422c7c2c88b28844b002400280390e82318a0f1c00302b219cc6c68b2682b305640368b2700062594004800500722d1c5a4848d002e2d44225866319fe2b3a0acc009000a0a1c01b800300de1eaa036c009000a000c037806d050e078c72c80490ce200dc01a8039002e0024593864518d605641128ae915ea04d403c8dbd0ee61dc41768d6f0da232dc66184ef1d1e2bea112c03918d6012401b8017164e08943b987711ade1b44661829b026a11bc43a844d16722e4c2778dbd05da3a3a237c037164e1854321828d167e0b3e18f8e608537315c6688b8a844b01e47578135171505666358049164e2bc459a8b7316ea056409a8eaf0b32354c3b88b7916f61b4434e862f0db22df433488371f3e2b52036c0030012368c58b806d000600240028037006a00e411282cf026a0acc14d42cf80060024002803700da2c5c1128039002e0b3c159846f03fa01f43b98d6f1b4e15345b38cd1166515360048005007200dc00b854d166a29ac39b8b408a9b0e8464b873716f511be5ba8b3916da0f463218eea8743190c6184329865222240ba889c865305ec0bb8882859f0024002803515cd0a6e5b98af518ae2dac6048b8a844b002472c41e38012001401b82310bce17ac1178db505960ff439983f30e8e07842d141bf8f5a1e4c0df415983fa08945ba406d80123a74001c06f164e01b400184851cda314c0ac8499095612945458aa116e2078c00480371b0d08960f681ef1fb1078e593822d0466371c5b280f1168e04f417683130cbe2b5459a8837003a34d43ac4159800601b459384851cda314c037822d04662ddc246849f17062e3428781591b8e0a6a0acc4a31722127c5c6848d1706007c2428413081a002401a81590fa22be45cb863115ba0d2c02281e300ea16643b88b4f0f2619f443c8d751b3e15e41da8e211619078e0f681ef1f662c320acc1210252357c56e4003964a01b40378b27045a08cc0018159044a005c00f801d0036371c55081e301e211bc551422582b2000c0368b27059e089419483a1044a2c9c55084671b8e202401c8035006e2b545b98b5915e22cd402281291f0601e40fe87731aa6369c54b8b7a865301b40018159059e08941948dc7007200d401b8b59108e04840948d5f15a90ca6036800302b20b3c1128b27046208cc1948db708de315c5c78b5d169618e42a64329968e0f440248b5915aa04a4194807888df193466a432996b23e9440a4225964e2a8405b8225045a08cc004804300d601940788ded10720c4c0908cbd166a01e45a3832915a90b3e0ac800300da2c9c209822d081a08cc221846f059e00240218065068a20e428786cb16ca03c409082ed062601e46de8b31150a205241ccb5d10722d2a1d0c3a1169601244c543a18826103436583a10689262e32f898a90732b640948f9d1071262e5938413081a1b2c7cf8344859f11bc036806f1f1200dc167482d825201e240ac77107b61b444258ef11e1d1536024886a87a301bc07a8d5f07a2048409e865916960124591446f82b2000c036806b1b8e00d44168121163204a42378d5f158d11be50781211b8e00dc33e806b0c6e04a41e888150cb221144258d991b4e0f6c2a6898b00f6357c2374a0f9b8e00dc01a806b1012273c5078b5d155704a456c4a0f82422c9c116850f0f8603bc1768a0f008a04a47228b5e941f2b346018ada939f2bb40948ac6905b01b40018dc7006e00d433e8637164e273c4168ea71b1a2bea416c0031b8e01b401a80370c6e) (ReplayFast.packedGroup 6 0xf0e0b08d028537012477842259ade369c3f341e9807a21ca0f1c4cd1d31045e0158643089d040602d815f040e079a078c38b04e1021e3268f7e80bb015c669404188a6137a00bc3bb1c8d001631b84a110d5000e0018a8d000a11c40418f88800b11c47c4808b01e22c9c20985e7081a17ac08080050082017c02e805900b60d142d0801703c6021c5b08b5b16062d7c08b858111e1021e0788101000a0104206805d082601641a281e3002e017c2f385eb00b61684593822f150e045c0f48087116107a658083231591045e08b87d9053612442538b8083c7017c2f385eb00b6168411788cb11a622ac04385b3110d005e0808005164e25940f1840d00ba104c02c834500be2d6c5a2846f002d078e0028059081a0174209834500822a72080c47101e22c9c11685e70bd608cc0f480e9093639b417683c31f12010c02f805d00b2016c2d0810103c6045c336866f044a161458941e3846608b407482ed1bda13bc593849b03c6056422543c3964e11c473683c308223e220acc64302b110462388ded164e08cc11680e90d6e0bb424d81e901e2010c02f805d00b2045c63a822503c50f0e2388b27046608b407482ed1cda07a407885e7081a10442f582b505923a5c1e1804312ca016402d8087044a16841e98b5b16062d5c49a8b5e878703c45938471093639b41168e9705920ad411884070bce10342f084110bd608bc05087370e5615b41d5859f07aa06a40f5821c82e3190c01583c281e303c40b8805f08e23e221b5c0a1042e0b320b8c003151a11c47c4817108e212e41b58b27080e104402e80590a9e16a45a48b7f15ae3aac191812d0f7a16643eb8a8f06b219347188dc31cda0bb44758563050a0af41d645a980b22b2c1b584b902e2153c02e805b008611c4593822d046616a42cc8083008204b473680e901d6126c5b982ed09de315c31b81588b532c9c245849116e62d2c584864d1b8639b4755856315721eec76d8af48b33020c476454f881a01742098059068a08bc5ad8b5d15a2124450e89bd01063cf20b8c47106d61d045938413081a1f640f48171000a017402c83450b32153c58c459980b22b2a2a7c05d0a9e2c5c1918083119512e63a08b2486d71d041188233090a03c426584d108e20dac5b08b83002a017402c8b4f1d6e2b72238c009005a00121b5c471013a0daa24dc22d0466126a1b5cb27045a08cc1b5849b862603a2238c36b090a2c9c209822d0bce10342f58233013a03a407582ed09de1adc0f18f890086017402c805b044a0d1433a85a9020218e40ac844b96e22d1c75b8ad482b300ac0ac41e396622d6401581e287bb015c42c43c394d60e2c603436b8116001214dcaff16b9089614d8b27045a08cc074831304490a6e2f685e70bc217ac5a88b79171e2e1461a8daa844b3e94209840d068e233c112829b01761eb43688cc3157e04b4567429b96e604b456a422598ae04b456641e9828e2d92078c003151902ee015864304dd005e5ad805716c608bc02c805b15a22b84581832b0f8226bc40b808708e206cc4914003964e000c00b80bb01e21d04631806d1f0105c60908b65008103c658c8017000601bc5938413081a371c0788005008201941a2836b1f4a05c400b8dc7164e000c05d806d03d22d1c2518741169907a60018b190176005c6e380f1008200140348065164e1034209834506d601b42258671090a07a402185e70bd61d0411287330b4611ea112c22509462de457b8598844b2c2c7348b6c83d32b545678adf1592128c2cc81f515b61d1c56940f1802e08c411980f100ca0052078cb27002e371c0018413081a0d141b580bb090a000c65d80171b8e2c647d2840d08260d1405d8485164e39b420880f1153631ac0f483dd1642127c5828b7d07862852078cb27002e371c001806f045a08cc28780f106261eaa05dcb19002e2c9c0018413046208b42068233017601b422582251b8e12e462683450d96005402180690536143c5b280f102420bb418986d88537103420983451f4a104402080790ee61dc4368878505362b845578acf160219a43a183d314250a6e2f685e70bc217ac5608b511b56370458740bb817608961128b1e8177005c1198231002a0a6c0018b271cde005c6e38b19082608b42068233008601a40328793068a0dac7d280bb06260afc07884ef0c8a007c03c87730ee235bc3688737093519165828b4716f22d9c3328dd88937007c22686150c7e0a345a9436b8ce2398205dc79306d602ec5b98abf003e3e721b5c22d04662cfc5bc801d1b7a01e4176877301e235bc65c40bb845a08cc05d82ed01e213bc1b58cc318721ef21b5cb2f168e00744298cb6817702ec5978dbd168d0a6e1128b19002e2c9c001806f0826103400280410cc60a6c24d8dc700ca0dac1a281511bba3a3c54e449b96320894002804100862c9c001806f156e006403c87710da2126c0318b49198625945c2449b8082104c2068ad702a225945c2834b09350dae00b8b19044a001402086630536010c59380030c8a01bc209840d1b8e01a40328c3f068a05441b580790ee60afc3948aaf15522a947348ab28e53104420683d3045e1ca45a38b01159e13d405288b31b362382394c7770e522c143ad8ac88eef2d9c569875b89ea2ff2394c40d08220f7c1dd8e6907a62b5427a88e08cc7010c5bf8dc700d2))) (q (q (ReplayFast.packedGroup 6 0x3dd40d34b0988620a443378b0907a92f4e3608bca979f10b420a451f8bf6147c28e84530a692c8e1ad829108622c8a5e5c35b052210c46ac43c586ce0f841e24af79a4e21dc57b47518d821d42020c6950b92010258dc41d16352ed637e8d4c871f0d9c1f0838e913b0f9c5a6889c973b09dc04982d481cb09dc0728318973706d443e4b9986e60f5a5cbc3f307a92e5624b866b10e12e4e1c28c569723112c2b64b8f87fa31ca0eec43303b92e361488d5497171a5416944b98a9e103c337432d85b20cb43b0828706ca12e21bbc5430a820dda43ec71510fa3c5a5c4c29d06892e1e1e68344970b0dcc20a46f18de237aa198c3311dd12e0e69388770ca6103c57b4b818062087a5bfc4210bee05ec11d4b7d8f3a08ea21cc79f0fba0e321c7c4391a8a0e3a5acc36d08521bfc1f783ad075619bc13d80f28ddb04ac5d346e796b21fda30cc6ed0c321b9a181c41b06052dee151834e96f30eb401d83aa96ef003c00480ec96eb10a438485fd0e9d2dce2fd851f0bd215d25b8c2e501a63bf25b7c2d7069d2db636080f506912c362de853f104b114c6bd41d983b220920ccc19905070a0c1d74701961a1d52379c36d0e021bcc5454b6b8a7e16f42fd84530ad92da60ec81d300292d9e2fd8b5687831d4c1e08d1a96cb00d401b83ae963300d458c4b1d963a2b2a577c603084e2bba5b1c42703322c62565c41b087d29ae3d3830d040911be3e88427045a180c5f0846f10ba2b2c5354aa788662a9a5b0c70315c92d6e6908f16960b1c0c2ff8b5a8ca7349c43b8b0487530ea432983ac96bf01a40f34aa186da2a825aec3ab082a099416b830284fb067457283af06e209f25adc19d16ad2b26564841496b321dc3a94b1783262c5a0f0c06103c10c0616c830096af16fc6964b558c0e098a5a9c4f310712d462fd851683bb181c0ee82628ebb1d7403d4b4f850e0b2a5a6cd4b08792d1e2fb8b46969718146ae830f0e9d2d262fb841d168f05d411d4b458a6631e25a1c1cd10492c2638681ad16112d062f280d1016915162a287190de61b7259fc5c70b492cf62458bb487a70db41e94b39884a06640708244966f21dc78b4b358bc6097a599c32519652cc601680a0960f3c5c0dd8b06965f0e5c20a4b2986e20eaa593c05b03cd2c8e16f83451ab203d43608b2304a92c9601783ae964734943aa4aa78e4207741eb46b18bfe2a9a357c70d0ea5185e35886170d5d2c862e381cb04392c7e3818197075d0c163538304963b1f347a74b1b95d211c258cc27b07512c5e13d83ae962b1c245554b13883a11c2587c05900c2086a586caa511012c2e0e784750b492c263a98b079a4a346a582c7531e1a346a581c5dd0bd2147a580c5cf043d2bfe3ce835715f12bee0cb836f15e52be63fc843e95ef1d546c8825485c70b8c20a4281884a0a0438083aa95eb071c7734af383823ca2578c23106de350256ec11315b92bbe0cc8f6095db03e412a4abb84c202ac55d4aeb830e066400a4ae99a9610fa558c5fb15612b9e694843e95cb109c6fd4ae39a520952570c4e91575022e149808b05a12b7e207840507552b76088801495b7060c00a4ad989ba142426d4ad782260a4c1a74ad586da2b5236ec3710db92b5614883d495a71a543a44799840a1e643ff4ad184ea0eba567c36f00292a6e2fd8453153615b2566c29302260d22565c18700292b2627384e905d52b1e4738414958b092c68f80351bed2b061b88414957f21443d84aa9884a2aa255ecab504a52aee12f826100c2046255ccd2908712ade01c84649567143c2994ab188a6145a557c0b105d52aae22985cb0ae52aa618b8395872a1052553c19d04991ca62ff8728951b17245464aa5900210f2551c79d08e1039e21580e706352a8621984148fa3109c3e84a9d8376346a54dc5e90a2d2a5e0cb8572951f17240ce8a8d88a615ca545c62f0e3e0a7c1ea427d84fa18ba543c36d110d1c7e38d871f0c5d2a161b283ac94d7109c68f41bd80a606f250ec0351d09284e0138d52941f1944680405d892201724fec0491cd1273e32f8e40937b08b47bc498b80923e324b2c4971f35257e01189fc926b128472248f18922334a476c643182923ae32e8c3a91a712743ef48cf89163b2242ec00b10b909ce381827281e31904078469786aa1a5a459c04b1ba522c629f8d1488a3006c228489d88423c6a038c01900e1221e2128f268a4312b42904879804e35da439c023179500a60148e3290df00e4721422b809e394a0aec22b02b921660f88c608eef108c3bb45118b9a1442429c06319b1211e0a18d92907300ac65b483780ae3aea414c4a31cb5207633b8cfa902b08246c1480980b63bea3e8c5ff1e311e5e0348ce088df08b440e43c38c9e11ba1ccc399078507a632881e88f27133462e478580d621e23bcc03f1c191dde2fc8f7c8eb717e421e8d4b1ef91cce41e8e6d06291ca668f824b015635fa36cc19b049909ce1b6819d04e51ade2148675832e1c241d6466f85223812334c8451f5d198e69388770c97346c1df875288e317e423846458bea183a0d5c1ab1a35179e21382488b6706cc68d45a98b62184a2ccc60f0b0b1e5c3a9454f88623c2a288c5db0bc6140e3818f2a8973072421983d28937180c1254471817e08f2237c03706260a12225c5030a2217ba208c64b1f71103600e863910dd) (ReplayFast.packedGroup 6 0x36a632c8da91be52e561f0843c957b08045ca487387ca2af2403c873100e386a6e5c0491b950cae195804f1b813e0632e8e709e1f124c6d24d478c7600ac17c8f8e974b38f441f4b31828e2cc25c4c1251529058e0b18d470802347a58cc41d0bea08f43ce8ba515f12bc61f38f0e847305d411c43d388620b7c1b68d4315e208cc0018b19002a0f4c5c44a9585ee2a5266cc0cf19b139f606a8e7c9eff193c7dc4e6f9cde29a27bec52514d93de61a88f7787be2e0a7abc6ff1ead3d661ab8aca9e971ce46a64f4185be3c5279ec10f1edd2fbe2fa860f17de36fa409c81310653cae16f835d06953c9e20c8f269d93349c43b8d1b1d921d4a793c3e708793c5621a8f149e471c847864f219eba2fd419387b6994f181c74e4c9380de0b525d6cbad190607ec6084bf398e232cc1958bfa87bb329c6498bf307ba31a278dc10f03b9056617c81589d3b043c74e4153816e054a78cc16b016e08e2787cab50b653c361f98f4c9e1717d46c04bb389322eca77dc827168d3bc62ed85749dd710cc0e48c5a952f1c0c2e68a969dcf1c3462d4edf8c0603741264edd8c063d0276dc6ff1dab10a41d64baf891a2eba398c73105a13b4604d82229a97352c11d4ad187f22b42128c0f504a13b260d6870d0b49216e29386108f1706b468d410390b61e2c0814ebd87fa028275dc1410a693ac617c80ba9d4b10d47b54ea18bb6347a74ec43504c12cf62528b3c8f5f18f43d74d639d9e12746b1484f8d3a1a841a546e98c4618a435f461f8c6a0bec3418845109e218c356861f0dd13a5e09180749d23011409584ab00f138360238e0c9d0b1b446b38ebd051d3696025801d1b49383600e81f500f5361e3848d86952713d45494c278c7638322bfc57f184e160c64d457f8b0215fc6164de18c7a378273ac5cd0ae539be2928a769c57197c09a8e2a9cd301246e04e5b863e0a6a72cc32505353146097804918a124e649c854a9c1b0094706476383f21d8a729c3b50af20402728c8431ace19744594e4f8096006c0fd807a9c8b01ac3e14e43808e07d46744e3f803e2252719c3a70785338e01d8ce29c5b18dc2528e649c571a147508cf09c4b00dc1858e21827637da70fc03f1dbd386e00c813100f1383627c844c99d312946744dfb9c7a1f526f9c6330d0537b62c98f049bcb1c742cf4c1f897e307a69ac66b045634d405d4de185f209ba6eec84d1d55376e02783231b81373e0288eb88fab18dc3ea46998d320bfc3564dc18cbe373a5c3c40f170d1f963078bef08791ebe17c87ae8fc70eec1f487e30fca1b4441747e58fca1f8c43186d11b81376630e86e89ba708ac7c287810f7931ee63d80749b9b00647524dcb803a01e26e3c04700f51bae33586ea9b831ba430e8c209b6f2ba468e4db58b5a19122efc5e90bbe15b26d5cdab11e6149447b4dab8a52149c5344d9d928e247c061890a927f253c2da893e9b3717ec2b64d939bc218626c8c1b1073536260058009012a318a5cdc3671735361e1b683ed1e4535de37f8d76969717d44514b178d721c143a74b15884208ea220c80108812bce2168b4a95af10d456b4a8f832e2c524b2c703151d217600e8964903b08b442e43f787ee2c5a209c18515e509ce213827281e3009c078440788423dda18dc0691039000e20980030d4e101c18d4d8380ae38fa3dcc0570f711676030859c999f00ac66740ff809a03fa1d8c42715d62b3c1d84bf1883a2fc23dbc7b70c1d29be2d885b90b6e29ba66ac4230479305e3918748963f0fec58f4bf1969a08f25dcc183182d2e9e07c8f5c974b1e6c3ce8d2710660954096861097432e9c5d08ba5025e2ee255bc513156d1bb63768cd5174a04d45f84d81883a2fda6bdc423047535de214874e8b0b16143084d6b881210041d54d5f802600340764d5982c6068a6a9c6050e9d35162e584dc9a83173c26e4d3396ca37ba696c0b108291ac621386b08df30dc437c4aa1845e2a823adc4230eb534961898f569a2b2bac68f4d05816e340e20e823c9a03012c4674cff96ca37da60bc547182d23d62f985f111e933ee41e845d17d219441d74ac58c0a2b12676c5f50be617c44ca4ceb88521bdc3a745178c02145a670c427159e2bac1d64cdd8c06145a66cc0d90029305e1b78c1699ab1bb4094812d17591be637c8dea95b700d456d4cd38c9a117255bc64d156d2e860948125174133466688cd3178a048c5d64cd3824e04ac5d04cd197e22ee40988ba48ddb2fac3768c7887373d2c68d439587360e5200bc053002d32e61ef822087a7018403183d2934b2b3c20a48ab80c2016410f449b81ba126a454c8ab134a0d5445448ab86a60d5c45547a38c221e8c12a4cb7815600b40764c7d956a095263bc6651c3131d60088009035131be3bb8d4b159531ae04c8f5898c717346be822298c3073414e83d898bb064412648b18bfe22c22a6c01f0a991ebe03d87af04dd314e2ff824a83c30fcc1488ee90a9d045608a81e0848b03840c68244974f2f0c5d3812317d504560098011022930fe1fe8220980f3d0c0c08c071edd3056301818d182930ee6998f169873073c02c82208db317fc21580e10db130d63038e36970710c45c1439188320e42618c03b0629305607182468cdf0dcc3374c079eea2b72601c30f06c52b862f28ae097fb0b6420f87608cdf0fcc3374bd99e86)) (q (ReplayFast.packedGroup 6 0x119c69e81710592321a137c00f0cd6015c00e82cf194609bc5e38eb3025e314431e86d3063e32c451d8cb2859f0074007866b00ae2f7409a8cb31b9619b43b987711b4e1b446f0828d059e32c2137c01d001e333464786430f0e1dc43d68805105a09bc41c8bfb05da13bc7f047878cd6015c0b3c6d119860a34659831f0d9d003e02b8caf0c72333c0078bb1003a38ac75987871945003e6578ccf0c2e328c0078cf902ce1eb2667ccaf0cd60d441328287090a1264248848b092a2ec46518c8f19562044007803306d633e402c87ad17f61b44115400f995e0d441328287178e1e1c2428499091612545d88c8f19562044016850b06d6003c5bb845f0bfe10ac2b18d1e8f0f2f1c33580570f0e2ec400e8cc70da21efc14d8bfb063e04f4055811900c230b47428d8300f5331e31c88430d091e1e31c87870f271b445ed8eab17f5185e3358eb717f6185c657863911d62a444218bdb178d185e75b8bfb0c2e2f1c0168bdb02721eb44028ccf191e13347368cb1059218f46f082f9190e009c1368c13070a332c65a461797ba32cc335805715260bdc647879309de331c3d687b10da22144146831f1476185c6584cc7998e302639b8cb4902319ac0a38141178e2fec17b80230456374c69a87bb09de323c6d387930eb232ba0b8c811182605c46048cb50e7a32aa408c66b00ae00bc3dd8811051e394c3754e999d3234f402d8c37014232ac16482071fc6321a69ecc9b059230b469e8c869fc73024609420d80be0d44132828703c612d465780a10c7221ac166820d00a630b26ebc1350da7372c6eb86d29fc33e2409e8f7501dd3b0632c81350956164466d86851936011c4258c2d07b63e6c03e8c1303fa3b047efc5931955366615c82a7062632046388e291b322fea7eec63705860ae41568c8718be31c400b8c091bfe30b47edcc13005e21127ecc8070a9a3e865e38f2d9f36304a6ddc1fd03ee304c7cd8c2c8d4702bc28086a29aa710bc6a9455988c2118c28384ff0ab217ba55fc58d0ba11a662b18ab6801b003400481e689ef13dc31e8dfd157e1a625c2c3611e59000e21882df068a0a7421680031e6608c45c24003885a10c416f80031b763e827ebc41d17e93e3e1fd8eda9efb10743fb87f91a4e1e7468d81f304750e3e20c838e8de70fbc3794b1d86a62c72737c6031f1d30662e08c1895e3106457845f79efa39ba11cc5f7047139de3198e76967b127459e4b8788122e1a6e6c0491b992e6e1f18b9a9be719646f941d187ea07427dfc5fd1f7d3e963038fa49f4700347d14dcf8852361a671c20919c52c5e2488dce8a0b180458b44ed8a0a13b276cc4bb1db10cb61a9832c9cf7012473d46f388621bca68ac4271a290f1620c83c49d67008c75945038b9a140a33ac3fb0ce93f4e2e686fd085e06445f68aab1fa315cc7368fc49e3f10b435e8f1e96db2db421e4fcf84aa0c9c3aa428b80460a2c1374e2f9a52346a656c053198632cc7178cac87230f841b3839095c71bfc6a64127883a3c2c21f812715c536de20e817b1b6d3f3620e8db688e310842384d938e4a3532627c5ad07352f0e2d7864495ab0fac56a42f3844e1fdc3fc87eb0f3a0bcc66a4b6d8fee349c43b8b6c87170e2c6c980f08cd3218c3344bc1989e2f0417c8bc296db09545b687549f9717d421e8bf10fee1ffc05b8d270fea095430880f50a4605427e4c25501ea05427e3c5b71f213f1630282469f8721dc3f583210ea93f0624e8d6495a70fcc56941d183a215da7dfc6fd16ad2a7e3b08a9e913b108444e4791870631940ff8790989f0bfc17d8c4e98331c2460c4fbd8a5223f27ddc34b1f720d12075cadd0695003e007800901d52ad655a8d1a8baf2a5c41e8b1e81cf1af407344fb89f6175c2a94fb786a631ba573c35515ce2bb27dac5af1f6714a43094fb18be6149c5fb4faf836616c41cd4fa9886a043c12d443b86a610ea2abc4430aad3e9e2d8860e9f4b151c0ea85a29f47004c0088ce095ff16c432240bd883a02f457f8cd49ec310bc302819b1ec13b1e2d6853b0c1a3b1c2aa4f7f85be3dfa7d0c2df1e560d747bfc3451aa23dfc18a4f9f87f60872081c1030d8d352e20e8d4b1b7d19ee2b8867b0ad9392e0d68a6b9a4e346a188ca6b1a350c1e00e80491c960a3a04ac30706221052044c095011200526eac72103a22cfa225c4cb0c9a3a8c6ea844a9c4f18dc0248e2719d135b600f849f009235b27cec2fb01913e6e05580351a5d335e2518cd695170984200824a8c57016409c8e8a8c5318a41f7836d0c56188c5454d99809e330a37ac6f508212f9e01386851b3221140bb8be6905b0114416422583de089223ec06508f93e5e7558dd71ded3e5634e86770c5d3e4e6518bfb02562ec27c8c5f10c1d3e3e22a80e30a313e360e181cd19b11b8631f80bb04e21b843554f89827a37da7c3c039156e1194328874e89db1a7c05784ec9f07124c7724b53893e2d4a60ec65f009218e400e8f83051e3e1c03d83e3183a38727c3c6391c013e0e32f8e218c723b32669c30f1c4111fe23f847d0c52166c2cb844b08c2334c00584ed0acd3b860248e7b1b95376602f8ee09b9318d46ec8eec9b8f04ac6e44bcd82be082c2c98b5f00d2380c2198797179a0fbc6c24cf5826a33d25e6c56304162f3264cc5631931089600e8dc6805f057c103802f0449) (q (ReplayFast.packedGroup 6 0x2ec409a82b3190e03fc1c183190ac2117423184ef00722f1c17b826b0f621ed43c083db18f50c666098c8707062ec41328cb5075e284c444804b043212f464d42fd982604fc6388171055e320417e8319065f16ac0378135095207f444682b304450bf62d58c1302e20abc64084cd176204d40fe82b31a32225a0b8c523055e32043398027024205c465582fd090a13342598bb102ae326c0fe804b0b221ebc5098cb3196232d434e8bf9156d0bf615781711956320417e8319856a2ec217ec1210a46009c03784a903fa055c03e8e6d0ee632c46d38de082e304842918c8109920ad45d881571cda32fc6588c9b0c7a0be4787413f800a32041638bb102e2326c2598d8b1c9231342bc8cb3194619941628c87027e38642548fdf185905c60028c81004e04ec6518143098a14d209dc00519020b1c5d881710926048409d8dcb0b222f1c3b98cb31b4e0cf451d8dfd196105fe0028c81058e2ec400e8649001201840328c2d1936023c65584c91caa39342318c13196a15240f7815b02fd05c60028c8100ba32bc1638bb1058a321c0b88485092612a464d8cab1b16392472a85930af232cc6098c77185905c602e8caf000a32041638bb1058a321c07f801d009201ec3b987711b4e359c64b8cb502e2304c66584b3059b378c64d417180ba32bc0028c81058a321c1638bb1003a012407f807b0ee6369c1c1887904e20bb430a8871063e0d8a09fc00519020b1c5d8801d009203fc03d87711ace15e43758db1193503fe10081fb19563954609405d800a320409f8bc7007204ec02e8bb101fe12142538cab058638c461b862b0632321a07fc059000a320409d80390cbe18e434288451086369c3688bdb193612d405082c3190e319461080fe80bb04fc5e38005190204ec055886f196218e407a8b2b003a12ac4e78e69108a210c18f8da70da21d6413882fd05ea0cbc02e8c9b00ca37e209fc0f5000a2cac09f8bb1009212ac09887fd1dc104fe32f8639000a320402c813f02e2326c24882cd099632ac04f82c3190e21045ff8c2d1826057c3dc42cd8066001464080a10586321c1668cab1c6230dc7458319996a30b442c8c12859b197c4208bff01fd08361038c1282e300cc0028c81027e016432f8639151212d465980a109ee0b0c6588c871e62003c65584a717fe005c07fcc13040e30b2007c4b50b8211f2002c00f193603fc5d88005191e078c65782cd17f62a24659832502e2048409c8a95178d05c60028c8f01fe2ec40078c9b059a2fec5448cb302e2328c0f18caf006612d402f835104ca0a1c1b5820d094e32aa166c0ff1762003c64d8005191e078c6578171194612d41918eab171204b43de8bc70fae39b41ac82c985f232c20b8c0ff1762003c64d8005191e078c657865f0c7205c46ee8bfa82e303fc5d8800f1936001464781e3006612d402f835104ca0a1c0a08ebd0599001607f8bb1000a2fec1648ca3028205c2164c00517f603fc5d8800f19360b246598e49090a13045498caf178e197c40742c9800a2fec07f8bb1001e326c33282c915262f1c0168139101e32bc2608e988593003c64d80ff1762017c242849d1b4232ba0b8c00517f600ac07f8bb1001e326c6268ed9195e32cc0b887590f5a369c3688845195a3a9c61684a1183e32aa0b8c2ed05f20bdc6588bc70a1e32da002c00f193603fc5d8805f06a20994143804f02e22f1c01682c9024204b465184bb1db232cc6d18caf06d6001465542c981fe2ec4015800f1936017c1648ca311a63a2465742c981fe2ec40b88bc7009e0c8c07a8443001e326c02f8351050e12ec76c8b31028e32cc1a48cc311961eec6d38de1017632c4176850f119a03bc22288d111623bfa0b8c04f0c8603fc5d8800f19360bdc7808125014a1eb414586d109ea330c65181679db232ca07fc00f193600740b88c8f059232bc33883190946127c6558ca31b3e31346168bfb02ce04a407f8bc686330b246578171191e190c00e8049001e326c7598bc702ce2fec6268ca3026a375c6b68dbd196613bc27982ed1d1e32c20b3c12902cd0b260b88c8f0c8601240078c9b0cbe12946a382c910d632c418f86cb196505c600e8049001e326c0b88caf0c72197c18c8cc31d5632cc5fd8e49090a12bc7158ca2863300743dd86d11b4e331c67c8de1090a0b2e5e3822b9cda32c20b8c06f06a2099414387aa82cf0c8c0078c9b0c86059c6f080bb19620bb40b882c9045632ba164c65f094a388414d422b80de0d4413282871d1e32cc36982cb09461d1c655417189de143c6b68ca282cf0c8c0248b2d0f5a1ed436883db19860a344168cb30cae1214251849f1956328c351847b0b1a143429740ff80560c8c78080a501fe1eb2007c265001e05c40b38bb1092e32ac3a38351169d059e0b88485001e19ac02b8167191e00ac2438489194632ac40882c9190e08ac3dd82cf9b4e09be64b873d196908ae146822b18420c7c5fd8c2d00b23b2c61b416782e2121400780330c92118c2a481671022328c2478cab1c62395465a838b1825059e007864902e2121401984630a92059c651848f195630dc1648e311caa30b46438cb51826009c0ad81f102fd059e007866b00ae1f646668cb1178e37f40b387ac82e3003c1a8826504de2ec430b8ca309a605c464787d9199a32c418c8bc113ed05c6007826f1762) (ReplayFast.packedGroup 6 0x1a246168843013a0a9c04f859d18e103fe0968c5f19be20f42fd8e95025a317c66f80510036156c6f8400f803604b462f865500ee2fec0288caf18262cb454484b50b4e32cc0078ca301fe32ac2538eff195615242bc82bd190e07fc6cb807281ff376433e8c71096a195c23e85790b260af46168e19190d003e32a85a7096a20f402c803f028213fc15e80a11dfe003c10e859b0a7e159c74d401b825a317c03b8bfb00a232bc6098b2d1762006c07f822b193606f424284ab095a337c41e8ca31956157c27f858d08f906f66388bb1195e0c6417e81bd0cee32ca18ccbb118e2012418c8cae84572ec407f8c71009201446578c13003612641158319994604d4679422b80a232bc24c80ff18e20124609801b025a317c18c83231962273c0b6884b025e08aa191cc13003600fc0288caf1f563b14655431980a232bc31a8633044b32d43a58cb0837b197c024803f064a21ac6288633178e32c428983131f1103fe0288caf1826006c0968c5f044a32c431980ff196619640de8c9b093205b40258685026a04bc4258ca304572f1c1ed8e351d5e32aa0dec051195e03fc6598659044a32c4319812d18be01dc5fd8c130cfa08ac17e86851946212c1ed81bc81ff08946588051195e04b462f807717f6304c33c82a5190e07ec18c8c9b04560bf407f4319893219744618e4e85fb12bc70b428b86862cea112c051195e04b462f822507b6212c1458d7919450bee2b08cde85171b146d9422580a232bc0968c5f007e304c0de8ca31d2636cc7d58c9b090a32ac0258eae837b12ac09a807d03f60a94643412d80ee2fec0288caf1826009c002863918e204b45d88225196206f44228da719f21d640788bc705da32d401c8513156e3e2437a8ca31d8232ca0decbb1195e0a2c0de8c9a851700146388caf0cfa08ac145867d06863982112cbb1000a31c4657802704ca0d446f087b51b4e0f6c42281bd193619f41158e71044a19646168cb31faa3a0a115c4851c2d06f624c8f80825b00146388caf025a369c42281bd0456326a0dec063181d04b667c87591bc22f1c1768cb10a2638a203bc051195e01dc62f8639025a06f45d884b5098e326c6518b171c7a23aa0dec12d090a01dc62f800518e201446578c13004e0114094882d1cf206f43b983db178e32c46d3884b156e03c465a86f5051732cc32c8e70825b01dc62f800518e2304c013812d196237846d3884500a232bc09f822b8c72197434141bd80a232bc03b8c5f1826009c6f087b507b60014638882d08a233bc2568c2d19361e5c655412d80ee317c0028c7100a232bc6098027025a0c9c6598679063e18e41a8864d1cda2f1c09280a519f20bdc14587b509de0f6c230800900660a845d882d508a20f24616412d800a31c45c48bc7025a04fe71d8c9a825b197431c8e6d19623e2c6f0407781ea01446578c130caa01dc010801b178e2ec41538c7106463aac3e086d1102e210c0968c9b162e328c2638cc880ef01dc5d882a700ee2ec432a80f500a232bc63883231d561eec3e086d10efe205c421812d19362c5c65184c70fb220f46648cb109de2f1c09280a51f3904b60288caf18e2197c32a8351165a376402f84b50cee32cc1a482bd025a1a0c6f98635196211fc65a412d990e31c40288caf182630b41ec81f1077621644908cb51c62087203bc655007e01446578c13165a04a403a81fb03de07f46438c2d19560a946388eab0f820f6c7488cf11946121424c85591936163c782407580ea121403b812b993612bc07fccf5194501de03a84851f2e31c4094816d187a32c4659869d0cf21b2203acef70ee2359c7cb8c71025220f471d8c9b02da2c5c658850919450146609813f17f601d464080511936078c5d8801b197e31c40028c5f1b6201a461689fd057e321a028c075190204fc5fd8c1300a2328c66684c5178e008403b8c7101fe20f417e8c5e81ff01dc6388ccd178e029409284ef0a1232c47ce87830f6a0aa46fe8c5e80ef33345e384c50cd6001462f8db3107a32c427782fb1ba5014603a8c8100a20ad463880050582317a028cc1300ea320409f8bfb00a204b403b8bb10036124c3e98c7102561d1c6438e4f06d61dcc30a8da701fd04ae09f80750a4605545d88c8118260cbc6554077890a13342648bb11956006c3e981fd18e201dc3b987711b4e359c236861501ff0acc1548c87185e317a03ac319182604fc115835919462fec095801b008a0b1415d82af190e317c63880ff070601d43b981bd1b4e30b413884bd0c2a326c1b5c4931b8d0d666668747178e321c01082c7176203fc15d82af18be0e0c135422b84560c661638bb0845732ac09f8bfb182601bc022801b03fa0b1415d82af190e088c62f838304d6328c7c984a900ee0c643b98c9b1b4e12cc138888d0c7a08ac0a7426b98e22fec0228ccd178e3a5c3b987711b4e1b4413582711bfa0bb430a8cb1051a1e3c5f94319808a01dc3b88d671bc60abc638413f982604fc030805900ca018c6168bb1193631c400d808f063104fe09f83198e8232aa09fcdb1027e326a0b8c2bb190104fe09f8c5f05822ec41548c71182607f400d84971cc504fe609813f18e20abc6408171194633346268bc719360bf617b8027056a2ec4097804b0566321c07f89f482e3304c09f8c71055e3204013864902e20bf465584c9056a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32042778c5f19620be41c2826d0f62369c42888451f321ab201fc00f199632d400d863518e203fc2b18cdf18be00fc00b8c1d185a2ec41038050807f003c07f856319be317c638801b199632d401f8bb10932007464d8c97179a1eb461686d1020900fe638800f01fe158c00d821300a230b408287bb1b4e00fa028c03d02be016c0438014807f003c07f821318e2158c66f8c5f000a320401e8f3119622fa400d8ccb196a37f40288bc70142142c01f40ff80360f7c340800f19961d22028c2b9028a317c5e38023192d006e0078ccb196a18d4643801b18be337c2a48563056e0af41528cab19022ec463884ad0092387443588431092212c65986d11b2a0f6c7558dcd17f62f1c7248f9b1b7615fc2dd401b990e003c6658cb50c6a00f4028801b18e20aac1588c811762007407f856317d23cc42778cb11bc20be43d88da710a22114356861b0d0903fe1588bb1003a0aac6408051001e32ac07f8c2d008e07dc73c87af059503fe01e815f102a082403383c903ce005430380870aba38ec2cf4087807a2fa4013c81d01e5006e6438051001e332c65a86351656197c0028c8105862ec400e8049003632ac70e8e47108a210c4258da70da20f6c3ac8271051a01ec1bf838905b207dc1e3401b800a32041618bb10092197c028800f007a2cb410a856317d23cc465880270036142c27f850702be2f1c55f8c2d1bfa257c64d8e850f5901460078b2d00a231c40028c8105862ec42568499095632ac64d8ca3042a158c5f484ff0a0e2afa028c2b11762126409f40279762012432f801d001e332c65a8635194601747c98cda803700f42b18c9917d2068c1ce850b0a0e092a007c0ff1936021c0f78c2d05f6009c643800f190201446578c13003632d467e885901e22ec200dc08701fe326c0138c87003601446578c131c6215845d88cdf0932393c72f8c5e810f03fc64d8087004e321c00d8051195e304c24284cb1762393c1ed884b1dda1ce465a41ef83de0bee00d8051195e18e431a8c5f05f632d20f7c0ff1936009c643801b00a232bc60981ef18be31943da83db05fa32d47188bb10932393a17ec027190e01446578c1303de317c6328da7108a03fc64d80870036003c6408cfd1dda2ec42488033186e052c65141ef81fe326c0138c87001e32040288caf182633f415c8bb081ff009c643801b001e32040288caf182612c407f8c5f0546337c6388561196a21640dfcded185903fe0438027190e01446578c130c723e2c63240f1855a31c2043c027190e006c0078c8100a232bc609865d0cbe196464d8c71196612c415187970f0a0ab419d8c5f185a15e45d88d7518ca011c0f7815b076a06fa013c00f1902014465781bd001e32040968c1301fe317c04382fd17620124013800b001200e45e38323196a03c43d687b50da20f6c1468dcb19ca0c7c090811917f50c8e39f801a804f03fc62f8051195e021c17e8bb10092304c013801b001e2cac1918bc7064a32d4328856108c612c42618c9b194603141b58e7b1c350c960288caf0c720c94609432381fe317c0288caf010e0bf45d8863918260c8c65a83259b5a03c2191c051195e304c013801b0ca2158423284630a1612c46518c9b00ba0dac5fd42fd801e0b0c640408781fe317c0078c81010e0b0c5d84087890a014465782870036003c6408049093212ac64d8ca305fa002c00480390f862f1c04387ad0da20a3418f8c4117e5021e00d8c1301e237f465a808719610bf600d800f19022cb465e8cb105fa0bb417f8bc71992142c0a4862308be2ddc57e855f0b1a120217eccbd196201446578c13004e0a1c00d8b2d0eb21eb43d886d110a20a3418f832319662fcc73b82fd09de188c23043238cee1b3423d86250b1e156207fc00f056e320201fc05f1946124464d401b801e320401f8c8701fe0144657800f190200fc64381bd1956006c5d884ad182618e41918ec318e10c8e0078c81007e08961558c86837b197c096c2ab18e100fe01f8c9b00a232bc655801b176212b40078c81182604b462f8c1d17fe1e446388659076a32cc19d8d74825b01446578cab00362ec4256800f1902304c1518c710cbe14841ed884b1dda3904112403f982632ac00d8bb100a232bc256804b007e321c75a8e4e807f01446578c131956006c5d8800f190200fc07fc2b718bd00fe0fe840c803732ac00d8c5f007e003c6408051195e304c15682c318e2300464340779c7631c201fc00f190201446578c13092a129c64d8ca30fb23b646588cb30586321c6d48c648037003c15c8c80801f0144657800f1936197407f8579003632ac24a868b08d1006e07f8579001e326c03b8bfb003604b462f803f00a232bc60984cb1c6232d431a8323054e328c638849111d638f437540ff801e326c00d812d18be00fc03b8bfb00a232bc60980ff099638c465a8323194612440de432382820af41538c37190e31c442c8c2c837b0144657801b01fe38c465a8635001e326c32e868510861b440288caf003603fc7188cb50c6a04b462f84cb107a13bc32a8dc30a92003c64d865d007e01dc5fd8c13165a0af41538c8718e20e1c00b87931cae30b45e383b5041e187c0f28cb104b2112a07fc00f1936006c0968c5f00ee2fec0288caf1956125407f82bd054e321c638884103790c6608c82571a5908ae6f18c70837b) (ReplayFast.packedGroup 6 0x321c1008649007a12cc6d88cbf198a332c231801118e232d42a487e306f21de43d081a0803b003c0118caf1caa32ac0138c9b096632fc6388cbb185a07dc00e817f1b4100760078023195e009c64d8cbf18e2001464084b3199632d400e803f194609ac1628385190d00fe0078023195e009c64d8cbf18e2001464080490966332c65a801d1caa32ac254807b0ee6369c64b82c5190d009e0078023195e395465584970096119c00e8027185a15fc0fb846b00f5009e0368c71001e008c6578e551956125c01f84ef003a01bc01e815f0566019c643801510ba009c05187730eea32d43bf87ef1996131465180731f2614aa039c2af1f3632045e38ba3198101b60078023195e39546558497007e0074324803d165a023c3358c2d00e6328c66684c500da13fc5e38463196215a431e8dfd05fe257c3d683071b4a07b436883b50242048c41b8bfb063e096408a4073803a003c0118caf1caa01cc655403f803a003c0118caf1caa32ac324803d198a118464d84c5194600fc6388073811e19ac616836b17f6018409d403f801e008c6578e55195600f46628c9b03d232d401382b3190d009e320801d10ba0e146834023801e006c242807318e2008c64d865d00ea07a465a803f098632ac0138c5f081a20fc10081f71086321c6168d6700ce0f241e58c6c804f01d400d803f098632ac0398c710046326c32e8485004e0a9467b8067190e15243b18c2c807f01d40398c710046006c340806f001e328c26e803f0ac633dc62f407580e631c40118c9b003612140378075194600fc62f8027054a018c0338c8717f63e4c6168b171b8a348a01fc07318e2008c64d865d003a0dac5fd8063007e2b0c64040758036121400784c30a1614246558bc7196201d462f895f03da07dc07f8c2c80eb141c285801b0986114c0398c7100de003c01e8027054a0044033822110da068a039c01b090a003c32f807300ea1dcc3b88da71ace021c229812b098612bc28585091956326c5e38cb117a237f46168ce318bd04ae00d808708a601d43b886d105360c7c039806f001e00f40958c5f073e0adc3bc8c810f422e1475581a918ea3b4c5fd412b80ea0f6c425865f00361214738408780ea0f6c425801b090a003c0f48cb50c6a387203ac04900361214037800f00ea317c00e8dcb00f607b404384c3095e32ac64d81f7185a03fc0f48cb517aa20fa07fc15f007a114c285850710da03ca043cca300ba3e4a03ac073003612140078655073e0adc6408dcd178e01d4229850b143a328c0f68ee480eb003c039839f078632c4319801b090a0adc6408ddb17f63e6c61689cf1086359c32f8cf70ac632ac6dd8bd1025501ce32f801b090a003c6438075183a320462f808700e62f1c18587790cce32d431a8eed002e210c6168d671f3603fc285814919ee1f4407740ff890a01bc7c98de300fa326c10084b11955021e32f801b090a003c3b883db0da2212c0828eed185a32d40af81e90cce1e8470f4073803201242428e1b131601ca03acc870d0201bc1a88087178e0b4c00c801b090a008c64d804b1cf2317c013806300ce2fec61681f500e9021e07f8087004701ac01140ff86a21a0403782d2818b30b47cd8bfa810f326c64380ff004e018c0338bfb185a04a40fa8087018a32aa07fc3510d02324a039cca3098632aa013c03f1902008c64d804b0cba006c242800f165a19541528c8700e632cc0138bc7003204bc0b6807919620f6c7dc884b1dda32d433386db012a0d04367402799361974037801b090a1a040138c2d03ea031465584dd0a161d8c2a48cf6818b197400d8485001e130c34c8ca31962230c7c14027801e00f40af8f9b002a2fec09480871956158c105802719ed021e64d865d00de006c2428681001e16ac10084dd00fa142c1ed81e910963bb465a40738cba006c242800f018a32ac10080731086212c6b383db17a239ac0388c2d010e2fea01fc0231936197400d80ff19660cec15582a3190e317c01f801d1956130c651836b17f633bc09081311bf22f1a07fc02319360314655803f04490316025801b001e158c2618ca311e203143198bc7156e32c201fc201081a0a8c62f40238036121400784b1095e32ac65180231966196401f8c810546317c00e8e7110960f6c7488bfb0556321c1008e0d00e230b4043cf9b178d00fe00d84af1946008c2588cab0cfa12141a88cf5001e00f410081f7190e30b40af88150792005470382a115ba1c1a011c01b095e328c2588cab0cfa12140078023190e0aac6408cf503ee30b440a83c90636381c74182608047006c2578ca3096232ac242800f040233d464082a30676317c6ba8639003a0ed477c8cb51e1232c44af8689178e21144258da707b609c47068379185a057c507401b801e00f46658cb50c6a006c01f80231762021c62f801d192e369c42280ff1e6232c46f98cb3027e383c64d806b1dad04fe2568499095632ac64d8e45194503fe0438c5f0036003c6658cb500462ec400e8c971b4e21143d98865070a15242b18dc9095a32aa043c00f1996006c1ef868119be158c3a44023807e008c028c2a718bd008e0288cab007e006c0078ccb196a18d4043800f199632d41c28c9704da008c5e382ad1cda0b2464040879b4e211441f813e80a300fc0078ccb196a006c31a803d0ac60ab45f48cdf1e62)) (q (ReplayFast.packedGroup 6 0x1ce0078c8f003632bc31b8e0f0d0e326c036c01b195e197c03b405d809204b202ac01b037a32ba027c01b195e017464d865d009e31c40078c8f054e0ac462f8c8700aa1f545ff8fda80ab30b402a8061803632bc00788cf191d017603b804f80ba317c0078c8f003632bc15c8c81009e1f7c5fd404f80ba317c15c8c81009e326c0298ebb1945014e00d8caf0cbe003c647863711d6210c5eb8793178d013e02e8c5f05723204027805317f5013e0078c8f003632bc31b88d3009e328c435816680a7017c02e8c5f00c232c415c8c810062006c657865f001e323c31b8e49196621ac753800100a621144218d65185a35bc36884ef1b322f1c5eb8c1f194632ac0a08029041a0282030c05d18be00c400d8caf0cbe003c64786370d0a21144218d6f0da2309c5e382b9057a32046438eab020a2fec61681391f3630dc60988031955017600d8caf00c2211402e4061803a326c02f80051902003c647802b003632bc5968d6f1b4e2ab43ac84ef05da018442186d100da32c4374848100e6328c7678bc7005a051407680ef015e3d0c1218fdd0b1a32aa039c2871db2385c5fd804f00e901b600d8caf001e323c31b802b1b4e09c43ac8d6f022e2ab40028c810cbe01bc44a86ab09f21b84651853d06d21b5c0a5878d026e23ca030c01b195e017600786a5191d015e0078c8f003632bc31b88171c45009e31686be803b003c647801b195e37ec00d8caf00ae3ae200dc0271762007400d8c70804f009c643805d057e317a02ec01d18e2009c6438005058a3202013c01d18e201240078c8f003e017401387c107b6205c4c5807b195607d461684bd0599017602e8c5f001e323c00f801d18e21234251849f193632ac65184bd189a0aec0308c2c804f00746388049001e323c00f8027100a20346b3877b131601ec03c8cab03da07d4090807f185a12f464d86eb0af21672013c05d18be00746388049001e323c00f8027193601cc61684bd00d232ac6d18829194632d404386150c760a340368cb0810f003c647844d005213cc27a8c13196238cc5e34073804e326c02e8c5f003a31c4024800f191e007c1dd8c21105e0a24332844d063e32cc51d8cb109e6328c15d8c4d00c332044fe8bfa804f017462f801d18e201240078c8f003e2cb441588371cae30b418f83b500e620643bd898b004e01ec03c8cab182607b4090803b02be159465a863f1cca15240d38397074a018403fc05d18be2fec094817080c3018418c811480e70074115406d863e007463882bb14762ccc640405d803a31c4024800f191e007c321805d0a9a304c03687730ee235bc6d38d67017609c464b82ed06f60e040398ca300fe3134166407f996a191c176800f191e20e427781171ace1b4400e8c71000a32043218b2b00ea01fc6588c2705ea1aa45e3814916ee368c64d866b0dd634c429d87f30dad01d66388cb317e63162039c00f191e20e4277801d18e200146408049003e201c5a98bc7196200d47478cd3196631545fd406d803a31c4024800f191e017400f806f1316383403c8cab185a04840368ca31fb23e4a036c00f191e133c13787b510162f9441c405d803a31c40078c8f003e12342518c9b195612f4616873d03ea0eec77c8cb4803b003c64782b505520abc1598bb118be3204643801f003a1234251849f193632ac65184bd189a30b45fd81f51dee0b3c3b9401d80ba304c0078c8f0552317c32182b51762007c1598c87055e32040368c9b00963acc5e380750ee635bc6d388391bc202ec03984ef19620bb400e8e8f0b2232ca03ac00f191e007c4168e0d018901ce0078c8f0552317c32182af19020ad45d8806d1936012c7598bc7003e378405d8cb105da143c7478fe1196618c45fd406d801e323c15a8bb1003e0acc64382a918be01b43b98da7192e3022036c05d1826003c64782b51762007c1598c87055e32041548c5f105a38345fd8c2d189a3e6c6518a93178d01760078c8f056a2ec400f82b3190e0abc64082a918be07ec1d087b507b63bdc5fd802719363134651801d093e0f42013c48d1c9d008e2e78222803b328c5d88135055e3202007c01d1762003c6578023056a31c2011c00f195e00745d8801b858e0b04640800518bd003e0138c5f003a2ec400d84c71946132c65584850046326c32e800f00da210c6b38bd1162e30b45fd805d18e20ab47cd8c8115222f1a036c02718be18e400d84850046383c64d4027803600745d8800f004e32d42b581e90cce0e9c3d0809f0349009e00d84850046326c32e801d1762132c6558027185a2e945e84027803a2ec4013803f854e31c2013c01d1762006c007815f040e009c65a863500b6121401187b91935009e2b58d72804700745d881e3096a006c657401d804632bc0138c2d003a326c0348db0803b003c0118caf003a317c15f8c87165a00f40138c2d055231c4024815f1caa32ac100816b1656125c01f8bfb00c23e6c6978bc7014602cc00c80710eba2af478187730ee215e42bd877f0da2395c1da83b703d6057412c856919be33dc26284ef194604c406380c908460b641ff403f803a317c0118caf001e0aa46388e551956125c15f8c87040205c43df81291d5a1f02013c00f004632bc72a8cab003a317c15f8c87004e326c04b82a918e1009e0078023195e395400e8c5f057e01bc0d682211956) (ReplayFast.packedGroup 6 0x42528bb1093a328c2458c9b1db232cc24286370009007600d8caf001e323c00084a517621274651848b19363b64659805f094232ac2428637042e0b0c5988c81178e0af462f80059866001417b87b118e21f5c33e89d31c2e2fea000c00f191e006c657863700022ec400f80251946007464380290ee60f6c6b78da710c6212c71f8ecf19622f1c3a58cb5192e3bb462f861d0dca0de41e140298036003c000804f004a137c26c8ca3191e2ec400f8caf1d222fec032802b009231c433e80288057006c0078001004a2ec400e8c87191e32bc7218c2d003e328c7488bfb00f6386c0fd8fa0803b006c0078001004a328c00e8c81191e2ec400f8caf00aa01740158845109635bc1ed8aad1c7e3b3c03c84ef19622f1c0518f928057006c007801d190201546478eef195d00960008bb1004a326c0258060804b0074640800f191e00045d8804f003632bc25b8cab004a195c32f8659037a31c46598c87067601ac1008d7509063dc44238bfb008a302c6744025801e323c00d8caf0c6e3b3402784b71956006c657800f191e00045d8801f127232d400e8c81004a2fec0a18065005600bc5e3807103da08040fb81fd190e30b4609805d07460aac0af8c7105360a3c18f83b50232046c636800b04b2165c0d389bd1c2100be00e8c8100022ec400d8caf10a6399c72d8c708057003c647801b173e32ba012c04f096e32ac00d8caf001e323c0008bb1003e24e465a8637004a38b42a48e0100022ec400d8caf001e323c0228935182633946748bc703da08040fb8035190e0c746164025803632bc0078d61191d007600e8c7100022ec40078c8f003e009442583db105a2fec031804f003600bc65184d909be04d433e802a805f007463880011762003c647801f004a212c1ed882d17f6018c00d8caf108a35bc55684ef1b4e2cb40178c271d622f1c62f80ab027a37a401b8119086a2b746f780ed067e10ac20a816502c200c6750825e805f32c400e8c7100022ec40078c8f003e009442583db105a2fec00d8caf108a35bc55684ef1086359c027828b196619644598c9b096e32ac01781210a6500be0128845001e323c0008bb1003e212c1ed882d17f6369c00e8c7100fa335c6dd8c87178e0a947808c5e805701e4014c0470906164c616402580361a24657401d801e323c00d8caf0c6e38740008bb1001e323c00f801b195e18dc7158ca3009e007464d84b719560124421884b0da20f6c7558ce91b9a2fec6dd8bc68003013c00d8caf001e323c0148c710002328c2688cab1bfe013c0008ca30976326c00d8caf005231c432f80571902003c6478843005e1e4c0128bc6800300046588057190200a4638800518be00c400d8caf0cbe003c6478bd700a6234c5e38c9b17f604e405583c30626017c7148e090a2a3452000c01b195e00a4638865f00ae3204027800f191e18dc3428ddb108a210c5fd8d6f00b2309c5e38bdb027202ac64d84bb194622540008e731b8100a602b8c81009e006c657800f191e00a432e8c9b0976328c0158cb109e60564028402b803632bc02780290cba326c25f8cab0cb232cc0078c8f0d1221146b782a718be00ac2a58cb50dde1042014c073009e003c647801b195e18dc3428d65108613bc6b3802f194613cc5eb8cb1178e00a425f8c9b162e2fec4078e290626317a014c00f191e006c65780730c6e1a140178ca317ae2f1c6b288451ade369c277804f195624e40148cb51826021c62f809f01760bb401687e7013a357a017c00f191e006c6578637108a35bc22785491086359c02784d1097632ac64d893900522f4465a8c13185a081c017815f1ae6317a039c00f191e00ac0284057801e323c00d8caf0c6e015c6588073194613cc03a8fc100560ae462f4075803632bc32f80f080af013c00d8caf001e323c03a82b918be01fc65982ad18e2015c00d8caf0cbe003c647802b009e1d2c65a8939195612fc64d8b1717f60cf4367407f801e323c15c8c5f003632bc31b865900e6328c5eb8bc7101e2fec19580f080e7013c00d8caf001e01cc6474075994601ce2688fdd1955013e039807f193601d40078c8f009e2ec400f801b195e18dc422884b1ade0f6c55684ef011e2f1c04b8ca3112a3a446588bfb1c9232cc32c80a3190238ac7608c708147003c647801b195e18dc02e8e2519a633a462f803517ce304a04bc08f178e006c657800f191e013c5d8801f108a35bc55684ef012e32040a48530812f212c1ed88430da201fc64d800f191e013c5d8801f003632bc4168bfb1c92385c659867d1cb231c2047c01b195e003c647804f1762007c4228d6f155a13bc42583db00fe326c7678ce519462fec70b867d18e2012403c81210a6101fe0078c8f009e2ec400d8d01195d01d60278bb1003632bc0078c8f00fe01d46808c9a80ff006c6058cae80eb01d46518c87001e323c0278bb1003e006c65786371d22390c5fd8c2d1c9232cc32c86871ac621145e38d6f00fe32ac43a8f2c80ff013c5d8801b195e003c64785930f0a31c47cd8e2703f6304a03acc87001e323c0278bb1003e006c6578073108a210c4258e511ade1b4464d8aad09de0f6c7218c2d00d23b5c03f8bc7011e2fec0228ce900ea08047ef8784811f04f4298407f809e2ec40078c8f003632bc039884b07b6390c6168e51193601c41008ded1955))) (q (q (ReplayFast.packedGroup 6 0x2ec5f641fd8a7e2fe40de816188b2366a070c05514ed02ee35d86b5037902261128d5280af106402b405f88322e5202dc1cf04e1013e06880e080970dcc5e7401180be00443d0842b00b614fc2ff87d11bea1b642df804b1a3e013c5f686fd06120c3c2b6873308ea3b24418805512821fdc4188f2700aa290a02dc05f00221e843028d5d0252034404483790a8a1bfc6bb8d1515e61aec35a83130c5e1c7423c81610b4a07f402d80ba82c3170c3a08dab0a6e327c6458c5711da3242044cf4317b205843d0822d129a022412488311076349c40082531e4e28d4506843104b1092602a820f9f8e29ca044cae70832292a02fc5c7041e10ac12480110f423d0c6ae82890252060406880150112017c08cc5f10be629ea02fc6110f4620c407a8ec900be02ee29986ec8157149c4a040638be62702008c0ab13923dd405d8607053618147a18d5d01a23dcc12f825d0d9e0464008806500c6151437f8d770d761ad4189862f1ad61c743a1867e8537181c21a826104be075456e428d8be217cc4e1426b8b8a2c2a055c7a104d602ac14689c50a4e17cc42d883b100226e449786c1083210f41f08bcb14bd0a3e29389c0851b271429385f313620d545fb841913710a2e29f85fb0a0509b600a85c716161cbc1364289841e35740688f43030200540e785c715e61cec392822100be1692138c1c5002902262918dab0b8a0224137c47509ad09ae59c826a84db171400a80891e8d09ae0c78bb91e76034400a81cf04d3171c7cf40bb885617fc2df804b0176347a055c5c7041e3db40e5860707fa2c841108c390302027c00a80ab009617742d08f130b45099e3b78aec834f1c343a88348804f0e647468d530c4e009a008c0110012069a131c9510b6e2a0a12cc2df179d092e14e8d5482cb05941a24061883a0182122c41b17e905f620c843f0fee21dc3a98d271a361fe43ed817d0dc609a41c740e181c200520bec8770eaa198438881b7048a18840be8766848b107c43b87550cc2349c3888663078206dc1c6826704d20832121c605031e1bfc1fd8d771a4a3f12003c795000d09062fa80bc83ef150c0fb423796e22da2115c3ef1835089635d86b50c5d085e1f986ff150d00c621a82df0856083c018813915ba2bd45a08260806307040c08030842b108411e421380b607aa107c42b048908363b287ec84173974689420795ba2dc2093c35700a1049658c8127024a04cc3d141fd9e863e6c6ae416582ca07f2100cf43030235747ba813901a62bd20fec06703cd07ee1148d2710ee0f043f540e785be0d6c07341f7831220920fac40b0ca507be04c815083c7026410f40c58b9603120e9c275163d07363818b6a837f0dd467341bd8e3a1c6431741a3883a06ec55a415f8d761d3a05dc2410336057c7cd872900ca02ea0bfc6071ee6098a0bbcadd04c105c60e78d5d02db034c071801482cf114c29685df0a3105061248f510806100406a80cb028104ae76e80dd0c0630540c0812a82c7063c5dc8f3b1cfa073c040821a82bf181c29f85ff045a09745458ea91ee5056e303813d04ba056c545415d8e72354a0adc0cb1ee505662a381d5030e2eea0a5c53f0dfa2fb42df8b90829305ac76f4145813208620a1c1c3039a39f20a0c413027a2bd412d412b8496100409e825b1516071c0958af4827b042c09e413f9ede04bc09ec107002904ee0c88249182a3d4420180d308262bd400a84010b9a2c3c12d4139886a2b7412d413787ea04d61488028826304bc21985ff04b609840e985e51cfa01c4096412f82163da2096cd7f1d0104ae2f28070825310bc3028f871f8a00f40f484650c9a354a091c3ef00f9045e6be801508b615ba08ac5830ea5041670a85a10e3a385a019c03300be028207fc36d154d000e1ae800281e30d5458d40c98136086a063c3df0445031604d821e8177181c79240b385220fcc21881e106620d3a057ca2b01f22722051cadd04c5025e16c841b153d023e2188291068e2db420783df1611021e69388771f9d01fe37e8d53151a3f4203ec36d1da901ee02a882708e101e62188f4880ef2d3411b40758bf61bf42ef856d16a21504359862e80e732141df8c2a80e339f43c480b480db060473e406b83923dbc10c8107021635f2030cae90479017611681630bdd015e1aa8bf680ab17cc42d4053885e2b12028c41b17ed013e00a81a1034e0344629404b8856092a024c10f0691011e38a8598808b0114023890502f624ea023c17302ee263a022c97b125205d451f403f88322fda01ac427093500be1298d291a2d00ae37e8b6a805321dc6938d1b1e5e1d4a012c5ff1afe2d5a00fc6010e9d00760898111002a2da4337401b879e0f3420a40178c6a005a007c15b009a1d5a002c04d014a1d7a000c01b195e003c64780010916326c242806d0c6e213400d8caf001e323c00084a517621274651848b1936001462f82b919023b642508cab003a164c6168cad007d007600d8caf001e323c00084a51762122c64d84851dfd001600e8c87000212140078c8f003632bc2458c9b00da128465584a5176200141078213185a304c63287ad0da2308403b4005803a321c0008485001e323c00d8caf093a328c2458c9b00da12945d8805f094232ac5988bc7000a320471d814b18e23a2c6098c650f5a1b4461081be800b006c657800f191e) (ReplayFast.packedGroup 6 0xa8c1bd85f30c2220ec400837f0006106c093843d07ca23a2001c37f0be6184441d88011e4e20cc3ce892f0d820dec008800300ba0d64589896f0706345c1a88acd13c60fe437f834b19fe044401d4383802227a21c0c41b083222f21a5c43506961c1c2078b6302fd0dfe7b8800286f7000c3038e9d00b90dce303822f0a7e16fc2fe86fd0bde19ec2b68d770c9a1a7c35f4341923e1ddc48540038006253218ec35708363ec2001c003063a0d0429388b886830c7400180110be6184441d880111723d644d6431d80060a8c2f986111062349c43b805d1a361d4c0d6870d1e1a0dca128c2911e9a0f540d68251170d04362188dde8007000c4e440e183360624084810d0029000e00185f3063a297c1298d270fee3c9c0708b0514950c762f9805d063a183c2dc809d14d90c7602e88311a4e0c7468d409d87e60d7c148809d17150c760d68f228007017400189c90be60d0441888331076349c3ce88011a363c9c0d6831d06f60dcc3908c1b07be0fbc21e841b12c1000e00189c8848b0fbc122400380ba17cc00183418c1e26740fcc41d06fe0d0421e879b03f229aa001c831106620ec693879d1002094c68d8255063a03d4001898686ff347420e834103fe10f21bdcf2713050dd620d895286e720c4693825314bd0dae2db8a7286d300444fc4359802223121a4ca11080e25da141c70b033e0a0a17dc93f0b720bea1a3c6f70db90d0e293889683e307c440942fd807a0bf20b3c5fb02cd0d062fa8f7c861f048418742a3854623f219ec3a5165d0cee1fe8d70838b16b47c84171838a05c2198c3fb1ead0cbe0088a80837f1c6c0df4033896a00ca196c43115a90c66218862885e7106c19642e988460bca164c5f11d8d03ae21a80ea848b10941e941a58be209120aecd1d03fe36fa094ca4d113a268202ec15d0bee017453b4089906220ec043844080bb057429388fd02ba01742918089129903fe2db89988113170c2f989c9145603fc4ce8605085e0224501841b06363c843fb85b71a4e3b2453f8d1b04aa11d429f8fbf17da066c0c481ad01ea00543f08e7d05120ba435f40898c0a170c04482c90832292c58285451aee04a411281a509a90b2651585c31e4221cc2db8a5f14fe1bf456940ff8be6107444e8fb710e60c62070c9c914be29fc2db8d9080bb29dc02e894d0be6181c4ce8a2b083a3edc44e80ff1406292c3fc80e10f3a0b22195c3e51b7d0ca62f88a7a82bb057451543258bea17cc4b8415d82ba17cc53b43238bea264a18ec41d1a3a07c421e415d929a05744e48611106220ec693880104a60c6c793831994be292c10b8a02841b1124223820c862f17cc2f8894286270d4c48f40ff887a0f9452f80ff1495057602e860702ba288418989930bea0c8c4fc4313932617d4189415d863217cc18b85f302ba0c744b4832388360d4c5fb431d8be63edc30888330f3a34745a4816b1f7e27fa18dc35315950c662f9860706250c5e49189730c2220cc3ce8d1d169205ac7df8a26862725344ce889d0c2220cc525879d01c22d2453f415d92123edc48d405d8c0e01720adc41b087501763028d5d1eea0c4c065815b1ee601742a384ed02ba354c39285a2862723f41518011061e00441b18b44861f1a5c1ab89d680772bac7e24037850a00ec01b8fc486171cbc3a285a486131cbc3a285a2860f11cc346871d0cfd0bfe41e8733062d0bf67518ccb0e9d07a611181e909b50bee2db8a7085f309d456f8d4883bf0a740ef857685ef149c51242f586aa2ae457642cf8c0e072c05142cd8bfa3062079c6ff01e50b2e1128d7681e70eb45bc80f28023004447e42c588ae3012070c5bf0a8a14fc5ba82bf044a11cc6f24011858a0044571841d01c220cc5518a7685932d1c53f42c7834a1d22161c6af0e9104963008cea8177149c4c94011802223f2022c355087d00460228011058602ec4ce85f5024a272205dc5230b8626742fa8a4b0176227415186bd1a9a29fc4a68d930dbe2dfc0bd81cb1c2a3d7c3cf85390a2e20842ab42c3808a004452582c3133a17d409282c70f3a2c4c68e8b7f138205ac58689c6858f20cc30842c3949601142e18011058a02ec2fa85c300f6184444e88330f3a340c68e8b7f016e05ac53982c312910b16008899c8587072c7df86bd0c0235340af87250e76385459f821f0b4e2c0a160c5f50249011602282bf8b7e14fc2fe842d0dfa3efc5f68d4d1e210af62fa82b78be226620fec5bf186a16fc38e81fc820b072c3038104808b004415b85c71e96011215bc2b50a6a327453685b514fd0ad67de8a6c8567149c13340bb8566072c05d42b38b7e14fc15980bb885a02ea159c6fd0bfa19ea157c2af0566122c5d742b3992a12945d542af9912323424c8ba882bf10b437d815e855b24542db89ca834b10b43468737044a1d3a022c1a50af236ac29b8c110e5a1d0439c8745008a000464f8ca11906196c31a86d5070e1b94430886710d21da438b8c65077e0ef462b8c2918ce20f4153859304e105ce19488a5112605cc46e42ab88560054027818d0499022638e80888023004447e41d19baa38ec0e842a5906220ec3318aa481ff0fbc07f42a38a4e29da150c7390e8a0eb2144c0b51ebe13ac0de4271976e2cf45d98d1084b339fc3a48da104931a34348862e81131c643928088814710d405140bb986a)) (q (ReplayFast.packedGroup 6 0x1a542e781e90e9104fe04c81c9043206040c6813e822f17ec08b42978b8224f20e1c1c31731024626c8d450e4d02160488085002907d67b68bb9027905a657a85dd0bb6097c12e8409021604f456d81688053349c0fa802904aa0a5c07a8cd91dfa0052097cf6f039204bc1f68368871f0234751438d82121c1a1c5c6e71b7d0e2626f877905a90e1e291814e8707026469d437f8b7e14fc33d42058a5a172c54d41e18c0e052a0efc2f10fd5059e347862e80ef2a340b58077040a02dc2d581668093043c1af829103be078402482e71ab5047608e8748865b1c7c196426982d609a20b0c70502c1049635c812486070b6418d87cd060500de21786051e7200da082c1051ed90dce20783711f750dae3ed87f902b50da6083809903060862035c09907e201aa17ec35f05f9091e0c6824680c317e403043598396171c110414387fa02640a1829704421cc41ec41f5881e07d213cc69304f20b521a6c5cf0a5d00ee7d48435021e07040e3803a8693175c2e683fb013634e2194c09906be0532191c0810699008e04d80228307060c0c9801485fb0fc425c427f84fe0052170cb791ab10b163cd879d010e2be214ec7770f363ddc3ad409786a60f841b3809684a30d746a841df86be153a0eec3e11205068e1f081a282530fcc128404b85be10c402540c189be19c426b40bf8252030405f89008253220c0618884812b0254094800314ea2954098c5b10e2a07742e98598812b0254302842f053a0b14098802503bd04c60948095053a0b142d88a451e4e10641f387ff0fca1fd408c85a902620a8a162c129058a09cc4e281191f5d0b160948a4302522bc44e04095853a16c409482c5045e10cc170842906da2a841f7809519da03cc773859885c304a41918fa7107620047938a42853b04a414e409596ea1c2435083ab012a363a162c9c5132e17d47d7429d800629d20eecf17036a0772098c12f0262041c394812d1afe100c06a8e7d16d23ca2144c6c100f1098e18787c4845716ac309410d85ca0432107c605084e077a0ccc8330f3a08e2012c36d086608bc5e782e1084a0b8c012415d84561612094c5f302ba16c42cc871514be04a4107815d0332109c2f985b10c1e20ec40085990e1a3ebc131831b0c0a0cb44d881df8dfe077c6bb4263841e280a0ccc5f30b62166438a819914bd07e62078405075906662f985b10c1e20ec40088330f3a1664386819906361ddc1968976833317cc2d8860f10661e7411c896e82bb083c094800302ba066413187ff0fea1f440fc4263851228020ccc19904c60a2620d843d07ca2992131c9ed065625b20aec1290006057413187ff0fea09cc0fc42638252000c144827304c50a261448a310be60a742cc415d82ba06663fc879d13461ddc504415d8512066451882c502ba268a162c79b10ee1d4c14ec70d06590a2618d8a08847334740b58122833317cc2cc860f0e1a20cc3ce832d0331083e001820f04722a0213ac36107f2017211cc5f30b621664115c71514bd083e10b812883f317cc131860e825304a402a883b10023c9c5254129800607e4107812911bd07561a883df00f104a62f985b10b321c5409481d50836277a0eac5f30c1e20ec40087b70d82166438687e517ea0f7c1a889e3063628e403c8a108253036c094841d12fd04a64c185f30b622fd41a885990f6e1b04307883b10663ebc0ea89b91e8204a411387150e1a08ac505879d0d822f2c1a4422b885a2fb41908a390fe610cc1b28b970de20a64112420f949207e62f983e708321f942d88a8083bf2a841f786a11b1e2b7a091c6ff0245077638a858883ab207c3ce85b10be614ec0ba82391eaa13c42a941a78b922b4a0ccc9d50eee25d2070c35f0522069c0f0405d84ea0be478c83ae804b0fbc37f828116f21c7c5b48c5a80373c5c4c340038006250400d801103aa000c02e802506d2106c008832901c100962178605045a14fc58285bf0dfa3efc5f681db0ada1f8435f869f0ad2181c01240e186d62fd43f283e503b9017600d801103aa0174217860503321c847a18d5d1abe2f6429f85bf0dfa15b456982fc8037017400181d503f2006c65380e10836076c4d38b0506b23f1c4fd40e18006075402e8ca703f2006c012ca5510e6270200dc1990036076c52183e706520dac3f2401b885e1814218822d0a7e16fc37e8fbf17da06fc0c486e90fc21afc473869d01c20d3c14e801b004a39f414441d78be21f920ccc721086208b421383ef06320db42a2822b03be374431781d70de60ea40cc801507560b9419e41f981b607520eec8e106ae279a0edc41b083227720eac0031326075402e800303e2270421a860704be0a6c7b8801103b60dcc1c341db8bea22743228fc70b5616e45338369017a236416288f883ab000c02e81f9021e0774107898507ca10d45aa81ad03aa076c1c1837f087a1ffc3fa8fc706e626521c1c98505be0d747998345050e35241e2897c841f10742fa81f900ba10d40878b5503b607540ee8003113a0e0c1b98387041d0e0e1ae838283f3000c4c989c103e310742fa81f90c1e1f940f8839a870f20cc41d879d10022d246df83e514ad0e0e16f8f2b1e661b046a4870107ca28ca1bfc41b083a259a1bdc41b10e50d664188d2704a629621a5c919111e3d94483403b86ba3cac799842d1aae3dfa001c94d06f6) (ReplayFast.packedGroup 6 0x1bc3e8802e834b2c1c498406f8be216b40d7402f960e24ca00cc14900ba3ebc2d987d10be2349c3fb801906a200bc56589ea8033181402e85b1029216cc69388310c26148c0d987a7061a35dc04a86b3004a10dc2bc81e5045a10a461282631dbe03740b5801904061d143a0806f02a22abc19e82d48293181437f8d770d4e10a402e8a2b004a0c943e8814906da0fbc1d58265060626b20a4c02514560c940d28095054e0d8c0a483250b6206d452f83e50f32345a153ca2b004a0c9415381a5834a16b448942a7804a15e40f28a2b064a16c40da8c45189217443968741090a312c62386d50c6a19a437241b5836a297a145caff00c106be1cd81bb14bd00660908faf036616cc2e98bbf0f4e349c0d5830d0ed620c410185870c26006424981ae834b24340d2891282e302544a240878c1e0b8c043883082c72fd41cc8374823317d42f8895a80bb017454040af812a254202eca2b004a05c44e480030b8e0fec37f82cd023202bc0b1832f133a107408d8351058a01720b1c9c9015e000c1fd85c7133a0d0417d811b883a3f34785843f02d617dc3fb809b1a4e1e2c10f40af8006058c121869706c614cc151811b015e30320b8c025145627240b8854508521bfc571801f0d9e1ae4359862f037a0d0419585ab133a07c415383fb05161d2453f868d0b6a29b2153c54505620a9c0b583131f9905c658284270a8a28ac01286ff15c6007c35c86b30c5e06f40b883490d9e0ac453f85f1073e0bee1a98a02856316ac17d852d08e6092418384dd05621d221cfcbf50836280a1a4cae306831a5c1b1834082e3109c37f801f0d721acc0de85450c5e0fec2e381710e9219c459f434182362fac057c0af11f9059e2a284290dfe007c35c86b302cd0cae4ce85f5083a3c82192c35313590c0615a8c7885f3106c57342f7835a05ac1ef81e285d716d4294860c85531bfc214801f0d721acc1fd85c70a8a059e0de81670e91058e2e38162842708741098d3884eb1c0c1fd8ae506e21ac45828273152e17345ba8fd31cda1ba434a8c16836f349c3318d1b04aa2fc46a581b704e9075e20d81d684eb0084002420f8a4e2912049c5cf012635a20ffc8db0a5228f20fac8330389066677d8fc682d3280c7b3899c825f0d044a340f192163d9c48f40db93323d9c4ff4025804a292a06ac0951255009601280f101b605a40cc80d512e60d241fd80d5064a1bfc0978a27145216b46da839910660d443ce805c825f28c4097841d044e0d241fd80d5064a07d43ce823d1a3a05ac7c783650ec2289c0ff85ad05e2166438a89d083eb21ec4198f171b6a285a0ccc095124505a60b4800281b70094078803501b625cc0b4812f03ea289c5148db5106221dc78b8a1a81b703c401280db006a25ca06dc02504ea036c17b864505d620ca06dc70301b6083c2d581990c89083e38180db07de0db42148b750a0a2a841d586b30e3e3ba4154874881b7083c68e816b151a036c322892315fe16e450f42f785ee16c42db8a2c85ef24942d6892684eb009413a42eb8f3a347454c892284eb3dc413a864501b720ec40080da84eb083c68e816b12460a9c175420f8f3a1fe406dc92306562852030c35312dd00960788061004a01de06d899c804b00942fa807715c61bfc1fd81ff06a20be20ffc41d0bea3f345fb839902d617dc2d58ed0804b036c0128ae3012a242a012c5f515c6009437f8095000624dc4a88f1710f61e7413a4077883a0bda030c07700c107ce20d8353060105d652f8f17134501de7a9899d02d207d4501841d0bea0d4c5fa8a7f0b5a2a02030c0610dfe01dc04a80031216083c6a98d5d0d4e02dc48f8f4f12a2297c59b87c880ef3d144ce406180c21bfc03b4061846a02546ce831300c2251a03bc41d140625341a9831b1f9a0e643fd81750b7207cc0ff830d14fe01dc53642f7816e08f45f8879d07be20cc17b85ab0c890bde06680d715ea087411080810305062e381854303160a8474d41f587f6173404c8d3882d3171c0fa40d59a7e3cec06a80cb02d107d60fa819303ea072c046821a85c72d2c1cc8bf50836226a0a5ca0704822682078c14b05c603c446d82430dfe00945a5832f11d21c542cc85ad11fe065c56840f185c60cbc0a580f1141a090c571802505ee0c941ce8a1a81e3292c197824315c6009407889970176297c2f9839c81e31074078804516b62962171c2e311aa0b8c0a588db1ea6229c37f842907f6098c46482d9083a089c5658fcd0fee05ac54287ea873b1c542c242e382960b8c5068f5312ee09044eb42e38296292c1718f5313390b8e2fa876d14050a0621283fb045e10cc1b68eeb05020b8c38f4355887e2fd43fb85ad10ee3c5c472412786aa106c18d812717ea1fdc29385ad10ee3c5c52b42eb8b6e289a153c70316cd052e4a6822f029610cc15388df11aa0fbc1b684290dfe009404a801f04c62324353841b06361f345ae42a782960254525860108660fbc1b684290dfe2b8c6bb8aa107560d8c35c86b3015a0bac058871f1b0a0a9c5d043998bea3f5a0a5ca4b085208bc04a860115c6098c1cc8a1b1a2e04c43ff8a810fea181c7e3814b145d0e661cc87ff0fea0e74540813114bd0e76300822f0c0e052c1cb43999a2e0c6c4f743979f8e29fa1b4c5b7140d07a62dc8fb2831b3ea4087809918d60ca40e08cd90a5e)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc196806f0fa22f7c0b580cd14be06c443983e50622106c1b440cd801a1f4452f83e5135a0ab40eb89ca817f2c1c4c4406f80de00d41bc801908521bfc00f86b3065a07c452f837b12dd01be01a8379003210a437f801f0d660cb400680bf00de273205fc03506f2006421486ff003e1acc196800d12ba26ec1f28bef0b720ab40e689be81430b9408484e9019e02d2033c52d184500d631186250249005e29a81e4801b0de400c8017006a02fc1ad8435045e109416f8ac1001a043c7a083451efe19e406b80cd00ce3634554406785be10d41a28703110e0a4c567400d800608bc6a1842505be1c0c21a80670222044c0508395062a003436c83b0801b37bc0cf800d0072097c2f18ef08143044c08880a10db23382050c42505be34cc7d680a080cf0fe4001822f1a861c0c03340bf95c600d2050c42505be10d411780670222044c4d24067886a096c0b28886806b019c1bc801906be00d2041c5f50be6241a01ac03506f200640338017021e1c0c21a8b75109e1ba435f8d8d0c9e3c541fc8ade80ff2df4419403586f20064033835f07f20de400c801700ce10d4381810f006a08bc2148b750a0a02841b9841505ca00540418acd01e6363201ac5fb08b6067c141803500fe15d42a08fba81430dbc0c5407f88b6067c5b28b7280cf005c5ba870306f2006421a80eb07f20ecc033809501561ba429980bf1b1a1ac40ce8b611bee0ebc2078b7a80cf005c07583f90e060ecc5ba842906f2006428286b3035e0cb454080a10d6206745b0896500ce09f45598513075e01fc2078371056a2b5c34782b90b563e54138861314a604c416a40a1802e10a40d78a810a0a0de400c8b750d660cb407583f90e060ecc21a822f014201040d981b5081e0dc41b7862f15ba0a54347826105a2178c19e8e9b05aa08aa0dac379003210a400b850516ea1acc19683f90e0602840d78a810766062c1d5813905762d7c16a86130c2216ac2d785f515b22412020c52300820ad20d9c017085206bc54085b106f200641fc870301422dd43598505076617f421a822f0c2606cc207837106de18bc56e82950d1e098416885e3067a15d45468daf175906ce41a830d1062208c21481af0a0a0fe438183b3086a08bc0c58415066e3b6c1d58add02720cd40b582bb035a2d7c10181b30df219fc56341b38e1a1cb42c58ca509320f72075c01716ea1c0c1bc801903661ac40da86e91abe36341fc83b304fa0b9c07541b5833a2dd42148703086a1414577807f055e0dcc15041b3836602540558533017d06ce00b8b7508521c0c1bc80190a0a1acc19681af0366062c21a8429045e1054172870307f20ecc76d8139002a040456680f30d9106ce21485050bfa2dd421a836f06e6044c56e81e708b6067c15341af8bfa08bc0f04169812a000c4a840bf812a02fa00bc01702b302544a640f3852a1a3c16940679f46081c6704035881e10145bc401786f2006400b836d07de07642378b58802f0de400c843507f210a43008d770d72005c0878fa9006a0d7c1b980f2802f0de400c86011aee1ae435986ff08520fe400b80a100ce1a3c15d8b290c5d028615c827b07560ebc14d836f020204e2033c01706f2006421483f9086a08bc033825b0222044c19c83331a562692033c01706f200643008d770dfe0fe40338159103a35747d18a8116be21bc28784d90ba20ad464e8a6f0561019e00b835106f200643008d770d721acc57186ff08520fe421a80f3081e0dc41b7862f052a06cc56e834f16221d242d5816905c5005e1bc80190c0235dc35c86b30dfe10a41fc80170e561a3c364862f159a0dc41a3846f05c23b6a00bc379003218046bb8ae30dfe10a41fc8435045e019c13d829b150206bc12d825f0222044c15785e5134a0284704833f090a06d400b85b105f716b44a74017985632146548ca5002e31a20dac1b5099614620d7cb2702020dbc76d40678d7210a41fc8435035e0b4c12d837300ce11bc07942d5906220ec43b880105aa3d6444b42d59e2e245a158c5ad0b5e24ea13dc27b16490abe088811307f2338205fc0ef069602fc5e242a7966a15d214cc52318460ad2145c3eb097102ae1a180ab111d09ce0e286451331085e21a822f1ba21bdc1d641e5856a32720b2c40f02c906d626784d1035f044c0888435045e0b540d782d283670a5469541af867e09ec4d2417f85ca3bf20acc43502b22bbc56e8b7102fd06ae31386230e4500be017891280df04c44dd401b8d2a0b5200cc02500ba006400d8911160e085c49b401b80322b8c04a401980ba28ac012842900321bfc037801b062606ac1b683ef02460eac0b58265035e16b44a78b751f9a1a9c1818900835f0c4c1cc890a83570c4c485841d087e1fdc0d3cd27153a24da00dc6ff085202542d881b30b66007c1cd87a71a4e1ea435385d30bea0c343b5883110fe06ac2c386130e1a006c1b683ef02460eac0b582650406124c0d781a7132106be2d98d27106216c40d9839b0be217d44b5828b060501be2bc86ff08520c9448a80950b6201bc00f836d07de048c35986b90e3e05246f581a70c5e1a3c14c8db907b2158c701880900d20abc4df4149864a04640b1406f8b620e64098895480330174515801904e601bc4a78313038a20ec4008acb123d01be00c814900ba3ebc2f8827314fd00660a4805d0032) (ReplayFast.packedGroup 6 0x7143fc85f10c1e16ac039805f14320c6c4f640ef933a3a9479e810f013203bc0518b7f0f3a1fe402f8a5c81df10742f885ad038a2fd441983510f3a34140a640cf803e25fa066c353017f0f8461d40a3803e292204fc01f11b5021e38683f51e9901ce0e4838280d301844bb40359e2e238a00fc0690be217d401a8379003e0094515800d00e625740c78fc5066202dc13280ce80e7254c13a89aa80d30de400f805d00d2003403980350af20094515832501e62c7c5ba82650d4e0c0a034c073003e01a4515407386f2007c01a8025135901be19d88c0806b00347a98379003e0174006806f006a17d42f88073010e373c15e408786f2007c02e800d017e1734043407392d6373c5838962806b00d41bc801f00ba28ac00680690b5a01cc04f8dcf1341027e0398379003e0174515803500d216b42d5806f010f0de400f8a2b00ba003405f809f035a346c69387f7063501ce00f8a2b006a01cc091816b1af61e743fc831a80e700d42118379003e017451580690b5a16ac16c806f045200341fd80730d6e027c1b281ad1a361d843d2407386361fdc6938a9d14b501a6307883b10020c6a01ac96f06f2007c02e80870b5a003401a8dcf140d00d61bc801f00ba021c2d7800d006a01cc5478b0713c900d604385ab00de0de400683fb003e01742bc8025006a184429180730d6e027c2eb809906de07ac34a80691a81021e4b48379003e017430788330f3a0e6c0dd823913dd01be1bc801f004a28ac006806f010e17d42f880cd12d5021e1bc801f00ba0034012806f010e16b407786ff07f628ac0f6826306c631cc63f861910ce1fa405183b507d1028e05f80a308460d52077c8c7058225aa043c01f14562e9c04340cf86361f340f940cd8be20be445240af8bda2b22051c20b15d9027e04c8f7a805f0a8c54682b4803f003400f802f00df0b346e785fd032e0fec2e685030a86084a00fc00d1ea6007a027c41b0c1e2fd43f2804f1ef220c2027c41b0c1e0a9452f401f814601bc0518969001a03bc02780a3003e2804039c5ad160e27aa01ac00d07f620c44198d270f3a346c79a8d1c803f003407780a3013e27a42fa86110a46107416085450dfe00341fd804f0b56028c214831f014e1e6c3fb8d1d1a0610fc0b580b706a23b6c1d781f9081202bc01a8601003e01cc7dd86b319be22ac0de82590a3102be30885230b5633dc50388c90b6a02646b489f6813f003441888331a4e1e7468d8d1d035a09a2027c0a3001a027c4b585f11f2220c4693887707f603bc4b185991a363c5c0d6804f12d9027e00685f50c1e20c4419883b0f3a20041fd86ff083a347421f816b06a2027a051c02f0146257401780a3023202bc2d580cf019a03ce4e585ad1399033637f800d07f6059c4e280cd137d033e2da89ca815f00bc00680ef019e2714057860f106221dc4e68f171375033e3bb879d10661912057c2a90019028e4ce831f001a03bc05180af14c5028e00680ef07f60c7c05185ab0b5a16d405780ce81df0fec21480470245033e37f8a6514a601cc52c80cd8eee1e6c34a8877058502be00683fb0bea106c11480a70f361fdc66a8d7b087a10fc178816b1db60d943f983ff11021ea432540a78bea0b040db40a38dfe00341fd85f50836183c5fa883110660d443ce8d7b02d6027e76d81f908122bda039c5450dfe10a401a801f0d6606f4124874880df00bc4d4404f8b8e01ca002cd1b000a0952023c36d1686060c021c233021900be0068435005e3dac79e8fa9038e02641fd835f01e6120c021822303060e3442f818c808700347d481c70382043c1948cd9069a31aa017c435001a00bc5f08f3b031e34fc2ed82611c520fec67f8739044500be0068429005e0db40e483ed16862a8470282e5053e060c10b402f801a0fec37f8043008e0fdc0378533009e36ac1bc800d07ee03bc54083fb03da320c6508bc5009e33ec645809f193a16bc2d6802f1141027e31f872d0e82000464f86d50dca219c43187e9108a0fa43ea83bf19223c1461440478dfe00341fd8429003e0fdc0378047056a173c04f406f886a2bec2888176808f0de400686ff0852007c0218a8107f601bc04f80170b5e16b402388ee813f027c34a8221023a2b62037c1ed0b56173c396874104e614d400088311906327c65086d510ee18d437288670fd23c5c1f4404f8b9e027c34a8d690e9206ac232402f99da1844418883310ee1e7478b802e808f00340218a810b5a052a021c3fb0c0e072c2e38bb90146064c5c083ae805f295c5898988801b01bc1bc8019005e0d74122806f06f20064017835d05be3c7c075800d022205a2017c06f06f200640178d43063217ac2f081bf059500be07580cd01560034037832f0dfe044c3e88f431aba354c18b802f02d6061c05b804f0d4e18442d6853b0592010c419881b103e154c31f8047019e02bc3d184fd089206e405384e30ece1614389870f0c41011e023890e822702ac04189150c22069c41840eb812a0336571806e815f313c017406f86f20064006806f0006025406680eb015e044652f8b07122903ae37f8d53045a10a4218836d07de0eac6e8864f0659033e04a8003034a05c2066c06f012a0de400c800d02d224544a3812f123e242c3cd8d2718de346c12a8a9d06a206b407a828b126d01be4a6803506f2006421486ff003e)) (q (ReplayFast.packedGroup 6 0x26ea03ac0010a4616ac06785f5083a2fd4307835110661e740a98d02806b007c4dc402d82a60852000c02d0b560004309883b1002106421f8351006901c603482fd14bd00d604c8154800316ac30988311a4e1cb43a087450e72171c0008c9f1906328436a86350dca219c3f4800903da007c52489b7153a0fa2016c0090b8e18242d5801f0c0200b401a83f50c2620ec400804100e203640a385011f1a014410c4071883210fc1a8806b8132053201ac613106220cc43b879d008205d45bf811c805b171c2d580a1065202dc06c802d0e5a009a016c01f0c2620c4419883b0f3a20040168035149101460d482311c1500b643b802d006b017c52f402d803e044c07785f11a05009e1fa8c610862070c00a4009804e002401a8a810a7e17040e58607005a007c2fe86fd1f7e14cc151856d032a06143bc82cf18ae00941b182631a1e0c241c28d08805b009c0048a810b9a17ec1178607039614fc2d08e3903fa139c2ca400b883e014477a843c8013009c79b899d0bea009c2e68009006a0a8c299806b193a297c0e48c290b061612004c027027600b452f8433039200d401385cd07ea0024005826306c61bf4038406b821a010600f8a4a805b009c37e8027006a1734020826306c6021c555816b08a6177c0358025084201942fa85fb005a01d470485190a463d8c11d40878a6a0c0203ac26304ba178c03a8e9a80e315e4570825f04b6178c7048d9b0a3e114c28482b508fa310c68685811a1500b601a806b0082098c1b18025004e01942e683b5003e2bd403884e90bc60ddc01684010816095c5f680b50a2639d403ac16b1f9900b6274822f04c22aec0164071810e366c3bc84530a6a0ad46878b931a11010601380650b9a0ed42bc807500e2009c2bc83b50b9a019403a843500d617d401a81c115ea2b740bf8261016e178c0208e9b1b3605ac2898bed082e3d8c11f40878422082474d406b806a033c035826306c60f845c7402d81621d3428f400b8272061410e40098b9a002c004819508b636246318535005a3c1a035c0270dfa009c2e683b50af20194035807580ea04e40c285431d3501d621a81c102022b7474d85e304c101ae01380650b9a01ac038c139030a086a035c02700ca10d401a80cf0b9a070457a8add02fe09841fe80410bc6366c28583e1190501960ca845b1ce901667b6810b020e35f40e585c10192016201ac035004e17340398a5e806b019401a807100d60f840928a0880e3009c0a08968806b00d4032806b00e217d411383e1024a025c5f8875b025e02dc5118611021e02641c34071804e05044ce406b804a329c05140659e2e2204400805f1e2e21ec3ce8035003e009403889df12fe01863bb8a44806b009c03580270b9a014c01a8a8100b314fc0824035804e00d4012812b00b2297c03285f50832018405f406588320f8403287e50b5e27da032c419019901660138035142a009c01a810d0049014e37e85cd01360814229852d01821ae403a40359d3a3ea405085e3038e070408b402794fe00d4043809300b2014c7b68a811ede3d0c0b58d5d004e17c403285271442049c4fc40658a7616b42f8860b106220cc43b881f1e2e15542a98a550dbe11146a98a6d18062acc13185cf1a1900d6043809300b2014c7b68a811ede16b42f8803510fe1fd4151860a804f021c049802700b3021c60a80931e8635740c080d302da2bd404f8a811eda0164032830b06b1027e2d68201004a17c420c826317e9009e00f8435045e3d0c7ba8d5d180e10bc07682e5004e1052049ca03010e027c038802501263d0c6ae816b016e297c16c835308320f841b5815b07221fe436f87cb060a354a04fc0711455024e1fa813e80e33a747d4810f0bb617940e381c11cfa01c41238014810f024c043809f048227fa04fc087018623e2049c999010f267411385f101861074043802516fe05ec3cd879f0f3a21dc3ee87f91066017c0e28a810396352c3a9860f1f9a1d541ef870d0cc216ac70a85390bb21a6c049843307ae0d943f580a906421b1c42a885705ba1fc417787170daa0e4a049c41d11c6090402289d0810f267406180930392027c5bf879b10ee021c3a9409f803e027c12089de812717c40918a81027a2dfc0bd879b0f3a3f3443b88330ea6183c308870d0b5616d42918fa5059e353c1518455012504f62f8801f013e02f44ef412f883a089c4188833107621dc3ce88010ea608f46df8acb0772077a091c01f0b5a0714418883310ee1e745bf8f170732235c1ab89d881df3c5c4bc40c782d60512061c123018e030c0778227144e3dbc07a89ff06361fdc3fc87cf07ea0bca091c0ef0186031c0918025024a0f8452d41259ed610240e58f6d0bea352c5f7816b0b563cfc088821a8247009408ec227023a298450280971459047652d810d9e2e348402f40c781de2662061c0ef003e3a9404c8fa9021e3cf40d681c70382043400f811d148e030c5308a7902462812061c5f5003e030c32286110b56148c0a780b71bce031c5f840c3906220cc43b879d1e2e340c4f580c314ad048e1f0875a823b17d466c814f029a148c1a88d8082273c5c51b410d930226244cf836707c221f2077c0ef133a00945bf879d10661fe43cd8877084217c408681cb1eda10f41ef87530c1e1c342d58fa504420446046813c821b00945bf879d1066) (ReplayFast.packedGroup 6 0x10f40b583df00450146029823500020144000800900a6019402c40518b8e04147b680510a8e044202cca6d150216bc5f783e114bd01462e381051ed63db4303805900b617742f485470802102c08580511e6630c2036c0530bea0004308860f0a4616ac0aa8157020e02dc06b8af519722fc2032c05307ea17d403981c90b56183c419879d018e347202ec37d1f85016e0e5821a80a701dc000404787da011a027c0270105012e118804a80770bb4000403983da03aa00cc379003100de1bc805c804f07b404a4015883a3f2a004c03b0049001e03f860e800300e400380010012009c41d880100be0052013c5f30c22149c4644015907620044188877000e106400080990012014c0134007803e00244ef40018002002400a801f1e6e3d0c6ae816b00da02dc0658081006e171c0e7822107be013c02d85f300ca106421e87ff0fea001a032c01f13c201944ed405b83b627ec4f885f10b6a1f9201bc001006e0262004c03900120c7447e400980023d0c6ae806d01020024065805a80cb17cc29284450b6a0194419860a80cb206c40f84fa80b73dd402d85c7187d013e7a181811eea09b201cc01514ed002601c8009002a2a040278f590fee349c54e841b06ae3ec45738a5f026e2892027cf590ffe1fd402a89c4807301bc540804f00ca00040c88015085e1bf45f68fc51cea1a9c05b864d00722c7435f8df70d3a1a8458388d511d210c4148834e80cb002445c404f80de2a0420d8065002a23d4027804d11fd013e47a804e80cb005447a8009003e22b445b810d0b5a22bc5fa87b70b320fd41a88065115101be0378f370001013611481c50a7616b441885d91e423d743db85990736138c272804d0cc2040a037c06f000200de00f80371e8635740368a81160e050c52f404f809e021e0e28a7a809f20c441d880106362894049804e80df00244e6801500120a3403780f30c1d01be20d8831107621dc40087550ea63c5c18d843d087e1b0438689bb03aa26c200ac0151405014e21f8351061e014c4f74027803e0e04418883b054a349c43b8801117e09543aa843d087e0f7c19381351175005604c8001003e00547ac87ff0fea3f4c0348a8114fe171c7ac87f71a4e095407b80f51a3601340d687ff0fea21dc20d8ae706ae17c41758bf714da148c5158a4b16e21d4c3868f5f1cde009c52f81fb05b605f2034c1c514fd005600a88fc80c3100c12640418d2a0ff404540159e8a0002005c5f305650006034800b0082000407a82551a4e1fdc6df83df0f4a1e7468e816b10620b0400a801f117a2dfc02f88c7117e0a5c030806e80d3010400a800b0bea000407a82551a4e1fdc6df87a50f3a3474681841d087e3d742d587a3044e007c17883df02d63bcc68c81fe8083002402089a880c32f0c5404041802a002c2fa8009017a22d200ac00b000203d404c8015008209543d28d270fee280c3ce877706362892020c0f504aa349c3fb87a50bea1e8c501879d003e17dc030805f0139005607a82551a4e1fdc00a8a03063628aa00ac0f504aa1e943ce8d1d02d617d47ae85ab1a4e1fdc6df83df11561e8c08480410bea1e7468180b71a3a05ac291801f13be2dfc4ff85fb1e0e116c00a85431d29010607a82551a4e1fdc3d2879d0f5217d4681841d087e0bc46df8d1d044e01041be83fe80cb1c34144400b8016000407a82550f5221fc69387f7003e260c20c805f087e01a41a8898700a71d54360808e80030004004899d13920b0447e402d8f462fdc193892e800f184429289f28003280c01680990002267400f8a2b000e292a000c099005a00044ce8a0300a6010418f808714be0194050848503a101960328a7c80a7007c2d780530346028604e80a0814f1074054409d813a297a050ca6914a6019663783510539014e5228a410eee1e6c693809d153a28e2000c02d0002014c2d580a1003e1bf403280a71501014e02985af14d902a655a85830715029e29f8fbf02c235f41428322814717d42f98956813f1b0438681d4805b000404c802d00e317d44ce402d8c1e027c03885cd0059027e00f89830b9a01d204cc0091391024e6938877022a346a003c093083a17d418d8353058a1fdc7e6823d1a4e21dc0bc816f0172346c12a87530b0603f40038e9e812708a404b808780be029c3fb4035816e07ba016c41d0bea2fbc1cd860f07be06b4419879d047605ac0f14001805a00044ce80350082024c4ff841d0bea007c5bf817b0b6a1e747e687f910660d4421e861107be148c4fb8099010d024e016899d008229fc20e8b7f02f61e6c3ce8fcd0ff20d441a9843d00be0f7c5158b8314bd021e34a838880eb10742fa8831106620ec693879d1002346c11d82f7087900d620e85f517de0e6c30783df035a20cc3ce8ee3047500b60048035005a002401a800b138e2dfc3cd879d10ee1fe402f80e1137500b600589af1352271c1a98db6801700244ac40018b5601d40008ced010e01c430788330f3a2dfc41d8801045200b4503879d083208f4005823a810f16ac676860f10661e7406783991a060d4405b8099069a054203ac009010e00d2000c00100ea00b629185ab010e024c2fa83990c1e0d44419879d0059024e2d582b700e310645fa839b0fca06b41f08070810f16ac004811912ba16643db816317de052438686c106a20f7c1f089b100f2))) (q (q (ReplayFast.packedGroup 6 0x1d4c3868b9b0062009c005802b003a297a015c02b139100c600d8f270ffe1fd41cb402b80360f9c20c843d0fee009c005802b006200d401b85bf1d9238ec1af8b6c806b006c20c887315e2297400d8027006203741f38419087a1fdc43b87530e1a1c04360802b001631f407a8b71156a06b4125812c8063006c1f38419087a1fdc43b87530e1a1c04360802b0ffe1fd463e80f5156a06b44398af1004e002c5408b8d11c607a437e8b6b14a100ae00d83e7083210f43fb88770ea61c3438086c10ffe1fd47e38c7d01ea21cc00580b314b500762188603052200745cb80e303360182014c43100b1006e00d894c803b0fcc00e82371e99006e00d802100ee00a4015800b000200c414780350be60a342f389b4806b002c00080310032161438a8243136500ae00c810d14be00a6005800100620a3c031800b17a624ba010c019160e297c0058b230001006e01088910002006c12188da80370de4005800108561814073801b0dfa064403285cd0db22fb473a80d11c260f0c751854300820aaa00dc001001600c445a80010016039c47a8019021a1064151861117ee20c41a8801b11c5009620c803480330004004832e8017002c515401180e2183a005c01100160094015899d0016009400880291f8e29fc01380190b62011200cc00b004a006400880291f8e29fc0908027045e183c30985d51e4e10bc5da87f9140601cc04b843314bd00a6014883a80330044005802500322674015c5f51139006600880271e8a23f2008c011129a0004005802500561ffc3fa80550032011c53b401982420132008c011129a002c012805700120064000405780122d2c45180570546184200cc32f114e00645da88fe80af089c20c8831106620ec3ce8801162a10fc02e843c8023004403b894c8023016c090800b004a004405589410be6015a008c12100222a0400580251e6e019c41d88010055019e02a808680b700ec47e4045950210bc0d7401980ea2dfa005c9c91456002c00c81f10075006600c899c805320047934019808a002c00480190076292c005800f01ba3f140c48f6108323c9c43987f714be0fcc01440458016002400c803b14960f9c0448396806f03742968066805b255c4aa85270739002e00589c880571064022400b805628ac01b805b001a002c5768d2710620714583802d003e109452c8d8714f5016e015802d006e2c1c474836d001a0fb4515801f084a23dc2f9867511fe07142d6853b106616643db8f5d0736207c38787130d8603f407d81b9041a15442a986df02d601f2016cae3003d00ae515802d11fa00ac03780471496016c4a6402b91fa2bb407c8f1d0f4a00b45d382670a5201a40408083150200ac15a40838b622532040c52304520004197857d0f8e138435e8ab114d901a65768d27106201a41cb894c80d30004026c069065d011e5da8000805b00b4515801115da349c41880f90016009c78e8a7d128e1c3438a81c51f6a000452c8a7b14d20fd42e686fd0bfa2ef4163402d91aa23dc0238001085a004447d85f3160e237c20c804d005a3c8447f8dab0b562fb437e86b511d21aec38f8ad2808f009c44b4043884a0fb4021804706da2f245a1827e80ff002449540778f42000203ac79d03e901ce50182b508a6148c5158bfd06ca10540578299015a3372036c89706ae247a033c06709d201b2037c5f114fd00460018011000101b658685bd08a607dc042826f1afd01ae3ce821480cb17fc62e405b88320f9c17a405986be04a2029c4391629014606f86bd085a094201dc009129900d61f387e480433d14007401b81262e0c1ef87e4802b0434481400f82b20026000800f06ba0b7c78f8001001e0d74028800900a617d4010809b0b9e00541ef80350c22148c00d4035906220cc693879d1a3634740d6816b00c90086007800900020d7402985f50a5e17dc3d1861101ea20cc3ce80351a05003e028800900b2003c29180210136000406f8053083a093c35e86011a9a14740af86ef0e761cdc27384e90c5e350423b811f02a20d447e6843f02d61fdc7258064804300240288059001e148c029841d00021af46a68f4b0a361cec6658d37011a039410f8351035a38bc21f400f89de014c2fa803b0f463c2c30888311066349c3ce8d1b1a06347405280211f0a003c3be405980d615e401b8053083a016402d8351087e1fe43ce8a7f16fe292a035c053083a016402d8351087e1ffc3fa8a7f038a2a0202dc5f70b9e026c291800100b6006e13c801b1ad209dc232406581362c0202cc0530bea1844419879d1a0602dc78583510f4603d4035405180a2002402c852300a600042168bed1f7e0afc35d86b502d6061404d81bd1a3a3f34135879b06a23ccc6938fc880a30144004405b80a610742fa83df18fa3d6c5f840598b9a014c2fa80750c2101462e68001085a2fb435e805100a617d43078611150201641a8811b07be029a02cc5f70136148c0298001002a0f7c34a82d3173a3afc0484051800210b45f686bd0dfa17340298831106620ec693879d1002346c68e8dbf035a05ac1ef8573043e03141c7400980120d840004023800210741138831106620ec3ce88011a3a10f40b5837d00460b5c3f54023885a1bf417f8e7480130004011837900122722011c9c900a2026c0298001001210840368053106620ec3ce88011a3a) (ReplayFast.packedGroup 5 0x4601c8018800f00442fa802f000d00c62fa802f913a00ea00ec5f5113a00244a54007802217d4003889d00561bf400e85f500da3f346c0816b005d00760088007005617f42fa889d084210b45da815f17da02ac35a892f0c2200fc38f86c110760d44400801d087900ae2fa889d000a00ac018817b006b01b47e640319126090448e402b85f60cba003c0050b56000421683f5000e001400c85ad14fd00a600d80ff005500460058431000a16ac00d801100322a0400186010e42008c29f8fbf0dfa2dac6cd867b007a3a1c0d08e3b0e69008e00d80ff00450046002801b0b62242400285ad0b56006c00083f5133210b4003c5fd0dfa00d45f64005800a17d430788330f3a101c41d88010052004402f8009126d00160028029002200ec00580070baa005c1b3813107c600940208435021e2d540d684191e4e1c041e287f70d820a1c5b787ea804b006c4cd4007804a00ea002c011024200c4005831f0bea1084003860f02f205bc4188833000a01aa018c011005200ac79387f70036349c12989868053004401485f50c1e20cc3ce840700750016693800480530044005801b006e00a478d899a80530044018801b1e4e1fdc4ac88770ea61c340058d27005100de008800b009200dc020c01b12b100de5788031802200ae00480238036242200bc01b130d005600d804108790046008802b004600542fa860f106220cc41d88770f3a200420380171ece01ec018805f122d00c61978f17176a24c200bc05f1115005601580110046297c00a8a8100061bf42df8b6b002d00565cd801b0029008e0008019004600c4322807b106221dc78b8bb514b100c601180190002006c5da80bb0c2620c443b8f1714bd008e000842d003217f400d8b4b0c1e20c4419883b10ee1e744008f17113e108458a8bef0b3210fc0b583df0e1a1bf45da85cd17da0d442b887490d6a008c2a08248802300dc00d8031002217d430788330f3a101c07885f50c1e20cc3ce8b15042a101c41d88010fea1084113888517de2b2c1be82f107fd004601b80450062006c008883b10023c9c7ac8900806300dc0158bb50036013c018404580362d2c0184037800210b401585fd0dfa2fb41fa85cd006b057c35a871f177a1d2434782248057006c015803900320cbc01b8419008200d43f2404187ce077201cc10d14bd00de1978019003617d430788330f3a101c58a8b7f02e63d9c48e402b8056006c01880358be2036c5a540318832002c2cc87e50f6e027c5fa402b80360af4013c00b17a61eda00ec3df00f2002a00dc01b003a00e4525401d803a00c400d8027085e06bc015401d9502006c79387f710ee)) (q (ReplayFast.packedGroup 4 0x400680091171000e000800d0032002400f800b0036003c44c800315c6028c016400f80020084006400794be0016000800d003e002c001c04b008500060038001001600440878435000a003c0048003003610743008199149a1bf40098a4f06fe2d52009c0030016000400880070262012451c40118006001c4db81f10009001e001807f0003001400380030002004c06a8241002900060028013000217d40038003176a083c3088011106500565da89e28027000c46d40118f3a00040018bb516262912003c003000e293400185b70b5a00644964007800a001c2fa860f10661e740018b491499001e00380031255001e00285f50c1e20c443b80191e2e000400180271471001600d897f0007001400580070006002400780510022004c2fa889d003a00547df816b1a960f8449b40158bea227420c8009123e24dc4a7836700be0f840bd82e900a5004e0028007000600440078009003600a448486fd0b7200945b5898c8023002400d85b1021a00c44814003800e0014008802f065e2a0400185f5113a00ac7df816b0069000e00380050022106400a87f710ee1d4c38687ff0fea006c0178a810006180419785ab00461bf429f8fbf16d615b433d803d1c6e16940d08be30066004c29a82b501d218446688b4a805f00442d8810d126d) (q (ReplayFast.packedGroup 2 0x3c5c43d88810f3a2004681843f016e0d446a440038002003400f800900060a0447140058002003400c8005001e3c5c43f87f5038a0154000801f001a006c57181d31329003e000801f001a000c1408016800b000400680090036229a001c0030002007c0078ae30002003400285f500320044147815c8023) (ReplayFast.packedGroup 1 0x2003400c80050bea107400180071e2e1c5443d88810b0a1e744008d03026610fa001c005083a17d4000801f001a002c16f80190006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31160 : (runProg 6 (evenMask 217) (s31160,get4 s31160 0) p31160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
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
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h80 h84 h103 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u124 Z3291 124) 126) 128)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u96 := (R u128 (R u126 (R u124 Z3303 124) 126) 128)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have u32 := (R (R (R (R (R Z5728 u39 39) u56 56) u96 96) u103 103) u120 120)
  have u48 := (R (R (R (R (R Z5828 u39 39) u56 56) u103 103) u112 112) u120 120)
  have u63 := (R (R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120) u127 127)
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s31160 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z585,(R (R Z5482 u39 39) u103 103),Z585,Z585⟩,⟨(R u93 Z1484 93),Z7085,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨Z172,Z3886,Z172,Z172⟩,⟨Z927,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z927,Z927⟩,⟨(R Z1815 u97 97),(R (R Z7432 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2628⟩,⟨⟨(R Z322 u39 39),Z4906,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1116,Z6242,Z1116,Z1116⟩,⟨Z1954,Z7554,Z1954,Z1954⟩,(R u124 Z2987 124)⟩,⟨⟨Z486,Z5120,Z486,Z486⟩,⟨Z1318,Z6574,Z1318,Z1318⟩,Z2198,Z3375⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z616 u80 80),(R (R Z5551 u39 39) u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z7293 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z189,Z4758,Z189,Z189⟩,⟨(R Z988 u81 81),Z6018,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1832,(R (R Z7465 u16 16) u80 80),Z1832,Z1832⟩,(R u113 Z2714 113)⟩,⟨⟨Z353,Z4967,Z353,Z353⟩,⟨Z1152,(R (R Z6318 u16 16) u80 80),Z1152,Z1152⟩,Z1976,(R u124 Z3035 124)⟩,⟨⟨Z506,(R (R Z5174 u56 56) u120 120),Z506,Z506⟩,⟨Z1348,(R (R Z6716 u16 16) u80 80),Z1348,Z1348⟩,Z2237,Z3456⟩⟩,⟨⟨⟨Z87,Z3774,Z87,Z87⟩,⟨Z714,(R (R Z5613 u56 56) u120 120),Z714,Z714⟩,⟨(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z7318,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64)⟩,(R u49 Z2531 49)⟩,⟨⟨Z263,Z4803,Z263,Z263⟩,⟨(R u84 Z1031 84),Z6086,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1854,Z7496,Z1854,Z1854⟩,Z2787⟩,⟨⟨Z386,(R (R Z5021 u39 39) u103 103),Z386,Z386⟩,⟨Z1192,Z6390,Z1192,Z1192⟩,(R u109 Z2115 109),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z539,(R (R Z5277 u39 39) u103 103),Z539,Z539⟩,⟨Z1376,(R (R Z6932 u16 16) u80 80),Z1376,Z1376⟩,Z2272,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z774 u80 80),Z5687,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1761 u97 97),(R (R Z7411 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u49 Z2586 49)⟩,⟨⟨Z290,Z4840,Z290,Z290⟩,⟨(R u93 Z1076 93),Z6158,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z7520,Z1871,Z1871⟩,Z2956⟩,⟨⟨(R u65 Z440 65),Z5089,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1239 84),Z6470,(R u84 Z1239 84),(R u84 Z1239 84)⟩,Z2176,Z3323⟩,⟨⟨Z559,Z5436,Z559,Z559⟩,⟨(R u32 Z1414 32),Z7039,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u109 Z2317 109),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z594,(R (R Z5495 u56 56) u120 120),Z594,Z594⟩,⟨(R u93 Z1489 93),Z7092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127)⟩,⟨⟨Z176,Z4738,Z176,Z176⟩,⟨(R (R Z957 u17 17) u20 20),Z5962,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1820,(R (R Z7444 u16 16) u80 80),Z1820,Z1820⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨Z329,(R (R Z4913 u39 39) u103 103),Z329,Z329⟩,⟨Z1131,Z6262,Z1131,Z1131⟩,⟨Z1962,Z7635,Z1962,Z1962⟩,(R u126 Z2991 126)⟩,⟨⟨Z492,Z5131,Z492,Z492⟩,⟨Z1325,Z6594,Z1325,Z1325⟩,(R Z2212 u47 47),Z3385⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5560 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z7299 u16 16) u80 80),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u1 Z213 1),Z4769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z1019 84),Z6038,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1836,(R (R Z7471 u16 16) u80 80),Z1836,Z1836⟩,Z2744⟩,⟨⟨Z359,Z4981,Z359,Z359⟩,⟨Z1160,(R (R Z6334 u16 16) u80 80),Z1160,Z1160⟩,(R u48 Z2048 48),(R u124 Z3082 124)⟩,⟨⟨Z510,(R (R Z5214 u39 39) u103 103),Z510,Z510⟩,⟨Z1354,(R (R Z6783 u16 16) u80 80),Z1354,Z1354⟩,Z2241,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z720 u80 80),(R (R Z5626 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1730,Z7340,Z1730,Z1730⟩,(R u113 Z2551 113)⟩,⟨⟨Z270,(R (R Z4809 u56 56) u120 120),Z270,Z270⟩,⟨(R u84 Z1035 84),Z6106,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1858,Z7503,Z1858,Z1858⟩,(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,⟨⟨Z395,(R (R Z5029 u39 39) u103 103),Z395,Z395⟩,⟨Z1197,Z6414,Z1197,Z1197⟩,Z2136,(R u124 Z3102 124)⟩,⟨⟨Z544,(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),Z544,Z544⟩,⟨Z1394,Z6946,Z1394,Z1394⟩,(R u124 Z2282 124),Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3850,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z901,(R (R Z5757 u56 56) u120 120),Z901,Z901⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z7416 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u49 Z2590 49)⟩,⟨⟨Z294,(R (R Z4845 u56 56) u120 120),Z294,Z294⟩,⟨(R u93 Z1088 93),Z6178,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z7528,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2970 u60 60)⟩,⟨⟨Z455,(R (R Z5094 u39 39) u103 103),Z455,Z455⟩,⟨(R u29 Z1261 29),Z6498,(R u29 Z1261 29),(R u29 Z1261 29)⟩,Z2180,Z3328⟩,⟨⟨Z563,(R (R Z5446 u39 39) u103 103),Z563,Z563⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z7069 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2322 109),Z3587⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z601,(R (R Z5517 u56 56) u120 120),Z601,Z601⟩,⟨(R u93 Z1494 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64)⟩,⟨⟨Z180,(R (R Z4743 u39 39) u103 103),Z180,Z180⟩,⟨(R u84 Z967 84),Z5978,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1824,(R (R Z7453 u16 16) u80 80),Z1824,Z1824⟩,(R u124 Z2668 124)⟩,⟨⟨Z340,(R (R Z4929 u39 39) u103 103),Z340,Z340⟩,⟨Z1139,Z6282,Z1139,Z1139⟩,⟨Z1967,Z7733,Z1967,Z1967⟩,(R u63 Z3012 63)⟩,⟨⟨Z498,(R (R Z5153 u56 56) u120 120),Z498,Z498⟩,⟨Z1330,Z6630,Z1330,Z1330⟩,Z2223,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5573 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1590 93),Z7308,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2522⟩,⟨⟨(R u65 Z232 65),Z4774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1023 84),Z6054,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1846,(R (R Z7481 u16 16) u80 80),Z1846,Z1846⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z366,Z4993,Z366,Z366⟩,⟨Z1175,Z6354,Z1175,Z1175⟩,(R (R Z2079 u103 103) u120 120),(R u124 Z3086 124)⟩,⟨⟨Z518,(R (R Z5231 u56 56) u120 120),Z518,Z518⟩,⟨Z1358,(R (R Z6791 u16 16) u80 80),Z1358,Z1358⟩,(R u48 Z2249 48),Z3491⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3813,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z5664 u39 39) u103 103),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1737 u33 33),(R (R Z7400 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2556 113)⟩,⟨⟨Z281,Z4819,Z281,Z281⟩,⟨(R u84 Z1039 84),Z6122,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1862,Z7509,Z1862,Z1862⟩,(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,⟨⟨Z402,(R (R Z5043 u56 56) u120 120),Z402,Z402⟩,⟨Z1201,Z6434,Z1201,Z1201⟩,Z2157,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z548,Z5419,Z548,Z548⟩,⟨Z1406,Z6950,Z1406,Z1406⟩,(R Z2290 u112 112),Z3540⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5770 u56 56) u120 120),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z7421 u16 16) u80 80),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u113 Z2604 113)⟩,⟨⟨Z298,Z4862,Z298,Z298⟩,⟨Z1098,Z6194,Z1098,Z1098⟩,⟨Z1931,Z7534,Z1931,Z1931⟩,(R u124 Z2975 124)⟩,⟨⟨Z466,Z5106,Z466,Z466⟩,⟨(R u93 Z1287 93),Z6534,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2185,Z3351⟩,⟨⟨Z568,Z5464,Z568,Z568⟩,⟨(R u84 Z1447 84),(R (R Z7074 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u48 (R u45 Z2330 45) 48),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z612 u80 80),Z5526,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u32 (R u29 Z1501 29) 32),Z7204,(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,(R u49 Z2492 49)⟩,⟨⟨(R u84 Z184 84),Z4751,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z971 84),Z5998,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1828,(R (R Z7457 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z349 u103 103),Z4957,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1144,(R (R Z6302 u16 16) u80 80),Z1144,Z1144⟩,Z1972,(R u124 Z3028 124)⟩,⟨⟨Z502,(R (R Z5165 u39 39) u103 103),Z502,Z502⟩,⟨Z1343,Z6662,Z1343,Z1343⟩,Z2232,Z3437⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z693 u16 16),(R (R Z5594 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u32 (R (R Z1627 u16 16) u31 31) 32),Z7313,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R u32 (R (R Z1627 u16 16) u31 31) 32)⟩,(R u49 Z2526 49)⟩,⟨⟨Z255,(R (R Z4780 u56 56) u120 120),Z255,Z255⟩,⟨(R u84 Z1027 84),Z6070,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1850,Z7491,Z1850,Z1850⟩,(R u126 Z2777 126)⟩,⟨⟨Z380,(R (R Z5013 u39 39) u103 103),Z380,Z380⟩,⟨Z1180,Z6374,Z1180,Z1180⟩,Z2083,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z525,(R (R Z5243 u56 56) u120 120),Z525,Z525⟩,⟨Z1364,(R (R Z6886 u16 16) u80 80),Z1364,Z1364⟩,(R u48 Z2260 48),Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z768,(R (R Z5676 u56 56) u120 120),Z768,Z768⟩,⟨Z1755,(R (R Z7404 u16 16) u80 80),Z1755,Z1755⟩,(R u49 Z2576 49)⟩,⟨⟨Z286,Z4829,Z286,Z286⟩,⟨(R u29 Z1044 29),Z6138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z7515,Z1867,Z1867⟩,(R u113 Z2921 113)⟩,⟨⟨Z406,(R (R Z5065 u39 39) u103 103),Z406,Z406⟩,⟨(R (R Z1224 u20 20) u56 56),Z6454,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,Z2164,Z3318⟩,⟨⟨Z555,Z5431,Z555,Z555⟩,⟨Z1410,Z6954,Z1410,Z1410⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3550⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z922 84),Z5796,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1811,(R (R Z7426 u16 16) u80 80),Z1811,Z1811⟩,(R u113 Z2614 113)⟩,⟨⟨Z308,(R (R Z4876 u39 39) u103 103),Z308,Z308⟩,⟨Z1108,Z6210,Z1108,Z1108⟩,⟨Z1943,Z7547,Z1943,Z1943⟩,Z2982⟩,⟨⟨Z476,Z5115,Z476,Z476⟩,⟨Z1307,Z6554,Z1307,Z1307⟩,Z2189,Z3357⟩,⟨⟨Z575,(R (R Z5473 u39 39) u103 103),Z575,Z575⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7078 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2338 45),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z587 u16 16),(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1485 93),Z7086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2364 109)⟩,⟨⟨(R u84 Z173 84),Z4733,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z929,(R (R Z5839 u56 56) u120 120),Z929,Z929⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7436 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z323 u39 39),Z4909,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1117,Z6246,Z1117,Z1117⟩,⟨Z1956,Z7555,Z1956,Z1956⟩,(R u124 Z2988 124)⟩,⟨⟨Z488,(R (R Z5123 u56 56) u120 120),Z488,Z488⟩,⟨Z1321,Z6578,Z1321,Z1321⟩,Z2199,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3716,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z617 u80 80),Z5553,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z7294 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2506 113)⟩,⟨⟨Z194,(R (R Z4760 u39 39) u103 103),Z194,Z194⟩,⟨(R u84 Z1016 84),Z6022,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,(R (R Z7466 u16 16) u80 80),Z1833,Z1833⟩,(R u113 Z2719 113)⟩,⟨⟨Z354,(R (R Z4971 u39 39) u103 103),Z354,Z354⟩,⟨Z1154,(R (R Z6322 u16 16) u80 80),Z1154,Z1154⟩,Z2030,(R Z3051 u127 127)⟩,⟨⟨Z507,(R (R Z5179 u56 56) u120 120),Z507,Z507⟩,⟨Z1349,Z6729,Z1349,Z1349⟩,Z2238,Z3460⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z715,(R (R Z5617 u39 39) u103 103),Z715,Z715⟩,⟨Z1712,Z7335,Z1712,Z1712⟩,(R u49 Z2532 49)⟩,⟨⟨Z267,Z4804,Z267,Z267⟩,⟨(R u84 Z1032 84),Z6090,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1855,Z7498,Z1855,Z1855⟩,(R u63 Z2802 63)⟩,⟨⟨Z389,Z5022,Z389,Z389⟩,⟨Z1193,Z6394,Z1193,Z1193⟩,(R u109 Z2116 109),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z541,Z5278,Z541,Z541⟩,⟨Z1380,(R (R Z6934 u16 16) u80 80),Z1380,Z1380⟩,(R u124 Z2276 124),Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z776,(R (R Z5689 u56 56) u120 120),Z776,Z776⟩,⟨(R Z1762 u97 97),(R (R Z7413 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u49 Z2587 49)⟩,⟨⟨Z291,(R (R Z4841 u39 39) u103 103),Z291,Z291⟩,⟨(R u93 Z1077 93),Z6162,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1879 45),Z7522,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2966⟩,⟨⟨(R u65 Z441 65),Z5090,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1251 u96 96) u120 120),Z6478,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,Z2177,Z3324⟩,⟨⟨Z560,(R (R Z5439 u56 56) u120 120),Z560,Z560⟩,⟨Z1416,(R (R Z7053 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2318 109),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z595,Z5509,Z595,Z595⟩,⟨(R u93 Z1490 93),Z7093,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R u48 (R Z2456 u47 47) 48) u64 64)⟩,⟨⟨(R u84 Z177 84),Z4739,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z958 u17 17) u20 20),Z5966,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1821,(R (R Z7445 u16 16) u80 80),Z1821,Z1821⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z331,(R (R Z4917 u56 56) u120 120),Z331,Z331⟩,⟨Z1133,Z6266,Z1133,Z1133⟩,⟨Z1963,Z7652,Z1963,Z1963⟩,Z2992⟩,⟨⟨Z495,Z5148,Z495,Z495⟩,⟨Z1327,Z6602,Z1327,Z1327⟩,(R Z2214 u47 47),Z3390⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1534 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u65 Z221 65),Z4770,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1020 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1837,(R (R Z7472 u16 16) u80 80),Z1837,Z1837⟩,Z2753⟩,⟨⟨Z360,(R (R Z4983 u39 39) u103 103),Z360,Z360⟩,⟨Z1167,(R (R Z6341 u16 16) u80 80),Z1167,Z1167⟩,(R (R Z2053 u39 39) u56 56),(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z511,Z5215,Z511,Z511⟩,⟨Z1355,(R (R Z6784 u16 16) u80 80),Z1355,Z1355⟩,Z2242,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z721 u80 80),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1734 u33 33),Z7341,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 Z2553 113)⟩,⟨⟨Z275,Z4816,Z275,Z275⟩,⟨(R u84 Z1036 84),(R (R Z6110 u16 16) u80 80),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1859,Z7505,Z1859,Z1859⟩,(R (R Z2835 u120 120) u127 127)⟩,⟨⟨Z398,(R (R Z5030 u39 39) u103 103),Z398,Z398⟩,⟨Z1198,Z6418,Z1198,Z1198⟩,Z2150,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨Z545,(R (R Z5294 u56 56) u120 120),Z545,Z545⟩,⟨Z1395,Z6947,Z1395,Z1395⟩,Z2283,Z3528⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5762 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z7417 u16 16) u80 80),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u49 Z2591 49)⟩,⟨⟨Z295,Z4859,Z295,Z295⟩,⟨(R Z1091 u81 81),Z6182,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1917 109),Z7529,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R Z2971 u62 62)⟩,⟨⟨Z459,Z5095,Z459,Z459⟩,⟨(R u29 Z1267 29),Z6502,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2182,Z3333⟩,⟨⟨Z564,Z5447,Z564,Z564⟩,⟨(R u84 Z1441 84),(R (R Z7070 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2324 109),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z606,Z5522,Z606,Z606⟩,⟨(R u93 Z1496 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64)⟩,⟨⟨(R u84 Z181 84),Z4744,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z968 84),Z5986,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1825,(R (R Z7454 u16 16) u80 80),Z1825,Z1825⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z343,Z4930,Z343,Z343⟩,⟨Z1140,Z6286,Z1140,Z1140⟩,⟨Z1969,Z7742,Z1969,Z1969⟩,(R u63 Z3016 63)⟩,⟨⟨Z499,(R (R Z5157 u39 39) u103 103),Z499,Z499⟩,⟨Z1332,Z6638,Z1332,Z1332⟩,Z2224,Z3422⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5589,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1591 93),Z7309,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z233 65),Z4775,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1024 84),Z6058,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1847,(R (R Z7484 u16 16) u80 80),Z1847,Z1847⟩,(R u126 Z2768 126)⟩,⟨⟨Z369,Z4995,Z369,Z369⟩,⟨Z1177,Z6358,Z1177,Z1177⟩,(R (R (R Z2080 u103 103) u112 112) u120 120),(R u124 Z3087 124)⟩,⟨⟨Z519,Z5235,Z519,Z519⟩,⟨Z1359,Z6840,Z1359,Z1359⟩,Z2251,Z3493⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z5668 u56 56) u120 120),(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1749,(R (R Z7401 u16 16) u80 80),Z1749,Z1749⟩,(R u113 Z2557 113)⟩,⟨⟨Z282,Z4820,Z282,Z282⟩,⟨(R u84 Z1040 84),Z6126,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1863,Z7510,Z1863,Z1863⟩,Z2893⟩,⟨⟨(R Z403 u80 80),Z5058,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u32 Z1203 32),Z6438,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2158,(R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z550,Z5422,Z550,Z550⟩,⟨Z1407,Z6951,Z1407,Z1407⟩,(R u45 Z2298 45),Z3545⟩⟩,⟨⟨⟨Z148,Z3868,Z148,Z148⟩,⟨(R Z908 u17 17),(R (R Z5789 u39 39) u103 103),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1799,(R (R Z7423 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2605 113)⟩,⟨⟨Z299,(R (R Z4864 u56 56) u120 120),Z299,Z299⟩,⟨Z1101,Z6198,Z1101,Z1101⟩,⟨Z1936,Z7536,Z1936,Z1936⟩,(R u124 Z2976 124)⟩,⟨⟨Z471,(R (R Z5107 u39 39) u103 103),Z471,Z471⟩,⟨(R u93 Z1292 93),Z6538,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2186,Z3352⟩,⟨⟨Z569,(R (R Z5465 u39 39) u103 103),Z569,Z569⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7075 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u48 (R u45 Z2331 45) 48),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z613 u80 80),(R (R Z5528 u56 56) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u29 Z1502 29) 32),Z7206,(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩,(R u49 Z2495 49)⟩,⟨⟨Z185,Z4753,Z185,Z185⟩,⟨(R u84 Z972 84),Z6002,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1829,(R (R Z7459 u16 16) u80 80),Z1829,Z1829⟩,(R u49 Z2693 49)⟩,⟨⟨(R Z350 u103 103),(R (R Z4958 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1145,(R (R Z6306 u16 16) u80 80),Z1145,Z1145⟩,Z1973,(R u124 Z3029 124)⟩,⟨⟨Z503,(R (R Z5166 u39 39) u103 103),Z503,Z503⟩,⟨Z1344,Z6666,Z1344,Z1344⟩,Z2233,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z694 u16 16),Z5608,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z7314,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u49 Z2528 49)⟩,⟨⟨Z256,Z4799,Z256,Z256⟩,⟨(R u84 Z1028 84),Z6074,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1851,Z7492,Z1851,Z1851⟩,(R u126 Z2778 126)⟩,⟨⟨Z382,Z5014,Z382,Z382⟩,⟨Z1181,Z6378,Z1181,Z1181⟩,(R u45 Z2084 45),(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z531,(R (R Z5254 u56 56) u120 120),Z531,Z531⟩,⟨Z1368,Z6887,Z1368,Z1368⟩,(R Z2266 u60 60),Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z771 u80 80),(R (R Z5680 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1756,(R (R Z7405 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2577 49)⟩,⟨⟨Z287,(R (R Z4830 u39 39) u103 103),Z287,Z287⟩,⟨(R u29 Z1051 29),Z6142,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1868,Z7516,Z1868,Z1868⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z408 1),Z5066,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1228 84),Z6458,(R u84 Z1228 84),(R u84 Z1228 84)⟩,Z2170,Z3319⟩,⟨⟨Z556,Z5433,Z556,Z556⟩,⟨Z1411,Z6955,Z1411,Z1411⟩,(R u109 Z2313 109),Z3564⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z923 84),(R (R Z5798 u56 56) u120 120),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7428 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2615 113)⟩,⟨⟨Z314,(R (R Z4877 u39 39) u103 103),Z314,Z314⟩,⟨Z1111,Z6218,Z1111,Z1111⟩,⟨Z1946,Z7550,Z1946,Z1946⟩,(R u126 (R u124 Z2983 124) 126)⟩,⟨⟨Z478,Z5117,Z478,Z478⟩,⟨Z1309,Z6558,Z1309,Z1309⟩,Z2191,Z3359⟩,⟨⟨Z579,Z5474,Z579,Z579⟩,⟨(R u124 Z1455 124),(R (R Z7080 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2360 109),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3632,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z588 u16 16),Z5488,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z7088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u126 (R u109 Z2365 109) 126)⟩,⟨⟨Z174,Z4736,Z174,Z174⟩,⟨(R Z934 u81 81),Z5954,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1818,(R (R Z7437 u16 16) u80 80),Z1818,Z1818⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨(R Z325 u39 39),Z4911,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1119,Z6254,Z1119,Z1119⟩,⟨Z1960,Z7558,Z1960,Z1960⟩,(R u126 Z2989 126)⟩,⟨⟨Z489,Z5129,Z489,Z489⟩,⟨Z1322,Z6586,Z1322,Z1322⟩,Z2209,Z3382⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z618,(R (R Z5555 u56 56) u120 120),Z618,Z618⟩,⟨(R u93 Z1531 93),(R (R Z7295 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u1 Z195 1),Z4761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1017 84),Z6030,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,(R (R Z7468 u16 16) u80 80),Z1834,Z1834⟩,(R Z2731 u125 125)⟩,⟨⟨Z356,Z4972,Z356,Z356⟩,⟨Z1155,(R (R Z6326 u16 16) u80 80),Z1155,Z1155⟩,(R u48 Z2041 48),(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z508,Z5208,Z508,Z508⟩,⟨Z1350,(R (R Z6733 u16 16) u80 80),Z1350,Z1350⟩,Z2239,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z718 u80 80),(R (R Z5621 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1723,Z7336,Z1723,Z1723⟩,(R u113 Z2549 113)⟩,⟨⟨Z268,(R (R Z4805 u39 39) u103 103),Z268,Z268⟩,⟨(R u84 Z1033 84),Z6094,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1856,Z7499,Z1856,Z1856⟩,(R u63 Z2805 63)⟩,⟨⟨Z391,Z5023,Z391,Z391⟩,⟨Z1195,Z6402,Z1195,Z1195⟩,(R u109 Z2121 109),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z542,(R (R Z5281 u56 56) u120 120),Z542,Z542⟩,⟨(R Z1381 u31 31),(R (R Z6938 u16 16) u80 80),(R Z1381 u31 31),(R Z1381 u31 31)⟩,Z2277,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z883,(R (R Z5694 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1763 u97 97),(R (R Z7414 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u49 Z2588 49)⟩,⟨⟨Z292,Z4842,Z292,Z292⟩,⟨(R u93 Z1082 93),Z6170,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1880 45),Z7524,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u65 Z446 65),Z5092,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1254,Z6486,Z1254,Z1254⟩,Z2178,Z3325⟩,⟨⟨Z561,Z5444,Z561,Z561⟩,⟨(R u32 Z1419 32),Z7054,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u109 Z2319 109),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z599,(R (R Z5513 u39 39) u103 103),Z599,Z599⟩,⟨(R u93 Z1491 93),Z7110,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u48 (R (R Z2457 u16 16) u47 47) 48)⟩,⟨⟨Z178,Z4741,Z178,Z178⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5970 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1822,(R (R Z7447 u16 16) u80 80),Z1822,Z1822⟩,(R u124 Z2662 124)⟩,⟨⟨Z332,Z4922,Z332,Z332⟩,⟨Z1134,Z6270,Z1134,Z1134⟩,⟨Z1965,Z7660,Z1965,Z1965⟩,Z2999⟩,⟨⟨Z496,(R (R Z5149 u39 39) u103 103),Z496,Z496⟩,⟨Z1328,Z6606,Z1328,Z1328⟩,Z2217,Z3399⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5566,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z7305 u16 16) u80 80),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z226 65),Z4771,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1021 84),Z6046,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1838,(R (R Z7475 u16 16) u80 80),Z1838,Z1838⟩,(R Z2757 u56 56)⟩,⟨⟨Z363,(R (R Z4987 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1169 u31 31),(R (R Z6342 u16 16) u80 80),(R Z1169 u31 31),(R Z1169 u31 31)⟩,Z2069,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z512,(R (R Z5218 u56 56) u120 120),Z512,Z512⟩,⟨Z1356,(R (R Z6785 u16 16) u80 80),Z1356,Z1356⟩,(R u48 Z2243 48),Z3488⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3800,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z722,(R (R Z5634 u56 56) u120 120),Z722,Z722⟩,⟨(R Z1735 u33 33),(R (R Z7398 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2554 113)⟩,⟨⟨Z276,Z4817,Z276,Z276⟩,⟨(R u84 Z1037 84),Z6114,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1860,Z7506,Z1860,Z1860⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1199,Z6422,Z1199,Z1199⟩,Z2151,(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z546,(R (R Z5299 u56 56) u120 120),Z546,Z546⟩,⟨Z1400,Z6948,Z1400,Z1400⟩,(R u124 Z2284 124),Z3531⟩⟩,⟨⟨⟨Z139,Z3855,Z139,Z139⟩,⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7418 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2602 113)⟩,⟨⟨Z296,(R (R Z4860 u39 39) u103 103),Z296,Z296⟩,⟨Z1095,Z6186,Z1095,Z1095⟩,⟨(R (R Z1920 u97 97) u103 103),Z7532,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z460,Z5096,Z460,Z460⟩,⟨(R u93 Z1281 93),Z6506,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2183,Z3337⟩,⟨⟨Z565,Z5448,Z565,Z565⟩,⟨Z1442,(R (R Z7072 u16 16) u80 80),Z1442,Z1442⟩,(R u109 Z2326 109),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3647,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z607,(R (R Z5524 u39 39) u103 103),Z607,Z607⟩,⟨(R (R u93 Z1499 93) u125 125),Z7202,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2490 49)⟩,⟨⟨Z182,Z4745,Z182,Z182⟩,⟨(R u84 Z969 84),Z5990,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1826,(R (R Z7455 u16 16) u80 80),Z1826,Z1826⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z347,(R (R Z4933 u56 56) u120 120),Z347,Z347⟩,⟨Z1142,(R (R Z6294 u16 16) u80 80),Z1142,Z1142⟩,⟨Z1970,Z7770,Z1970,Z1970⟩,(R u63 Z3018 63)⟩,⟨⟨Z500,Z5158,Z500,Z500⟩,⟨Z1335,Z6642,Z1335,Z1335⟩,Z2229,Z3427⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z671,(R (R Z5590 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1593 93),Z7310,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2524 49)⟩,⟨⟨Z244,(R (R Z4776 u39 39) u103 103),Z244,Z244⟩,⟨(R u84 Z1025 84),Z6062,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1848,(R (R Z7486 u16 16) u80 80),Z1848,Z1848⟩,(R u126 Z2769 126)⟩,⟨⟨Z372,Z4996,Z372,Z372⟩,⟨Z1178,Z6362,Z1178,Z1178⟩,(R (R (R Z2081 u103 103) u112 112) u120 120),(R u124 Z3088 124)⟩,⟨⟨Z522,Z5238,Z522,Z522⟩,⟨Z1360,Z6848,Z1360,Z1360⟩,(R u48 Z2253 48),Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z5672 u39 39) u103 103),(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1751,(R (R Z7402 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2558 113)⟩,⟨⟨Z284,(R (R Z4822 u56 56) u120 120),Z284,Z284⟩,⟨(R u84 Z1041 84),Z6130,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1865,Z7512,Z1865,Z1865⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z404 u80 80),Z5061,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u32 Z1209 32),Z6442,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2159,(R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z551,Z5425,Z551,Z551⟩,⟨Z1408,Z6952,Z1408,Z1408⟩,(R u45 Z2301 45),Z3546⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z920 84),(R (R Z5790 u39 39) u103 103),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,(R (R Z7424 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2612 113)⟩,⟨⟨Z300,Z4869,Z300,Z300⟩,⟨Z1102,Z6202,Z1102,Z1102⟩,⟨Z1937,Z7537,Z1937,Z1937⟩,(R u126 Z2978 126)⟩,⟨⟨Z472,Z5109,Z472,Z472⟩,⟨(R u93 Z1293 93),Z6542,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2187,Z3353⟩,⟨⟨Z573,Z5466,Z573,Z573⟩,⟨(R u124 Z1449 124),(R (R Z7076 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u48 (R u45 Z2333 45) 48),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3691,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z614 u80 80),(R (R Z5543 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z7209,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u84 Z186 84),Z4755,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z979,Z6006,Z979,Z979⟩,⟨Z1830,(R (R Z7461 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z351 u103 103),Z4959,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1147,(R (R Z6310 u16 16) u80 80),Z1147,Z1147⟩,Z1974,(R u124 Z3033 124)⟩,⟨⟨Z504,(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),Z504,Z504⟩,⟨Z1345,Z6690,Z1345,Z1345⟩,Z2235,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z695 u16 16),(R (R Z5609 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z7315,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64)⟩,(R u49 Z2529 49)⟩,⟨⟨Z261,Z4800,Z261,Z261⟩,⟨(R u84 Z1029 84),Z6078,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1852,Z7494,Z1852,Z1852⟩,(R u126 Z2780 126)⟩,⟨⟨Z383,Z5015,Z383,Z383⟩,⟨Z1184,Z6382,Z1184,Z1184⟩,(R u45 Z2089 45),(R u124 Z3092 124)⟩,⟨⟨Z533,(R (R Z5269 u39 39) u103 103),Z533,Z533⟩,⟨Z1369,Z6903,Z1369,Z1369⟩,Z2270,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z772 u80 80),(R (R Z5681 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1759 u97 97),(R (R Z7408 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2578 49)⟩,⟨⟨Z288,Z4831,Z288,Z288⟩,⟨(R Z1065 u17 17),Z6146,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1869,Z7517,Z1869,Z1869⟩,(R Z2942 u125 125)⟩,⟨⟨Z429,(R (R Z5069 u56 56) u120 120),Z429,Z429⟩,⟨Z1230,Z6462,Z1230,Z1230⟩,Z2171,Z3320⟩,⟨⟨Z557,Z5434,Z557,Z557⟩,⟨Z1412,Z6956,Z1412,Z1412⟩,(R u109 Z2314 109),Z3566⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3883,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z924 84),(R (R Z5803 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7430 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u113 Z2617 113)⟩,⟨⟨Z317,(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),Z317,Z317⟩,⟨Z1113,(R (R Z6234 u16 16) u80 80),Z1113,Z1113⟩,⟨Z1948,Z7552,Z1948,Z1948⟩,(R u126 (R u124 Z2984 124) 126)⟩,⟨⟨Z479,Z5118,Z479,Z479⟩,⟨Z1310,Z6562,Z1310,Z1310⟩,Z2192,Z3372⟩,⟨⟨Z580,(R (R Z5477 u56 56) u120 120),Z580,Z580⟩,⟨(R u124 (R u84 Z1459 84) 124),Z7082,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u126 (R u109 Z2361 109) 126),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3633,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z593,(R (R Z5490 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1487 93),Z7089,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2421 109)⟩,⟨⟨(R u84 Z175 84),Z4737,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z936,Z5958,Z936,Z936⟩,⟨Z1819,(R (R Z7442 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨Z328,Z4912,Z328,Z328⟩,⟨Z1128,Z6258,Z1128,Z1128⟩,⟨Z1961,Z7559,Z1961,Z1961⟩,(R u126 Z2990 126)⟩,⟨⟨Z491,(R (R Z5130 u39 39) u103 103),Z491,Z491⟩,⟨Z1323,Z6590,Z1323,Z1323⟩,(R Z2211 u47 47),Z3384⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5559 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1532 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u1 Z207 1),(R (R Z4764 u56 56) u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1018 84),Z6034,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1835,(R (R Z7470 u16 16) u80 80),Z1835,Z1835⟩,Z2734⟩,⟨⟨Z357,Z4973,Z357,Z357⟩,⟨Z1158,(R (R Z6330 u16 16) u80 80),Z1158,Z1158⟩,(R u48 Z2045 48),(R u124 Z3081 124)⟩,⟨⟨Z509,Z5213,Z509,Z509⟩,⟨Z1353,(R (R Z6781 u16 16) u80 80),Z1353,Z1353⟩,Z2240,Z3463⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3795,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z719 u80 80),(R (R Z5625 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1729,Z7337,Z1729,Z1729⟩,(R u113 Z2550 113)⟩,⟨⟨Z269,Z4806,Z269,Z269⟩,⟨(R u84 Z1034 84),Z6102,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1857,Z7502,Z1857,Z1857⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z392,(R (R Z5025 u56 56) u120 120),Z392,Z392⟩,⟨Z1196,Z6410,Z1196,Z1196⟩,(R u109 Z2122 109),(R u124 Z3098 124)⟩,⟨⟨Z543,(R (R Z5285 u39 39) u103 103),Z543,Z543⟩,⟨(R Z1383 u31 31),(R (R Z6944 u16 16) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u124 Z2278 124),Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3849,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z900,(R (R Z5753 u39 39) u103 103),Z900,Z900⟩,⟨Z1765,(R (R Z7415 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2589 49)⟩,⟨⟨Z293,Z4843,Z293,Z293⟩,⟨(R u93 Z1083 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z7525,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨(R u65 Z447 65),Z5093,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1255 29),Z6494,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2179,Z3327⟩,⟨⟨Z562,Z5445,Z562,Z562⟩,⟨(R u32 Z1425 32),(R (R Z7068 u16 16) u80 80),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u109 Z2321 109),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z600,Z5514,Z600,Z600⟩,⟨(R u93 Z1493 93),(R (R Z7188 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64)⟩,⟨⟨(R u84 Z179 84),Z4742,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z960 u17 17) u20 20),Z5974,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1823,(R (R Z7451 u16 16) u80 80),Z1823,Z1823⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨Z334,Z4925,Z334,Z334⟩,⟨Z1137,Z6278,Z1137,Z1137⟩,⟨Z1966,Z7664,Z1966,Z1966⟩,(R u63 Z3011 63)⟩,⟨⟨Z497,Z5150,Z497,Z497⟩,⟨Z1329,Z6614,Z1329,Z1329⟩,Z2220,Z3408⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5568 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7307,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u65 Z227 65),Z4772,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1022 84),Z6050,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1845,(R (R Z7477 u16 16) u80 80),Z1845,Z1845⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨Z365,Z4992,Z365,Z365⟩,⟨(R Z1172 u31 31),Z6350,(R Z1172 u31 31),(R Z1172 u31 31)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z513,(R (R Z5227 u39 39) u103 103),Z513,Z513⟩,⟨Z1357,(R (R Z6787 u16 16) u80 80),Z1357,Z1357⟩,(R u48 Z2247 48),Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3811,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z724,(R (R Z5639 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1736 u33 33),(R (R Z7399 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2555 113)⟩,⟨⟨Z277,(R (R Z4818 u39 39) u103 103),Z277,Z277⟩,⟨(R u84 Z1038 84),Z6118,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1861,Z7507,Z1861,Z1861⟩,(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,⟨⟨(R Z401 u80 80),(R (R Z5038 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1200,Z6426,Z1200,Z1200⟩,Z2156,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z547,Z5418,Z547,Z547⟩,⟨Z1403,Z6949,Z1403,Z1403⟩,(R u124 Z2288 124),Z3536⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨(R (R Z906 u17 17) u20 20),Z5768,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),(R (R Z7419 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2603 113)⟩,⟨⟨Z297,Z4861,Z297,Z297⟩,⟨Z1096,Z6190,Z1096,Z1096⟩,⟨Z1924,Z7533,Z1924,Z1924⟩,(R u126 (R u124 Z2973 124) 126)⟩,⟨⟨Z465,(R (R Z5098 u56 56) u120 120),Z465,Z465⟩,⟨(R u93 Z1286 93),Z6518,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2184,Z3339⟩,⟨⟨Z567,(R (R Z5450 u56 56) u120 120),Z567,Z567⟩,⟨(R u124 Z1443 124),(R (R Z7073 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R (R u109 Z2328 109) u125 125),Z3594⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,⟨Z611,Z5525,Z611,Z611⟩,⟨Z1500,Z7203,Z1500,Z1500⟩,(R u49 Z2491 49)⟩,⟨⟨(R u84 Z183 84),(R (R Z4747 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z970 84),Z5994,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1827,(R (R Z7456 u16 16) u80 80),Z1827,Z1827⟩,Z2681⟩,⟨⟨(R Z348 u103 103),Z4954,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1143,(R (R Z6298 u16 16) u80 80),Z1143,Z1143⟩,Z1971,(R Z3023 u60 60)⟩,⟨⟨Z501,(R (R Z5161 u56 56) u120 120),Z501,Z501⟩,⟨Z1341,Z6658,Z1341,Z1341⟩,Z2230,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z692 u16 16),Z5591,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1604 u96 96) u127 127),Z7311,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u49 Z2525 49)⟩,⟨⟨Z247,Z4777,Z247,Z247⟩,⟨(R u84 Z1026 84),Z6066,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1849,Z7490,Z1849,Z1849⟩,Z2770⟩,⟨⟨(R Z379 u16 16),(R (R Z4998 u56 56) u120 120),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1179,Z6366,Z1179,Z1179⟩,(R (R Z2082 u112 112) u120 120),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z524,(R (R Z5239 u39 39) u103 103),Z524,Z524⟩,⟨Z1362,Z6857,Z1362,Z1362⟩,(R u48 Z2255 48),Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3822,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z767,Z5673,Z767,Z767⟩,⟨Z1753,(R (R Z7403 u16 16) u80 80),Z1753,Z1753⟩,Z2575⟩,⟨⟨Z285,Z4826,Z285,Z285⟩,⟨Z1042,Z6134,Z1042,Z1042⟩,⟨Z1866,Z7513,Z1866,Z1866⟩,(R Z2916 u61 61)⟩,⟨⟨(R Z405 u80 80),Z5064,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u32 Z1215 32),Z6450,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2161,Z3317⟩,⟨⟨Z554,(R (R Z5427 u56 56) u120 120),Z554,Z554⟩,⟨Z1409,Z6953,Z1409,Z1409⟩,(R u45 Z2306 45),Z3547⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨(R u84 Z921 84),(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1801,(R (R Z7425 u16 16) u80 80),Z1801,Z1801⟩,(R u113 Z2613 113)⟩,⟨⟨Z302,(R (R Z4872 u56 56) u120 120),Z302,Z302⟩,⟨Z1107,Z6206,Z1107,Z1107⟩,⟨Z1940,Z7546,Z1940,Z1940⟩,(R u126 Z2979 126)⟩,⟨⟨Z475,(R (R Z5111 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1304 u81 81),Z6546,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2188,Z3355⟩,⟨⟨Z574,(R (R Z5469 u56 56) u120 120),Z574,Z574⟩,⟨(R u84 Z1453 84),(R (R Z7077 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2336 45),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z615,Z5545,Z615,Z615⟩,⟨(R u29 Z1505 29),Z7213,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2499 49)⟩,⟨⟨(R u84 Z187 84),Z4756,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z980,Z6014,Z980,Z980⟩,⟨Z1831,(R (R Z7462 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z352 u103 103),(R (R Z4962 u56 56) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1148,(R (R Z6314 u16 16) u80 80),Z1148,Z1148⟩,Z1975,(R u124 Z3034 124)⟩,⟨⟨Z505,Z5172,Z505,Z505⟩,⟨Z1347,Z6694,Z1347,Z1347⟩,Z2236,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z696,Z5610,Z696,Z696⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z7317,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩,(R u49 Z2530 49)⟩,⟨⟨Z262,Z4801,Z262,Z262⟩,⟨(R u84 Z1030 84),Z6082,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1853,Z7495,Z1853,Z1853⟩,(R Z2783 u120 120)⟩,⟨⟨Z385,(R (R Z5017 u56 56) u120 120),Z385,Z385⟩,⟨Z1186,Z6386,Z1186,Z1186⟩,(R u109 Z2110 109),(R u124 Z3094 124)⟩,⟨⟨Z536,(R (R Z5273 u56 56) u120 120),Z536,Z536⟩,⟨Z1370,Z6925,Z1370,Z1370⟩,(R u124 Z2271 124),Z3503⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z773 u80 80),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1760 u97 97),(R (R Z7409 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u49 Z2579 49)⟩,⟨⟨Z289,(R (R Z4834 u56 56) u120 120),Z289,Z289⟩,⟨(R u93 Z1070 93),Z6154,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1870,Z7519,Z1870,Z1870⟩,Z2946⟩,⟨⟨(R u65 Z434 65),Z5088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1233 84),Z6466,(R u84 Z1233 84),(R u84 Z1233 84)⟩,Z2173,Z3321⟩,⟨⟨Z558,(R (R Z5435 u39 39) u103 103),Z558,Z558⟩,⟨Z1413,Z6957,Z1413,Z1413⟩,(R u109 Z2315 109),Z3574⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3885,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z926,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z926,Z926⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7431 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2626⟩,⟨⟨Z321,(R (R Z4885 u56 56) u120 120),Z321,Z321⟩,⟨Z1114,Z6238,Z1114,Z1114⟩,⟨Z1951,Z7553,Z1951,Z1951⟩,(R u126 (R u124 Z2985 124) 126)⟩,⟨⟨Z483,(R (R Z5119 u39 39) u103 103),Z483,Z483⟩,⟨Z1316,Z6570,Z1316,Z1316⟩,Z2197,Z3373⟩,⟨⟨Z581,(R (R Z5481 u39 39) u103 103),Z581,Z581⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z7084,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,(R u109 Z2362 109),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31160 ok31160)
